import sys
from typing import List, Dict

from sexpdata import dumps, loads
from pysmt import typing
from pysmt.fnode import FNode
from pysmt.smtlib.parser import SmtLibParser, Tokenizer
from pathlib import Path
from pysmt.shortcuts import is_sat, FALSE, And, Exists, Equals, is_valid, Implies, TRUE, Or, INT, Int, FreshSymbol, Not, get_model
from pysmt.shortcuts import Symbol as Sym
from pysmt.oracles import get_logic
from io import StringIO

from sexpdata import Symbol

# left-hand side of a rule
# the arguments are variables
# locations are represented by strings
class Lhs:
    def __init__(self, loc: str, children: List[Symbol]):
        self.loc = loc
        self.children = children

    def subs(self, subs):
        children = []
        for c in self.children:
            children.append(subs[c] if c in subs else c)
        return Lhs(self.loc, children)

# right-hand side of a rule
# the arguments are SMT-LIB expressions (i.e., FNodes)
class Rhs:
    def __init__(self, loc: str, children: List[FNode]):
        self.loc = loc
        self.children = children

    def subs(self, subs):
        children = []
        for c in self.children:
            children.append(c.substitute(subs))
        return Rhs(self.loc, children)

class Rule:
    def __init__(self, lhs: Lhs, rhs: Rhs, guard: FNode):
        self.lhs = lhs
        self.rhs = rhs
        self.guard = guard

    def vars(self):
        res = self.guard.get_free_variables()
        for t in self.rhs.children:
            res = res.union(t.get_free_variables())
        return res

    def free_vars(self):
        return self.vars() - set(self.lhs.children)

    # Transforms the rule into a transition formula.
    # More precisely, it transforms
    # f(x_1,...,f_n) -> g(t_1,...,t_m) [\phi] to
    # \exists @1,...,@m. \phi /\ @1 = t1 /\ ... /\ @m = t_m
    def to_formula(self) -> FNode:
        res = self.guard
        cnt = 0
        for t in self.rhs.children:
            res = And(res, Equals(get_fresh_symbol(), t))
            cnt += 1
        fvars = self.free_vars()
        if len(fvars) > 0:
            res = Exists(fvars, res)
        return res

    def subs(self, subs):
        lhs = self.lhs.subs(subs)
        rhs = self.rhs.subs(subs)
        guard = self.guard.substitute(subs)
        return Rule(lhs, rhs, guard)

# the signature maps locations to their arity
class ITS:
    def __init__(self, signature: Dict[str, int], entrypoint: str, rules: List[Rule]):
        self.signature = signature
        self.entrypoint = entrypoint
        self.rules = rules

    # returns all rules that lead from the given source to the given destination
    def rules_from_to(self, src: str, dest: str) -> List[Rule]:
        res = []
        for r in self.rules:
            if r.lhs.loc == src and r.rhs.loc == dest:
                res.append(r)
        return res

    # returns all rules that originate from the given source
    def rules_from(self, src: str) -> List[Rule]:
        res = []
        for r in self.rules:
            if r.lhs.loc == src:
                res.append(r)
        return res

    def source_locations(self):
        res = set()
        for r in self.rules:
            res.add(r.lhs.loc)
        return res

def parse_lhs(sexp, signature: Dict[str, int]) -> Lhs:
    if isinstance(sexp, Symbol):
        f = sexp
    else:
        f = sexp[0]
    assert f in signature
    arity = signature[f]
    assert (arity == 0 and isinstance(sexp, Symbol)) or len(sexp) == arity + 1
    i = 1
    children = []
    while i < arity + 1:
        assert isinstance(sexp[i], Symbol)
        children.append(Sym(str(sexp[i]), INT))
        i += 1
    return Lhs(f, children)

# declares the given symbol as a variable in the given parser
# TODO all variables are declared as integers, so this breaks as soon as we allow variables of other types
def declare_var(sexp, parser: SmtLibParser):
    assert isinstance(sexp, Symbol)
    s = str(sexp)
    sym = parser.env.formula_manager.get_or_create_symbol(s, typing.INT)
    parser.cache.bind(s, sym)

# declares all variables that occur in the given sexpression
def declare_vars(sexp, parser: SmtLibParser):
    if isinstance(sexp, Symbol) and not sexp.isdigit() and sexp not in [Symbol('true'), Symbol('false')]:
        declare_var(sexp, parser)
    elif isinstance(sexp, List):
        idx = 1
        while idx < len(sexp):
            declare_vars(sexp[idx], parser)
            idx += 1

# parses an SMT-LIB expression
def parse_expr(sexp, parser: SmtLibParser) -> FNode:
    declare_vars(sexp, parser)
    s = dumps(sexp)
    # TODO for some reason, the parser fails in these cases
    if s == 'true':
        return TRUE()
    if s == 'false':
        return FALSE()
    if s.isdigit():
        return Int(int(s))
    if isinstance(sexp, Symbol):
        return parser.cache.get(str(sexp))
    stream = StringIO(s)
    tokens = Tokenizer(stream)
    return parser.get_expression(tokens)

def parse_rhs(sexp, signature: Dict[str, int], parser: SmtLibParser) -> Rhs:
    if isinstance(sexp, Symbol):
        f = sexp
    else:
        f = sexp[0]
    assert f in signature
    arity = signature[f]
    assert (arity == 0 and isinstance(sexp, Symbol)) or len(sexp) == arity + 1
    i = 1
    children = []
    while i < arity + 1:
        children.append(parse_expr(sexp[i], parser))
        i += 1
    return Rhs(f, children)

def parse_rule(sexp, signature: Dict[str, int]) -> Rule:
    assert len(sexp) >= 3
    assert sexp[0] == Symbol('rule')
    lhs = parse_lhs(sexp[1], signature)
    guard_sexp = sexp[4] if len(sexp) >= 4 and sexp[3] == Symbol(':guard') else Symbol('true')
    parser = SmtLibParser()
    rhs = parse_rhs(sexp[2], signature, parser)
    guard = parse_expr(guard_sexp, parser)
    return Rule(lhs, rhs, guard)

# parses an ITS in the ARI format
def parse_ari(sexp):
    assert len(sexp) >= 5
    assert sexp[0] == [Symbol('format'), Symbol('LCTRS')]
    assert sexp[1] == [Symbol('theory'), Symbol('Ints')]
    assert sexp[2][0] == Symbol('fun')
    idx = 2
    signature = {}
    while sexp[idx][0] == Symbol('fun'):
        if sexp[idx][2][0] == Symbol('->'):
            arity = len(sexp[idx][2]) - 2
        else:
            arity = 0
        signature[sexp[idx][1]] = arity
        idx += 1
    assert sexp[idx][0] == Symbol('entrypoint')
    entrypoint = sexp[idx][1]
    assert entrypoint in signature
    idx += 1
    assert sexp[idx][0] == Symbol('rule')
    rules = []
    while idx < len(sexp) and sexp[idx][0] == Symbol('rule'):
        rules.append(parse_rule(sexp[idx], signature))
        idx += 1
    return ITS(signature, entrypoint, rules)

# a function definition, consisting of a list of pairwise different parameters and the function body
class FunDef:
    def __init__(self, params: List[Symbol], body: FNode):
        assert(len(params) == len(set(params)))
        self.params = params
        self.body = body

    def subs(self, s):
        new_params = []
        for p in self.params:
            new_params.append(s[p] if p in s else p)
        return FunDef(new_params, self.body.substitute(s))

    def vars(self):
        res = set()
        res = res.union(self.params)
        res = res.union(self.body.get_free_variables())
        return res

# a certificate, consisting of a recurrent set and the successor relation
# a recurrent set rs is represented by a mapping from locations to Boolean functions
# then f(c_1,...,c_n) is contained in the set if rs(f)(c_1,...,c_n) is true
# the successor relation is given by a set of rules
class Cert:
    def __init__(self, recurrent_set: Dict[str, FunDef], successor: List[Rule]):
        self.recurrent_set = recurrent_set
        self.successor = successor

def parse_recurrent_set(sexp, signature: Dict[str, int]) -> Dict[str, FunDef]:
    res = {}
    for child in sexp:
        assert child[0] == Symbol('define-fun')
        f = child[1]
        assert f not in res
        arity = signature[f]
        parameter_sexp = child[2]
        parameters = []
        assert len(parameter_sexp) == arity
        assert child[3] == Symbol('Bool')
        parser = SmtLibParser()
        for p in parameter_sexp:
            declare_var(p[0], parser)
            parameters.append(Sym(str(p[0]), INT))
        cond = parse_expr(child[4], parser)
        res[f] = FunDef(parameters, cond)
    return res

def parse_successor(sexp, signature: Dict[str, int]) -> List[Rule]:
    res = []
    for child in sexp:
        res.append(parse_rule(child, signature))
    return res

def parse_cert(sexp, signature: Dict[str, int]) -> Cert:
    assert len(sexp) == 2
    assert sexp[0][0] == Symbol('recurrent-set')
    recurrent_set = parse_recurrent_set(sexp[0][1], signature)
    assert sexp[1][0] == Symbol('successor')
    successor = parse_successor(sexp[1][1], signature)
    return Cert(recurrent_set, successor)

def get_fresh_symbol():
    return FreshSymbol(typename=INT, template="x_%d")

# renames all variables in the given object
def get_fresh_variant(f):
    subs = {}
    for x in f.vars():
        subs[x] = get_fresh_symbol()
    return f.subs(subs)

def check_cert(its: ITS, certificate: Cert) -> bool:
    # constant function that maps to false
    false_fun = FunDef([], FALSE())
    successor_its = ITS(its.signature, its.entrypoint, certificate.successor)
    cnt = 1
    # we do not support free variables in the recurrent set as the semantics would be unclear
    for k, v in certificate.recurrent_set.items():
        for x in v.body.get_free_variables():
            if x not in v.params:
                print("recurrent set has free variables")
                print("failed at location " + k)
                return False
    # check if the recurrent set contains an initial state
    if not is_sat(certificate.recurrent_set.get(its.entrypoint, false_fun).body):
        print("failed to show that the recurrent set contains an initial state")
        return False
    cnt = 1
    # check if the successor relation is a subset of the original transition relation
    for s in certificate.successor:
        rules = its.rules_from_to(s.lhs.loc, s.rhs.loc)
        disjuncts = []
        for r in rules:
            renamed = get_fresh_variant(r)
            subs = {}
            idx = 0
            for x in renamed.lhs.children:
                subs[x] = s.lhs.children[idx]
                idx += 1
            renamed = renamed.subs(subs)
            idx = 0
            subs = {}
            conjuncts = []
            for x in s.rhs.children:
                y = renamed.rhs.children[idx]
                if y.is_symbol():
                    subs[y] = x
                else:
                    conjuncts.append(Equals(x, renamed.rhs.children[idx]))
                idx += 1
            renamed = renamed.subs(subs)
            conjuncts.append(renamed.guard)
            conj = And(conjuncts)
            fvars = conj.get_free_variables() - set(s.lhs.children)
            if fvars:
                conj = Exists(fvars, conj)
            disjuncts.append(conj)
        formula = Implies(s.to_formula(), Or(disjuncts))
        logic = get_logic(formula)
        if not is_valid(formula, logic=logic):
            print("failed to show that the successor relation is a subset of the transition relation")
            print("failed at rule number " + str(cnt))
            print(s.to_formula().serialize())
            print(Or(disjuncts).serialize())
            return False
        cnt += 1
    # check if the recurrent set is closed under the successor relation
    src_locs = successor_its.source_locations()
    if its.entrypoint not in src_locs:
        print("failed to show that the recurrent set is closed under the successor relation")
        print("failed at initial location")
        return False
    for l in successor_its.source_locations():
        src = get_fresh_variant(certificate.recurrent_set.get(l, false_fun))
        disjuncts = []
        for s in successor_its.rules_from(l):
            dest = get_fresh_variant(certificate.recurrent_set.get(s.rhs.loc, false_fun))
            s_subs = {}
            idx = 0
            for x in src.params:
                s_subs[s.lhs.children[idx]] = x
                idx += 1
            conjuncts = [s.guard.substitute(s_subs)]
            d_subs = {}
            idx = 0
            for x in dest.params:
                d_subs[x] = s.rhs.children[idx].substitute(s_subs)
                idx += 1
            conjuncts.append(dest.body.substitute(d_subs))
            conc = And(conjuncts)
            fvars = s.free_vars()
            if fvars:
                conc = Exists(fvars, conc)
            disjuncts.append(conc)
        formula = Implies(src.body, Or(disjuncts))
        logic = get_logic(formula)
        if not is_valid(formula, logic=logic):
            print("failed to show that the recurrent set is closed under the successor relation")
            print("failed at location " + l)
            print(src.body.serialize())
            print(Or(disjuncts).serialize())
            return False
    return True

def run(ari_str: str, cert_str: str) -> bool:
    ari_content = Path(ari_str).read_text()
    cert_content = Path(cert_str).read_text()
    ari_sexp = loads('(' + ari_content + ')')
    cert_sexp = loads(cert_content)
    its = parse_ari(ari_sexp)
    cert = parse_cert(cert_sexp, its.signature)
    return check_cert(its, cert)

if __name__ == '__main__':
    args = sys.argv[1:]
    assert len(args) == 2
    sys.setrecursionlimit(10000)
    if run(args[0], args[1]):
        print("cert")
    else:
        print("uncert")
