import sys
from typing import List, Dict

from sexpdata import dumps, loads
from pysmt import typing
from pysmt.fnode import FNode
from pysmt.smtlib.parser import SmtLibParser, Tokenizer
from pathlib import Path
import tempfile
from pysmt.shortcuts import is_sat, FALSE, And, Exists, Equals, is_valid, Implies, TRUE, Or, INT
from pysmt.shortcuts import Symbol as Sym

from sexpdata import Symbol

# left-hand side of a rule
# the arguments are variables, represented by strings
# locations are represented by strings as well
class Lhs:
    def __init__(self, loc: str, children: List[str]):
        self.loc = loc
        self.children = children

# right-hand side of a rule
# the argumentsare SMT-LIB expressions (i.e., FNodes)
class Rhs:
    def __init__(self, loc: str, children: List[FNode]):
        self.loc = loc
        self.children = children

class Rule:
    def __init__(self, lhs: Lhs, rhs: Rhs, guard: FNode):
        self.lhs = lhs
        self.rhs = rhs
        self.guard = guard

    # Transforms the rule into a transition formula.
    # More precisely, it transforms
    # f(x_1,...,f_n) -> g(t_1,...,t_m) [\phi] to
    # \phi /\ @1 = t1 /\ ... /\ @m = t_m
    def to_formula(self) -> FNode:
        res = self.guard
        cnt = 0
        for t in self.rhs.children:
            # in SMT-LIB, identifiers starting with @ are reserved for internal use of solvers
            res = And(res, Equals(Sym("@" + str(cnt), INT), t))
            cnt += 1
        all_vars = res.get_free_variables()
        bound_vars = self.lhs.children
        free_vars = []
        for x in all_vars:
            if str(x) not in bound_vars:
                free_vars.append(x)
        if len(free_vars) > 0:
            res = Exists(free_vars, res)
        return res

    def has_free_vars(self) -> bool:
        var_sets = [self.guard.get_free_variables()]
        for t in self.rhs.children:
            var_sets.append(t.get_free_variables())
        for xs in var_sets:
            for x in xs:
                if str(x) not in self.lhs.children:
                    return True
        return False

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

def parse_lhs(sexp, signature: Dict[str, int]) -> Lhs:
    f = sexp[0]
    assert f in signature
    arity = signature[f]
    assert len(sexp) == arity + 1
    i = 1
    children = []
    while i < len(sexp):
        assert isinstance(sexp[i], Symbol)
        children.append(str(sexp[i]))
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
    tmp = tempfile.NamedTemporaryFile()
    with open(tmp.name, 'w') as file:
        file.write(s)
    with open(tmp.name, 'r') as file:
        tokens = Tokenizer(file)
        return parser.get_expression(tokens)

def parse_rhs(sexp, signature: Dict[str, int], parser: SmtLibParser) -> Rhs:
    f = sexp[0]
    assert f in signature
    arity = signature[f]
    assert len(sexp) == arity + 1
    i = 1
    children = []
    while i < len(sexp):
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
        assert sexp[idx][2][0] == Symbol('->')
        arity = len(sexp[idx][2]) - 2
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
    def __init__(self, params: List[str], body: FNode):
        assert(len(params) == len(set(params)))
        self.params = params
        self.body = body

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
            declare_var(p, parser)
            parameters.append(str(p[0]))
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

def check_cert(its: ITS, certificate: Cert):
    # constant function that maps to false
    false_fun = FunDef([], FALSE())
    successor_its = ITS(its.signature, its.entrypoint, certificate.successor)
    cnt = 1
    # we do not support free variables in the successor relation to make our live easier
    for s in certificate.successor:
        if s.has_free_vars():
            print("uncert")
            print("successor relation has free variables")
            print("failed at rule number " + str(cnt))
            return
        cnt += 1
    # we do not support free variables in the recurrent set as the semantics would be unclear
    for k, v in certificate.recurrent_set.items():
        for x in v.body.get_free_variables():
            if str(x) not in v.params:
                print("uncert")
                print("recurrent set has free variables")
                print("failed at location " + k)
                return
    # intersect the recurrent set with the active states
    for k,v in certificate.recurrent_set.items():
        rules = successor_its.rules_from(k)
        active = FALSE()
        for r in rules:
            subs = {}
            idx = 0
            for x in v.params:
                subs[Sym(x, INT)] = Sym(r.lhs.children[idx], INT)
                idx += 1
            active = Or(active, r.guard.substitute(subs))
        certificate.recurrent_set[k].body = And(v.body, active)
    # check if the recurrent set contains an initial state
    if not is_sat(certificate.recurrent_set.get(its.entrypoint, false_fun).body):
        print("uncert")
        print("failed to show that the recurrent set contains an initial state")
        return
    cnt = 1
    # check if the successor relation is a subset of the original transition relation
    for s in certificate.successor:
        rules = its.rules_from_to(s.lhs.loc, s.rhs.loc)
        conclusion = FALSE()
        for r in rules:
            conclusion = Or(conclusion, r.to_formula())
        if not is_valid(Implies(s.to_formula(), conclusion)):
            print("uncert")
            print("failed to show that the successor relation is a subset of the transition relation")
            print("failed at rule number " + str(cnt))
            return
        cnt += 1
    cnt = 1
    # check if the recurrent set is closed under the successo relation
    for s in certificate.successor:
        src = certificate.recurrent_set.get(s.lhs.loc, false_fun)
        dest = certificate.recurrent_set.get(s.rhs.loc, false_fun)
        src_subs = {}
        dest_subs = {}
        idx = 0
        for x in src.params:
            src_subs[Sym(x, INT)] = Sym(s.lhs.children[idx], INT)
            idx += 1
        idx = 0
        for x in dest.params:
            dest_subs[Sym(x, INT)] = s.rhs.children[idx]
            idx += 1
        if not is_valid(Implies(And(src.body.substitute(src_subs), s.guard), dest.body.substitute(dest_subs))):
            print("uncert")
            print("failed to show that the recurrent set is closed under the successor relation")
            print("failed at rule number " + str(cnt))
            return
        cnt += 1
    print("cert")

if __name__ == '__main__':
    args = sys.argv[1:]
    assert len(args) == 2
    ari_str = args[0]
    cert_str = args[1]
    ari_content = Path(ari_str).read_text()
    cert_content = Path(cert_str).read_text()
    ari_sexp = loads('(' + ari_content + ')')
    cert_sexp = loads('(' + cert_content + ')')
    its = parse_ari(ari_sexp)
    cert = parse_cert(cert_sexp, its.signature)
    check_cert(its, cert)
