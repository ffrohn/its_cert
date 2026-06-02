from cert import run

def test_empty():
    assert not run("./tests/inc/test.ari", "./tests/inc/empty.cert")

def test_free_vars_1():
    assert not run("./tests/inc/test.ari", "./tests/inc/free_vars_1.cert")

def test_free_vars_2():
    assert not run("./tests/inc/test.ari", "./tests/inc/free_vars_2.cert")

def test_inactive():
    assert not run("./tests/inc/test.ari", "./tests/inc/inactive.cert")

def test_no_initial():
    assert not run("./tests/inc/test.ari", "./tests/inc/no_initial.cert")

def test_no_specialization():
    assert not run("./tests/inc/test.ari", "./tests/inc/no_specialization.cert")

def test_not_closed():
    assert not run("./tests/inc/test.ari", "./tests/inc/not_closed.cert")

def test_perfect():
    assert run("./tests/inc/test.ari", "./tests/inc/perfect.cert")

def test_restrictive():
    assert run("./tests/inc/test.ari", "./tests/inc/restrictive.cert")

def test_split1():
    assert run("./tests/inc/test.ari", "./tests/inc/split1.cert")

def test_split2():
    assert not run("./tests/inc/test.ari", "./tests/inc/split2.cert")

def test_trivial():
    assert not run("./tests/inc/test.ari", "./tests/inc/trivial.cert")
