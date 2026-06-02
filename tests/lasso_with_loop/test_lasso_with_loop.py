from cert import run

def test_cert():
    assert run("./tests/lasso_with_loop/test.ari", "./tests/lasso_with_loop/test.cert")

def test_fail():
    assert not run("./tests/lasso_with_loop/test.ari", "./tests/lasso_with_loop/fail.cert")