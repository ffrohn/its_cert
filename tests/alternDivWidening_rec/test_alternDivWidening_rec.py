from cert import run

def test_cert():
    assert run("./tests/alternDivWidening_rec/test.ari", "./tests/alternDivWidening_rec/test.cert")

def test_fail():
    assert not run("./tests/alternDivWidening_rec/test.ari", "./tests/alternDivWidening_rec/fail.cert")
