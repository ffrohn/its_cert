from cert import run

def test_cert():
    assert run("./tests/Exc2/test.ari", "./tests/Exc2/test.cert")
