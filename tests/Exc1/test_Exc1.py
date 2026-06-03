from cert import run

def test_cert():
    assert run("./tests/Exc1/test.ari", "./tests/Exc1/test.cert")
