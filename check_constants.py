"""Check rational constants and endpoints of the delayed pulse construction."""
from fractions import Fraction as F


def check(N):
    R = 100 * (N + 1)**3
    d = F(1, R)
    assert R >= max(800, 128, 16*N, 8)
    assert (N+3)*d < F(3,8)  # initial V > R²/8
    assert (N+2)*d < 1 and (2*N+2)*d < 1
    assert -1-d >= -2
    energy = ((N+3)+N*(2*N+2))*d + F(N,R*R)
    coarse = 4*(N+1)**2*d + F(N,R*R)
    assert energy <= coarse < F(1,8*N)
    assert F(R,8)**2/2 >= R  # exp(R/8) >= R by Taylor lower bound
    assert -R + F(R*R,8*N) >= R
    assert F(R**3,8) >= R**2
    assert R**2 >= 8  # b_j R >= 2 from b_j² >= 1/2
    for j in set([0,N-1,N//2]):
        bj2 = 1-F(j+1,2*N)
        bp2 = 1-F(j,2*N)
        assert bj2 >= F(1,2) and bp2-bj2 == F(1,2*N)
        assert bp2/2-F(1,8*N) == bj2/2+F(1,8*N) > F(1,8)
        a = j+j*d; c = j+(j+1)*d; end = j+(N+1)*d
        prev_end = j-1+(N+1)*d
        assert j <= a < c <= end < j+1
        assert 0 < j-prev_end < j+1-prev_end < 2
        assert c-a == d
        if j:
            assert a-1 == (j-1)+j*d
            assert end-1 == prev_end
    assert N-1 <= N-1+(N+1)*d < N

if __name__ == '__main__':
    ns = list(range(1,10001)) + [10**6,10**12]
    for n in ns:
        check(n)
    print(f'PASS: exact rational constant/endpoint checks for {len(ns)} sampled N values.')
    print('Scope: arithmetic checks at selected indices for the construction in COUNTEREXAMPLE.md.')
    print('Not checked: analytic RFDE hypotheses, proof logic, Lean kernel, or novelty.')
