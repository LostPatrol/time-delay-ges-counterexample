#!/usr/bin/env python3
"""Exact arithmetic checks of sufficient constants, NOT a theorem or trajectory checker.
No external dependencies. All transcendental estimates in the proof are justified
analytically; only their rational sufficient bounds are checked here.
"""
from fractions import Fraction as Q

C=10000; U=2**23; K=2**40; K0=2**15; D0=128; H=33
EPS=Q(1,1000); SEED=Q(1,10**6); DELTA=Q(1,16)

# Seed: p<=10 ramp, then p<=100 with z<=.11, P=0.
assert 10/EPS+H*10**5 < U
assert Q(100)*EPS == Q(1,10)
assert Q(1,10)+100**2*SEED == Q(11,100)
assert C-5000-3*(Q(11,100)+Q(3,2)*DELTA)>1
assert U-H*11**5>10**6
assert Q(1,K0*10**6)<SEED/4
assert K-H*100**5+U>400/SEED
# Reset: e^(.2)>=1+.2 gives 1-e^(-.2)>=1/6;
# e^(.7)>2 from partial Taylor polynomial through cubic.
assert Q(100,6)>11
assert Q(1,5)+Q(10,U)<Q(1,4)
assert 1-Q(1,4)-EPS>Q(7,10)
assert 1+Q(7,10)+Q(7,10)**2/2+Q(7,10)**3/6>2
assert Q(11,2)+Q(1,10)==Q(28,5)<6
# Upper bounds on the log f: e/8<1, use e<3.
assert Q(3,8)<1
# Full-rank defect and LKF constants: e<3, L_S>=1.
assert Q(1,2)+19*3+Q(1,4)<58
assert 4*3+32*9+Q(1,2)<301<20000
assert -Q(1,2)+Q(1,8)+Q(1,8)==-Q(1,4)
assert Q(1,32)-Q(1,8)*Q(1,2)==-Q(1,32)
assert K0>=256*D0
# Uniform-in-M sufficient inequalities for M>=100, with monotonicity
# of positive inverse powers. M=100 is the worst case for these margins.
M=100
assert U<=M**5
assert D0>H+1
assert Q(M*M+2,D0*M**6)<Q(2,5)
assert C-2-3*(6+Q(3,2)*DELTA)>1
assert Q(K,128)-Q(32*H,M**2)>=4*D0
assert Q(3,4*D0)*(4*D0)==3
# GES N>=1: R>=10^6 (N+1)^3 is enough for the energy and widths.
assert Q(12,10**6)+Q(3,256)<Q(1,8)
assert 10**6>=32
# R²/(8N)-3eδ/2>1 follows already from R>=10^6(N+1)^3, (N+1)^6>=N.
assert Q(10**12,8)-Q(9,2)*DELTA>1
assert Q(100,9)>11
assert Q(K,128)-Q(H,200**2)>1 # for all R>=200: p'>=R^7>=R²
# Finite samples: independently check original explicit R_N inequalities
# and response estimates, not their induction or continuous trajectories.
for n in range(1,1001):
    # Use exact but moderate bit-size (3**1001).
    R=10**6*(n+1)**3*3**(n+1)
    L=Q(R,16*(n+1)); d=Q(1,R)
    assert L>=200 and L*L>=2*C
    assert 1/(8*L*L)<=d
    assert Q(2*n+2,R)<1
    assert Q(R*R,4*3**(n+1))>30
    assert 3*(Q(4*(n+1)**2,R)+Q(1,256*(n+1)))<Q(1,8*n)
    assert Q(R*R,8*n)-Q(9,2)*DELTA>1
    assert Q(K,128)*R**7-H*R**5>=R**2
for n in range(1000):
    m2=10000+2*n  # M_n² exact, avoid sqrt approximations
    assert m2>=10000
    assert Q(m2+2,D0*m2**3)<Q(2,5)
    assert Q(K,128)-Q(32*H,m2)>=4*D0
    assert Q(64,K0*m2**3)<=Q(1,4*D0*m2**3)
print('PASS: new P/L sufficient rational bounds; 1000 GES and 1000 ISS parameter samples.')
print('Analytic transcendental bounds assumed as stated in main/03 (e<3, e²>e+1, pi/4<1).')
print('NOT a trajectory proof, Lean check, novelty check or independent certification.')
