# Scalar history construction

For the delay interval $[-2,0]$, let $\phi$ be a continuous real history. Define

$$
V(\phi)=\max_{-2\le\theta\le 0}
\left(\frac{\phi(\theta)^2}{2}-\int_\theta^0\phi(s)^2\,ds\right).
$$

Let $\chi(y)=\min(1,\max(0,y-1))$. The fixed history map of the candidate is

$$
f(\phi)=(1+V(\phi))\left[-\phi(0)+
\chi(\phi(-1))\bigl(V(\phi)-\phi(0)^2/2\bigr)\right].
$$

The bounds $\phi(0)^2/2\le V(\phi)\le\|\phi\|_\infty^2/2$ follow from the endpoint and nonnegative integral. On a bounded history ball the maximum and integral obey a common Lipschitz estimate. For the Driver derivative, write the shifted maximum as a maximum over retained and new samples. Retained samples lose the energy over the new time interval. New samples either have strictly positive initial slack or begin at a history with $\phi(0)f(\phi)\le-\phi(0)^2$. This yields the candidate inequality $D^+V(\phi,f(\phi))\le-\phi(0)^2$ for all continuous histories.

For each integer $N\ge1$, the construction takes a narrow trapezoidal history of height $R=100(N+1)^3$ and width of order $N/R$. The proof uses energy estimates and induction over unit slots to propagate $N$ narrow pulses. The last pulse reaches at least $R/\sqrt2$ at a time at least $N-1$. The initial history norm is $R$, so no fixed global exponential rate and overshoot can bound all such histories. The history map itself is independent of $N$.

The arithmetic checks support the constants and endpoints of this argument. The Driver comparison, RFDE continuation, and slot induction await independent proof audit. [Original target](SOURCES.md)
