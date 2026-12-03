# Sources and exact target

Antoine Chaillet, Iasson Karafyllis, Pierdomenico Pepe, and Yuan Wang, *The ISS framework for time-delay systems: a survey*, Mathematics of Control, Signals, and Systems 35 (2023), 237–306. [Original preprint, §8.2](https://arxiv.org/pdf/2206.06167v1#page=62) · [Journal DOI](https://doi.org/10.1007/s00498-023-00341-w)

**Conjecture 3** assumes that the autonomous history map $f_0$ is Lipschitz on bounded sets and $f_0(0)=0$. It postulates a Lyapunov–Krasovskii functional with positive constants and the following inequalities for every continuous history $\phi$, transcribed in equivalent notation.

$$
a_1|\phi(0)|^2\le V(\phi)\le a_2\|\phi\|_\infty^2,\qquad
D^+V(\phi,f_0(\phi))\le -a_3|\phi(0)|^2.
$$

> Then the system (17) is GES.

Definition 5 specifies the Driver derivative. Theorem 4 relates it to the derivative along actual solutions. The candidate here is an autonomous scalar RFDE with a history maximum and integral. See [the construction](https://github.com/LostPatrol/time-delay-ges-counterexample/blob/v0.1.0/COUNTEREXAMPLE.md).

A related positive result uses additional growth conditions on the history map. [Growth conditions for GES and exp-ISS](https://doi.org/10.1016/j.sysconle.2023.105570)
