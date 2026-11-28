# Pointwise Dissipation and Exponential Stability of Time-Delay Systems

Research by LostPatrol.

This snapshot studies a scalar retarded functional differential equation as a candidate counterexample to the survey conjecture that quadratic pointwise Lyapunov–Krasovskii dissipation implies global exponential stability.

A single fixed history map and functional are specified. The construction uses increasingly large initial histories to produce late pulses. The public checker covers exact constants and time endpoints at selected indices. The analytic derivative, existence, and pulse arguments await independent audit.

[Construction](COUNTEREXAMPLE.md) · [Original conjecture and references](SOURCES.md)

## Reproduce

Use Python 3.13. The script uses only the Python standard library. It checks 10,002 selected values of the pulse-count parameter.

```powershell
python check_constants.py
```

## Citation and evidence

The Windows run passed exact arithmetic checks for 10,002 selected pulse counts, including $10^6$ and $10^{12}$.

Use the immutable release and [CITATION.cff](CITATION.cff) to cite this snapshot. Original materials in this repository are available under the [MIT License](LICENSE). Source excerpts in [SOURCES.md](SOURCES.md) retain their original attribution.

[research-commitment.sha256](research-commitment.sha256) records the SHA-256 digest of a retained research manifest. The manifest contains one UTF-8 LF-terminated entry per selected file, with its SHA-256 and relative path separated by two spaces. To verify a later disclosure, compare the supplied manifest's hash with this release, then hash each supplied file and compare it with its manifest entry. A match links the disclosed bytes to the digest recorded at release.
