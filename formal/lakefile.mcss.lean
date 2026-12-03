/- Build target for the exact MCSS bridge statements in a pinned Lean environment. -/
import Lake

open Lake DSL

package tameDelayMcssVerification

/-- Check the reused recurrence and the continuous-time and Driver bridges. -/
@[default_target]
target verify pkg : Unit := Job.async do
  let lean ← getLean
  let base := pkg.dir / "CertifiedBounds.lean"
  let compiled := pkg.dir / "CertifiedBounds.olean"
  proc {cmd := lean.toString, args := #["-o", compiled.toString, base.toString]}
  for file in ["QuantitativeBridges.lean", "DriverBridges.lean"] do
    proc {cmd := lean.toString, args := #[(pkg.dir / file).toString]}
