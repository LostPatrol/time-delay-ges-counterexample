/- Lake target that checks the bounds against a pinned, prebuilt Mathlib checkout. -/
import Lake

open Lake DSL

package tameDelayVerification

/-- Run Lean with the read-only library search paths set by verify_lean.ps1. -/
@[default_target]
target verify pkg : Unit := Job.async do
  let lean ← getLean
  proc {cmd := lean.toString, args := #[(pkg.dir / "CertifiedBounds.lean").toString]}
