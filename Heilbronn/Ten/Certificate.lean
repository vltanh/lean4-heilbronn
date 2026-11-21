module

public import Heilbronn.Common.CertNotation

/-! Shared weight normalization for printed tables with rational coefficients. -/

@[expose] public section

namespace Heilbronn.Ten.TableCertificate

open Cert

/-- Correct the weights for the positive denominator clearing done in
`Cert.prepare`. All products thereby receive the same positive scale. -/
def scaledWeights (fs : List Expr) (ts : List (ℤ × List ℕ)) : List (ℤ × List ℕ) :=
  let scales := fs.map fun e => e.toPoly.1
  let denominator := fun t : ℤ × List ℕ => (t.2.map fun i => scales.getD i 1).prod
  let common := ts.foldl (fun d t => Nat.lcm d (denominator t)) 1
  ts.map fun t => (t.1 * (↑(common / denominator t) : ℤ), t.2)

theorem row_false (fs : List Expr) (ts : List (ℤ × List ℕ))
    (hcheck : Cert.check fs (scaledWeights fs ts) = true)
    (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ e ∈ fs, 0 ≤ e.eval z) : False :=
  Cert.check_sound hcheck z hz h

end Heilbronn.Ten.TableCertificate
