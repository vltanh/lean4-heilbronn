module

public import Heilbronn.Ten.Corners.U3ThreeSide.Tables
public import Heilbronn.Ten.Corners.U3ThreeSide.Evaluation

/-!
# Sign coverage of the three/one coefficient rows

The six primary signs and the three extra signs are a finite datum.
The hull implications leave a sign assignment covered by at least one
printed row whose factors have the indicated signs.
-/

@[expose] public section

namespace Heilbronn.Ten.Corners.U3ThreeSide

/-- Signs of BZP, BZQ, BXR, APR, CPR, CQR, YXP, YXQ, YZR. -/
abbrev Signs := Fin 9 → Bool

/-- The sign implications obtained from the B and C orders and the
conditional containments. -/
def ValidSigns (s : Signs) : Bool :=
  (!s 0 || s 1) &&
  (!s 5 || s 4) &&
  (s 0 || (s 4 && s 6)) &&
  (s 1 || (s 5 && s 7)) &&
  (!s 2 || (s 3 && s 4 && s 5 && !s 8)) &&
  (s 3 || (!s 2 && s 0 && s 8)) &&
  (s 4 || (s 0 && !s 2 && !s 6)) &&
  (s 5 || (s 1 && !s 2 && !s 7))

/-- Signed triangle factors whose signs hold throughout the model. -/
def fixedSigns : List Factor := [
  .triangle true 0 3 4, .triangle true 0 3 5, .triangle false 0 4 5,
  .triangle false 1 3 4, .triangle true 1 3 5, .triangle true 1 4 5,
  .triangle false 2 3 4, .triangle false 2 3 5, .triangle false 2 4 5,
  .triangle false 3 4 5, .triangle false 1 3 6, .triangle false 1 3 7,
  .triangle true 1 3 8, .triangle true 1 4 8, .triangle false 1 5 6,
  .triangle false 1 5 7, .triangle true 1 6 7, .triangle true 1 6 8,
  .triangle true 1 7 8, .triangle false 0 6 7, .triangle true 0 7 8,
  .triangle true 2 6 7, .triangle true 3 6 7, .triangle true 5 6 7,
  .triangle true 3 6 8, .triangle true 3 7 8, .triangle true 5 6 8,
  .triangle true 5 7 8, .triangle true 4 6 8, .triangle true 4 7 8,
  .triangle false 4 5 6, .triangle false 4 5 7, .triangle false 4 5 8,
  .triangle false 0 3 6, .triangle false 0 3 7, .triangle false 0 3 8,
  .triangle false 0 4 6, .triangle false 0 4 7, .triangle false 0 4 8,
  .triangle false 0 5 6, .triangle false 0 5 7, .triangle false 0 5 8,
  .triangle true 2 3 6, .triangle true 2 3 7, .triangle true 2 3 8,
  .triangle true 2 4 6, .triangle true 2 4 7, .triangle true 2 4 8,
  .triangle true 2 5 6, .triangle true 2 5 7, .triangle true 2 5 8]

/-- A factor is available if its sign follows from these fixed signs or
the current elementary sign conditions. -/
def available (s : Signs) (a : Factor) : Bool :=
  fixedSigns.contains a || match a with
  | .affine _ | .quadratic _ => true
  | .conditional .pWide => s 0
  | .conditional .qWide => s 1
  | .conditional .pLow => !s 0 || !s 4
  | .conditional .qLow => !s 1 || !s 5
  | .conditional .rWide => s 2 || !s 3
  | .conditional .rLow => !s 2
  | .triangle dir 1 4 6 => dir == s 0
  | .triangle dir 1 4 7 => dir == s 1
  | .triangle dir 1 5 8 => dir == s 2
  | .triangle dir 0 6 8 => dir == s 3
  | .triangle dir 2 6 8 => dir == s 4
  | .triangle dir 2 7 8 => dir == s 5
  | .triangle dir 3 5 6 => dir == s 6
  | .triangle dir 3 5 7 => dir == s 7
  | .triangle dir 3 4 8 => dir == s 8
  | .triangle true 4 6 7 => !s 0
  | .triangle false 3 5 8 => s 2
  | _ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem covered (s : Signs) (hs : ValidSigns s = true) :
    ∃ i : Fin 20, ((rowNames i).all (available s)) = true := by
  have cover : ∀ a : Signs, ValidSigns a = true →
      ∃ i : Fin 20, ((rowNames i).all (available a)) = true := by
    decide +kernel
  exact cover s hs

/-- The exact polynomial checker excludes all sign possibilities once
the geometric sign and factor implications hold. -/
theorem contradiction_of_signs (w : ℕ → ℝ) (s : Signs)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hs : ValidSigns s = true)
    (hf : ∀ a, available s a = true → 0 ≤ a.expression.eval w) : False := by
  obtain ⟨i, hi⟩ := covered s hs
  exact row_false i w hw (fun a ha => hf a ((List.all_eq_true.mp hi) a ha))

end Heilbronn.Ten.Corners.U3ThreeSide
