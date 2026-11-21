module

public import Heilbronn.Ten.Corners.U3TwoSide.Tables
public import Heilbronn.Ten.Corners.U3TwoSide.Evaluation

/-!
# Sign coverage of the two/two coefficient rows

The four primary signs and the extra CPS sign are a finite datum.
The hull implications leave a sign assignment covered by at least one
printed row whose factors have the indicated signs.
-/

@[expose] public section

namespace Heilbronn.Ten.Corners.U3TwoSide

/-- Signs of BZP, BXS, YXP, YZS, CPS. -/
abbrev Signs := Fin 5 → Bool

/-- A negative BZP sign forces a positive CPS sign. -/
def ValidSigns (s : Signs) : Bool := s 0 || s 4

/-- Signed triangle factors whose signs hold throughout the model. -/
def fixedSigns : List Factor := [
  .triangle false 0 1 2, .triangle true 0 3 4, .triangle true 0 3 5,
  .triangle false 0 4 5, .triangle false 1 3 4, .triangle true 1 3 5,
  .triangle true 1 4 5, .triangle false 2 3 4, .triangle false 2 3 5,
  .triangle false 2 4 5, .triangle false 3 4 5, .triangle false 1 3 6,
  .triangle true 1 3 7, .triangle true 1 3 8, .triangle true 1 4 7,
  .triangle true 1 4 8, .triangle false 1 5 6, .triangle false 1 5 7,
  .triangle true 1 6 7, .triangle true 1 6 8, .triangle true 1 7 8,
  .triangle true 0 7 8, .triangle true 2 6 7, .triangle false 2 7 8,
  .triangle true 5 7 8, .triangle true 3 7 8, .triangle false 0 3 6,
  .triangle false 0 3 7, .triangle false 0 3 8, .triangle false 0 4 6,
  .triangle false 0 4 7, .triangle false 0 4 8, .triangle false 0 5 6,
  .triangle false 0 5 7, .triangle false 0 5 8, .triangle true 2 3 6,
  .triangle true 2 3 7, .triangle true 2 3 8, .triangle true 2 4 6,
  .triangle true 2 4 7, .triangle true 2 4 8, .triangle true 2 5 6,
  .triangle true 2 5 7, .triangle true 2 5 8]

/-- A factor is available from the fixed signs and the current row's
orientation conditions. -/
def available (s : Signs) (a : Factor) : Bool :=
  fixedSigns.contains a || match a with
  | .affine _ | .quadratic _ => true
  | .conditional .sWide => s 1
  | .triangle dir 1 4 6 => dir == s 0
  | .triangle dir 1 5 8 => dir == s 1
  | .triangle dir 3 5 6 => dir == s 2
  | .triangle dir 3 4 8 => dir == s 3
  | .triangle dir 2 6 8 => dir == s 4
  | .triangle true 0 6 8 => s 1
  | .triangle false 3 5 8 => !s 1
  | _ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem covered (s : Signs) (hs : ValidSigns s = true) :
    ∃ i : Fin 17, ((rowNames i).all (available s)) = true := by
  have cover : ∀ a : Signs, ValidSigns a = true →
      ∃ i : Fin 17, ((rowNames i).all (available a)) = true := by
    decide +kernel
  exact cover s hs

/-- The exact polynomial checker excludes all sign possibilities once
the geometric sign and factor implications hold. -/
theorem contradiction_of_signs (w : ℕ → ℝ) (s : Signs)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hs : ValidSigns s = true)
    (hf : ∀ a, available s a = true → 0 ≤ a.expression.eval w) : False := by
  obtain ⟨i, hi⟩ := covered s hs
  exact row_false i w hw (fun a ha => hf a ((List.all_eq_true.mp hi) a ha))

end Heilbronn.Ten.Corners.U3TwoSide
