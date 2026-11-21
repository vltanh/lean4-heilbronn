module

public import Heilbronn.Common.RationalArea
public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.Factors

/-! Corner tests for signed determinants using integer arithmetic. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace
open TwoLowerSideTop (physicalPoint)

def rationalPoint (x : ℕ → ℚ) : ℕ → ℚ × ℚ
  | 0 => (0,0)
  | 1 => (0,x 0)
  | 2 => (x 1,0)
  | 3 => (1,x 2)
  | 4 => (x 3,1)
  | 5 => (x 4,x 5)
  | 6 => (x 6,x 7)
  | 7 => (x 8,x 9)
  | 8 => (x 10,x 11)
  | 9 => (x 12,x 13)
  | _ => (0,0)

private theorem physicalPoint_cast (x : ℕ → ℚ) (i : ℕ) :
    physicalPoint (fun j => (x j : ℝ)) i =
      (((rationalPoint x i).1 : ℝ), ((rationalPoint x i).2 : ℝ)) := by
  unfold physicalPoint rationalPoint
  split <;> simp

export RationalArea (homogeneous homogeneousArea rationalAreaLE rationalAreaLE_sound)

def determinantLE (x : ℕ → ℚ) (t : Bracket) (positive : Bool) (cap : ℚ) : Bool :=
  rationalAreaLE (rationalPoint x t.1) (rationalPoint x t.2.1) (rationalPoint x t.2.2) positive cap

theorem determinantLE_sound {x : ℕ → ℚ} {t : Bracket} {positive : Bool} {cap : ℚ}
    (h : determinantLE x t positive cap = true) :
    sgArea positive (t.eval (physicalPoint (fun j => (x j : ℝ)))) ≤ (cap : ℝ) := by
  simp only [Bracket.eval,physicalPoint_cast]
  exact rationalAreaLE_sound h

end Heilbronn.Ten.OneCorner.TopTriple
