module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.TriangleCeilings

/-! Five-chain support factors with a checked upper bound on either triangle. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior

open SameUpperCap (capHull)

local notation "s" => (93/1000 : ℝ)

def fiveChainOK (t : Fin 5 → Fin 8) (forY : Bool) (b : ℚ) : Bool :=
  decide (Function.Injective t) &&
    decide (∀ i j k : Fin 5, i < j → j < k →
      (t i < t j ∧ t j < t k) ∨ (t j < t k ∧ t k < t i) ∨ (t k < t i ∧ t i < t j)) &&
    TriangleCeilings.allowed (t 0,t (if forY then 3 else 1),t 4) b

theorem five_chain_cost {a h b c d e f : ℝ} {G O P : Point}
    (S : Setting a h b c d e f G O P) (t : Fin 5 → Fin 8) (forY : Bool) (q : ℚ)
    (ht : fiveChainOK t forY q = true) :
    let V := capHull a h b c d e f G
    let X := sarea (V (t 0)) (V (t 1)) (V (t 4))
    let Y := sarea (V (t 0)) (V (t 3)) (V (t 4))
    let Z := sarea (V (t 0)) (V (t 1)) (V (t 3))
    0 ≤ if forY then 11*s*Z-(11*s-(q : ℝ))*X else (q : ℝ)*Y-11*s*(X-Z) := by
  simp only [fiveChainOK,Bool.and_eq_true,decide_eq_true_eq] at ht
  have h := Metric.pentagon_product S t ht.1.1 ht.1.2
  cases forY
  · have hX := TriangleCeilings.area_le S ht.2
    simp only [Bool.false_eq_true,ite_false] at hX
    have hY := Metric.cyclic_pos S (ht.1.2 0 3 4 (by decide) (by decide))
    have hu := mul_le_mul_of_nonneg_right hX hY.le
    dsimp
    linarith only [h,hu]
  · have hY := TriangleCeilings.area_le S ht.2
    simp only [ite_true] at hY
    have hX := Metric.cyclic_pos S (ht.1.2 0 1 4 (by decide) (by decide))
    have hu := mul_le_mul_of_nonneg_left hY hX.le
    dsimp
    linarith only [h,hu]

end Heilbronn.Ten.SevenBoundary.SingleExterior
