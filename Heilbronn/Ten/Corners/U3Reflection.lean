module

public import Heilbronn.Ten.Corners.U3Geometry

/-!
# Reflection of the distributed upper fan
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.U3

open ThreeCorners

private def mirror : SquareSymmetry := ⟨true, true, true⟩

private theorem mirror_eval (Q : Point) : mirror.apply Q = (1 - Q.2, 1 - Q.1) := rfl

private theorem mirror_area (A B C : Point) :
    sarea (mirror.apply A) (mirror.apply B) (mirror.apply C) = -sarea A B C := by
  simp only [mirror_eval, sarea]
  ring

private theorem reflect_inTriangle {X A B C : Point} (h : InTriangle X A B C) :
    InTriangle (mirror.apply X) (mirror.apply B) (mirror.apply A) (mirror.apply C) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mirror_area, sarea_swap₁₂ A B X, neg_neg]
    exact h.1
  · rw [mirror_area, sarea_swap₁₂ C A X, neg_neg]
    exact h.2.2
  · rw [mirror_area, sarea_swap₁₂ B C X, neg_neg]
    exact h.2.1

/-- Reflection in the anti-diagonal interchanges the sides of BY and the
roles of X and Z. The free labels retain their indices. -/
theorem mirror_fan {P : Fin 10 → Point} {x y z : Fin 7} (F : FanGeometry P x y z) :
    ∃ Q : Fin 10 → Point, FanGeometry Q z y x ∧ lowerA Q y = lowerC P y ∧
      lowerC Q y = lowerA P y ∧
      ∀ i : Fin 7, Q (freeIndex i) = (1 - (P (freeIndex i)).2, 1 - (P (freeIndex i)).1) := by
  let sw : Equiv.Perm (Fin 10) := Equiv.swap 0 2
  let Q := mirror.apply ∘ (P ∘ sw)
  have s0 : sw 0 = 2 := by decide
  have s1 : sw 1 = 1 := by decide
  have s2 : sw 2 = 0 := by decide
  have sf (i : Fin 7) : sw (freeIndex i) = freeIndex i := by fin_cases i <;> decide
  have e0 : Q 0 = mirror.apply (P 2) := by simp only [Q, Function.comp_apply, s0]
  have e1 : Q 1 = mirror.apply (P 1) := by simp only [Q, Function.comp_apply, s1]
  have e2 : Q 2 = mirror.apply (P 0) := by simp only [Q, Function.comp_apply, s2]
  have ef (i : Fin 7) : Q (freeIndex i) = mirror.apply (P (freeIndex i)) := by
    simp only [Q, Function.comp_apply, sf]
  have upp : upperPoints Q = upperPoints P := by
    ext i
    change (Q (freeIndex i)).1 < (Q (freeIndex i)).2 ↔
      (P (freeIndex i)).1 < (P (freeIndex i)).2
    rw [ef, mirror_eval]
    exact ⟨fun h => by linarith only [h], fun h => by linarith only [h]⟩
  have lower : lowerPoints Q = lowerPoints P := by
    ext i
    change (Q (freeIndex i)).2 < (Q (freeIndex i)).1 ↔
      (P (freeIndex i)).2 < (P (freeIndex i)).1
    rw [ef, mirror_eval]
    exact ⟨fun h => by linarith only [h], fun h => by linarith only [h]⟩
  refine ⟨Q, ?_, ?_, ?_, fun i => (ef i).trans (mirror_eval _)⟩
  · refine ⟨fun i => mirror.apply_mem (F.square _), ?_, ?_, ?_, ?_, ?_, F.yz.symm, F.xz.symm,
      F.xy.symm, ?_, ?_, ?_, ?_⟩
    · rw [e0, F.anchorC, mirror_eval]; norm_num
    · rw [e1, F.anchorB, mirror_eval]; norm_num
    · rw [e2, F.anchorA, mirror_eval]; norm_num
    · unfold Q
      rw [SquareSymmetry.minTriangleArea_comp, minTriangleArea_comp_perm]
      exact F.floor
    · rw [upp, F.upper]
      simp [Set.ext_iff, or_comm, or_left_comm]
    · intro i hi
      have h := F.least i (upp ▸ hi)
      change (Q (freeIndex y)).2 - (Q (freeIndex y)).1 ≤
        (Q (freeIndex i)).2 - (Q (freeIndex i)).1
      rw [ef, ef, mirror_eval, mirror_eval]
      linarith only [h]
    · rw [ef, e0, e2, e1]
      exact reflect_inTriangle F.outerY
    · rw [ef, e2, e1, ef]
      exact reflect_inTriangle F.innerZ
    · rw [ef, e1, e0, ef]
      exact reflect_inTriangle F.innerX
  · ext i
    change (i ∈ lowerPoints Q ∧ sarea (Q 1) (Q (freeIndex y)) (Q (freeIndex i)) < 0) ↔
      (i ∈ lowerPoints P ∧ 0 < sarea (P 1) (P (freeIndex y)) (P (freeIndex i)))
    rw [lower, e1, ef, ef, mirror_area, neg_lt_zero]
  · ext i
    change (i ∈ lowerPoints Q ∧ 0 < sarea (Q 1) (Q (freeIndex y)) (Q (freeIndex i))) ↔
      (i ∈ lowerPoints P ∧ sarea (P 1) (P (freeIndex y)) (P (freeIndex i)) < 0)
    rw [lower, e1, ef, ef, mirror_area, neg_pos]

end Heilbronn.Ten.U3
