module

public import Heilbronn.Ten.SevenBoundary.Heptagon
public import Heilbronn.Ten.SevenBoundary.Symmetry
public import Heilbronn.Ten.SevenBoundary.SameUpperCap

/-! Relabel a seven-contact configuration with a unique exterior point. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior

open Nine.SevenBoundary (InHeptagon)
open Heptagon (freePoints)

/-- The left exterior point is first among the free points. -/
structure Setting (a h b c d e f : ℝ) (G O P : Point) : Prop where
  anchors : SevenAnchors a h b c d e f
  clearance : Astar ≤ minTriangleArea (sevenConfig a h b c d e f G O P)
  G_open : InOpenSquare G
  O_open : InOpenSquare O
  P_open : InOpenSquare P
  exterior : InTriangle G (0,h) (f,1) (0,1)
  O_in : InHeptagon a h b c d e f O
  P_in : InHeptagon a h b c d e f P

section
variable {a h b c d e f : ℝ} {X Y Z : Point}
local notation "P" => sevenConfig a h b c d e f X Y Z
local notation "U" => freePoints X Y Z
local notation "L" => (Set.ofPred fun i : Fin 3 => InTriangle (U i) (0,h) (f,1) (0,1))
local notation "R" => (Set.ofPred fun i : Fin 3 => InTriangle (U i) (f,1) (1,e) (1,1))

private theorem free_eq (i : Fin 3) : P (freeIndex i) = U i := by fin_cases i <;> rfl

private theorem others_inside (ha : SevenAnchors a h b c d e f)
    (hs : ∀ i, InOpenSquare (U i)) (hm : Astar ≤ minTriangleArea P)
    {i : Fin 3} (hcap : (L = {i} ∧ R = ∅) ∨ (R = {i} ∧ L = ∅)) {j : Fin 3} (hj : j ≠ i) :
    InHeptagon a h b c d e f (U j) := by
  have ⟨hL,hR⟩ : j ∉ L ∧ j ∉ R := by
    rcases hcap with ⟨hl,hr⟩ | ⟨hr,hl⟩ <;> simp [hl,hr,hj]
  have hsq : InOpenSquare (P (freeIndex j)) := by rw [free_eq]; exact hs j
  have hv : 7 ≤ (freeIndex j).val := by fin_cases j <;> decide
  rcases free_placement ha (threshold_lt_Astar.le.trans hm) (freeIndex j) hv hsq with h | h | h
  · rwa [free_eq] at h
  · exact (hL (by simpa only [Set.mem_ofPred_eq,free_eq] using h)).elim
  · exact (hR (by simpa only [Set.mem_ofPred_eq,free_eq] using h)).elim

/-- Exactly one exterior point can be moved into the upper-left cap. -/
theorem exists_setting (ha : SevenAnchors a h b c d e f)
    (hs : ∀ i, InOpenSquare (U i)) (hm : Astar ≤ minTriangleArea P)
    (hE : Set.ncard L + Set.ncard R = 1) :
    ∃ (a' h' b' c' d' e' f' : ℝ) (G O Q : Point), Setting a' h' b' c' d' e' f' G O Q := by
  have split : (Set.ncard L = 1 ∧ Set.ncard R = 0) ∨ (Set.ncard L = 0 ∧ Set.ncard R = 1) := by omega
  rcases split with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · obtain ⟨i,hi⟩ := Set.ncard_eq_one.mp hl
    have hempty := (Set.ncard_eq_zero (Set.toFinite R)).mp hr
    let j := i+1
    let k := i+2
    have choose : i ≠ j ∧ i ≠ k ∧ j ≠ k := by fin_cases i <;> decide
    have hinJ := others_inside ha hs hm (Or.inl ⟨hi,hempty⟩) choose.1.symm
    have hinK := others_inside ha hs hm (Or.inl ⟨hi,hempty⟩) choose.2.1.symm
    have hg : i ∈ L := by simp [hi]
    exact ⟨a,h,b,c,d,e,f,U i,U j,U k,ha,Heptagon.relabel_clearance hm choose.1 choose.2.1 choose.2.2,
      hs i,hs j,hs k,hg,hinJ,hinK⟩
  · obtain ⟨i,hi⟩ := Set.ncard_eq_one.mp hr
    have hempty := (Set.ncard_eq_zero (Set.toFinite L)).mp hl
    let j := i+1
    let k := i+2
    have choose : i ≠ j ∧ i ≠ k ∧ j ≠ k := by fin_cases i <;> decide
    have hinJ := others_inside ha hs hm (Or.inr ⟨hi,hempty⟩) choose.1.symm
    have hinK := others_inside ha hs hm (Or.inr ⟨hi,hempty⟩) choose.2.1.symm
    have hg : i ∈ R := by simp [hi]
    refine ⟨d,e,1-c,1-b,a,h,1-f,reflect (U i),reflect (U j),reflect (U k),
      reflect_anchors ha,?_,reflect_open (hs i),reflect_open (hs j),reflect_open (hs k),
      reflect_upper_cap hg,reflect_heptagon hinJ,reflect_heptagon hinK⟩
    rw [minTriangleArea_reflect]
    exact Heptagon.relabel_clearance hm choose.1 choose.2.1 choose.2.2

end
end Heilbronn.Ten.SevenBoundary.SingleExterior
