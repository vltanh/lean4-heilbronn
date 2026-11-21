module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.Hull
public import Heilbronn.Ten.EightBoundary.LineChords

/-! The two sign-changing edges of the heptagon. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open Nine.SixRadial (sarea_bary)
open EightBoundary (cap_contains_of_crossing_edges positive_of_hull)

def capLabels (u v : Fin 7) : Fin 4 → Fin 7 := ![u,u+1,v,v+1]

def cyclic (i j k : Fin 7) : Prop :=
  (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)

instance (i j k : Fin 7) : Decidable (cyclic i j k) := by unfold cyclic; infer_instance

def Crosses (V : Fin 7 → Point) (Q R : Point) (u v : Fin 7) : Prop :=
  u < v ∧ ∀ i, if u < i ∧ i ≤ v then sarea (V i) Q R < 0 else 0 < sarea (V i) Q R

theorem Crosses.negative {V : Fin 7 → Point} {Q R : Point} {u v i : Fin 7}
    (hc : Crosses V Q R u v) (hi : u < i ∧ i ≤ v) : sarea (V i) Q R < 0 := by
  have h := hc.2 i
  rwa [ite_eq_left hi] at h

theorem Crosses.positive {V : Fin 7 → Point} {Q R : Point} {u v i : Fin 7}
    (hc : Crosses V Q R u v) (hi : ¬(u < i ∧ i ≤ v)) : 0 < sarea (V i) Q R := by
  simpa only [hi,ite_false] using hc.2 i

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => hull a h b c e f X
local notation "Q" => X 1
local notation "R" => X 2

theorem Setting.cyclic_pos (S : Setting a h b c e f X) {i j k : Fin 7} (ht : cyclic i j k) :
    0 < sarea (V i) (V j) (V k) := by
  rcases ht with h | h | h
  · exact S.hull_convex i j k h.1 h.2
  · rw [← sarea_cycle (V i) (V j) (V k)]
    exact S.hull_convex j k i h.1 h.2
  · rw [sarea_cycle (V k) (V i) (V j)]
    exact S.hull_convex k i j h.1 h.2

private theorem hullLabel_injective : Function.Injective hullLabel := by decide

theorem Setting.hull_chord_ne (S : Setting a h b c e f X) {i j : Fin 7} (hij : i ≠ j) :
    sarea (V i) (V j) Q ≠ 0 ∧ sarea (V i) (V j) R ≠ 0 := by
  have hv (i : Fin 7) : hullLabel i ≠ 7 ∧ hullLabel i ≠ 8 := by fin_cases i <;> decide
  exact ⟨S.area_ne _ _ 7 (hullLabel_injective.ne hij) (hv j).1 (hv i).1,
    S.area_ne _ _ 8 (hullLabel_injective.ne hij) (hv j).2 (hv i).2⟩

theorem Setting.line_ne (S : Setting a h b c e f X) (i : Fin 7) : sarea (V i) Q R ≠ 0 := by
  have hv : hullLabel i ≠ 7 ∧ hullLabel i ≠ 8 := by fin_cases i <;> decide
  exact S.area_ne _ 7 8 hv.1 (by decide) hv.2

private theorem exists_negative (S : Setting a h b c e f X) : ∃ i, sarea (V i) Q R < 0 := by
  by_contra! hn
  have ho (i : Fin 7) := lt_of_le_of_ne (hn i) (S.line_ne i).symm
  have inside {i j k : Fin 7} (hq : InTriangle Q (V i) (V j) (V k)) : False := by
    have hf := sarea_bary Q R (V i) (V j) (V k) Q
    rw [sarea_self₁₃,zero_mul,sarea_cycle (V i) Q R,sarea_cycle (V j) Q R,
      sarea_cycle (V k) Q R] at hf
    have h₁ := mul_pos (ho i) hq.2.1
    have h₂ := mul_pos (ho j) hq.2.2
    have h₃ := mul_pos (ho k) hq.1
    linarith only [hf,h₁,h₂,h₃]
  rcases S.upper_split (Or.inl rfl) with h | h
  · exact inside (i := 2) (j := 4) (k := 6) h
  · exact inside (i := 4) (j := 5) (k := 6) h

def negativeBlock (w : Fin 7 → Bool) : Prop :=
  ∀ i j k, i < j → j < k → w i = true → w k = true → w j = true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem word_cut :
    ∀ (b₁ b₂ b₃ b₄ b₅ b₆ : Bool),
      let w : Fin 7 → Bool := ![false,b₁,b₂,b₃,b₄,b₅,b₆]
      (∃ i, w i = true) → negativeBlock w →
      ∃ u v : Fin 7, u < v ∧ ∀ i, w i = decide (u < i ∧ i ≤ v) := by
  unfold negativeBlock
  decide +kernel

theorem Setting.exists_crossing (S : Setting a h b c e f X) : ∃ u v, Crosses V Q R u v := by
  classical
  let w (i : Fin 7) := decide (sarea (V i) Q R < 0)
  have h0 : w 0 = false := decide_eq_false (not_lt_of_gt S.upper_order)
  have hb : ![false,w 1,w 2,w 3,w 4,w 5,w 6] = w := by
    funext i
    fin_cases i <;> first | rfl | exact h0.symm
  have hblock : negativeBlock w := by
    intro i j k hij hjk hi hk
    by_cases hj : w j = true
    · exact hj
    exfalso
    have h0i : (0 : Fin 7) < i := by
      rcases (Fin.zero_le i).eq_or_lt with he | ht
      · subst i
        simp only [h0,Bool.false_eq_true] at hi
      · exact ht
    have hdet :
        sarea (V i) (V j) (V k)*sarea (V 0) Q R -
        sarea (V 0) (V j) (V k)*sarea (V i) Q R +
        sarea (V 0) (V i) (V k)*sarea (V j) Q R -
        sarea (V 0) (V i) (V j)*sarea (V k) Q R = 0 := by
      unfold sarea
      ring
    have hi' : sarea (V i) Q R < 0 := of_decide_eq_true hi
    have hk' : sarea (V k) Q R < 0 := of_decide_eq_true hk
    have hj' : 0 ≤ sarea (V j) Q R := le_of_not_gt (fun h => hj (decide_eq_true h))
    have hA : 0 < sarea (V 0) Q R := S.upper_order
    have h₁ := mul_pos (S.hull_convex i j k hij hjk) hA
    have h₂ := mul_neg_of_pos_of_neg (S.hull_convex 0 j k (h0i.trans hij) hjk) hi'
    have h₃ := mul_nonneg (S.hull_convex 0 i k h0i (hij.trans hjk)).le hj'
    have h₄ := mul_neg_of_pos_of_neg (S.hull_convex 0 i j h0i hij) hk'
    linarith only [hdet,h₁,h₂,h₃,h₄]
  obtain ⟨i,hi⟩ := exists_negative S
  have hsome : ∃ i, w i = true := ⟨i,decide_eq_true hi⟩
  have h := word_cut (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)
  rw [hb] at h
  obtain ⟨u,v,huv,hcuts⟩ := h hsome hblock
  refine ⟨u,v,huv,fun j => ?_⟩
  by_cases h : u < j ∧ j ≤ v
  · rw [ite_eq_left h]
    exact of_decide_eq_true ((hcuts j).trans (decide_eq_true h))
  · rw [ite_eq_right h]
    have hj : w j = false := (hcuts j).trans (decide_eq_false h)
    exact lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false hj)) (S.line_ne j).symm

theorem crossing_end_signs {u v : Fin 7} (h : u < v) :
    ¬(u < u ∧ u ≤ v) ∧ (u < u+1 ∧ u+1 ≤ v) ∧ (u < v ∧ v ≤ v) ∧ ¬(u < v+1 ∧ v+1 ≤ v) := by
  revert u v
  decide +kernel

theorem Setting.crossing_cap (S : Setting a h b c e f X) {u v : Fin 7} (hc : Crosses V Q R u v) :
    let T := Set.range (V ∘ capLabels u v)
    Q ∈ convexHull ℝ T ∧ R ∈ convexHull ℝ T := by
  have he := crossing_end_signs hc.1
  have hQ := S.upper_in_hull (Or.inl rfl : (1 : Fin 4) = 1 ∨ (1 : Fin 4) = 2) u
  have hR := S.upper_in_hull (Or.inr rfl : (2 : Fin 4) = 1 ∨ (2 : Fin 4) = 2) v
  rw [finRotate_apply] at hQ hR
  apply cap_contains_of_crossing_edges (A := V u) (B := V (u+1)) (C := V v) (D := V (v+1))
    (S := Set.range (V ∘ capLabels u v))
    ⟨0,rfl⟩ ⟨1,rfl⟩ ⟨2,rfl⟩ ⟨3,rfl⟩ hQ hR
  · rw [sarea_cycle]; exact hc.positive he.1
  · rw [sarea_cycle]; exact hc.negative he.2.1
  · rw [sarea_cycle]; exact hc.negative he.2.2.1
  · rw [sarea_cycle]; exact hc.positive he.2.2.2

/-- A hull chord has the same strict sign at both interior points when
all four crossing endpoints lie weakly on that side. -/
theorem Setting.chord_of_crossing (S : Setting a h b c e f X) {u v i j : Fin 7} (hc : Crosses V Q R u v)
    (hij : i ≠ j) (hs : ∀ k, capLabels u v k = i ∨ capLabels u v k = j ∨ cyclic i j (capLabels u v k)) :
    0 < sarea (V i) (V j) Q ∧ 0 < sarea (V i) (V j) R := by
  have hT : ∀ T ∈ Set.range (V ∘ capLabels u v), 0 ≤ sarea (V i) (V j) T := by
    rintro T ⟨k,rfl⟩
    change 0 ≤ sarea (V i) (V j) (V (capLabels u v k))
    rcases hs k with ht | ht | ht
    · simp only [ht,sarea_self₁₃,le_refl]
    · simp only [ht,sarea_self₂₃,le_refl]
    · exact (S.cyclic_pos ht).le
  obtain ⟨hQ,hR⟩ := S.crossing_cap hc
  obtain ⟨hnQ,hnR⟩ := S.hull_chord_ne hij
  exact ⟨positive_of_hull hQ hT hnQ,positive_of_hull hR hT hnR⟩

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
