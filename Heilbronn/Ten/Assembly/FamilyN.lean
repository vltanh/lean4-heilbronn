module

public import Heilbronn.Ten.Normalization.ContactCatalogue
public import Heilbronn.Ten.SevenBoundary.HeptagonOneEar
public import Heilbronn.Ten.SevenBoundary.HeptagonTwoLower
public import Heilbronn.Ten.SevenBoundary.HeptagonTwoUpper
public import Heilbronn.Ten.SevenBoundary.SingleExterior
public import Heilbronn.Ten.SixBoundary.Completion
public import Heilbronn.Ten.EightBoundary.Completion

/-!
# Assembly of the corner-free family

The six- and seven-contact cases require strict exclusions. The complete
eight-contact bound is sharp and classifies equality.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Assembly

open SevenBoundary (SevenAnchors sevenConfig exists_sevenConfig)
/-- The finite count obligations for the six-contact family. -/
abbrev SixContactExclusion := SixBoundary.ExcludesCounts

private theorem remaining_heptagon_counts {a h b c d e f : ℝ} {X Y Z : Point}
    (ha : SevenAnchors a h b c d e f) (heh : e ≤ h)
    (hs : ∀ j, InOpenSquare (SevenBoundary.Heptagon.freePoints X Y Z j))
    (hm : 93 / 2000 ≤ minTriangleArea (sevenConfig a h b c d e f X Y Z))
    (hH : ∀ j, Nine.SevenBoundary.InHeptagon a h b c d e f (SevenBoundary.Heptagon.freePoints X Y Z j)) :
    SevenBoundary.Heptagon.occupancies a h b c d e f X Y Z ∈
      ({(1,2,0),(0,2,1)} : Finset (ℕ × ℕ × ℕ)) := by
  have hsquare (j : Fin 3) : SevenBoundary.Heptagon.freePoints X Y Z j ∈ unitSquare :=
    ⟨(hs j).1.le,(hs j).2.1.le,(hs j).2.2.1.le,(hs j).2.2.2.le⟩
  have hc := SevenBoundary.Heptagon.counts ha heh hsquare hm hH
  change SevenBoundary.Heptagon.occupancies a h b c d e f X Y Z ∈
    ({(1,2,0),(2,1,0),(0,2,1),(1,1,1)} : Finset (ℕ × ℕ × ℕ)) at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
  rcases hc with h | h | h | h
  · exact Or.inl h
  · exact (SevenBoundary.HeptagonTwoLower.not_count ha heh hsquare hm hH h).elim
  · exact Or.inr h
  · exact (SevenBoundary.HeptagonOneEar.not_count ha heh hs hm hH h).elim

private theorem not_sevenContacts (six : SixContactExclusion)
    {a h b c d e f : ℝ} {X Y Z : Point}
    (ha : SevenAnchors a h b c d e f) (hX : InOpenSquare X) (hY : InOpenSquare Y) (hZ : InOpenSquare Z)
    (hmin : Astar ≤ minTriangleArea (sevenConfig a h b c d e f X Y Z)) : False := by
  let P := sevenConfig a h b c d e f X Y Z
  let U := SevenBoundary.Heptagon.freePoints X Y Z
  let L := {j : Fin 3 | InTriangle (P (SevenBoundary.freeIndex j)) (0,h) (f,1) (0,1)}
  let R := {j : Fin 3 | InTriangle (P (SevenBoundary.freeIndex j)) (f,1) (1,e) (1,1)}
  have hm := threshold_lt_Astar.le.trans hmin
  have hcaps : L.ncard + R.ncard ≤ 1 := SevenBoundary.SameUpperCap.upper_caps_at_most_one ha hX hY hZ hm
  have hU (j : Fin 3) : InOpenSquare (U j) := by fin_cases j; exacts [hX,hY,hZ]
  by_cases htotal : L.ncard + R.ncard = 1
  · have eq (i : Fin 3) : P (SevenBoundary.freeIndex i) = U i := by fin_cases i <;> rfl
    have eL : L = {i : Fin 3 | InTriangle (U i) (0,h) (f,1) (0,1)} := by ext i; simp [L,eq]
    have eR : R = {i : Fin 3 | InTriangle (U i) (f,1) (1,e) (1,1)} := by ext i; simp [R,eq]
    rw [eL,eR] at htotal
    obtain ⟨_,_,_,_,_,_,_,_,_,_,S⟩ := SevenBoundary.SingleExterior.exists_setting ha hU hmin htotal
    exact SevenBoundary.SingleExterior.excluded S
  have hLe : L = ∅ := (Set.ncard_eq_zero (Set.toFinite L)).mp (by omega)
  have hRe : R = ∅ := (Set.ncard_eq_zero (Set.toFinite R)).mp (by omega)
  have hhept (j : Fin 3) : Nine.SevenBoundary.InHeptagon a h b c d e f (U j) := by
    have he : P (SevenBoundary.freeIndex j) = U j := by fin_cases j <;> rfl
    have hi : 7 ≤ (SevenBoundary.freeIndex j).val := by fin_cases j <;> decide
    have hsq : InOpenSquare (P (SevenBoundary.freeIndex j)) := by rw [he]; exact hU j
    rcases SevenBoundary.free_placement ha hm (SevenBoundary.freeIndex j) hi hsq with hh | hl | hr
    · rw [← he]; exact hh
    · exact ((Set.eq_empty_iff_forall_notMem.mp hLe) j hl).elim
    · exact ((Set.eq_empty_iff_forall_notMem.mp hRe) j hr).elim
  rcases le_total e h with heh | hhe
  · have hc := remaining_heptagon_counts ha heh hU hm hhept
    exact SevenBoundary.HeptagonTwoUpper.not_counts six ha heh hU hmin hhept hc
  · let r := SevenBoundary.reflect
    let T := SevenBoundary.Heptagon.freePoints (r X) (r Y) (r Z)
    have hEq (j : Fin 3) : T j = r (U j) := by fin_cases j <;> rfl
    have hT (j : Fin 3) : InOpenSquare (T j) := by rw [hEq]; exact SevenBoundary.reflect_open (hU j)
    have hHept (j : Fin 3) : Nine.SevenBoundary.InHeptagon d e (1-c) (1-b) a h (1-f) (T j) := by
      rw [hEq]
      exact SevenBoundary.reflect_heptagon (hhept j)
    have hmin' : Astar ≤ minTriangleArea (sevenConfig d e (1-c) (1-b) a h (1-f) (r X) (r Y) (r Z)) := by
      rw [SevenBoundary.minTriangleArea_reflect]
      exact hmin
    have ha' := SevenBoundary.reflect_anchors ha
    have hc := remaining_heptagon_counts ha' hhe hT
      (threshold_lt_Astar.le.trans hmin') hHept
    exact SevenBoundary.HeptagonTwoUpper.not_counts six ha' hhe hT hmin' hHept hc

/-- The seven-contact cases follow from the two relevant six-contact exclusions. -/
theorem sevenContactExclusion (six : SixContactExclusion) : SevenBoundary.SevenContactExclusion := by
  intro a h b c d e f X Y Z ha hx hy hz
  by_contra! hm
  exact not_sevenContacts six ha hx hy hz hm

/-- The normalized corner-free conclusion, conditional on the remaining
six-contact obligations from the hand proof. -/
theorem isN_congruent
    (sixContacts : SixContactExclusion)
    {P : Fin 10 → Point} (hP : IsN P) (hsq : ∀ i, P i ∈ unitSquare)
    (hov : Normalization.ContactOverlap P) (hmin : Astar ≤ minTriangleArea P) :
    Congruent P optimalConfiguration := by
  have hpos := Astar_pos.trans_le hmin
  rcases boundary_catalogue hP hpos with h6 | h7 | h8
  · obtain ⟨a, h, b, c, e, f, X, hA, hX, rfl⟩ := SixBoundary.exists_sixConfig_of_isN6 h6
    exact (not_lt_of_ge hmin (SixBoundary.minTriangleArea_lt_of_cases sixContacts hA hX)).elim
  · obtain ⟨a,h,b,c,d,e,f,X,Y,Z,ha,hX,hY,hZ,hcong⟩ := exists_sevenConfig h7 hsq hpos hov
    rw [hcong.minTriangleArea_eq] at hmin
    exact (not_sevenContacts sixContacts ha hX hY hZ hmin).elim
  · exact EightBoundary.isN8_congruent h8 hmin

end Heilbronn.Ten.Assembly
