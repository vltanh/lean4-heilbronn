module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Setting
import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Rmmm
import Heilbronn.Ten.SixBoundary.UpperSidePairTop.RmmpmmTerminal
import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Rmmpmp
import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Rmmpp
import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Rmpm
import Heilbronn.Ten.SixBoundary.UpperSidePairTop.RmppTerminal
import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Rpmm
import Heilbronn.Ten.SixBoundary.UpperSidePairTop.RpmpTerminal
import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Rppm
import Heilbronn.Ten.SixBoundary.UpperSidePairTop.RpppmmTerminal
import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Rpppmp
import Heilbronn.Ten.SixBoundary.UpperSidePairTop.RppppmTerminal
import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Rppppp
/-!
# One upper point, a side pair, and one top point

The right-cap version follows the sign tree in `N6_IRRT.md`. Transposing
the square proves the left-cap version.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop

open Cover SignTrace

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem Placement.excluded {a h b c e f : ℝ} {X : Fin 4 → Point}
    (p : Placement a h b c e f X) : False := by
  rcases lt_or_gt_of_ne (p.area_ne 6 8 9 (by decide) (by decide) (by decide)) with hr | hr
  · rcases lt_or_gt_of_ne (p.area_ne 0 6 7 (by decide) (by decide) (by decide)) with hrm | hrm
    · rcases lt_or_gt_of_ne (p.area_ne 0 8 9 (by decide) (by decide) (by decide)) with hrmm | hrmm
      · apply rmmm.excluded p
        simp only [AllHold,rmmm.assumptions,List.forall_mem_cons]
        exact ⟨Bracket.fact_intro (6,8,9) false hr,
          Bracket.fact_intro (0,6,7) false hrm,
          Bracket.fact_intro (0,8,9) false hrmm,
          List.forall_mem_nil _⟩
      · rcases lt_or_gt_of_ne (p.area_ne 3 5 6 (by decide) (by decide) (by decide)) with hrmmp | hrmmp
        · rcases lt_or_gt_of_ne (p.area_ne 5 6 8 (by decide) (by decide) (by decide)) with hrmmpm | hrmmpm
          · apply rmmpmm.excluded p
            simp only [AllHold,rmmpmm.assumptions,List.forall_mem_cons]
            exact ⟨Bracket.fact_intro (6,8,9) false hr,
              Bracket.fact_intro (0,6,7) false hrm,
              Bracket.fact_intro (0,8,9) true hrmm,
              Bracket.fact_intro (3,5,6) false hrmmp,
              Bracket.fact_intro (5,6,8) false hrmmpm,
              List.forall_mem_nil _⟩
          · apply rmmpmp.excluded p
            simp only [AllHold,rmmpmp.assumptions,List.forall_mem_cons]
            exact ⟨Bracket.fact_intro (6,8,9) false hr,
              Bracket.fact_intro (0,6,7) false hrm,
              Bracket.fact_intro (0,8,9) true hrmm,
              Bracket.fact_intro (3,5,6) false hrmmp,
              Bracket.fact_intro (5,6,8) true hrmmpm,
              List.forall_mem_nil _⟩
        · apply rmmpp.excluded p
          simp only [AllHold,rmmpp.assumptions,List.forall_mem_cons]
          exact ⟨Bracket.fact_intro (6,8,9) false hr,
            Bracket.fact_intro (0,6,7) false hrm,
            Bracket.fact_intro (0,8,9) true hrmm,
            Bracket.fact_intro (3,5,6) true hrmmp,
            List.forall_mem_nil _⟩
    · rcases lt_or_gt_of_ne (p.area_ne 0 8 9 (by decide) (by decide) (by decide)) with hrmp | hrmp
      · apply rmpm.excluded p
        simp only [AllHold,rmpm.assumptions,List.forall_mem_cons]
        exact ⟨Bracket.fact_intro (6,8,9) false hr,
          Bracket.fact_intro (0,6,7) true hrm,
          Bracket.fact_intro (0,8,9) false hrmp,
          List.forall_mem_nil _⟩
      · apply rmpp.excluded p
        simp only [AllHold,rmpp.assumptions,List.forall_mem_cons]
        exact ⟨Bracket.fact_intro (6,8,9) false hr,
          Bracket.fact_intro (0,6,7) true hrm,
          Bracket.fact_intro (0,8,9) true hrmp,
          List.forall_mem_nil _⟩
  · rcases lt_or_gt_of_ne (p.area_ne 0 6 7 (by decide) (by decide) (by decide)) with hrp | hrp
    · rcases lt_or_gt_of_ne (p.area_ne 3 5 6 (by decide) (by decide) (by decide)) with hrpm | hrpm
      · apply rpmm.excluded p
        simp only [AllHold,rpmm.assumptions,List.forall_mem_cons]
        exact ⟨Bracket.fact_intro (6,8,9) true hr,
          Bracket.fact_intro (0,6,7) false hrp,
          Bracket.fact_intro (3,5,6) false hrpm,
          List.forall_mem_nil _⟩
      · apply rpmp.excluded p
        simp only [AllHold,rpmp.assumptions,List.forall_mem_cons]
        exact ⟨Bracket.fact_intro (6,8,9) true hr,
          Bracket.fact_intro (0,6,7) false hrp,
          Bracket.fact_intro (3,5,6) true hrpm,
          List.forall_mem_nil _⟩
    · rcases lt_or_gt_of_ne (p.area_ne 0 8 9 (by decide) (by decide) (by decide)) with hrpp | hrpp
      · apply rppm.excluded p
        simp only [AllHold,rppm.assumptions,List.forall_mem_cons]
        exact ⟨Bracket.fact_intro (6,8,9) true hr,
          Bracket.fact_intro (0,6,7) true hrp,
          Bracket.fact_intro (0,8,9) false hrpp,
          List.forall_mem_nil _⟩
      · rcases lt_or_gt_of_ne (p.area_ne 3 5 6 (by decide) (by decide) (by decide)) with hrppp | hrppp
        · rcases lt_or_gt_of_ne (p.area_ne 0 4 6 (by decide) (by decide) (by decide)) with hrpppm | hrpppm
          · apply rpppmm.excluded p
            simp only [AllHold,rpppmm.assumptions,List.forall_mem_cons]
            exact ⟨Bracket.fact_intro (6,8,9) true hr,
              Bracket.fact_intro (0,6,7) true hrp,
              Bracket.fact_intro (0,8,9) true hrpp,
              Bracket.fact_intro (3,5,6) false hrppp,
              Bracket.fact_intro (0,4,6) false hrpppm,
              List.forall_mem_nil _⟩
          · apply rpppmp.excluded p
            simp only [AllHold,rpppmp.assumptions,List.forall_mem_cons]
            exact ⟨Bracket.fact_intro (6,8,9) true hr,
              Bracket.fact_intro (0,6,7) true hrp,
              Bracket.fact_intro (0,8,9) true hrpp,
              Bracket.fact_intro (3,5,6) false hrppp,
              Bracket.fact_intro (0,4,6) true hrpppm,
              List.forall_mem_nil _⟩
        · rcases lt_or_gt_of_ne (p.area_ne 0 4 6 (by decide) (by decide) (by decide)) with hrpppp | hrpppp
          · apply rppppm.excluded p
            simp only [AllHold,rppppm.assumptions,List.forall_mem_cons]
            exact ⟨Bracket.fact_intro (6,8,9) true hr,
              Bracket.fact_intro (0,6,7) true hrp,
              Bracket.fact_intro (0,8,9) true hrpp,
              Bracket.fact_intro (3,5,6) true hrppp,
              Bracket.fact_intro (0,4,6) false hrpppp,
              List.forall_mem_nil _⟩
          · apply rppppp.excluded p
            simp only [AllHold,rppppp.assumptions,List.forall_mem_cons]
            exact ⟨Bracket.fact_intro (6,8,9) true hr,
              Bracket.fact_intro (0,6,7) true hrp,
              Bracket.fact_intro (0,8,9) true hrpp,
              Bracket.fact_intro (3,5,6) true hrppp,
              Bracket.fact_intro (0,4,6) true hrpppp,
              List.forall_mem_nil _⟩

variable {a h b c e f : ℝ} {X : Fin 4 → Point}

theorem minTriangleArea_lt_threshold (hA : NAnchors a h b c e f) (hs : ∀ i, X i ∈ unitSquare)
    (hI : InCell a h b c e f (X 0) .upper)
    (hT : TwoLowerCaps.Cap.top.Outside h c e f (X 1))
    (hR : TwoLowerCaps.Cap.right.Outside h c e f (X 2))
    (hS : TwoLowerCaps.Cap.right.Outside h c e f (X 3)) :
    minTriangleArea (sixConfig a h b c e f X) < 93/2000 := by
  by_contra! hm
  obtain ⟨Y,p⟩ := exists_placement hA hs hm hI hT hR hS
  exact p.excluded

private theorem right_side {i : Fin 4} (hi : InCell a h b c e f (X i) .right) :
    TwoLowerCaps.Cap.right.Outside h c e f (X i) := by
  change sarea (c,0) (1,e) (X i) < 0
  rw [sarea_swap₁₂]
  exact neg_lt_zero.mpr hi.1

private theorem top_side {i : Fin 4} (hi : InCell a h b c e f (X i) .top) :
    TwoLowerCaps.Cap.top.Outside h c e f (X i) := by
  change sarea (1,e) (f,1) (X i) < 0
  rw [sarea_swap₁₂]
  exact neg_lt_zero.mpr hi.1

private theorem not_placement (hA : NAnchors a h b c e f) (hSq : ∀ i, X i ∈ unitSquare)
    (hmin : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    {i j r s : Fin 4} (hI : InCell a h b c e f (X i) .upper)
    (hT : InCell a h b c e f (X j) .top)
    (hR : InCell a h b c e f (X r) .right) (hS : InCell a h b c e f (X s) .right)
    (hrs : r ≠ s) : False := by
  have hu : 0 < sarea (c,0) (1,e) (X i) := hI.2.1
  have hv : 0 < sarea (1,e) (f,1) (X i) := hI.2.2.1
  have ht : sarea (1,e) (f,1) (X j) < 0 := top_side hT
  have hn (k : Fin 4) (hk : InCell a h b c e f (X k) .right) : i ≠ k ∧ j ≠ k := by
    have hh := (SidePairCases.right_signs hA (hSq k) (right_side hk)).2.2.1
    have hr : sarea (c,0) (1,e) (X k) < 0 := right_side hk
    constructor
    · rintro rfl
      linarith only [hu,hr]
    · rintro rfl
      linarith only [ht,hh]
  have hij : i ≠ j := by
    rintro rfl
    linarith only [hv,ht]
  obtain ⟨hir,hjr⟩ := hn r hR
  obtain ⟨his,hjs⟩ := hn s hS
  let σ : Fin 4 → Fin 4 := ![i,j,r,s]
  have hσ : Function.Injective σ := by
    rw [← List.nodup_ofFn]
    simp [σ,List.ofFn_succ,hij,hir,hjr,his,hjs,hrs]
  have hlt := minTriangleArea_lt_threshold (X := X ∘ σ) hA
    (fun k => hSq (σ k)) hI (top_side hT) (right_side hR) (right_side hS)
  exact (not_lt_of_ge (relabel_clearance hmin σ hσ)) hlt

/-- The upper, two-right, and top counts cannot occur together. -/
theorem right_not_counts (hA : NAnchors a h b c e f) (hSq : ∀ i, X i ∈ unitSquare)
    (hmin : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hU : 0 < cellCount a h b c e f X .upper) (hR : 2 ≤ cellCount a h b c e f X .right)
    (hT : 0 < cellCount a h b c e f X .top) : False := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hU
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hT
  obtain ⟨r,hr,s,hs,hrs⟩ := Finset.one_lt_card.mp hR
  exact not_placement hA hSq hmin (mem_cellIndices.mp hi) (mem_cellIndices.mp hj)
    (mem_cellIndices.mp hr) (mem_cellIndices.mp hs) hrs

/-- Reflecting the square excludes the corresponding two-left count. -/
theorem left_not_counts (hA : NAnchors a h b c e f) (hSq : ∀ i, X i ∈ unitSquare)
    (hmin : 93/2000 ≤ minTriangleArea (sixConfig a h b c e f X))
    (hU : 0 < cellCount a h b c e f X .upper) (hL : 2 ≤ cellCount a h b c e f X .left)
    (hT : 0 < cellCount a h b c e f X .top) : False := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hU
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hT
  obtain ⟨r,hr,s,hs,hrs⟩ := Finset.one_lt_card.mp hL
  let Y := Nine.SixBoundary.transpose ∘ X
  have hY (k : Fin 4) : Y k ∈ unitSquare :=
    ⟨(hSq k).2.2.1,(hSq k).2.2.2,(hSq k).1,(hSq k).2.1⟩
  have hm : 93/2000 ≤ minTriangleArea (sixConfig b c a h f e Y) := by
    simpa only [Y,minTriangleArea_transpose] using hmin
  exact not_placement (anchors_transpose hA) hY hm
    (inCell_transpose (mem_cellIndices.mp hi)) (inCell_transpose (mem_cellIndices.mp hj))
    (inCell_transpose (mem_cellIndices.mp hr)) (inCell_transpose (mem_cellIndices.mp hs)) hrs

end Heilbronn.Ten.SixBoundary.UpperSidePairTop
