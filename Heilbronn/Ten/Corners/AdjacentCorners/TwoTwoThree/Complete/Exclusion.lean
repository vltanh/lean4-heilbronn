module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Complete.RowCoverage
public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Complete.BoxCatalogue

/-!
# Exhaustive case split for the eighteen central-point rows
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete

open Nine.TypeII Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)

macro "finish_factors" w:term : tactic => `(tactic|
  (intro f hf
   simp [rowExtras] at hf
   repeat' rcases hf with he | hf
   all_goals subst_vars
   all_goals
     first
     | apply Witness.valid_pos $w
       simp only [Witness.v0 $w, Witness.v1 $w, Witness.v2 $w, Witness.v3 $w, Witness.v4 $w,
         Witness.v5 $w, Witness.v6 $w, Witness.v7 $w, Witness.v8 $w]
       assumption
     | apply Witness.valid_neg $w
       simp only [Witness.v0 $w, Witness.v1 $w, Witness.v2 $w, Witness.v3 $w, Witness.v4 $w,
         Witness.v5 $w, Witness.v6 $w, Witness.v7 $w, Witness.v8 $w]
       assumption
     | simp only [Factor.holds, Witness.validTriangle, ite_true, Bool.false_eq_true, ite_false,
         Rat.cast_ofNat, Rat.cast_div, Witness.v0 $w, Witness.v1 $w, Witness.v2 $w, Witness.v3 $w,
         Witness.v4 $w, Witness.v5 $w, Witness.v6 $w, Witness.v7 $w, Witness.v8 $w]
       assumption))

namespace Witness

variable {Q : Fin 10 → Point} (W : Witness Q)

private theorem before_top (i : Fin 18) (h : i.val < 11) :
    11 ≤ i.val → 2 * σ ≤ W.Y.2 - W.X.2 := fun hi => (Nat.not_le_of_lt h hi).elim

private theorem exclude_bottom (hg : InRegion W.B W.P W.X W.Y .bottom)
    (ep : sarea W.E W.P W.Y < 0) : False := by
  have cp := W.C_P_Y_in_bottom hg
  have dx := dxy_negative_in_bottom W.config W.support hg
  have px : sarea W.P W.X W.Y < 0 := by
    rw [← neg_pos, ← sarea_swap₁₂]
    exact hg.2.1
  have fx := fxy_positive_in_bottom W.config W.support W.central W.signs hg
  have hx := central_hxy_of_fxy W.config W.support W.central W.signs fx
  have floorCF := W.floor_CFY fx
  have floorCH := W.floor_CHY hx
  have floorFP := W.floor_FPX hg fx
  have nDF := W.tri_ne 0 4 (by decide)
  change sarea ptD W.F W.Y ≠ 0 at nDF
  rcases nDF.lt_or_gt with df | df
  · have nEC := W.tri_ne 1 5 (by decide)
    change sarea W.E ptC W.Y ≠ 0 at nEC
    rcases nEC.lt_or_gt with ec | ec
    · have nDH := W.tri_ne 0 3 (by decide)
      have nEX := W.tri_ne 1 7 (by decide)
      change sarea ptD W.H W.Y ≠ 0 at nDH
      change sarea W.E W.X W.Y ≠ 0 at nEX
      have bC := W.box_C hg ep fx ec
      rcases nDH.lt_or_gt with dh | dh <;> rcases nEX.lt_or_gt with ex | ex
      · apply W.row_contradiction 3 bC (W.before_top 3 (by decide))
        finish_factors W
      · apply W.row_contradiction 4 bC (W.before_top 4 (by decide))
        finish_factors W
      · apply W.row_contradiction 5 bC (W.before_top 5 (by decide))
        finish_factors W
      · have floorDE := W.floor_DEY ep
        apply W.row_contradiction 6 bC (W.before_top 6 (by decide))
        finish_factors W
    · apply W.row_contradiction 2 (W.box_B hg ep fx ec) (W.before_top 2 (by decide))
      finish_factors W
  · apply W.row_contradiction 1 W.box_A (W.before_top 1 (by decide))
    finish_factors W

private theorem exclude_left (hg : InRegion W.B W.P W.X W.Y .left)
    (ep : sarea W.E W.P W.Y < 0) : False := by
  have dx : sarea ptD W.X W.Y < 0 := by
    rw [← neg_pos, ← sarea_swap₁₂]
    exact hg.2.2
  have px : 0 < sarea W.P W.X W.Y := hg.2.1
  have ex : 0 < sarea W.E W.X W.Y := by
    have hP : 0 ≤ sarea W.E W.X W.P := by
      rw [sarea_swap₂₃]
      exact neg_nonneg.mpr (W.placement.epx.trans (by norm_num))
    have hD : 0 < sarea W.E W.X ptD := by
      rw [sarea_cycle ptD W.E W.X]
      rw [show sarea ptD W.E W.X = (1 - W.l) * W.X.1 by unfold E ptD ptE sarea; ring]
      exact mul_pos (sub_pos.mpr W.config.left_lt) (W.config.bottom_pos.trans (right_horizontal W.config W.x))
    exact line_positive (inTri_rot hg) hP (sarea_self₂₃ _ _).ge hD
  have floorEX := W.floor_DEX dx ex
  have nFX := W.tri_ne 4 7 (by decide)
  change sarea W.F W.X W.Y ≠ 0 at nFX
  rcases nFX.lt_or_gt with fx | fx
  · apply W.row_contradiction 7 W.box_A (W.before_top 7 (by decide))
    finish_factors W
  · have nDF := W.tri_ne 0 4 (by decide)
    change sarea ptD W.F W.Y ≠ 0 at nDF
    rcases nDF.lt_or_gt with df | df
    · have nEC := W.tri_ne 1 5 (by decide)
      change sarea W.E ptC W.Y ≠ 0 at nEC
      rcases nEC.lt_or_gt with ec | ec
      · apply W.row_contradiction 9 (W.box_D hg ep fx ec) (W.before_top 9 (by decide))
        finish_factors W
      · apply W.row_contradiction 10 (W.box_E hg ep fx df ec) (W.before_top 10 (by decide))
        finish_factors W
    · have floorDF := W.floor_DFC df
      have floorDE := W.floor_DEY ep
      apply W.row_contradiction 8 W.box_A (W.before_top 8 (by decide))
      finish_factors W

private theorem exclude_top (hg : InRegion W.B W.P W.X W.Y .top)
    (ep : sarea W.E W.P W.Y < 0) : False := by
  have dx : 0 < sarea ptD W.X W.Y := hg.1
  have df := (top_region_signs W.config W.support W.central W.signs hg).1
  have dh := central_dhy_of_dfy W.config W.support df
  have gap := W.top_region_gap hg
  have floorDF := W.floor_DFC df
  have nFX := W.tri_ne 4 7 (by decide)
  have nEC := W.tri_ne 1 5 (by decide)
  change sarea W.F W.X W.Y ≠ 0 at nFX
  change sarea W.E ptC W.Y ≠ 0 at nEC
  rcases nFX.lt_or_gt with fx | fx
  · rcases nEC.lt_or_gt with ec | ec
    · apply W.row_contradiction 13 (W.box_H hg ep ec) (fun _ => gap)
      finish_factors W
    · have nCP := W.tri_ne 5 6 (by decide)
      have nHX := W.tri_ne 3 7 (by decide)
      change sarea ptC W.P W.Y ≠ 0 at nCP
      change sarea W.H W.X W.Y ≠ 0 at nHX
      have floorDC := W.floor_DEC ec
      have floorDE := W.floor_DEY ep
      have bI := W.box_I hg ep df
      rcases nCP.lt_or_gt with cp | cp <;> rcases nHX.lt_or_gt with hx | hx
      · apply W.row_contradiction 14 bI (fun _ => gap)
        finish_factors W
      · have floorCH := W.floor_CHY hx
        apply W.row_contradiction 15 bI (fun _ => gap)
        finish_factors W
      · apply W.row_contradiction 16 bI (fun _ => gap)
        finish_factors W
      · have floorCH := W.floor_CHY hx
        apply W.row_contradiction 17 bI (fun _ => gap)
        finish_factors W
  · have hx := central_hxy_of_fxy W.config W.support W.central W.signs fx
    have floorCF := W.floor_CFY fx
    have floorCH := W.floor_CHY hx
    rcases nEC.lt_or_gt with ec | ec
    · apply W.row_contradiction 11 (W.box_F hg ep fx ec) (fun _ => gap)
      finish_factors W
    · have floorDC := W.floor_DEC ec
      apply W.row_contradiction 12 (W.box_G hg ep fx df) (fun _ => gap)
      finish_factors W

/-- The selected central point is excluded by the exhaustive eighteen-row catalogue. -/
theorem exclusion (W : Witness Q) : False := by
  have n := W.tri_ne 1 6 (by decide)
  change sarea W.E W.P W.Y ≠ 0 at n
  rcases n.lt_or_gt with ep | ep
  · obtain ⟨region, hr⟩ := W.region
    cases region
    · exact W.exclude_bottom hr ep
    · exact W.exclude_left hr ep
    · exact W.exclude_top hr ep
  · have floorDC := W.floor_DEC (W.E_P_Y_positive_to_E_C_Y ep)
    apply W.row_contradiction 0 W.box_A (W.before_top 0 (by decide))
    finish_factors W

end Witness

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete
