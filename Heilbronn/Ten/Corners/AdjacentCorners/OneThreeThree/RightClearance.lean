module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportRoots

/-! Right-contact and interior-point clearances used by the affine boxes. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)

variable {F : Frame} {S : RightSupport F} {N : Normal S} {cell : Cell}

theorem support_cbr_floor (F : Frame) : σ ≤ F.R.1-F.b-(1-F.b)*F.R.2 := by
  have h := F.signed 3 2 9 (support_cbr F)
  change σ ≤ sarea F.C F.B F.R at h
  rwa [F.right_area] at h

theorem support_bhr_floor (N : Normal S) : σ ≤ (F.H.1-F.b)*F.R.2-F.H.2*(F.R.1-F.b) := by
  have h := F.signed 2 7 9 (support_bhr N)
  change σ ≤ sarea F.B F.H F.R at h
  have eq : sarea F.B F.H F.R = (F.H.1-F.b)*F.R.2-F.H.2*(F.R.1-F.b) := by
    unfold Frame.B ptB sarea
    ring
  rwa [eq] at h

theorem support_gcr_floor (N : Normal S) :
    σ ≤ (1-F.G.2)*(1-F.R.1)-(1-F.G.1)*(1-F.R.2) := by
  have h := F.signed 8 3 9 (support_gcr N)
  change σ ≤ sarea F.G F.C F.R at h
  have eq : sarea F.G F.C F.R = (1-F.G.2)*(1-F.R.1)-(1-F.G.1)*(1-F.R.2) := by
    unfold Frame.C ptC sarea
    ring
  rwa [eq] at h

theorem lower_j_budget (H : CellPlacement N .lower) :
    σ*(2*F.G.2-F.H.2) ≤ sarea F.B F.H F.G*(F.G.2-F.R.2) := by
  have xy := support_xy N
  have h := F.signed 7 8 9 H.physical.1.2.1
  have g := F.signed 8 2 9 H.physical.1.2.2
  change σ ≤ sarea F.H F.G F.R at h
  change σ ≤ sarea F.G F.B F.R at g
  have p := mul_le_mul_of_nonneg_left h (show 0 ≤ F.G.2 from (F.right_mem 1).2.2.1)
  have q := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr xy.2.le)
  have e : sarea F.B F.H F.G*(F.G.2-F.R.2) =
      F.G.2*sarea F.H F.G F.R+(F.G.2-F.H.2)*sarea F.G F.B F.R := by
    unfold Frame.B ptB sarea
    ring
  linarith only [p,q,e]

theorem middle_height_budget (H : CellPlacement N cell) (hcell : cell ≠ .upper) :
    2*σ ≤ (F.H.1-F.b)*(1-F.R.2) := by
  have tri : InTriangle F.R F.B F.H F.C := by
    cases cell
    · exact H.physical.2
    · exact H.physical.1
    · exact (hcell rfl).elim
  have h := F.signed 7 3 9 tri.2.1
  have c := F.signed 3 2 9 tri.2.2
  change σ ≤ sarea F.H F.C F.R at h
  change σ ≤ sarea F.C F.B F.R at c
  have hk : F.H.2 ≤ 1 := (F.right_mem 0).2.2.2
  have j1 : F.R.2 ≤ 1 := (F.right_mem 2).2.2.2
  have a1 : F.H.1 ≤ 1 := (F.right_mem 0).2.1
  have k0 : 0 ≤ F.H.2 := (F.right_mem 0).2.2.1
  have p := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr hk)
  have e : sarea F.B F.H F.C*(1-F.R.2) =
      (1-F.H.2)*sarea F.C F.B F.R + sarea F.H F.C F.R := by
    unfold Frame.B ptB Frame.C ptC sarea
    ring
  have p' : σ*(2-F.H.2) ≤ sarea F.B F.H F.C*(1-F.R.2) := by
    linarith only [p,h,e]
  have alt : (2-F.H.2)*(F.H.1-F.b) - 2*sarea F.B F.H F.C =
      F.H.2*(2-F.b-F.H.1) := by
    unfold Frame.B Frame.C ptB ptC sarea
    ring
  have n : 0 ≤ 2-F.b-F.H.1 := by linarith only [F.bottom_lt,a1]
  have e' := mul_le_mul_of_nonneg_right (show 2*sarea F.B F.H F.C ≤ (2-F.H.2)*(F.H.1-F.b) by
    linarith only [alt,mul_nonneg k0 n]) (sub_nonneg.mpr j1)
  apply le_of_mul_le_mul_left _ (show 0 < 2-F.H.2 by linarith only [hk])
  linarith only [p',e']

theorem upper_j_budget (H : CellPlacement N .upper) :
    σ*(2-F.G.2-F.H.2) ≤ sarea F.H F.G F.C*(1-F.R.2) := by
  have g := F.signed 8 3 9 H.physical.1.2.1
  have h := F.signed 3 7 9 H.physical.1.2.2
  change σ ≤ sarea F.G F.C F.R at g
  change σ ≤ sarea F.C F.H F.R at h
  have p := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr (show F.H.2 ≤ 1 from (F.right_mem 0).2.2.2))
  have q := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (show F.G.2 ≤ 1 from (F.right_mem 1).2.2.2))
  have e : sarea F.H F.G F.C*(1-F.R.2) =
      (1-F.H.2)*sarea F.G F.C F.R+(1-F.G.2)*sarea F.C F.H F.R := by
    unfold Frame.C ptC sarea
    ring
  linarith only [e,p,q]

theorem upper_r_budget (H : CellPlacement N .upper) :
    σ*(F.G.1+1-2*F.H.1) ≤ sarea F.H F.G F.C*(F.R.1-F.H.1) := by
  have h := F.signed 3 7 9 H.physical.1.2.2
  have g := F.signed 7 8 9 H.physical.1.1
  change σ ≤ sarea F.C F.H F.R at h
  change σ ≤ sarea F.H F.G F.R at g
  have p := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (support_xy N).1.le)
  have q := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr (show F.H.1 ≤ 1 from (F.right_mem 0).2.1))
  have e : sarea F.H F.G F.C*(F.R.1-F.H.1) =
      (F.G.1-F.H.1)*sarea F.C F.H F.R+(1-F.H.1)*sarea F.H F.G F.R := by
    unfold Frame.C ptC sarea
    ring
  linarith only [e,p,q]

theorem upper_contact_area_cap (_N : Normal S) :
    sarea F.H F.G F.C ≤ (1-F.H.1)*(1-F.G.2) := by
  rw [support_hgc_formula]
  have p := mul_le_mul_of_nonneg_right (sub_le_sub_right (show F.G.1 ≤ 1 from (F.right_mem 1).2.1) F.H.1)
    (sub_nonneg.mpr (show F.H.2 ≤ 1 from (F.right_mem 0).2.2.2))
  linarith only [p]

theorem upper_height_budget (H : CellPlacement N .upper) :
    2*σ ≤ (1-F.H.1)*(1-F.R.2) := by
  have g := upper_j_budget H
  have p := mul_le_mul_of_nonneg_right (upper_contact_area_cap N)
    (sub_nonneg.mpr (show F.R.2 ≤ 1 from (F.right_mem 2).2.2.2))
  have q := mul_le_mul_of_nonneg_left (sub_le_sub_left (support_xy N).2.le 1) (by norm_num : 0 ≤ σ)
  have hd : F.G.2 < 1 := F.dc_actual 8
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hd)
  linarith only [g,p,q]

theorem outer_width_budget (H : CellPlacement N cell) (hn : cell ≠ .lower) :
    2*σ ≤ (1-F.G.2)*(F.R.1-F.b) := by
  have tri : InTriangle F.R F.B F.G F.C := by
    cases cell
    · exact (hn rfl).elim
    · exact H.physical.2
    · exact H.physical.2
  have h := F.signed 2 8 9 tri.1
  have c := F.signed 3 2 9 tri.2.2
  change σ ≤ sarea F.B F.G F.R at h
  change σ ≤ sarea F.C F.B F.R at c
  have G1 : F.G.1 ≤ 1 := (F.right_mem 1).2.1
  have G2 : 0 ≤ F.G.2 := (F.right_mem 1).2.2.1
  have w := sub_pos.mpr F.bottom_lt
  have rx : 0 ≤ F.R.1-F.b := sub_nonneg.mpr (F.right_x 2).le
  have p := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr (show F.b ≤ F.G.1 from (F.right_x 1).le))
  have q := mul_le_mul_of_nonneg_left h w.le
  have e : sarea F.B F.G F.C*(F.R.1-F.b) =
      (F.G.1-F.b)*sarea F.C F.B F.R + (1-F.b)*sarea F.B F.G F.R := by
    unfold Frame.B ptB Frame.C ptC sarea
    ring
  have p' : σ*(F.G.1-F.b+(1-F.b)) ≤ sarea F.B F.G F.C*(F.R.1-F.b) := by
    linarith only [p,q,e]
  have alt : (1-F.G.2)*(F.G.1-F.b+(1-F.b)) - 2*sarea F.B F.G F.C =
      (1-F.G.1)*(1+F.G.2) := by
    unfold Frame.B Frame.C ptB ptC sarea
    ring
  have n := mul_nonneg (sub_nonneg.mpr G1) (add_nonneg zero_le_one G2)
  have e' := mul_le_mul_of_nonneg_right (show 2*sarea F.B F.G F.C ≤
      (1-F.G.2)*(F.G.1-F.b+(1-F.b)) by linarith only [alt,n]) rx
  apply le_of_mul_le_mul_left _ (show 0 < F.G.1-F.b+(1-F.b) from add_pos (sub_pos.mpr (F.right_x 1)) w)
  linarith only [p',e']

theorem lower_width_budget (H : CellPlacement N .lower) :
    2*σ ≤ F.G.2*(F.R.1-F.b) := by
  have h := F.signed 8 2 9 H.physical.1.2.2
  change σ ≤ sarea F.G F.B F.R at h
  have eq : sarea F.G F.B F.R =
      F.G.2*(F.R.1-F.b) - (F.G.1-F.b)*F.R.2 := by
    unfold Frame.B ptB sarea
    ring
  rw [eq] at h
  have k0 : 0 ≤ F.H.2 := (F.right_mem 0).2.2.1
  have j0 : 0 ≤ F.R.2 := (F.right_mem 2).2.2.1
  have p := mul_nonneg k0 (sub_nonneg.mpr (show F.b ≤ F.R.1 from (F.right_x 2).le))
  have q := mul_le_mul_of_nonneg_right (sub_le_sub_right (support_xy N).1.le F.b) j0
  linarith only [h,p,q,support_bhr_floor N]

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
