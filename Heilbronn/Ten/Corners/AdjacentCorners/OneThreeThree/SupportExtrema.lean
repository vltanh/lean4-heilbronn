module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportLimits

/-! The remaining scalar bounds on the interior label in the support cells. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open SupportLimits

local notation "σ" => ((93 : ℝ) / 1000)

variable {F : Frame} {S : RightSupport F} {N : Normal S} {cell : Cell}

theorem support_j_lower_box (H : CellPlacement N .lower) (ec : ECCut) (he : ec.holds F) :
    F.R.2 ≤ (Cell.lower.limits ec).jMaxLower := by
  let L := Cell.lower.limits ec
  have lim : ActualLimits F L := actual_limits H ec he
  have num : L.Numeric := numeric_limits .lower ec
  have dmin : 0 < L.dMin := div_pos num.m num.r
  have hd : L.dMin ≤ F.G.2 := by
    have hk : 0 ≤ F.H.2 := (F.right_mem 0).2.2.1
    linarith only [lim.dk,hk]
  have hd0 := dmin.trans_le hd
  have ag := lower_j_budget H
  have gj : 0 ≤ F.G.2-F.R.2 := by
    have z : 0 ≤ 2*F.G.2-F.H.2 := by linarith only [(support_xy N).2,hd0]
    have pos := (mul_nonneg (by norm_num : 0 ≤ σ) z).trans ag
    exact nonneg_of_mul_nonneg_right pos ((sarea_cycle F.B F.H F.G) ▸ HG_B H)
  have cap : sarea F.B F.H F.G ≤ L.P₀*F.G.2 := by
    rw [support_bhg_formula]
    have k0 : 0 ≤ F.H.2 := (F.right_mem 0).2.2.1
    have a := mul_le_mul (show F.H.1-F.b ≤ L.P₀ from sub_le_sub lim.a.2 (support_cut_bounds H ec he).bottom)
      (sub_le_self _ k0) (sub_nonneg.mpr (support_xy N).2.le) num.r.le
    linarith only [a,mul_nonneg k0 (sub_nonneg.mpr (support_xy N).1.le)]
  have h := ag.trans (mul_le_mul_of_nonneg_right cap gj)
  have sub : L.jMin*(2-L.kMax/F.G.2) ≤ F.G.2-F.R.2 := by
    have e : L.jMin*(2-L.kMax/F.G.2)*(L.P₀*F.G.2) = σ*(2*F.G.2-L.kMax) := by
      unfold jMin
      field_simp [num.r.ne', hd0.ne']
    apply le_of_mul_le_mul_right _ (mul_pos num.r hd0)
    rw [e]
    linarith only [h,lim.k]
  have sq : L.dMin^2 ≤ F.G.2*L.dMax := by
    simpa only [pow_two] using mul_le_mul hd (hd.trans lim.d) dmin.le hd0.le
  have delta : 0 ≤ 1-L.jMin*L.kMax/(F.G.2*L.dMax) := by
    rw [sub_nonneg,div_le_one (mul_pos hd0 num.dMax)]
    exact (lower_numeric ec).trans sq
  have difference : L.jMaxLower-(F.G.2-L.jMin*(2-L.kMax/F.G.2)) =
      (L.dMax-F.G.2)*(1-L.jMin*L.kMax/(F.G.2*L.dMax)) := by
    unfold jMaxLower
    field_simp [hd0.ne',num.dMax.ne']
    ring
  have q := sub_nonneg.mp (difference.symm ▸ mul_nonneg (sub_nonneg.mpr lim.d) delta)
  linarith only [sub,q]

theorem support_j_middle_box (H : CellPlacement N .middle) (ec : ECCut) (he : ec.holds F) :
    F.R.2 ≤ (Cell.middle.limits ec).jMaxMiddle := by
  let L := Cell.middle.limits ec
  have num : L.Numeric := numeric_limits .middle ec
  have lim : ActualLimits F L := actual_limits H ec he
  have hj : F.R.2 ≤ 1 := (F.right_mem 2).2.2.2
  have c := mul_le_mul_of_nonneg_right (show F.H.1-F.b ≤ L.P₀ from
    sub_le_sub lim.a.2 (support_cut_bounds H ec he).bottom) (sub_nonneg.mpr hj)
  have p : 2*L.jMin ≤ 1-F.R.2 := by
    rw [jMin,← mul_div_assoc,div_le_iff₀ num.r]
    linarith only [c,middle_height_budget H (by decide)]
  unfold jMaxMiddle
  linarith only [p]

theorem support_j_upper_box (H : CellPlacement N .upper) (ec : ECCut) (he : ec.holds F) :
    F.R.2 ≤ (Cell.upper.limits ec).jMaxUpper := by
  let L := Cell.upper.limits ec
  have num : L.Numeric := numeric_limits .upper ec
  have lim : ActualLimits F L := actual_limits H ec he
  have a : F.H.1 < 1 := lim.a.2.trans_lt num.aMax
  have d : F.G.2 < 1 := F.dc_actual 8
  have j : F.R.2 ≤ 1 := (F.right_mem 2).2.2.2
  have k : F.H.2 ≤ 1 := (F.right_mem 0).2.2.2
  have dmin : L.dMin ≤ F.G.2 := by
    have k0 : 0 ≤ F.H.2 := (F.right_mem 0).2.2.1
    linarith only [k0,lim.dk]
  have p := (upper_j_budget H).trans (mul_le_mul_of_nonneg_right (upper_contact_area_cap N) (sub_nonneg.mpr j))
  have e : (σ/(1-F.H.1))*(1+(1-F.H.2)/(1-F.G.2)) * ((1-F.H.1)*(1-F.G.2)) =
      σ*(2-F.G.2-F.H.2) := by
    field_simp [(sub_pos.mpr a).ne',(sub_pos.mpr d).ne']
    ring
  have h : (σ/(1-F.H.1))*(1+(1-F.H.2)/(1-F.G.2)) ≤ 1-F.R.2 := by
    apply le_of_mul_le_mul_right _ (mul_pos (sub_pos.mpr a) (sub_pos.mpr d))
    rw [e]
    linarith only [p]
  have m := div_le_div_of_nonneg_left (show 0 ≤ σ by norm_num) (sub_pos.mpr a) (sub_le_sub_left lim.a.1 1)
  have m' : (1-L.kMax)/(1-L.dMin) ≤ (1-F.H.2)/(1-F.G.2) :=
    (div_le_div_of_nonneg_left (sub_nonneg.mpr num.kMax1) (sub_pos.mpr d) (sub_le_sub_left dmin 1)).trans
      (div_le_div_of_nonneg_right (sub_le_sub_left lim.k 1) (sub_nonneg.mpr d.le))
  have plus : 1+(1-L.kMax)/(1-L.dMin) ≤ 1+(1-F.H.2)/(1-F.G.2) := by linarith only [m']
  have q := mul_le_mul m plus
    (add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr num.kMax1) (sub_pos.mpr num.dMin).le))
    (div_nonneg (by norm_num) (sub_pos.mpr a).le)
  have total := q.trans h
  unfold jMaxUpper
  linarith only [total]

theorem support_r_upper_box (H : CellPlacement N .upper) (ec : ECCut) (he : ec.holds F) :
    (Cell.upper.limits ec).rMinUpper ≤ F.R.1 := by
  let L := Cell.upper.limits ec
  have num : L.Numeric := numeric_limits .upper ec
  have lim : ActualLimits F L := actual_limits H ec he
  have a : F.H.1 < 1 := lim.a.2.trans_lt num.aMax
  have d : F.G.2 < 1 := F.dc_actual 8
  have dmin : L.dMin ≤ F.G.2 := by
    have k0 : 0 ≤ F.H.2 := (F.right_mem 0).2.2.1
    linarith only [k0,lim.dk]
  have rx : 0 ≤ F.R.1-F.H.1 := by
    have g := upper_r_budget H
    have x : 0 ≤ F.G.1+1-2*F.H.1 := by linarith only [(support_xy N).1,a]
    have pos := (mul_nonneg (by norm_num : 0 ≤ σ) x).trans g
    exact nonneg_of_mul_nonneg_right pos (HG_C H)
  have p := (upper_r_budget H).trans (mul_le_mul_of_nonneg_right (upper_contact_area_cap N) rx)
  have e : (σ/(1-F.G.2))*(1+(F.G.1-F.H.1)/(1-F.H.1)) * ((1-F.H.1)*(1-F.G.2)) =
      σ*(F.G.1+1-2*F.H.1) := by
    field_simp [(sub_pos.mpr a).ne',(sub_pos.mpr d).ne']
    ring
  have h : (σ/(1-F.G.2))*(1+(F.G.1-F.H.1)/(1-F.H.1)) ≤ F.R.1-F.H.1 := by
    apply le_of_mul_le_mul_right _ (mul_pos (sub_pos.mpr a) (sub_pos.mpr d))
    rw [e]
    linarith only [p]
  let α := σ/(1-L.dMin)
  have m := div_le_div_of_nonneg_left (show 0 ≤ σ by norm_num) (sub_pos.mpr d) (sub_le_sub_left dmin 1)
  have c : 1+(L.cMin-F.H.1)/(1-F.H.1) ≤ 1+(F.G.1-F.H.1)/(1-F.H.1) := by
    linarith only [div_le_div_of_nonneg_right (sub_le_sub_right lim.c F.H.1) (sub_nonneg.mpr a.le)]
  have ha : 0 ≤ 1+(L.cMin-F.H.1)/(1-F.H.1) :=
    add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr (lim.a.2.trans (upper_numeric ec).2)) (sub_pos.mpr a).le)
  have cmp := (mul_le_mul m c ha (div_nonneg (by norm_num) (sub_pos.mpr d).le)).trans h
  change α*(1+(L.cMin-F.H.1)/(1-F.H.1)) ≤ F.R.1-F.H.1 at cmp
  have diff : F.H.1+α*(1+(L.cMin-F.H.1)/(1-F.H.1))-L.rMinUpper =
      (F.H.1-L.aMin)*(1-α*(1-L.cMin)/((1-F.H.1)*(1-L.aMin))) := by
    unfold rMinUpper α
    field_simp [(sub_pos.mpr a).ne',(sub_pos.mpr num.aMin).ne',(sub_pos.mpr num.dMin).ne']
    ring
  have s : (1-L.aMax)^2 ≤ (1-F.H.1)*(1-L.aMin) := by
    simp only [pow_two]
    exact mul_le_mul (sub_le_sub_left lim.a.2 1) (sub_le_sub_left (lim.a.1.trans lim.a.2) 1)
      (sub_nonneg.mpr num.aMax.le) (sub_nonneg.mpr a.le)
  have nonneg : 0 ≤ 1-α*(1-L.cMin)/((1-F.H.1)*(1-L.aMin)) :=
    sub_nonneg.mpr ((div_le_one (mul_pos (sub_pos.mpr a) (sub_pos.mpr num.aMin))).2 ((upper_numeric ec).1.trans s))
  have t := sub_nonneg.mp (diff.symm ▸ mul_nonneg (sub_nonneg.mpr lim.a.1) nonneg)
  linarith only [t,cmp]

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
