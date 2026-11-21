module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportBounds

/-!
# Bottom-coordinate bounds for each support cell
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)

variable {F : Frame} {S : RightSupport F} {N : Normal S} {cell : Cell}

theorem bridge_bound (H : CellPlacement N cell) {b₀ a₁ : ℝ}
    (hb : b₀ ≤ F.b) (ha : F.H.1 ≤ a₁) :
    σ - cell.bkBound ≤ (a₁-b₀) * F.l := by
  have h := F.signed 1 2 7 (eb_right F 0)
  change σ ≤ sarea F.E F.B F.H at h
  rw [eb_area] at h
  have a := mul_le_mul_of_nonneg_right (sub_le_sub ha hb) F.left_pos.le
  linarith only [h,a,contact_product_bound H]

theorem bottom_from_left (F : Frame) {l₀ : ℝ} (hl : l₀ ≤ F.l) :
    σ ≤ (1-l₀)*F.b := by
  have a := mul_le_mul_of_nonneg_right (sub_le_sub_left hl 1) F.bottom_pos.le
  linarith only [a,F.bq_floor]

theorem middle_endpoint (H : CellPlacement N .middle) :
    (1 - N.f ≤ N.h → S.normalized_threshold ≤ (1-N.f)*N.f/(1+N.f)) ∧
    (N.h ≤ 1 - N.f → S.normalized_threshold ≤ N.h*(1-N.h)/(2-N.h)) := by
  let U := S.map F.R
  let t := S.normalized_threshold
  have hX : InCellII hsA hsE (hsH N.h) (hsF N.f) U := H.normalized
  refine ⟨(inCellII_bound N.normal S.threshold_pos N.floor hX).1,?_⟩
  intro hhβ
  obtain ⟨hw, hhx, hβy, hL, hK, hNN, hhf, hab, -, -, -⟩ :=
    hsNormal_area_bounds N.normal S.threshold_pos N.floor
  obtain ⟨hL',hK',hN'⟩ := hX
  rw [sarea_AFX] at hL'
  rw [sarea_EHX] at hK'
  rw [sarea_HFX] at hN'
  rw [abs_of_neg hL'] at hL
  rw [abs_of_pos hK'] at hK
  rw [abs_of_neg hN'] at hNN
  change t ≤ U.2-U.1 at hw
  change t ≤ N.h * (1 - U.1) - (U.2 - U.1) at hK
  have hx : t*(2-N.h) ≤ N.h*(1-U.2) := by
    nlinarith only [hK, mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr N.h1.le)]
  have e1 := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-N.f-N.h by linarith only [hhβ])
  have e2 := mul_le_mul_of_nonneg_left hw (mul_nonneg N.h0.le (sub_nonneg.mpr N.h1.le))
  have e3 : N.h * (t + (1-N.h)*(U.2-U.1) + (1-N.f-N.h)*(1-U.2)) ≤
      N.h*((1-N.h)*(1-N.f)) := by
    apply mul_le_mul_of_nonneg_left _ N.h0.le
    linarith only [hNN]
  have key : (1-N.f)*(t*(2-N.h)) ≤ (1-N.f)*(N.h*(1-N.h)) := by
    nlinarith only [e1,e2,e3]
  rw [le_div_iff₀ (by linarith only [N.h1] : 0 < 2-N.h)]
  exact le_of_mul_le_mul_left key (sub_pos.mpr N.f1)

theorem endpoint_decreasing {x y : ℝ} (hx : 3/4 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    y*(1-y)/(2-y) ≤ x*(1-x)/(2-x) := by
  have p := mul_le_mul (show x ≤ 1 from hxy.trans hy) hy
    (by linarith only [hx,hxy] : 0 ≤ y) (by norm_num : (0 : ℝ) ≤ 1)
  rw [div_le_div_iff₀ (by linarith only [hy]) (by linarith only [hxy,hy])]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy)
    (show 0 ≤ -2+2*x+2*y-x*y by linarith only [hx,hxy,p])]

theorem middle_contact_cap (H : CellPlacement N .middle) (hb : 97/1000 < F.b) :
    F.H.1 < 893/1000 := by
  by_contra! hc
  let ε : ℝ := 107/1000
  let w := 1-F.b
  let β := 1-N.f
  have w0 : 0 < w := sub_pos.mpr F.bottom_lt
  have wlow : (542/1000 : ℝ) ≤ w := by
    have a : S.area ≤ w := S.cap
    exact H.area_large.le.trans a
  have whi : w ≤ 1 := by unfold w; linarith only [F.bottom_pos]
  have a : (1-N.h)*w ≤ ε := by
    have ap := mul_le_mul_of_nonneg_left (sub_le_sub_right S.apex_square.2.1 F.b) N.h0.le
    unfold w ε
    linarith only [ap,N.h_coords.1,hc]
  have b : σ/ε ≤ β := by
    rw [div_le_iff₀ (by norm_num [ε] : 0 < ε)]
    have h := (contact_areas H).hgc
    rw [(contact_area_identities N).2.1] at h
    norm_num [Cell.hgcCost] at h
    have v := mul_le_mul_of_nonneg_left (show S.area ≤ w from S.cap) (sub_nonneg.mpr N.h1.le)
    have m := mul_le_mul_of_nonneg_left (v.trans a) (show 0 ≤ β from sub_nonneg.mpr N.f1.le)
    change β*((1-N.h)*S.area) ≤ β*ε at m
    change σ ≤ (1-N.h)*β*S.area at h
    rw [show (1-N.h)*β*S.area = β*((1-N.h)*S.area) by ring] at h
    exact h.trans m
  have η : 1-ε/w ≤ N.h := by
    rw [sub_le_comm,le_div_iff₀ w0]
    exact a
  have ηlo : (3/4 : ℝ) ≤ 1-ε/w := by
    rw [le_sub_comm,div_le_iff₀ w0]
    linarith only [wlow,show ε = 107/1000 by rfl]
  have tlo : σ/w ≤ S.normalized_threshold := by
    unfold RightSupport.normalized_threshold
    exact div_le_div_of_nonneg_left (by norm_num) S.area_pos S.cap
  obtain ⟨end₁,end₂⟩ := middle_endpoint H
  rcases le_total β N.h with h | h
  · have v := endpoint_decreasing (show 3/4 ≤ σ/ε by norm_num [ε]) b
      (show β ≤ 1 by unfold β; linarith only [N.f0])
    have h' : S.normalized_threshold ≤ β*(1-β)/(2-β) := by
      have e : β*(1-β)/(2-β) = (1-N.f)*N.f/(1+N.f) := by
        unfold β
        congr 1 <;> ring
      rw [e]
      exact end₁ h
    have u : σ/(903/1000) ≤ σ/w := by
      apply div_le_div_of_nonneg_left (by norm_num) w0
      unfold w
      linarith only [hb]
    have bad := ((u.trans tlo).trans h').trans v
    norm_num [ε] at bad
  · have v := endpoint_decreasing ηlo η N.h1.le
    have bad := (tlo.trans (end₂ h)).trans v
    have ep : (1-ε/w)*(1-(1-ε/w))/(2-(1-ε/w)) = ε*(w-ε)/(w*(w+ε)) := by
      have p : 0 < w+ε := add_pos w0 (by norm_num [ε])
      have e : 2-(1-ε/w) = (w+ε)/w := by field_simp [w0.ne']; ring
      rw [e]
      field_simp [w0.ne',p.ne']; ring
    rw [ep] at bad
    have p : 0 < w+ε := add_pos w0 (by norm_num [ε])
    rw [div_le_div_iff₀ w0 (mul_pos w0 p)] at bad
    have line : σ*(w+ε) ≤ ε*(w-ε) := by
      apply le_of_mul_le_mul_right _ w0
      linarith only [bad]
    norm_num [ε] at line
    linarith only [line,whi]

def Cell.bFloor : Cell → ℝ
  | .lower => 101/1000 | .middle => 97/1000 | .upper => 106/1000

def Cell.leftFloor : Cell → ℝ
  | .lower => 85/1000 | .middle => 44/1000 | .upper => 124/1000

def Cell.leftCap : Cell → ℝ
  | .middle => 797/1000 | _ => 696/1000

def Cell.contactCap : Cell → ℝ
  | .middle => 893/1000 | c => c.contactRoughCap

structure ContactBounds (F : Frame) (cell : Cell) : Prop where
  bottom : cell.bFloor < F.b
  left : cell.leftFloor < F.l
  left_cap : F.l < cell.leftCap
  contact : F.H.1 ≤ cell.contactCap

theorem contact_bounds (H : CellPlacement N cell) : ContactBounds F cell := by
  have lr := contact_rough_cap H
  have bmax := support_b_cap H
  have upper := mul_le_mul_of_nonneg_right bmax.le (sub_nonneg.mpr F.left_lt.le)
  have left_max : F.l < cell.leftCap := by
    cases cell <;> norm_num [Cell.omegaFloor,Cell.leftCap] at upper ⊢ <;>
      linarith only [upper,F.bq_floor]
  have boot := bridge_bound H F.bottom_floor lr
  cases cell
  · have l0 : (84/1000 : ℝ) < F.l := by
      norm_num [Cell.bkBound,Cell.heightFactor,Cell.hgcCost,Cell.omegaFloor,Cell.contactRoughCap] at boot
      linarith only [boot]
    have b0 : (101/1000 : ℝ) < F.b := by linarith only [bottom_from_left F l0.le]
    have b := bridge_bound H b0.le lr
    norm_num [Cell.bkBound,Cell.heightFactor,Cell.hgcCost,Cell.omegaFloor,Cell.contactRoughCap] at b
    exact ⟨b0,by change (85/1000 : ℝ) < F.l; linarith only [b],left_max,lr⟩
  · have l0 : (43/1000 : ℝ) < F.l := by
      norm_num [Cell.bkBound,Cell.heightFactor,Cell.hgcCost,Cell.omegaFloor,Cell.contactRoughCap] at boot
      linarith only [boot]
    have b0 : (97/1000 : ℝ) < F.b := by linarith only [bottom_from_left F l0.le]
    have c := (middle_contact_cap H b0).le
    have b := bridge_bound H b0.le c
    norm_num [Cell.bkBound,Cell.heightFactor,Cell.hgcCost,Cell.omegaFloor] at b
    exact ⟨b0,by change (44/1000 : ℝ) < F.l; linarith only [b],left_max,c⟩
  · have l0 : (121/1000 : ℝ) < F.l := by
      norm_num [Cell.bkBound,Cell.heightFactor,Cell.hgcCost,Cell.omegaFloor,Cell.contactRoughCap] at boot
      linarith only [boot]
    have b0 : (105/1000 : ℝ) < F.b := by linarith only [bottom_from_left F l0.le]
    have b := bridge_bound H b0.le lr
    have l1 : (1238/10000 : ℝ) < F.l := by
      norm_num [Cell.bkBound,Cell.heightFactor,Cell.hgcCost,Cell.omegaFloor,Cell.contactRoughCap] at b
      linarith only [b]
    have b1 : (106/1000 : ℝ) < F.b := by linarith only [bottom_from_left F l1.le]
    have b' := bridge_bound H b1.le lr
    norm_num [Cell.bkBound,Cell.heightFactor,Cell.hgcCost,Cell.omegaFloor,Cell.contactRoughCap] at b'
    exact ⟨b1,by change (124/1000 : ℝ) < F.l; linarith only [b'],left_max,lr⟩

theorem upper_contact_lower (H : CellPlacement N cell) :
    F.b + cell.omegaFloor + (cell.bhgCost*σ)*(1-F.b-cell.omegaFloor)/cell.omegaFloor ≤ F.G.1 := by
  let o := cell.omegaFloor
  let m := cell.bhgCost * σ
  let u := S.apex.1-F.b
  let w := 1-F.b
  have o0 : 0 < o := by cases cell <;> norm_num [o,Cell.omegaFloor]
  have m0 : 0 ≤ m := by cases cell <;> norm_num [m,Cell.bhgCost]
  have uΩ : S.area ≤ u := by
    have ha : S.area = u-w*S.apex.2 := F.right_area S.apex
    rw [ha]
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr F.bottom_lt.le) S.apex_square.2.2.1)
  have ou : o ≤ u := H.area_large.le.trans uΩ
  have u0 := o0.trans_le ou
  have wu : u ≤ w := sub_le_sub_right S.apex_square.2.1 _
  have mf : m ≤ N.f * u := by
    have h := (contact_areas H).bhg
    rw [(contact_area_identities N).1] at h
    have cap := mul_le_mul_of_nonneg_right N.h1.le S.area_pos.le
    have a : N.h*S.area ≤ u := (by simpa using cap : N.h*S.area ≤ S.area).trans uΩ
    have b := mul_le_mul_of_nonneg_left a N.f0.le
    change m ≤ N.h*N.f*S.area at h
    rw [show N.h*N.f*S.area = N.f*(N.h*S.area) by ring] at h
    exact h.trans b
  have f : m/u ≤ N.f := (div_le_iff₀ u0).2 mf
  have lo : F.b+u+(m/u)*(w-u) ≤ F.G.1 := by
    have h := mul_le_mul_of_nonneg_right f (sub_nonneg.mpr wu)
    have rw₁ : F.b+u=S.apex.1 := by unfold u; ring
    have rw₂ : w-u=1-S.apex.1 := by unfold w u; ring
    rw [rw₁,rw₂]
    rw [rw₂] at h
    linarith only [h,N.g_coords.1]
  have wo : w ≤ 1-σ := by unfold w; linarith only [F.bottom_floor]
  have mwo : m*w ≤ o^2 := by
    have h := mul_le_mul_of_nonneg_left wo m0
    have k : m*(1-σ) ≤ o^2 := by cases cell <;> norm_num [m,o,Cell.omegaFloor,Cell.bhgCost]
    exact h.trans k
  have monotone : 0 ≤ 1 - m*w/(u*o) := by
    rw [sub_nonneg,div_le_iff₀ (mul_pos u0 o0),one_mul]
    have k := mul_le_mul_of_nonneg_right ou o0.le
    nlinarith only [mwo,k]
  have difference : (F.b+u+(m/u)*(w-u))-(F.b+o+m*(w-o)/o) =
      (u-o)*(1-m*w/(u*o)) := by
    field_simp [u0.ne',o0.ne']
    ring
  have cmp := sub_nonneg.mp (difference.symm ▸ mul_nonneg (sub_nonneg.mpr ou) monotone)
  exact cmp.trans lo

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
