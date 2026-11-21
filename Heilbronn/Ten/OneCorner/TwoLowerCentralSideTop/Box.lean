module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.Setting
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.Scalar
public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.Separation
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.Box
public import Heilbronn.Ten.IntervalCertificate

/-! The initial rational boxes for the six orders of the central, top, and side points. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open Pentagon (atLabels)
open Nine.SixBoundary (transpose)
open TopPair (SideWitness)
open TwoLowerThreeTop (top_products)

local notation "s" => (93/1000 : ℝ)
local notation "ρ" => (347/500 : ℝ)
local notation "d₀" => (7750/17697 : ℝ)
local notation "d₁" => (814/907 : ℝ)
local notation "f₁" => (1-s/(1-d₀))
local notation "capB" => (177/200 : ℝ)


def boundsList : Fin 6 → Box
  | 0 => [
    (694/885,1),(347/500,177/200),(7750/17697,814/907),(93/1000,8301179/9947000),(279/1000,699/1000),(31/295,171/295),(93/1000,513/1000),(31/295,233/295),(93/1000,907/1000),(31/295,907/1000),(29775169/35307250,1),(31/295,54911/92514),(642723/2486750,1),(8675071/16051179,1)]
  | 1 => [
    (694/885,1),(347/500,177/200),(7750/17697,814/907),(93/1000,8301179/9947000),(279/1000,699/1000),(31/295,171/295),(93/1000,513/1000),(31/295,233/295),(29775169/35307250,1),(31/295,54911/92514),(93/1000,907/1000),(31/295,907/1000),(642723/2486750,1),(8675071/16051179,1)]
  | 2 => [
    (694/885,1),(347/500,177/200),(7750/17697,814/907),(93/1000,8301179/9947000),(279/1000,699/1000),(31/295,171/295),(93/1000,513/1000),(31/295,233/295),(29775169/35307250,1),(31/295,54911/92514),(642723/2486750,1),(8675071/16051179,1),(93/1000,907/1000),(31/295,907/1000)]
  | 3 => [
    (347/500,177/200),(694/885,1),(93/1000,8301179/9947000),(7750/17697,814/907),(93/295,233/295),(93/1000,513/1000),(31/295,171/295),(93/1000,699/1000),(31/295,907/1000),(93/1000,907/1000),(8675071/16051179,1),(642723/2486750,1),(31/295,54911/92514),(29775169/35307250,1)]
  | 4 => [
    (347/500,177/200),(694/885,1),(93/1000,8301179/9947000),(7750/17697,814/907),(93/295,233/295),(93/1000,513/1000),(31/295,171/295),(93/1000,699/1000),(8675071/16051179,1),(642723/2486750,1),(31/295,907/1000),(93/1000,907/1000),(31/295,54911/92514),(29775169/35307250,1)]
  | _ => [
    (347/500,177/200),(694/885,1),(93/1000,8301179/9947000),(7750/17697,814/907),(93/295,233/295),(93/1000,513/1000),(31/295,171/295),(93/1000,699/1000),(8675071/16051179,1),(642723/2486750,1),(31/295,54911/92514),(29775169/35307250,1),(31/295,907/1000),(93/1000,907/1000)]

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Fin 6}
local notation "coords" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint coords
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)
local notation "U" => (![P,Q,R] : Fin 3 → Point)

theorem Core.anchor_floor (S : Core h c d f Y Z P Q R m) : s ≤ d ∧ s ≤ f := by
  have hd := S.domain.abs_clearance (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hf := S.domain.abs_clearance (a := 0) (b := 4) (c := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  change s ≤ |sarea O C D| at hd
  change s ≤ |sarea O F H| at hf
  have hc := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
  have hh := S.anchors.1.trans_le S.anchors.2.1
  simp only [sarea,sub_zero,zero_mul,one_mul] at hd hf
  rw [abs_of_nonneg (mul_nonneg hc.le S.anchors.1.le)] at hd
  rw [abs_of_nonneg (mul_nonneg S.anchors.2.2.2.1.le hh.le)] at hf
  exact ⟨by nlinarith only [hd,mul_le_mul_of_nonneg_right S.anchors.2.2.2.2.2.le S.anchors.1.le],
    by nlinarith only [hf,mul_le_mul_of_nonneg_left S.anchors.2.2.1.le S.anchors.2.2.2.1.le]⟩

theorem Core.top_signed (S : Core h c d f Y Z P Q R m) :
    s ≤ -sarea D F (U (topIndex m)) := by
  let j : Fin 10 := ⟨7+(topIndex m).val,by omega⟩
  have eq : V j.val = U (topIndex m) := by fin_cases m <;> rfl
  have h := S.domain.abs_clearance (a := 3) (b := 4) (c := j.val) (by decide) (by decide) j.isLt
    (by decide) (by dsimp [j]; omega) (by dsimp [j]; omega)
  change s ≤ |sarea D F (V j.val)| at h
  rw [eq,abs_of_neg S.top_mem] at h
  exact h

theorem Core.top_floor (S : Core h c d f Y Z P Q R m) : s ≤ (1-d)*(1-f) :=
  (top_products S.anchors (S.upper_square _) S.top_signed).2.2

theorem Core.right_side (S : Core h c d f Y Z P Q R m) (hm : isRight m = true) :
    SideWitness c d (U (sideIndex m)) := by
  fin_cases m <;> first
  | exact TopPair.right_witness S.anchors S.square S.clearance 2 S.side_mem
  | exact TopPair.right_witness S.anchors S.square S.clearance 3 S.side_mem
  | simp [isRight] at hm

theorem Core.left_side (S : Core h c d f Y Z P Q R m) (hm : isRight m = false) :
    SideWitness h f (transpose (U (sideIndex m))) := by
  fin_cases m <;> first
  | exact TopPair.left_witness S.anchors S.square S.clearance 3 S.side_mem
  | exact TopPair.left_witness S.anchors S.square S.clearance 4 S.side_mem
  | simp [isRight] at hm

theorem Core.right_anchor (S : Core h c d f Y Z P Q R m) (hm : isRight m = true) :
    RightAnchorBox h c d f :=
  right_anchor_box S.anchors S.toLowerFrame.lower_product S.anchor_floor.2 S.top_floor (S.right_side hm).side

theorem Core.left_anchor (S : Core h c d f Y Z P Q R m) (hm : isRight m = false) :
    RightAnchorBox c h f d :=
  right_anchor_box (anchors_transpose S.anchors) (by linarith only [S.toLowerFrame.lower_product])
    S.anchor_floor.1 (by simpa only [mul_comm (1-d)] using S.top_floor) (S.left_side hm).side

theorem Core.project_top (S : Core h c d f Y Z P Q R m) {D₀ F₀ : ℝ}
    (hd : D₀ ≤ d) (hf : F₀ ≤ f) (hd' : D₀ < 1) (hf' : F₀ < 1) :
    let T := U (topIndex m)
    (F₀+s/(1-D₀) ≤ T.1 ∧ T.1 ≤ 1) ∧ (D₀+s/(1-F₀) ≤ T.2 ∧ T.2 ≤ 1) := by
  let T := U (topIndex m)
  have ts := S.upper_square (topIndex m)
  obtain ⟨hx,hy,_⟩ := top_products S.anchors ts S.top_signed
  obtain ⟨dx,dy⟩ := TopPair.top_position S.anchors ts S.top_mem
  have hx' := hx.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hd 1) (sub_nonneg.mpr dx.le))
  have hy' := hy.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hf 1) (sub_nonneg.mpr dy.le))
  have dx' : s/(1-D₀) ≤ T.1-f := (div_le_iff₀ (sub_pos.mpr hd')).2 (by simpa only [mul_comm] using hx')
  have dy' : s/(1-F₀) ≤ T.2-d := (div_le_iff₀ (sub_pos.mpr hf')).2 (by simpa only [mul_comm] using hy')
  exact ⟨⟨by linarith only [dx',hf],ts.2.1⟩,⟨by linarith only [dy',hd],ts.2.2.2⟩⟩

theorem Core.central_box (S : Core h c d f Y Z P Q R m) {HM CM : ℝ}
    (hhB : h ≤ HM) (hcB : c ≤ CM) (hhP : 0 < HM) (hcP : 0 < CM) :
    let T := U (centralIndex m)
    (s/HM ≤ T.1 ∧ T.1 ≤ 907/1000) ∧ (s/CM ≤ T.2 ∧ T.2 ≤ 907/1000) := by
  let T := U (centralIndex m)
  let j : Fin 10 := ⟨7+(centralIndex m).val,by omega⟩
  have eT : V j.val = T := by fin_cases m <;> rfl
  have ci := S.central_mem
  have ts := S.upper_square (centralIndex m)
  have hxy : s ≤ h*T.1 ∧ s ≤ c*T.2 := by
    fin_cases m
    · exact coord_clearance S.anchors S.square S.clearance 2
    · exact coord_clearance S.anchors S.square S.clearance 3
    · exact coord_clearance S.anchors S.square S.clearance 4
    · exact coord_clearance S.anchors S.square S.clearance 2
    · exact coord_clearance S.anchors S.square S.clearance 3
    · exact coord_clearance S.anchors S.square S.clearance 4
  have floor {a b : ℕ} (ha : a < 7) (hb : b < 7) (hn : a ≠ b)
      (hp : 0 < sarea (V a) (V b) T) : s ≤ sarea (V a) (V b) T := by
    have h := S.domain.abs_clearance (a := a) (b := b) (c := j.val) (by omega) (by omega) j.isLt hn
      (by dsimp [j]; omega) (by dsimp [j]; omega)
    rwa [eT,abs_of_pos hp] at h
  have hCD : s ≤ sarea C D T := floor (a := 2) (b := 3) (by decide) (by decide) (by decide) ci.2.1
  have hDF : s ≤ sarea D F T := floor (a := 3) (b := 4) (by decide) (by decide) (by decide) ci.2.2.1
  have hFH : s ≤ sarea F H T := floor (a := 4) (b := 1) (by decide) (by decide) (by decide) ci.2.2.2
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := S.anchors
  have df := hdh.trans_lt hh
  have ff := hfc.trans_lt hc
  have ex : (1-f)*sarea C D T+(1-c)*sarea D F T = sarea C D F*(1-T.1) := by unfold sarea; ring
  have ey : (1-d)*sarea F H T+(1-h)*sarea D F T = sarea H D F*(1-T.2) := by unfold sarea; ring
  have bx : sarea C D F ≤ 1-f := by
    unfold sarea
    linarith only [mul_nonneg (sub_nonneg.mpr df.le) (sub_nonneg.mpr hfc)]
  have by' : sarea H D F ≤ 1-d := by
    unfold sarea
    linarith only [mul_nonneg (sub_nonneg.mpr ff.le) (sub_nonneg.mpr hdh)]
  have cap {α β u p q budget : ℝ} (ha : 0 < α) (hb : 0 ≤ β) (hu : u ≤ 1)
      (hp : s ≤ p) (hq : s ≤ q) (hr : budget ≤ α)
      (he : α*p+β*q = budget*(1-u)) : u ≤ 1-s := by
    have hle := mul_le_mul_of_nonneg_left hp ha.le
    have hneg := mul_nonneg hb ((by norm_num : 0 ≤ s).trans hq)
    have hbd := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hu)
    have h' : α*u ≤ α*(1-s) := by linarith only [hle,hneg,hbd,he]
    exact le_of_mul_le_mul_left h' ha
  refine ⟨⟨(div_le_iff₀ hhP).2 (hxy.1.trans ?_),by linarith only [cap (sub_pos.mpr ff) (sub_nonneg.mpr hc.le) ts.2.1 hCD hDF bx ex]⟩,
    ⟨(div_le_iff₀ hcP).2 (hxy.2.trans ?_),by linarith only [cap (sub_pos.mpr df) (sub_nonneg.mpr hh.le) ts.2.2.2 hFH hDF by' ey]⟩⟩
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_right hhB ts.1
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_right hcB ts.2.2.1

theorem Core.lower_box (S : Core h c d f Y Z P Q R m) {HM CM : ℝ}
    (hh : h ≤ HM) (hc : c ≤ CM) (hhP : 0 < HM) (hcP : 0 < CM) :
    (3*s/HM ≤ Y.1 ∧ Y.1 ≤ CM-2*s/HM) ∧ (s/CM ≤ Y.2 ∧ Y.2 ≤ HM-4*s/CM) ∧
    (s/HM ≤ Z.1 ∧ Z.1 ≤ CM-4*s/HM) ∧ (s/CM ≤ Z.2 ∧ Z.2 ≤ HM-2*s/CM) := by
  have hy : Y ∈ unitSquare := S.square 0
  have hz : Z ∈ unitSquare := S.square 1
  have hH := S.anchors.1.trans_le S.anchors.2.1
  have hC := S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1
  have l := S.toLowerFrame.lower_slacks
  have floor {a A x cost : ℝ} (ha : a ≤ A) (hA : 0 < A) (hx : 0 ≤ x) (h : cost ≤ a*x) :
      cost/A ≤ x := (div_le_iff₀ hA).2 (by simpa only [mul_comm] using h.trans (mul_le_mul_of_nonneg_right ha hx))
  have ceil {a A b B x cost : ℝ} (ha : 0 < a) (hA : 0 < A) (hcap : a ≤ A)
      (hb : b ≤ B) (h0 : 0 ≤ cost) (h : cost ≤ a*(b-x)) : x ≤ B-cost/A := by
    have g := nonneg_of_mul_nonneg_right (h0.trans h) ha
    have k := mul_le_mul hcap (sub_le_sub_right hb x) g hA.le
    have v := (div_le_iff₀ hA).2 (by simpa only [mul_comm] using h.trans k)
    linarith only [v]
  have Zgap : 4*s ≤ h*(c-Z.1) := by linarith only [l.ray_gap,l.roomYx]
  exact ⟨⟨floor hh hhP hy.1 l.fan,ceil hH hhP hh hc (by norm_num) l.roomYx⟩,
    ⟨floor hc hcP hy.2.2.1 l.Yy,ceil hC hcP hc hh (by norm_num) l.roomYy⟩,
    ⟨floor hh hhP hz.1 l.Zx,ceil hH hhP hh hc (by norm_num) Zgap⟩,
    ⟨floor hc hcP hz.2.2.1 l.Zy,ceil hC hcP hc hh (by norm_num) l.roomZy⟩⟩

theorem Core.contact_ceiling (S : Core h c d f Y Z P Q R m) :
    d < 897/1000 ∧ f < 897/1000 := by
  have hA := SidePairOppositeCentral.anchorSigns S.anchors
  have hD := S.domain.abs_clearance (a := 1) (b := 3) (c := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hF := S.domain.abs_clearance (a := 2) (b := 3) (c := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hHF := S.domain.abs_clearance (a := 0) (b := 1) (c := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hCD := S.domain.abs_clearance (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  change s ≤ |sarea H D F| at hD
  change s ≤ |sarea C D F| at hF
  change s ≤ |sarea O H F| at hHF
  change s ≤ |sarea O C D| at hCD
  rw [abs_of_pos hA.hdf] at hD
  rw [abs_of_pos hA.cdf] at hF
  rw [abs_of_neg hA.ohf] at hHF
  rw [abs_of_pos hA.ocd] at hCD
  have hf := S.anchors.2.2.2.1
  have hf1 := S.anchors.2.2.2.2.1.trans S.anchors.2.2.2.2.2.le
  have hd1 := S.anchors.2.1.trans S.anchors.2.2.1.le
  constructor
  · refine contact_lt (h := h) hf.le hf1 S.top_floor ?_ (by simpa [sarea] using hHF)
    unfold sarea at hD
    linarith only [hD]
  · refine contact_lt (h := c) S.anchors.1.le hd1 (by simpa only [mul_comm] using S.top_floor) ?_ ?_
    · unfold sarea at hF
      linarith only [hF]
    · simpa [sarea] using hCD

set_option maxRecDepth 4096 in
theorem Core.base_box (S : Core h c d f Y Z P Q R m) : Box.Holds (boundsList m) coords := by
  have ha := S.anchors
  by_cases hr : isRight m = true
  · have hb := S.right_anchor hr
    obtain ⟨ya,yb,za,zb⟩ := S.lower_box ha.2.2.1.le hb.ch (by norm_num) (by norm_num)
    obtain ⟨ua,ub⟩ := S.central_box ha.2.2.1.le hb.ch (by norm_num) (by norm_num)
    obtain ⟨ra,rb⟩ := right_point_bounds ha hb (S.right_side hr)
    obtain ⟨ta,tb⟩ := S.project_top hb.dl hb.fl (by norm_num) (by norm_num)
    have haH := hb.hl
    have hfH := hb.fh
    norm_num at ya yb za zb ua ub ra rb ta tb haH hfH
    fin_cases m <;> try (simp [isRight] at hr; done)
    all_goals
      intro j
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
      <;> norm_num [boundsList,Box.lower,Box.upper,coordinates]
      <;> first
          | exact ⟨haH,ha.2.2.1.le⟩ | exact ⟨hb.cl,hb.ch⟩
          | exact ⟨hb.dl,hb.dh⟩ | exact ⟨hb.fl,hfH⟩
          | exact ya | exact yb | exact za | exact zb | exact ua | exact ub
          | exact ra | exact rb | exact ta | exact tb
  · have hL : isRight m = false := Bool.eq_false_iff.mpr hr
    have hb := S.left_anchor hL
    obtain ⟨ya,yb,za,zb⟩ := S.lower_box hb.ch ha.2.2.2.2.2.le (by norm_num) (by norm_num)
    obtain ⟨ua,ub⟩ := S.central_box hb.ch ha.2.2.2.2.2.le (by norm_num) (by norm_num)
    obtain ⟨rb,ra⟩ := right_point_bounds (anchors_transpose ha) hb (S.left_side hL)
    obtain ⟨ta,tb⟩ := S.project_top hb.fl hb.dl (by norm_num) (by norm_num)
    have haH := hb.hl
    have hfH := hb.fh
    norm_num at ya yb za zb ua ub ra rb ta tb haH hfH
    fin_cases m <;> try (simp [isRight] at hL; done)
    all_goals
      intro j
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
      <;> norm_num [boundsList,Box.lower,Box.upper,coordinates]
      <;> first
          | exact ⟨hb.cl,hb.ch⟩ | exact ⟨haH,ha.2.2.2.2.2.le⟩
          | exact ⟨hb.fl,hfH⟩ | exact ⟨hb.dl,hb.dh⟩
          | exact ya | exact yb | exact za | exact zb | exact ua | exact ub
          | exact ra | exact rb | exact ta | exact tb

end
end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
