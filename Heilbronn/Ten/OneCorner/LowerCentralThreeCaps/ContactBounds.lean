module

public import Heilbronn.Ten.OneCorner.LowerCentralThreeCaps.Setting
public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.Box

/-! Uniform contact and cap-coordinate bounds for three individually occupied caps. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralThreeCaps

open TwoLowerSideTop (coordinates physicalPoint Box Endpoints)
open Nine.SixBoundary (transpose)
open Nine.QuadrilateralHull (InQuad)

local notation "s" => (93/1000 : ℝ)
local notation "α" => (213/250 : ℝ)
local notation "β" => (219/250 : ℝ)
local notation "d₀" => (93/250 : ℝ)
local notation "ell" => (31/292 : ℝ)
local notation "chi" => (55257/78500 : ℝ)
local notation "theta" => (40827/78500 : ℝ)
local notation "p₀" => (133/200 : ℝ)

structure Contacts (h c d f : ℝ) : Prop where
  lowh : d₀ ≤ h
  lowc : d₀ ≤ c
  lowd : d₀ ≤ d
  lowf : d₀ ≤ f
  highh : h ≤ β
  highc : c ≤ β
  highd : d ≤ α
  highf : f ≤ α

def boundsList : List (ℚ × ℚ) :=
  [(66/125,219/250),(93/250,219/250),(93/250,213/250),(93/250,213/250),
    (31/292,219/250-31/146),(31/292,219/250-31/146),(31/292,907/1000),(31/292,907/1000),
    (133/200,1),(31/292,55257/78500),(40827/78500,1),(40827/78500,1),
    (31/292,55257/78500),(133/200,1)]

def bounds : Endpoints := fun i => boundsList[i]?.getD (0,1)

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "W" => (![Y,Z,P,Q,R] : Fin 5 → Point)
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem Core.clearance_signed (S : Core h c d f Y Z P Q R) (i j k : Fin 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hp : 0 < sarea (V i.val) (V j.val) (V k.val)) :
    s ≤ sarea (V i.val) (V j.val) (V k.val) :=
  signed_clearance S.domain.min_physical i j k hij hjk hik hp

theorem Core.top_signed (S : Core h c d f Y Z P Q R) : s ≤ sarea F D Q := by
  apply S.clearance_signed 4 3 8 (by decide) (by decide) (by decide)
  change 0 < sarea F D Q
  rw [sarea_swap₁₂ D F,neg_pos]
  exact S.topQ

theorem Core.right_support (S : Core h c d f Y Z P Q R) :
    s ≤ c*d*(P.1-c) ∧ s ≤ d*c*(1-c) ∧ d₀ ≤ d := by
  have h := right_cap_support S.anchors S.square S.clearance 2 S.rightP
  norm_num at h
  exact h

theorem Core.left_support (S : Core h c d f Y Z P Q R) :
    s ≤ h*f*(R.2-h) ∧ s ≤ f*h*(1-h) ∧ d₀ ≤ f := by
  have h := left_cap_support S.anchors S.square S.clearance 4 S.leftR
  norm_num at h
  exact h

theorem Core.top_support (S : Core h c d f Y Z P Q R) : s ≤ (1-d)*(1-f) := by
  have hc := S.top_signed
  have hQ : Q ∈ unitSquare := S.square 3
  have hd := sub_nonneg.mpr (S.anchors.2.1.trans S.anchors.2.2.1.le)
  have hf := sub_nonneg.mpr (S.anchors.2.2.2.2.1.trans S.anchors.2.2.2.2.2.le)
  unfold sarea at hc
  nlinarith only [hc,mul_nonneg hd (sub_nonneg.mpr hQ.2.1),mul_nonneg hf (sub_nonneg.mpr hQ.2.2.2)]

private theorem top_contact {d f : ℝ} (hd : d ≤ 1) (hf : d₀ ≤ f)
    (h : s ≤ (1-d)*(1-f)) : d ≤ α := by
  nlinarith only [h,mul_le_mul_of_nonneg_left (sub_le_sub_left hf 1) (sub_nonneg.mpr hd)]

private theorem long_contact {c d : ℝ} (hc : c ≤ 1) (hd : d ≤ α)
    (h : s ≤ d*c*(1-c)) : c < β := by
  by_contra! hh
  have hc₀ : 0 ≤ c := by linarith only [hh]
  have hprod := mul_le_mul_of_nonneg_right hd (mul_nonneg hc₀ (sub_nonneg.mpr hc))
  nlinarith only [h,hprod,sq_nonneg (c-β),hh]

theorem Core.contacts (S : Core h c d f Y Z P Q R) : Contacts h c d f := by
  obtain ⟨_,hc,hd₀⟩ := S.right_support
  obtain ⟨_,hh,hf₀⟩ := S.left_support
  have hd := top_contact (S.anchors.2.1.trans S.anchors.2.2.1.le) hf₀ S.top_support
  have hf := top_contact (S.anchors.2.2.2.2.1.trans S.anchors.2.2.2.2.2.le) hd₀
    (by simpa only [mul_comm (1-d)] using S.top_support)
  exact ⟨hd₀.trans S.anchors.2.1,hf₀.trans S.anchors.2.2.2.2.1,hd₀,hf₀,
    (long_contact S.anchors.2.2.1.le hf hh).le,(long_contact S.anchors.2.2.2.2.2.le hd hc).le,hd,hf⟩

theorem Core.coordinate_lowers (S : Core h c d f Y Z P Q R) (i : Fin 5) :
    ell ≤ (W i).1 ∧ ell ≤ (W i).2 := by
  obtain ⟨hx,hy⟩ := coord_clearance S.anchors S.square S.clearance i
  exact ⟨by nlinarith only [hx,mul_le_mul_of_nonneg_right S.contacts.highh (S.square i).1],
    by nlinarith only [hy,mul_le_mul_of_nonneg_right S.contacts.highc (S.square i).2.2.1]⟩

private theorem side_range {c d : ℝ} {T : Point} (hT : T ∈ unitSquare)
    (hc : d₀ ≤ c) (hc' : c ≤ 1) (hd : d ≤ α) (hd₀ : d₀ ≤ d)
    (hs : s ≤ c*d*(T.1-c)) (hcap : s ≤ sarea (1,d) (c,0) T) :
    p₀ ≤ T.1 ∧ T.2 ≤ chi := by
  have hcp : 0 < c := by linarith only [hc]
  have hdp : 0 < d := by linarith only [hd₀]
  have hx := pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le hs) (mul_nonneg hcp.le hdp.le)
  have hu : s ≤ (1-c)*(α-T.2) := by
    unfold sarea at hcap
    nlinarith only [hcap,mul_le_mul_of_nonneg_left hT.2.1 hdp.le,
      mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hc')]
  have hpos := pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le hu) (sub_nonneg.mpr hc')
  refine ⟨?_,?_⟩
  · by_contra! hn
    have ht : s ≤ α*c*(T.1-c) := by
      nlinarith only [hs,mul_le_mul_of_nonneg_right hd (mul_nonneg hcp.le hx.le)]
    nlinarith only [ht,hc,sq_nonneg (c-d₀),mul_pos hcp (sub_pos.mpr hn)]
  · nlinarith only [hu,mul_le_mul_of_nonneg_right hc hpos.le]

theorem Core.right_bounds (S : Core h c d f Y Z P Q R) :
    p₀ ≤ P.1 ∧ P.2 ≤ chi :=
  side_range (S.square 2) S.contacts.lowc S.anchors.2.2.2.2.2.le S.contacts.highd S.contacts.lowd
    S.right_support.1 (right_point_signed S.clearance 2 S.rightP)

theorem Core.left_bounds (S : Core h c d f Y Z P Q R) :
    p₀ ≤ R.2 ∧ R.1 ≤ chi := by
  have hm : 93/2000 ≤ minTriangleArea (config c h f d (transpose ∘ W)) := by
    rw [minTriangleArea_transpose]
    exact S.clearance
  exact side_range (unitSquare_transpose (S.square 4)) S.contacts.lowh S.anchors.2.2.1.le
    S.contacts.highf S.contacts.lowf S.left_support.1 (right_point_signed hm 4 (inCell_transpose S.leftR))

theorem Core.top_bounds (S : Core h c d f Y Z P Q R) : theta ≤ Q.1 ∧ theta ≤ Q.2 := by
  have hw : Q ∈ unitSquare := S.square 3
  obtain ⟨q₁,q₂⟩ := TopPair.top_position S.anchors hw S.topQ
  have hcap := S.top_signed
  dsimp [sarea] at hcap
  exact ⟨by nlinarith only [hcap,S.contacts.lowf,
      mul_nonneg (sub_nonneg.mpr (S.anchors.2.2.2.2.1.trans S.anchors.2.2.2.2.2.le)) (sub_nonneg.mpr hw.2.2.2),
      mul_le_mul_of_nonneg_right (sub_le_sub_left S.contacts.lowd 1) (sub_nonneg.mpr q₁.le)],
    by nlinarith only [hcap,S.contacts.lowd,
      mul_nonneg (sub_nonneg.mpr (S.anchors.2.1.trans S.anchors.2.2.1.le)) (sub_nonneg.mpr hw.2.1),
      mul_le_mul_of_nonneg_right (sub_le_sub_left S.contacts.lowf 1) (sub_nonneg.mpr q₂.le)]⟩

theorem Core.central_upper (S : Core h c d f Y Z P Q R) (i : Fin 5)
    (hi : i = 0 ∨ i = 1) (hT : InCell h c d f (W i) .central) :
    (W i).1 ≤ 907/1000 ∧ (W i).2 ≤ 907/1000 := by
  let j : Fin 10 := ⟨5+i.val,by omega⟩
  have he : V j.val = W i := by rcases hi with rfl | rfl <;> rfl
  have ht : InQuad (V j.val) H C D F := he ▸ hT
  have hg (k : Fin 10) (hk : k.val < 5) : k ≠ j := by
    intro e
    have hv := congrArg Fin.val e
    dsimp [j] at hv
    omega
  have hm₁ := S.clearance_signed 2 3 j (by decide) (hg 3 (by decide)) (hg 2 (by decide)) ht.2.1
  have hm₂ := S.clearance_signed 3 4 j (by decide) (hg 4 (by decide)) (hg 3 (by decide)) ht.2.2.1
  have hm₃ := S.clearance_signed 4 1 j (by decide) (hg 1 (by decide)) (hg 4 (by decide)) ht.2.2.2
  rw [sarea_swap₁₂] at hm₃
  have cap := SidePairOppositeCentral.central_caps S.anchors (S.domain.square_physical j) hm₁ hm₂ hm₃
  simpa only [he] using cap

theorem Core.lower_fan (S : Core h c d f Y Z P Q R) :
    s ≤ h*Y.1 ∧ s ≤ c*Y.2 ∧ s ≤ h*c-h*Y.1-c*Y.2 := by
  have ⟨hx,hy⟩ := coord_clearance S.anchors S.square S.clearance 0
  have hCY := S.clearance_signed 2 1 5 (by decide) (by decide) (by decide) S.lowerY.2.1
  refine ⟨hx,hy,?_⟩
  change s ≤ sarea C H Y at hCY
  unfold sarea at hCY
  linarith only [hCY]

theorem Core.lower_sum (S : Core h c d f Y Z P Q R) : Y.1+Y.2 ≤ 1-s := by
  have hY : Y ∈ unitSquare := S.square 0
  have ht₁ := mul_le_mul_of_nonneg_right S.anchors.2.2.2.2.2.le
    (mul_nonneg (show 0 ≤ h by linarith only [S.contacts.lowh]) hY.1)
  have ht₂ := mul_le_mul_of_nonneg_right S.anchors.2.2.1.le
    (mul_nonneg (show 0 ≤ c by linarith only [S.contacts.lowc]) hY.2.2.1)
  have hc : 0 < h*c := mul_pos (by linarith only [S.contacts.lowh]) (by linarith only [S.contacts.lowc])
  have hu : h*c ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_left S.anchors.2.2.2.2.2.le
      (show 0 ≤ h by linarith only [S.contacts.lowh]),S.anchors.2.2.1.le]
  have hm : s ≤ h*c*(1-Y.1-Y.2) := by nlinarith only [S.lower_fan.2.2,ht₁,ht₂]
  by_contra! hf
  have hn : 1-Y.1-Y.2 < s := by linarith only [hf]
  nlinarith only [hm,mul_lt_mul_of_pos_right hn hc,mul_le_mul_of_nonneg_left hu (by norm_num : 0 ≤ s)]

theorem Core.h_lower (S : Core h c d f Y Z P Q R) : (66/125 : ℝ) ≤ h := by
  have hh : 0 ≤ h := by linarith only [S.contacts.lowh]
  by_contra! hf
  nlinarith only [S.lower_fan.1,S.lower_fan.2.1,S.lower_fan.2.2,
    mul_le_mul_of_nonneg_left S.order hh,
    mul_nonneg (sub_nonneg.mpr hf.le) (show 0 ≤ 66/125+h by linarith only [hh])]

theorem Core.lower_upper (S : Core h c d f Y Z P Q R) :
    Y.1 ≤ β-31/146 ∧ Y.2 ≤ β-31/146 := by
  have hx : 2*s ≤ h*(c-Y.1) := by linarith only [S.lower_fan.2.1,S.lower_fan.2.2]
  have hy : 2*s ≤ c*(h-Y.2) := by linarith only [S.lower_fan.1,S.lower_fan.2.2]
  have hx₀ := (pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 2*s).trans_le hx)
    (show 0 ≤ h by linarith only [S.contacts.lowh])).le
  have hy₀ := (pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 2*s).trans_le hy)
    (show 0 ≤ c by linarith only [S.contacts.lowc])).le
  exact ⟨by nlinarith only [hx,mul_le_mul_of_nonneg_right S.contacts.highh hx₀,S.contacts.highc],
    by nlinarith only [hy,mul_le_mul_of_nonneg_right S.contacts.highc hy₀,S.contacts.highh]⟩

set_option maxHeartbeats 1000000 in
theorem Core.base_box (S : Core h c d f Y Z P Q R) : Box bounds z := by
  obtain ⟨y₀,y₂⟩ := S.coordinate_lowers 0
  obtain ⟨z₀,z₂⟩ := S.coordinate_lowers 1
  obtain ⟨y₁,y₃⟩ := S.lower_upper
  obtain ⟨z₁,z₃⟩ := S.central_upper 1 (Or.inr rfl) S.centralZ
  obtain ⟨p₁,p₂⟩ := S.right_bounds
  obtain ⟨r₁,r₂⟩ := S.left_bounds
  obtain ⟨q₁,q₂⟩ := S.top_bounds
  have pyp := (S.coordinate_lowers 2).2
  have rxp := (S.coordinate_lowers 4).1
  have px : P.1 ≤ 1 := (S.square 2).2.1
  have qx : Q.1 ≤ 1 := (S.square 3).2.1
  have qy : Q.2 ≤ 1 := (S.square 3).2.2.2
  have ry : R.2 ≤ 1 := (S.square 4).2.2.2
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals norm_num [bounds,boundsList,coordinates] at *
  · exact ⟨S.h_lower,S.contacts.highh⟩
  · exact ⟨S.contacts.lowc,S.contacts.highc⟩
  · exact ⟨S.contacts.lowd,S.contacts.highd⟩
  · exact ⟨S.contacts.lowf,S.contacts.highf⟩
  · exact ⟨y₀,y₁⟩
  · exact ⟨y₂,y₃⟩
  · exact ⟨z₀,z₁⟩
  · exact ⟨z₂,z₃⟩
  · exact ⟨p₁,px⟩
  · exact ⟨pyp,p₂⟩
  · exact ⟨q₁,qx⟩
  · exact ⟨q₂,qy⟩
  · exact ⟨rxp,r₂⟩
  · exact ⟨r₁,ry⟩

end

end Heilbronn.Ten.OneCorner.LowerCentralThreeCaps
