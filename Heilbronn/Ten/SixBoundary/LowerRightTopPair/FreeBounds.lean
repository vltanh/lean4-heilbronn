module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.LowerBounds
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.LowerPlacement

/-! Coordinates of the four free points in the BRTT row. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair

open LowerUpperPairSide (refine_floor central_coordinate_floor)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "P" => X 0
local notation "Q" => X 1
local notation "s" => (93/1000 : ℝ)

theorem Setting.span_floors (S : Setting a h b c e f X) (i : Fin 4) {A C B : ℝ}
    (ha : A ≤ a) (hc : c ≤ C) (hb : B ≤ b) :
    s/(1-A) ≤ (X i).1 ∧ s/(C-B) ≤ (X i).2 := by
  obtain ⟨_,hah,hh,_,hbc,_,_,_,_,_⟩ := S.anchors
  obtain ⟨hx,hy⟩ := free_span_clearance S.anchors S.clearance i (S.free_open i)
  exact ⟨refine_floor (by linarith only [ha,hah,hh]) (sub_le_sub hh.le ha) (S.free_open i).1.le hx,
    refine_floor (by linarith only [hc,hb,hbc]) (sub_le_sub hc hb) (S.free_open i).2.2.1.le hy⟩

theorem Setting.lower_diag (S : Setting a h b c e f X) : s ≤ h*c-h*P.1-c*P.2 := by
  have hh := S.domain.abs_clearance (a := 2) (b := 5) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change s ≤ |sarea (c,0) (0,h) P| at hh
  rw [abs_of_pos S.lower.2.2.2] at hh
  unfold sarea at hh
  linarith only [hh]

theorem Setting.lower_caps (S : Setting a h b c e f X) {C : ℝ} (hc : c ≤ C) :
    P.1 ≤ C-s ∧ P.1+P.2 ≤ 1-s/C := by
  obtain ⟨ha,hah,hh,hb,hbc,hc₁,_,_,_,_⟩ := S.anchors
  have hh₀ := ha.trans hah
  have hc₀ := hb.trans hbc
  have hp := (S.free_open 0).1.le
  have hq := (S.free_open 0).2.2.1.le
  have hd : s ≤ h*(c-P.1) := by nlinarith only [S.lower_diag,mul_nonneg hc₀.le hq]
  have hpc := pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le hd) hh₀.le
  have hv : P.1 ≤ C-s := by
    nlinarith only [hd,mul_le_mul_of_nonneg_right hh.le hpc.le,hc]
  have hsum : s ≤ (h*c)*(1-(P.1+P.2)) := by
    have hp' := mul_nonneg (mul_nonneg hh₀.le (sub_nonneg.mpr hc₁.le)) hp
    have hq' := mul_nonneg (mul_nonneg hc₀.le (sub_nonneg.mpr hh.le)) hq
    nlinarith only [S.lower_diag,hp',hq']
  have hnonneg := pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le hsum) (mul_pos hh₀ hc₀).le
  have hprod : h*c ≤ C := by
    have hmul := mul_le_mul_of_nonneg_right hh.le hc₀.le
    rw [one_mul] at hmul
    exact hmul.trans hc
  have hcap := (div_le_iff₀ (hc₀.trans_le hc)).2 (by
    nlinarith only [hsum,mul_le_mul_of_nonneg_right hprod hnonneg.le] : s ≤ (1-(P.1+P.2))*C)
  exact ⟨hv,by linarith only [hcap]⟩

theorem Setting.central_strip (S : Setting a h b c e f X)
    (ha : 0 < sarea (0,a) (c,0) P) (hb : 0 < sarea (0,h) (b,0) P) :
    s*(c+b) ≤ h*(c-b)*P.1 ∧ s*(h+a) ≤ c*(h-a)*P.2 ∧
    s*(3*h*c-a*c-b*h-a*b) ≤ (h*c)*(h-a)*(c-b) := by
  have hAC := S.domain.abs_clearance (a := 0) (b := 2) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hHB := S.domain.abs_clearance (a := 5) (b := 1) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change s ≤ |sarea (0,a) (c,0) P| at hAC
  change s ≤ |sarea (0,h) (b,0) P| at hHB
  rw [abs_of_pos ha] at hAC
  rw [abs_of_pos hb] at hHB
  unfold sarea at hAC hHB
  obtain ⟨ha₀,hah,_,hb₀,hbc,_,_,_,_,_⟩ := S.anchors
  have hd := S.lower_diag
  have hP : s*(c+b) ≤ h*(c-b)*P.1 := by
    nlinarith only [mul_le_mul_of_nonneg_left hHB (hb₀.trans hbc).le,mul_le_mul_of_nonneg_left hd hb₀.le]
  have hQ : s*(h+a) ≤ c*(h-a)*P.2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hAC (ha₀.trans hah).le,mul_le_mul_of_nonneg_left hd ha₀.le]
  have h₁ := (sub_pos.mpr hah).le
  have h₂ := (sub_pos.mpr hbc).le
  refine ⟨hP,hQ,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hP h₁,mul_le_mul_of_nonneg_left hQ h₂,
    mul_le_mul_of_nonneg_left hd (mul_nonneg h₁ h₂)]

theorem Setting.central_floors (S : Setting a h b c e f X) {A B C : ℝ}
    (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B) (hA : A ≤ a) (hB : B ≤ b) (hC : c ≤ C)
    (ha : 0 < sarea (0,a) (c,0) P) (hb : 0 < sarea (0,h) (b,0) P) :
    s*(C+B)/(C-B) ≤ P.1 ∧ s*(1+A)/(C*(1-A)) ≤ P.2 := by
  obtain ⟨_,hah,hh,hb₀,hbc,_,_,_,_,_⟩ := S.anchors
  obtain ⟨hx,hy,_⟩ := S.central_strip ha hb
  have hx' := central_coordinate_floor hh.le hC hB hB₀ hbc zero_lt_one (S.free_open 0).1.le hx
  have hy' := central_coordinate_floor hC hh.le hA hA₀ hah (hb₀.trans (hbc.trans_le hC))
    (S.free_open 0).2.2.1.le hy
  simpa only [one_mul] using And.intro hx' hy'

theorem Setting.right_factors (S : Setting a h b c e f X) :
    s ≤ Q.1-c ∧ s ≤ e-Q.2 ∧ s ≤ e*(Q.1-c) ∧ s ≤ (1-c)*(e-Q.2) := by
  obtain ⟨ha,_,hh,hb,hbc,hc,hae,heh,_,_⟩ := S.anchors
  have hy := (S.free_open 1).2.2.1.le
  have hx := (S.free_open 1).2.1.le
  have he := ha.trans_le hae
  have hx' : s ≤ e*(Q.1-c) := by
    nlinarith only [S.right_clearance,mul_nonneg (sub_nonneg.mpr hc.le) hy]
  have hy' : s ≤ (1-c)*(e-Q.2) := by
    nlinarith only [S.right_clearance,mul_nonneg he.le (sub_nonneg.mpr hx)]
  have hdx := pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le hx') he.le
  have hdy := pos_of_mul_pos_right ((by norm_num : 0 < s).trans_le hy') (sub_nonneg.mpr hc.le)
  have h₁ := mul_le_mul_of_nonneg_right (heh.trans_lt hh).le hdx.le
  have h₂ := mul_le_mul_of_nonneg_right (by linarith only [hb,hbc] : 1-c ≤ 1) hdy.le
  exact ⟨by linarith only [hx',h₁],by linarith only [hy',h₂],hx',hy'⟩

theorem Setting.right_caps (S : Setting a h b c e f X) {C U : ℝ}
    (hc : C ≤ c) (he : e ≤ U) : C+s/U ≤ Q.1 ∧ Q.2 ≤ U-s/(1-C) := by
  obtain ⟨ha,_,_,_,_,hc₁,hae,_,_,_⟩ := S.anchors
  obtain ⟨hx,hy,hxp,hyp⟩ := S.right_factors
  have h₁ := refine_floor (ha.trans_le (hae.trans he)) he (by linarith only [hx]) hxp
  have h₂ := refine_floor (sub_pos.mpr (hc.trans_lt hc₁)) (sub_le_sub_left hc 1)
    (by linarith only [hy]) hyp
  constructor <;> linarith only [h₁,h₂,hc,he]

theorem Setting.top_floors (S : Setting a h b c e f X) {T : Point} {τ F E : ℝ}
    (hT : T ∈ unitSquare) (hτ₀ : 0 < τ) (hτ : τ ≤ sarea (f,1) (1,e) T)
    (hF : F ≤ f) (hE : E ≤ e) :
    F+τ/(1-E) ≤ T.1 ∧ E+τ/(1-F) ≤ T.2 := by
  obtain ⟨ha,_,hh,hb,_,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have he₁ := (heh.trans_lt hh).le
  have hf₁ := (hfc.trans_lt hc).le
  have hx : τ ≤ (1-e)*(T.1-f) := by
    unfold sarea at hτ
    nlinarith only [hτ,mul_nonneg (sub_nonneg.mpr hf₁) (sub_nonneg.mpr hT.2.2.2)]
  have hy : τ ≤ (1-f)*(T.2-e) := by
    unfold sarea at hτ
    nlinarith only [hτ,mul_nonneg (sub_nonneg.mpr he₁) (sub_nonneg.mpr hT.2.1)]
  have hdx := pos_of_mul_pos_right (hτ₀.trans_le hx) (sub_nonneg.mpr he₁)
  have hdy := pos_of_mul_pos_right (hτ₀.trans_le hy) (sub_nonneg.mpr hf₁)
  have hx' := refine_floor (sub_pos.mpr (hE.trans_lt (heh.trans_lt hh))) (sub_le_sub_left hE 1) hdx.le hx
  have hy' := refine_floor (sub_pos.mpr (hF.trans_lt (hfc.trans_lt hc))) (sub_le_sub_left hF 1) hdy.le hy
  constructor <;> linarith only [hx',hy',hF,hE]

end Heilbronn.Ten.SixBoundary.LowerRightTopPair
