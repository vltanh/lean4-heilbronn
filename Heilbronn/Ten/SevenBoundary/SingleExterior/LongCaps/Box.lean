module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps.Bounds
public import Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps.Setting

/-! Soundness of each exact bound update on the actual octagon. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps

open SameUpperCap (capHull)
open Heilbronn.Ten.SevenBoundary.SingleExterior.Metric (σ eta ell fMin hMin)

local notation "s" => (93/1000 : ℝ)
local notation "w" => (1-(ell : ℝ) : ℝ)

structure EarData (a h b c d e f : ℝ) (G : Point) : Prop where
  ABH : s ≤ b*(h-a)
  AGH : s ≤ G.1*(h-a)
  ABC : s ≤ a*(c-b)
  CDE : s ≤ (1-c)*(e-d)
  DEF : s ≤ (1-f)*(e-d)
  FGH : s ≤ (f-G.1)*(1-h)
  FGH_height : s ≤ f*(G.2-h)
  EP : 4*s ≤ f*(1-a)
  ER : 4*s ≤ e*(1-b)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "z" => (Metric.physical a h b c d e f G)
local notation "V" => (capHull a h b c d e f G)

theorem ear_data (S : Setting a h b c d e f G O P) : EarData a h b c d e f G := by
  have hABH := S.hull_area 0 1 7 (by decide) (by decide)
  have hAGH := S.hull_area 0 6 7 (by decide) (by decide)
  have hABC := S.hull_area 0 1 2 (by decide) (by decide)
  have hCDE := S.hull_area 2 3 4 (by decide) (by decide)
  have hDEF := S.hull_area 3 4 5 (by decide) (by decide)
  have hFGH := S.hull_area 5 6 7 (by decide) (by decide)
  obtain ⟨⟨_,_,hh,hb,_,_,_,_,_,hbf,_⟩,_,_⟩ := S.anchors
  have hf := hb.trans_le hbf
  simp [capHull,sarea] at hABH hAGH hABC hCDE hDEF hFGH
  refine ⟨by linarith only [hABH],by linarith only [hAGH],by linarith only [hABC],
    by linarith only [hCDE],by linarith only [hDEF],?_,?_,S.ear_metrics.2.2.1,S.ear_metrics.2.1⟩
  · nlinarith only [hFGH,mul_nonneg hf.le (sub_nonneg.mpr S.G_open.2.2.2.le)]
  · nlinarith only [hFGH,mul_nonneg S.G_open.1.le (sub_nonneg.mpr hh.le)]

private theorem initial_holds (S : Setting a h b c d e f G O P) : initial.Holds z :=
  fun i => Metric.box S i.idx

private theorem f_upper (S : Setting a h b c d e f G O P) : f ≤ w :=
  by simpa [initial,Coordinate.idx,Metric.high,Metric.physical] using (initial_holds S .f).2

private theorem c_upper (S : Setting a h b c d e f G O P) : c ≤ w :=
  by simpa [initial,Coordinate.idx,Metric.high,Metric.physical] using (initial_holds S .c).2

private theorem eta_le_d (S : Setting a h b c d e f G O P) : (eta : ℝ) ≤ d :=
  (initial_holds S .d).1

private theorem f_upper_pos : 0 < w := by norm_num [Fmax,ell,Metric.ell]

theorem tighten_holds (S : Setting a h b c d e f G O P) : (tighten initial).Holds z := by
  obtain ⟨⟨_,hah,hh,_,_,_,_,hde,he,_,hfc⟩,_,_⟩ := S.anchors
  have B := initial_holds S
  have T := ear_data S
  have hF := f_upper S
  have hfmin : (fMin : ℝ) ≤ f := (B .f).1
  unfold tighten
  apply Bounds.cut_holds
  · apply Bounds.cut_holds
    · apply Bounds.cut_holds
      · exact B.raise_holds .c (hfmin.trans hfc)
      · change a ≤ (↑(1-4*σ/Fmax) : ℝ)
        push_cast
        have hx : 4*s/w ≤ 1-a := (div_le_iff₀ f_upper_pos).mpr (by
          have hk := mul_le_mul_of_nonneg_right hF (by linarith only [hah,hh] : 0 ≤ 1-a)
          linarith only [hk,T.EP])
        norm_num [σ,Metric.σ]
        linarith only [hx]
    · change h ≤ (↑(1-σ/Fmax) : ℝ)
      push_cast
      have hx : s/w ≤ 1-h := (div_le_iff₀ f_upper_pos).mpr (by
        have hk := mul_le_mul_of_nonneg_right
          (by linarith only [hF,S.G_open.1] : f-G.1 ≤ w) (sub_nonneg.mpr hh.le)
        linarith only [hk,T.FGH])
      norm_num [σ,Metric.σ]
      linarith only [hx]
  · change d ≤ (↑(1-σ/(1-fMin)) : ℝ)
    push_cast
    have hD : 0 < 1-(fMin : ℝ) := by linarith only [hfmin,hfc,S.anchors.1.2.2.2.2.2.1]
    have hx := T.DEF.trans (mul_le_mul (sub_le_sub_left hfmin 1)
      (show e-d ≤ 1-d by linarith only [he]) (sub_nonneg.mpr hde.le) hD.le)
    have hy : s/(1-(fMin : ℝ)) ≤ 1-d := (div_le_iff₀ hD).mpr (by linarith only [hx])
    norm_num [σ,Metric.σ]
    linarith only [hy]

theorem refineOnce_holds (S : Setting a h b c d e f G O P) (hhE : h ≤ e) {B : Bounds}
    (Hb : B.Holds z) : (refineOnce B).Holds z := by
  let T := ear_data S
  obtain ⟨⟨_,hah,hh,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,_,hdh⟩ := S.anchors
  obtain ⟨_,hgf,_,_,_⟩ := upper_support_height S
  have hf := hb.le.trans hbf
  have hF := f_upper S
  have initial_span : 0 < (B.upper .h : ℝ)-(B.lower .a : ℝ) := by
    have hu := (Hb .h).2
    have h' := (Hb .a).1
    change h ≤ (B.upper .h : ℝ) at hu
    change (B.lower .a : ℝ) ≤ a at h'
    linarith only [hu,h',hah]
  have lower_x {x : ℝ} (hx : 0 ≤ x) (ha : s ≤ x*(h-a)) :
      (↑(σ/(B.upper .h-B.lower .a)) : ℝ) ≤ x := by
    push_cast
    norm_num [σ,Metric.σ]
    exact (div_le_iff₀ initial_span).mpr <| ha.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub (Hb .h).2 (Hb .a).1) hx)
  let B₁ := refineOne B
  have Hb₁ : B₁.Holds z := (Hb.raise_holds .b (lower_x hb.le T.ABH)).raise_holds .g (lower_x S.G_open.1.le T.AGH)
  have lower_h : (↑(B₁.lower .a+σ/B₁.upper .g) : ℝ) ≤ h := by
    have hgHi : 0 < (B₁.upper .g : ℝ) := S.G_open.1.trans_le (Hb₁ .g).2
    have hg : s/(B₁.upper .g : ℝ) ≤ h-a := (div_le_iff₀ hgHi).mpr (by
      have hgu : G.1 ≤ (B₁.upper .g : ℝ) := (Hb₁ .g).2
      have hs := mul_le_mul_of_nonneg_right hgu (sub_nonneg.mpr hah.le)
      linarith only [hs,T.AGH])
    have ha : (B₁.lower .a : ℝ) ≤ a := (Hb₁ .a).1
    push_cast
    norm_num [σ,Metric.σ]
    linarith only [ha,hg]
  have upper_h : h ≤ (↑(1-σ/(Fmax-B₁.lower .g)) : ℝ) := by
    have hp : 0 < w-(B₁.lower .g : ℝ) :=
      (sub_pos.mpr hgf).trans_le (sub_le_sub hF (Hb₁ .g).1)
    have hg : s/(w-(B₁.lower .g : ℝ)) ≤ 1-h := (div_le_iff₀ hp).mpr (by
      have hgl : (B₁.lower .g : ℝ) ≤ G.1 := (Hb₁ .g).1
      have hs := mul_le_mul_of_nonneg_right (sub_le_sub hF hgl) (sub_nonneg.mpr hh.le)
      linarith only [T.FGH,hs])
    push_cast
    norm_num [σ,Metric.σ]
    linarith only [hg]
  let B₂ := refineTwo B₁
  have Hb₂ : B₂.Holds z := (Hb₁.raise_holds .h lower_h).cut_holds .h upper_h
  have lower_fg : s/(1-(B₂.lower .h : ℝ)) ≤ f-G.1 := by
    have hp : 0 < 1-(B₂.lower .h : ℝ) := sub_pos.mpr ((Hb₂ .h).1.trans_lt hh)
    exact (div_le_iff₀ hp).mpr
      (T.FGH.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (Hb₂ .h).1 1) (sub_nonneg.mpr hgf.le)))
  let B₃ := refineThree B₂
  have Hb₃ : B₃.Holds z := by
    apply Bounds.raise_holds
    · apply Bounds.cut_holds Hb₂ .g
      change G.1 ≤ (↑(Fmax-σ/(1-B₂.lower .h)) : ℝ)
      push_cast
      norm_num [σ,Metric.σ]
      linarith only [hF,lower_fg]
    · change (↑(B₂.lower .g+σ/(1-B₂.lower .h)) : ℝ) ≤ f
      have hg : (B₂.lower .g : ℝ) ≤ G.1 := (Hb₂ .g).1
      push_cast
      norm_num [σ,Metric.σ]
      linarith only [hg,lower_fg]
  let C := B₃.raise .c (B₃.lower .f)
  have HC : C.Holds z := Hb₃.raise_holds .c ((Hb₃ .f).1.trans hfc)
  have low_e : (↑(max (C.lower .h) (max (eta+σ/(1-C.lower .c)) (4*σ/(1-C.lower .b)))) : ℝ) ≤ e := by
    have hcc : (C.lower .c : ℝ) ≤ c := (HC .c).1
    have hbb : (C.lower .b : ℝ) ≤ b := (HC .b).1
    have hβ : 0 < 1-(C.lower .b : ℝ) := sub_pos.mpr (hbb.trans_lt (hbc.trans hc))
    have hγ : 0 < 1-(C.lower .c : ℝ) := sub_pos.mpr (hcc.trans_lt hc)
    have hE : s/(1-(C.lower .c : ℝ)) ≤ e-d := (div_le_iff₀ hγ).mpr (by
      have hk := mul_le_mul_of_nonneg_right (sub_le_sub_left hcc 1) (sub_nonneg.mpr hde.le)
      linarith only [hk,T.CDE])
    have hR := (div_le_iff₀ hβ).mpr
      (T.ER.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hbb 1) (hd.trans hde).le))
    push_cast
    norm_num [σ,Metric.σ]
    exact ⟨(HC .h).1.trans hhE,by linarith only [eta_le_d S,hE],by linarith only [hR]⟩
  let D := refineFour B₃
  have HD : D.Holds z := HC.raise_holds .e low_e
  have hfl : (D.lower .f : ℝ) ≤ f := (HD .f).1
  have hdU : d ≤ (D.upper .h : ℝ) := hdh.trans (HD .h).2
  have hzU : G.2 ≤ 1 := S.G_open.2.2.2.le
  have fh : 0 < 1-(D.lower .f : ℝ) := sub_pos.mpr (hfl.trans_lt (hfc.trans_lt hc))
  have hdF : s/(1-(D.lower .f : ℝ)) ≤ 1-d := (div_le_iff₀ fh).mpr (by
    have hk := mul_le_mul (sub_le_sub_left hfl 1) (sub_le_sub_right he.le d) (sub_nonneg.mpr hde.le) fh.le
    linarith only [hk,T.DEF])
  have hp : 0 ≤ G.2-h := (pos_of_mul_pos_right ((by norm_num : (0:ℝ) < s).trans_le T.FGH_height) hf).le
  have hzF : s/w ≤ G.2-h := (div_le_iff₀ f_upper_pos).mpr (by
    have hk := mul_le_mul_of_nonneg_right hF hp
    linarith only [hk,T.FGH_height])
  have h'l : (D.lower .h : ℝ) ≤ h := (HD .h).1
  apply Bounds.raise_holds
  · apply Bounds.cut_holds HD .d
    change d ≤ (↑(min (D.upper .h) (1-σ/(1-D.lower .f))) : ℝ)
    push_cast
    norm_num [σ,Metric.σ]
    exact ⟨hdU,by linarith only [hdF]⟩
  · change (↑(D.lower .h+σ/Fmax) : ℝ) ≤ G.2
    push_cast
    norm_num [σ,Metric.σ]
    linarith only [hzF,h'l]

def Row.heightCondition (r : Row) (g : ℝ) : Prop :=
  match r with
  | .DGHlo | .CGHlo => g ≤ 1/2
  | .DGHhi | .CGHhi => 1/2 ≤ g
  | _ => True

def area (r : Row) (a h b c d e f : ℝ) (G : Point) : ℝ :=
  let (i,j,k) := r.triangle
  sarea (capHull a h b c d e f G i) (capHull a h b c d e f G j) (capHull a h b c d e f G k)

private theorem cutHalf_holds (S : Setting a h b c d e f G O P) (r : Row)
    (hHalf : r.heightCondition G.1) {B : Bounds} (hb : B.Holds z) : (cutHalf B r).Holds z := by
  cases r
  · exact hb
  · exact hb
  · exact hb
  · exact hb
  · exact hb.cut_holds .g (by simpa [Row.heightCondition,Metric.physical,Coordinate.idx] using hHalf)
  · exact (hb.raise_holds .g (by simpa [Row.heightCondition,Metric.physical,Coordinate.idx] using hHalf)).cut_holds .g
      (by simpa [Metric.physical,Coordinate.idx] using (exterior_abscissa_lt S).le)
  · exact hb.cut_holds .g (by simpa [Row.heightCondition,Metric.physical,Coordinate.idx] using hHalf)
  · exact (hb.raise_holds .g (by simpa [Row.heightCondition,Metric.physical,Coordinate.idx] using hHalf)).cut_holds .g
      (by simpa [Metric.physical,Coordinate.idx] using (exterior_abscissa_lt S).le)

private theorem lower_b (S : Setting a h b c d e f G O P)
    (hm : (69/100 : ℝ) ≤ a+(1-a)*b) :
    (↑((t₀-(tighten initial).upper .a)/(1-(tighten initial).upper .a)) : ℝ) ≤ b := by
  let A := ((tighten initial).upper .a : ℝ)
  have ha : a ≤ A := (tighten_holds S .a).2
  have hA : 0 < 1-A := by
    norm_num [A,tighten,initial,Bounds.raise,Bounds.cut,Fmax,Metric.high,σ,ell,Metric.ell,Metric.σ,Coordinate.idx]
  obtain ⟨⟨_,_,_,_,hbc,hc,_,_,_,_,_⟩,_,_⟩ := S.anchors
  have hb₁ := hbc.trans hc
  push_cast
  change ((69/100:ℝ)-A)/(1-A) ≤ b
  apply (div_le_iff₀ hA).mpr
  nlinarith only [hm,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb₁.le)]

private theorem abe_holds (S : Setting a h b c d e f G O P) (hm : 69/100 ≤ area .ABE a h b c d e f G) :
    (target (tighten initial) .ABE).Holds z := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,_,_,he,_,_⟩,hae,_⟩ := S.anchors
  have hb₁ := hbc.trans hc
  have T := ear_data S
  have hcH := c_upper S
  have hu : s/a ≤ w-b := (div_le_iff₀ ha).mpr (by
    have hx := mul_le_mul_of_nonneg_left (sub_le_sub_right hcH b) ha.le
    linarith only [hx,T.ABC])
  change (69/100:ℝ) ≤ sarea (0,a) (b,0) (1,e) at hm
  unfold sarea at hm
  have hBest : (69/100:ℝ) ≤ w+s+(1-w)*a-s/a := by
    have hleft := mul_le_mul_of_nonneg_right (show b ≤ w-s/a by linarith only [hu])
      (by linarith only [hah,hh] : 0 ≤ 1-a)
    have heq : (s/a)*a = s := div_mul_cancel₀ s ha.ne'
    nlinarith only [hm,hleft,heq,mul_nonneg hb.le (sub_nonneg.mpr he.le)]
  have haMin : (7/25:ℝ) ≤ a := by
    by_contra! h
    have hd := div_le_div_of_nonneg_left (by norm_num : 0 ≤ s) ha h.le
    have hn : 0 ≤ 1-w := by norm_num [Fmax,ell,Metric.ell]
    have he' := mul_le_mul_of_nonneg_left h.le hn
    norm_num [Fmax,ell,Metric.ell] at hBest he'
    linarith only [hBest,he',hd]
  apply Bounds.raise_holds
  · apply Bounds.raise_holds
    · have hh : 69/100 ≤ a+(1-a)*b := by
        nlinarith only [hm,mul_nonneg hb.le (sub_nonneg.mpr he.le)]
      exact (tighten_holds S).raise_holds .b (lower_b S hh)
    · simpa [Coordinate.idx,Metric.physical] using haMin
  · change (t₀ : ℝ) ≤ e
    norm_num [t₀]
    nlinarith only [hm,mul_nonneg (sub_nonneg.mpr hae) (sub_nonneg.mpr hb₁.le)]

private theorem abf_holds (S : Setting a h b c d e f G O P) (hm : 69/100 ≤ area .ABF a h b c d e f G) :
    (target (tighten initial) .ABF).Holds z := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,_,_,_,hbf,hfc⟩,_,_⟩ := S.anchors
  have T := ear_data S
  have hcH := c_upper S
  have hu : s/a ≤ w-b := (div_le_iff₀ ha).mpr (by
    have hx := mul_le_mul_of_nonneg_left (sub_le_sub_right hcH b) ha.le
    linarith only [hx,T.ABC])
  have h0 : 0 ≤ 1-a := by linarith only [hah,hh]
  change (69/100:ℝ) ≤ sarea (0,a) (b,0) (f,1) at hm
  unfold sarea at hm
  have hBest : (69/100:ℝ) ≤ w+s-s/a := by
    have hl := mul_le_mul_of_nonneg_right (show b ≤ w-s/a by linarith only [hu]) h0
    have hf := mul_le_mul_of_nonneg_right (f_upper S) ha.le
    have heq : (s/a)*a = s := div_mul_cancel₀ s ha.ne'
    nlinarith only [hm,hl,hf,heq]
  have haMin : (↑(σ/(Fmax+σ-t₀)) : ℝ) ≤ a := by
    push_cast
    norm_num [σ,Metric.σ,t₀]
    have hp : (0:ℝ) < w+s-69/100 := by norm_num [ell,Metric.ell]
    have hx : s ≤ (w+s-69/100)*a := (div_le_iff₀ ha).mp (by linarith only [hBest])
    exact (div_le_iff₀ hp).mpr (by linarith only [hx])
  have hfMin : (t₀ : ℝ) ≤ f := by
    norm_num [t₀]
    nlinarith only [hm,mul_nonneg h0 (sub_nonneg.mpr hbf)]
  apply Bounds.raise_holds
  · apply Bounds.raise_holds
    · apply Bounds.raise_holds
      · have hh : 69/100 ≤ a+(1-a)*b := by
          nlinarith only [hm,mul_nonneg ha.le (sub_nonneg.mpr (hfc.trans hc.le))]
        exact (tighten_holds S).raise_holds .b (lower_b S hh)
      · exact haMin
    · exact hfMin
  · exact hfMin.trans hfc

private theorem cgh_holds (S : Setting a h b c d e f G O P)
    (hm : 69/100 ≤ sarea (c,0) G (0,h)) :
    let B := tighten initial
    (((B.raise .c t₀).raise .z (t₀/Fmax)).raise .g (Fmax-(Fmax-t₀)/B.lower .h)).Holds z := by
  let B := tighten initial
  have hcH := c_upper S
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,_,_,_,hbf,hfc⟩,_,_⟩ := S.anchors
  obtain ⟨_,hgf,_,_,_⟩ := upper_support_height S
  have hgc : G.1 ≤ c := hgf.le.trans hfc
  have hT := ear_data S
  have hz : 0 ≤ G.2-h := (pos_of_mul_pos_right ((by norm_num : (0:ℝ) < s).trans_le hT.FGH_height)
    (hb.le.trans hbf)).le
  have hze : G.2 ≤ 1 := S.G_open.2.2.2.le
  have hL : (B.lower .h : ℝ) ≤ h := (tighten_holds S .h).1
  have hl : 0 < (B.lower .h : ℝ) := by
    norm_num [B,tighten,initial,Bounds.raise,Bounds.cut,Metric.low,hMin,σ,Metric.σ,ell,Metric.ell,Coordinate.idx]
  unfold sarea at hm
  have hcMin : (t₀ : ℝ) ≤ c := by
    norm_num [t₀]
    nlinarith only [hm,mul_nonneg (sub_nonneg.mpr hgc) (ha.trans hah).le,
      mul_nonneg (hb.trans hbc).le (sub_nonneg.mpr hze)]
  have hzMin : (↑(t₀/Fmax) : ℝ) ≤ G.2 := by
    push_cast
    apply (div_le_iff₀ f_upper_pos).mpr
    change (69/100:ℝ) ≤ G.2*w
    have hhW := mul_le_mul_of_nonneg_right hcH S.G_open.2.2.1.le
    nlinarith only [hm,hhW,mul_nonneg (sub_nonneg.mpr hgc) (ha.trans hah).le]
  have hgMin : (↑(Fmax-(Fmax-t₀)/B.lower .h) : ℝ) ≤ G.1 := by
    have he : (w-G.1)*(B.lower .h : ℝ) ≤ w-69/100 := by
      have hp₁ := mul_le_mul_of_nonneg_right hcH hz
      have hp₂ := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hze) (le_of_lt f_upper_pos)
      have hp₃ := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr (hgc.trans hcH))
      nlinarith only [hm,hp₁,hp₂,hp₃]
    have hp := (le_div_iff₀ hl).mpr he
    push_cast
    change w-(w-69/100)/(B.lower .h : ℝ) ≤ G.1
    linarith only [hp]
  exact (((tighten_holds S).raise_holds .c hcMin).raise_holds .z hzMin).raise_holds .g hgMin

private theorem dgh_holds (S : Setting a h b c d e f G O P)
    (hm : 69/100 ≤ sarea (1,d) G (0,h)) :
    let B := tighten initial
    (((B.cut .d (1-t₀)).raise .z (t₀+eta)).raise .g ((t₀-1+B.lower .h)/(B.lower .h-eta))).Holds z := by
  let B := tighten initial
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_⟩,_,hdh⟩ := S.anchors
  have hL : (B.lower .h : ℝ) ≤ h := (tighten_holds S .h).1
  have hd : (eta : ℝ) ≤ d := eta_le_d S
  have hz : G.2 ≤ 1 := S.G_open.2.2.2.le
  have hg : 0 ≤ 1-G.1 := sub_nonneg.mpr S.G_open.2.1.le
  have hD : 0 < (B.lower .h : ℝ)-(eta : ℝ) := by
    norm_num [B,tighten,initial,Bounds.raise,Bounds.cut,Metric.low,hMin,σ,Metric.σ,ell,Metric.ell,
      eta,Metric.eta,Coordinate.idx]
  unfold sarea at hm
  have hcap : (69/100:ℝ) ≤ G.2-d := by nlinarith only [hm,mul_nonneg hg (sub_nonneg.mpr hdh)]
  have hdU : d ≤ (↑(1-t₀) : ℝ) := by norm_num [t₀]; linarith only [hcap,hz]
  have hzL : (↑(t₀+eta) : ℝ) ≤ G.2 := by push_cast; norm_num [t₀]; linarith only [hcap,hd]
  have hgL : (↑((t₀-1+B.lower .h)/(B.lower .h-eta)) : ℝ) ≤ G.1 := by
    push_cast
    apply (div_le_iff₀ hD).mpr
    change (69/100:ℝ)-1+(B.lower .h : ℝ) ≤ G.1*((B.lower .h : ℝ)-(eta : ℝ))
    nlinarith only [hm,hz,mul_le_mul_of_nonneg_left hL hg,mul_le_mul_of_nonneg_left hd S.G_open.1.le]
  exact (((tighten_holds S).cut_holds .d hdU).raise_holds .z hzL).raise_holds .g hgL

theorem box_holds (S : Setting a h b c d e f G O P) (hh : h ≤ e) (r : Row)
    (hHalf : r.heightCondition G.1) (hm : 69/100 ≤ area r a h b c d e f G) :
    r.bounds.Holds z := by
  have hTarget : (target (tighten initial) r).Holds z := by
    cases r
    · exact tighten_holds S
    · exact tighten_holds S
    · exact abe_holds S hm
    · exact abf_holds S hm
    · exact dgh_holds S hm
    · exact dgh_holds S hm
    · exact cgh_holds S hm
    · exact cgh_holds S hm
  have Hb := refineOnce_holds S hh (refineOnce_holds S hh (cutHalf_holds S r hHalf hTarget))
  cases r
  · exact initial_holds S
  · exact initial_holds S
  all_goals exact Hb

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps
