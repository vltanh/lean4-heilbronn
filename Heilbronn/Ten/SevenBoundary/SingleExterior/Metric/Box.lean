module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.Metric.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.EarBounds

/-! The closed rational box and affine factors for the short arcs. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.Metric

open SameUpperCap (capHull)
open Cert Cert.Expr

local notation "s" => (93/1000 : ℝ)

def physical (a h b c d e f : ℝ) (G : Point) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => G.1
  | 7 => h
  | 8 => G.2
  | _ => 0

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "u" => (physical a h b c d e f G)
local notation "V" => (capHull a h b c d e f G)

theorem upper_support_cost (S : Setting a h b c d e f G O P) :
    4*s*(f-G.1) ≤ f*f*(G.2-a)-f*G.1*(1-a) := by
  obtain ⟨⟨ha,hah,_,hb,_,hc,_,_,_,hbf,hfc⟩,_,_⟩ := S.anchors
  obtain ⟨z₀,hg,hz,hz₁,he⟩ := upper_support_height S
  have hA := S.hull_area 0 6 7 (by decide) (by decide)
  have hF := S.hull_area 5 6 7 (by decide) (by decide)
  change s ≤ sarea (f,1) G (0,h) at hF
  rw [he,mul_comm (f-G.1)] at hF
  have hA' : s ≤ (h-a)*G.1 := by simpa [capHull,sarea,mul_comm] using hA
  have hf := hb.trans_le hbf
  have hbox : ((h-a)+(z₀-h))*(G.1+(f-G.1)) ≤ 1 := by
    have hi := mul_le_mul (show z₀-a ≤ 1 by linarith only [ha,hz₁])
      (hfc.trans hc.le) hf.le (by norm_num : (0 : ℝ) ≤ 1)
    linarith only [hi]
  have hcost := (paired_ears (sub_nonneg.mpr hah.le) S.G_open.1.le
    (sub_nonneg.mpr hz.le) (sub_nonneg.mpr hg.le) hA' hF hbox).1
  have hs := mul_le_mul_of_nonneg_right hcost (sub_nonneg.mpr hg.le)
  have hz₀ : (f-G.1)*z₀ = f*G.2-G.1 := by
    unfold sarea at he
    linarith only [he]
  calc
    4*s*(f-G.1) ≤ ((h-a)+(z₀-h))*(G.1+(f-G.1))*(f-G.1) := hs
    _ = f*((f-G.1)*z₀)-f*a*(f-G.1) := by ring
    _ = _ := by rw [hz₀]; ring

theorem box (S : Setting a h b c d e f G O P) : Box u := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,_,hdh⟩ := S.anchors
  have B := boundaryBounds_of_min S.anchors (threshold_lt_Astar.le.trans S.clearance)
  obtain ⟨hL,hR,hT,_⟩ := S.ear_metrics
  obtain ⟨_,hgf,_,_,_⟩ := upper_support_height S
  have hf := hb.trans_le hbf
  have hf₁ := hfc.trans_lt hc
  have hfg := S.hull_area 5 6 7 (by decide) (by decide)
  have hab := S.hull_area 0 1 7 (by decide) (by decide)
  have hag := S.hull_area 0 6 7 (by decide) (by decide)
  have hFG : s ≤ (f-G.1)*(1-h) := by
    simp [capHull,sarea] at hfg
    nlinarith only [hfg,mul_nonneg hf.le (sub_nonneg.mpr S.G_open.2.2.2.le)]
  have hgap : h+s ≤ G.2 := by
    simp [capHull,sarea] at hfg
    have hz : h < G.2 := by
      have hp : 0 < (G.2-h)*f := by
        nlinarith only [hfg,mul_nonneg S.G_open.1.le (sub_nonneg.mpr hh.le)]
      exact sub_pos.mp (pos_of_mul_pos_left hp hf.le)
    nlinarith only [hfg,mul_nonneg S.G_open.1.le (sub_nonneg.mpr hh.le),
      mul_nonneg (sub_nonneg.mpr hf₁.le) (sub_nonneg.mpr hz.le)]
  have hac : (eta : ℝ) ≤ a := by simpa [eta] using B.leftLower.le
  have hdc : (eta : ℝ) ≤ d := by simpa [eta] using B.rightLower.le
  have hcc : c ≤ 1-(ell : ℝ) := by unfold ell; push_cast; linarith only [B.lowerRight]
  have hbc' : 1-b ≤ 1-(ell : ℝ) := by unfold ell; push_cast; linarith only [B.lowerLeft]
  have hfc' : f ≤ 1-(ell : ℝ) := hfc.trans hcc
  have hc' : (ell : ℝ) ≤ c := by unfold ell; push_cast; linarith only [B.lowerLeft,hbc]
  have hbb : b ≤ 1-(ell : ℝ) := hbc.le.trans hcc
  have hm : (hMin : ℝ) = 4*s/(1-(ell : ℝ)) := by
    unfold hMin σ
    push_cast
    ring
  have hceil : (hMax : ℝ) = 1-s := by norm_num [hMax,σ]
  have hhm : (hMin : ℝ) ≤ h := by
    rw [hm,div_le_iff₀ (by norm_num [ell])]
    exact hL.trans (mul_le_mul_of_nonneg_left hcc (ha.trans hah).le)
  have hem : (hMin : ℝ) ≤ e := by
    rw [hm,div_le_iff₀ (by norm_num [ell])]
    exact hR.trans (mul_le_mul_of_nonneg_left hbc' (hd.trans hde).le)
  have hflo : (fMin : ℝ) ≤ f := by
    unfold fMin σ
    push_cast
    rw [div_le_iff₀ (by norm_num [eta])]
    exact hT.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hac 1) hf.le)
  have hau : a ≤ 1-4*s := by
    nlinarith only [hT,mul_nonneg (sub_nonneg.mpr hf₁.le) (by linarith only [hah,hh] : 0 ≤ 1-a)]
  have hhu : h ≤ (hMax : ℝ) := by
    rw [hceil]
    nlinarith only [hFG,mul_nonneg (show 0 ≤ 1-f+G.1 by linarith only [hf₁,S.G_open.1]) (sub_nonneg.mpr hh.le)]
  have hspan : h-a ≤ (hMax : ℝ)-(eta : ℝ) := sub_le_sub hhu hac
  have hx : (xMin : ℝ) = s/((hMax : ℝ)-(eta : ℝ)) := by
    unfold xMin σ
    push_cast
    ring
  have hbl : (xMin : ℝ) ≤ b := by
    rw [hx,div_le_iff₀ (by norm_num [hMax,eta,σ])]
    exact (show s ≤ b*(h-a) by simp [capHull,sarea] at hab; linarith only [hab]).trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hspan hb.le)
  have hgl : (xMin : ℝ) ≤ G.1 := by
    rw [hx,div_le_iff₀ (by norm_num [hMax,eta,σ])]
    exact (show s ≤ G.1*(h-a) by simp [capHull,sarea] at hag; linarith only [hag]).trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hspan S.G_open.1.le)
  have hgu : G.1 ≤ (gMax : ℝ) := by
    unfold gMax σ
    push_cast
    have hp : s/(1-(hMin : ℝ)) ≤ f-G.1 :=
      (div_le_iff₀ (by norm_num [hMin,σ,ell])).2
        (hFG.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hhm 1) (sub_nonneg.mpr hgf.le)))
    linarith only [hp,hfc']
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  · exact ⟨hac,by simpa [physical,high,σ] using hau⟩
  · exact ⟨hbl,by simpa [physical,high] using hbb⟩
  · exact ⟨hc',by simpa [physical,high] using hcc⟩
  · exact ⟨hdc,hdh.trans hhu⟩
  · exact ⟨hem,by simpa [physical,high] using he.le⟩
  · exact ⟨hflo,by simpa [physical,high] using hfc'⟩
  · exact ⟨hgl,hgu⟩
  · exact ⟨hhm,hhu⟩
  · constructor
    · have he : (hMin : ℝ)+s ≤ G.2 := by linarith only [hhm,hgap]
      simpa [physical,low,σ] using he
    · simpa [physical,high] using S.G_open.2.2.2.le
  · norm_num [physical,low,high]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.Metric
