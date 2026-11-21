module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedChamber
public import Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine.Spread

/-! The two coordinate boxes in the inward-secondary sign chamber. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns

open SameUpperCap (capHull)
open Cover
open Heilbronn.Ten.SevenBoundary.SingleExterior.Metric (eta ell σ)

local notation "s" => (93/1000 : ℝ)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "u" => (TopThreeFive.coordinates a h b c d e f G O P)
local notation "W" => (TopThreeFive.realPoint u)

theorem coordinate_gaps (S : Setting a h b c d e f G O P)
    (F : CornerLine.Placement a h b e f G O P) : 2*s ≤ P.1-O.1 ∧ 2*s ≤ P.2-O.2 := by
  have h₁ := mul_nonneg (sub_nonneg.mpr S.anchors.2.1) (sub_nonneg.mpr F.O_left.le)
  have h₂ := mul_nonneg (sub_nonneg.mpr S.anchors.1.2.2.2.2.2.2.2.2.2.1) (sub_nonneg.mpr F.O_below.le)
  exact ⟨by linarith only [F.bf_gap,h₂],by linarith only [F.ae_gap,h₁]⟩

theorem hle_box (S : Setting a h b c d e f G O P) : Box false u := by
  obtain ⟨⟨ha,hah,hh,hb,hbc,hc,hd,hde,he,hbf,hfc⟩,_,_⟩ := S.anchors
  have hm := threshold_lt_Astar.le.trans S.clearance
  have B := boundaryBounds_of_min S.anchors hm
  have hG := interiorBounds B hm 7 (by decide) S.G_open
  have hO := interiorBounds B hm 8 (by decide) S.O_open
  have hP := interiorBounds B hm 9 (by decide) S.P_open
  have ha' := B.leftLower
  have hd' := B.rightLower
  have hcL := B.lowerLeft.trans hbc
  have hcH : c < 1-7347/69700 := by linarith only [B.lowerRight]
  have hbH := hbc.trans hcH
  have heL := hd'.trans hde
  have hhL := ha'.trans hah
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  · simpa [low,high,TopThreeFive.coordinates,Metric.physical,Metric.eta] using And.intro ha'.le (hah.trans hh).le
  · simpa [low,high,TopThreeFive.coordinates,Metric.physical,Metric.ell] using And.intro B.lowerLeft.le hbH.le
  · simpa [low,high,TopThreeFive.coordinates,Metric.physical,Metric.ell] using And.intro hcL.le hcH.le
  · simpa [low,high,TopThreeFive.coordinates,Metric.physical,Metric.eta] using And.intro hd'.le (hde.trans he).le
  · simpa [low,high,TopThreeFive.coordinates,Metric.physical,Metric.eta] using And.intro heL.le he.le
  · simpa [low,high,TopThreeFive.coordinates,Metric.physical,Metric.ell] using And.intro B.topLeft.le B.topRight.le
  · simpa [low,high,TopThreeFive.coordinates,Metric.physical,Metric.ell,sevenConfig] using And.intro hG.1.le hG.2.1.le
  · simpa [low,high,TopThreeFive.coordinates,Metric.physical,Metric.eta] using And.intro hhL.le hh.le
  · simpa [low,high,TopThreeFive.coordinates,Metric.physical,Metric.eta,sevenConfig] using And.intro hG.2.2.le S.G_open.2.2.2.le
  · simpa [low,high,TopThreeFive.coordinates,Metric.ell,sevenConfig] using And.intro hO.1.le hO.2.1.le
  · simpa [low,high,TopThreeFive.coordinates,Metric.eta,sevenConfig] using And.intro hO.2.2.le S.O_open.2.2.2.le
  · simpa [low,high,TopThreeFive.coordinates,Metric.ell,sevenConfig] using And.intro hP.1.le hP.2.1.le
  · simpa [low,high,TopThreeFive.coordinates,Metric.eta,sevenConfig] using And.intro hP.2.2.le S.P_open.2.2.2.le
  · norm_num [low,high,TopThreeFive.coordinates,Metric.physical]

theorem projected_spans (S : Setting a h b c d e f G O P) (hh : e ≤ h) :
    h-a < 753/1000 ∧ e-d < 753/1000 ∧ c-b < 753/1000 ∧ f-G.1 < 753/1000 := by
  have B := S.projection_of_height hh
  exact ⟨(B.spans (h-a) (by simp [EightBoundary.sideSpans])).2,
    (B.spans (e-d) (by simp [EightBoundary.sideSpans])).2,
    (B.spans (c-b) (by simp [EightBoundary.sideSpans])).2,
    (B.spans (f-G.1) (by simp [EightBoundary.sideSpans])).2⟩

theorem square_ranges (S : Setting a h b c d e f G O P) (hh : e ≤ h) :
    (E₀ : ℝ) ≤ O.1 ∧ O.1 ≤ 1-(E₀ : ℝ) ∧ (E₀ : ℝ) ≤ O.2 ∧
    (E₀ : ℝ) ≤ P.1 ∧ P.1 ≤ 1-(E₀ : ℝ) ∧ (E₀ : ℝ) ≤ P.2 := by
  have hm := threshold_lt_Astar.le.trans S.clearance
  obtain ⟨hL,hR,hB,_⟩ := projected_spans S hh
  obtain ⟨⟨_,hah,_,_,hbc,_,_,hde,_,_,_⟩,_,_⟩ := S.anchors
  have get (i : Fin 10) (hS : InOpenSquare (sevenConfig a h b c d e f G O P i))
      (hi : i = 8 ∨ i = 9) :
      let T := sevenConfig a h b c d e f G O P i
      (E₀ : ℝ) ≤ T.1 ∧ T.1 ≤ 1-(E₀ : ℝ) ∧ (E₀ : ℝ) ≤ T.2 := by
    let T := sevenConfig a h b c d e f G O P i
    have hn (k : Fin 10) (hk : k.val < 7) : k ≠ i := by
      rintro rfl
      rcases hi with he | he <;> rw [he] at hk <;> norm_num at hk
    have xl := two_le_abs (area_of_le_min hm 1 0 i (by decide) (hn 0 (by decide)) (hn 1 (by decide)))
    have xr := two_le_abs (area_of_le_min hm 4 5 i (by decide) (hn 5 (by decide)) (hn 4 (by decide)))
    have yl := two_le_abs (area_of_le_min hm 2 3 i (by decide) (hn 3 (by decide)) (hn 2 (by decide)))
    change 2*(93/2000:ℝ) ≤ |sarea (0,h) (0,a) T| at xl
    change 2*(93/2000:ℝ) ≤ |sarea (1,d) (1,e) T| at xr
    change 2*(93/2000:ℝ) ≤ |sarea (b,0) (c,0) T| at yl
    rw [show sarea (0,h) (0,a) T=(h-a)*T.1 by unfold sarea; ring,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hah.le) hS.1.le)] at xl
    rw [show sarea (1,d) (1,e) T=(e-d)*(1-T.1) by unfold sarea; ring,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hde.le) (sub_nonneg.mpr hS.2.1.le))] at xr
    rw [show sarea (b,0) (c,0) T=(c-b)*T.2 by unfold sarea; ring,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hbc.le) hS.2.2.1.le)] at yl
    have hx₁ := mul_le_mul_of_nonneg_right hL.le hS.1.le
    have hx₂ := mul_le_mul_of_nonneg_right hR.le (sub_nonneg.mpr hS.2.1.le)
    have hy := mul_le_mul_of_nonneg_right hB.le hS.2.2.1.le
    norm_num [E₀]
    exact ⟨by linarith only [xl,hx₁],by linarith only [xr,hx₂],by linarith only [yl,hy]⟩
  have hO := get 8 S.O_open (Or.inl rfl)
  have hP := get 9 S.P_open (Or.inr rfl)
  exact ⟨hO.1,hO.2.1,hO.2.2,hP.1,hP.2.1,hP.2.2⟩

theorem hge_box (S : Setting a h b c d e f G O P) (F : CornerLine.Placement a h b e f G O P)
    (Sgn : ProjectedChamber.Signs a h b c d e f G O P) (hh : e ≤ h) : Box true u := by
  have B := S.projection_of_height hh
  have ha := B.offsets a (by simp [EightBoundary.cornerOffsets])
  have hb := B.offsets b (by simp [EightBoundary.cornerOffsets])
  have hc := B.offsets (1-c) (by simp [EightBoundary.cornerOffsets])
  have hd := B.offsets d (by simp [EightBoundary.cornerOffsets])
  have he := B.offsets (1-e) (by simp [EightBoundary.cornerOffsets])
  have hf := B.offsets (1-f) (by simp [EightBoundary.cornerOffsets])
  have hg := B.offsets G.1 (by simp [EightBoundary.cornerOffsets])
  have hh' := B.offsets (1-h) (by simp [EightBoundary.cornerOffsets])
  have hm := threshold_lt_Astar.le.trans S.clearance
  have B' := boundaryBounds_of_min S.anchors hm
  have hG := interiorBounds B' hm 7 (by decide) S.G_open
  obtain ⟨hOx,hOx',hOy,hPx,hPx',hPy⟩ := square_ranges S hh
  have h₀ : P.2 ≤ 1-(E₀ : ℝ) := by
    have h := Sgn.ehp
    unfold sarea at h
    have hp := mul_nonneg (sub_nonneg.mpr hh) S.P_open.1.le
    norm_num [E₀]
    nlinarith only [h,hp,hh'.1]
  have ho' := F.O_below.le.trans h₀
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  · simpa [low,high,E₀,C₀,TopThreeFive.coordinates,Metric.physical] using And.intro ha.1.le ha.2
  · simpa [low,high,E₀,C₀,TopThreeFive.coordinates,Metric.physical] using And.intro hb.1.le hb.2
  · norm_num [low,high,E₀,C₀,TopThreeFive.coordinates,Metric.physical]
    exact ⟨by linarith only [hc.2],by linarith only [hc.1]⟩
  · simpa [low,high,E₀,C₀,TopThreeFive.coordinates,Metric.physical] using And.intro hd.1.le hd.2
  · norm_num [low,high,E₀,C₀,TopThreeFive.coordinates,Metric.physical]
    exact ⟨by linarith only [he.2],by linarith only [he.1]⟩
  · norm_num [low,high,E₀,C₀,TopThreeFive.coordinates,Metric.physical]
    exact ⟨by linarith only [hf.2],by linarith only [hf.1]⟩
  · simpa [low,high,E₀,C₀,TopThreeFive.coordinates,Metric.physical] using And.intro hg.1.le hg.2
  · norm_num [low,high,E₀,C₀,TopThreeFive.coordinates,Metric.physical]
    exact ⟨by linarith only [hh'.2],by linarith only [hh'.1]⟩
  · simpa [low,high,Metric.eta,TopThreeFive.coordinates,Metric.physical,sevenConfig] using
      And.intro hG.2.2.le S.G_open.2.2.2.le
  · simpa [low,high,TopThreeFive.coordinates] using And.intro hOx hOx'
  · simpa [low,high,TopThreeFive.coordinates] using And.intro hOy ho'
  · simpa [low,high,TopThreeFive.coordinates] using And.intro hPx hPx'
  · simpa [low,high,TopThreeFive.coordinates] using And.intro hPy h₀
  · norm_num [low,high,TopThreeFive.coordinates,Metric.physical]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns
