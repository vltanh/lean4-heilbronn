module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive.Factors
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ProjectedSigns.Box

/-! Coordinate bounds from raising the exterior point to the top edge. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive

open SameUpperCap (capHull)
open Cover

local notation "s" => (93/1000 : ℝ)

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "u" => (TopThreeFive.coordinates a h b c d e f G O P)
local notation "V" => (capHull a h b c d e f G)
local notation "W" => (TopThreeFive.realPoint u)

theorem projected_offsets (S : Setting a h b c d e f G O P) (hh : e ≤ h) (i : ℕ) (hi : i < 8) :
    (projectedLow i : ℝ) ≤ u i ∧ u i ≤ (projectedHigh i : ℝ) := by
  have B := S.projection_of_height hh
  have ha := B.offsets a (by simp [EightBoundary.cornerOffsets])
  have hb := B.offsets b (by simp [EightBoundary.cornerOffsets])
  have hc := B.offsets (1-c) (by simp [EightBoundary.cornerOffsets])
  have hd := B.offsets d (by simp [EightBoundary.cornerOffsets])
  have he := B.offsets (1-e) (by simp [EightBoundary.cornerOffsets])
  have hf := B.offsets (1-f) (by simp [EightBoundary.cornerOffsets])
  have hg := B.offsets G.1 (by simp [EightBoundary.cornerOffsets])
  have hh₀ := B.offsets (1-h) (by simp [EightBoundary.cornerOffsets])
  interval_cases i <;> norm_num
    [projectedLow,projectedHigh,offsetMin,offsetMax,TopThreeFive.coordinates,Metric.physical]
  · exact ⟨ha.1.le,ha.2⟩
  · exact ⟨hb.1.le,hb.2⟩
  · exact ⟨by linarith only [hc.2],by linarith only [hc.1]⟩
  · exact ⟨hd.1.le,hd.2⟩
  · exact ⟨by linarith only [he.2],by linarith only [he.1]⟩
  · exact ⟨by linarith only [hf.2],by linarith only [hf.1]⟩
  · exact ⟨hg.1.le,hg.2⟩
  · exact ⟨by linarith only [hh₀.2],by linarith only [hh₀.1]⟩

private theorem top_ordinate (S : Setting a h b c d e f G O P) (hh : e ≤ h) {T : Point}
    (hFG : s ≤ sarea (f,1) G T) (hEF : s ≤ sarea (1,e) (f,1) T) (ht : T.2 ≤ 1) :
    T.2 ≤ 1-(offsetMin : ℝ) := by
  have B := S.projection_of_height hh
  have hf := (B.offsets (1-f) (by simp [EightBoundary.cornerOffsets])).2
  have hgf := (B.spans (f-G.1) (by simp [EightBoundary.sideSpans])).2
  have he := S.anchors.1.2.2.2.2.2.2.2.2.1
  rcases le_total T.1 f with hp | hp
  · have hneg := mul_nonneg (sub_nonneg.mpr S.G_open.2.2.2.le) (sub_nonneg.mpr hp)
    have hl : s ≤ (f-G.1)*(1-T.2) := by
      unfold sarea at hFG
      nlinarith only [hFG,hneg]
    have hu := hl.trans (mul_le_mul_of_nonneg_right hgf.le (sub_nonneg.mpr ht))
    norm_num [offsetMin]
    linarith only [hu]
  · have hnon := mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr hp)
    have hl : s ≤ (1-f)*(1-T.2) := by
      unfold sarea at hEF
      nlinarith only [hEF,hnon]
    have hu := hl.trans (mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr ht))
    norm_num [offsetMin]
    linarith only [hu]

theorem projected_ordinates (S : Setting a h b c d e f G O P) (hh : e ≤ h) :
    O.2 ≤ 1-(offsetMin : ℝ) ∧ P.2 ≤ 1-(offsetMin : ℝ) := by
  have hOi := S.in_octagon 8 (by decide) S.O_in
  have hPi := S.in_octagon 9 (by decide) S.P_in
  have h₁ : OrientHolds true (sarea (W 5) (W 6) (W 8)) := hOi 5
  have h₂ : OrientHolds true (sarea (W 4) (W 5) (W 8)) := hOi 4
  have h₃ : OrientHolds true (sarea (W 5) (W 6) (W 9)) := hPi 5
  have h₄ : OrientHolds true (sarea (W 4) (W 5) (W 9)) := hPi 4
  have hO₁ := TopThreeFive.actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₁
  have hO₂ := TopThreeFive.actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₂
  have hP₁ := TopThreeFive.actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₃
  have hP₂ := TopThreeFive.actual_area S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₄
  exact ⟨top_ordinate S hh hO₁ hO₂ S.O_open.2.2.2.le,top_ordinate S hh hP₁ hP₂ S.P_open.2.2.2.le⟩

theorem projected_interior (S : Setting a h b c d e f G O P) (hh : e ≤ h) :
    (offsetMin : ℝ) ≤ O.1 ∧ O.1 ≤ 1-(offsetMin : ℝ) ∧
    (offsetMin : ℝ) ≤ O.2 ∧ O.2 ≤ 1-(offsetMin : ℝ) ∧
    (offsetMin : ℝ) ≤ P.1 ∧ P.1 ≤ 1-(offsetMin : ℝ) ∧
    (offsetMin : ℝ) ≤ P.2 ∧ P.2 ≤ 1-(offsetMin : ℝ) := by
  obtain ⟨hx,hx',hy,hu,hu',hv⟩ := ProjectedSigns.square_ranges S hh
  obtain ⟨hy',hv'⟩ := projected_ordinates S hh
  exact ⟨hx,hx',hy,hy',hu,hu',hv,hv'⟩

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive
