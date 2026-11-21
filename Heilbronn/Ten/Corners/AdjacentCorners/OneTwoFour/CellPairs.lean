module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.SupportBounds
public import Heilbronn.Ten.Corners.EndpointCentral

/-!
# The four possible ordered mixed pairs of support cells
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour

open Nine.TypeII (hsA hsE hsH hsF HSNormal hsConfig inCellIV_bound inCellV_bound)
open Nine.OppositeCorners

private theorem cell {h f t : ℝ} (hh : 0 < h) (hh' : h < 1) (hf : 0 < f) (hf' : f < 1)
    (ht : 1 / 10 < t) (P : Point) (hp : P ∈ halfSquare) (hm : t / 2 ≤ minTriangleArea (anchorConfig h f P)) :
    CellI h f P ∨ CellII h f P ∨ CellIII h f P := by
  have ht0 : 0 < t := lt_trans (by norm_num) ht
  have hn : HSNormal h f P := ⟨hh, hh', hf, hf', hp⟩
  rcases five_cells_cover h f t hh hh' hf hf' ht0 P hp hm with a | a | a | a | a
  · exact Or.inl a
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr a)
  · have h := inCellIV_bound hn ht0 hm a
    linarith only [h, ht]
  · obtain ⟨-, hu, hv⟩ := inCellV_bound hn ht0 hm a
    linarith only [hu, hv, ht]

private theorem cauchy_three_three {h f t : ℝ} (hh : 0 < h) (hh' : h < 1) (hf : 0 < f) (hf' : f < 1)
    (ht : 1 / 10 < t) (h₁ : 3 * t ≤ h * f) (h₂ : 3 * t ≤ (1 - h) * (1 - f)) : False := by
  have a := cs_poly hh.le hh'.le hf.le hf'.le (by linarith only [ht]) h₁ h₂
  linarith only [a.2, ht]

private theorem cauchy_five {h f t : ℝ} (hh : 0 < h) (hh' : h < 1) (hf : 0 < f) (hf' : f < 1)
    (ht : 1 / 10 < t) (h₁ : 5 * t ≤ h * f) (h₂ : t ≤ (1 - h) * (1 - f)) : False := by
  have a := cs_poly hh.le hh'.le hf.le hf'.le (by linarith only [ht]) h₁ h₂
  have hq := pow_le_pow_left₀ (show 0 ≤ 1 - 5 * t - t by linarith only [a.1])
    (show 1 - 5 * t - t ≤ (2 / 5 : ℝ) by linarith only [ht]) 2
  have hp := pow_le_pow_left₀ (show 0 ≤ (1 / 10 : ℝ) by norm_num) ht.le 2
  linarith only [a.2, hq, hp]

/-- The n9 exclusion of three cell pairs, at the lower threshold used here. -/
theorem pair_exclusions {h f t : ℝ} (hh : 0 < h) (hh' : h < 1) (hf : 0 < f) (hf' : f < 1)
    (ht : 1 / 10 < t) {P Q : Point} (hP : P ∈ halfSquare) (hQ : Q ∈ halfSquare)
    (hmin : t / 2 ≤ minTriangleArea (halfSquareConfig h f P Q)) :
    ¬ (CellI h f P ∧ CellIII h f Q) ∧ ¬ (CellI h f P ∧ CellI h f Q) ∧
      ¬ (CellIII h f P ∧ CellIII h f Q) := by
  have t0 : 0 < t := lt_trans (by norm_num) ht
  have hmP := hmin.trans (min_anchor_le h f P Q).1
  have hmQ := hmin.trans (min_anchor_le h f P Q).2
  obtain ⟨-, -, -, -, -, -, hf₁, hf₂⟩ := anchor_area_bounds h f t hh hh' hf hf' t0 P hP hmP
  have insideI {X : Point} (hx : X ∈ halfSquare) (hm : t / 2 ≤ minTriangleArea (anchorConfig h f X))
      (hc : CellI h f X) : InTriangle X (0, 0) (f, 1) (0, h) :=
    inTri_AFH hh hh' hf hf' t0 hx hm hc.1 hc.2.2
  have insideIII {X : Point} (hx : X ∈ halfSquare) (hm : t / 2 ≤ minTriangleArea (anchorConfig h f X))
      (hc : CellIII h f X) : InTriangle X (1, 1) (f, 1) (0, h) :=
    inTri_EFH hh hh' hf hf' t0 hx hm hc.2.1 hc.2.2
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hi, hj⟩
    exact cauchy_three_three hh hh' hf hf' ht (AFH_bound hmP (insideI hP hmP hi))
      (EFH_bound hmQ (insideIII hQ hmQ hj))
  · rintro ⟨hi, hj⟩
    have hm : t / 2 ≤ minTriangleArea ![(0, 0), (f, 1), (0, h), P, Q] :=
      hmin.trans (Nine.OppositeCorners.min_sub _ 0 3 2 4 5 (by decide))
    have hhCost := five_le_of_two_inTriangle t0 hm (insideI hP hmP hi) (insideI hQ hmQ hj)
    rw [show sarea (0, 0) (f, 1) (0, h) = h * f by unfold sarea; ring] at hhCost
    exact cauchy_five hh hh' hf hf' ht hhCost hf₂
  · rintro ⟨hi, hj⟩
    have hm : t / 2 ≤ minTriangleArea ![(1, 1), (f, 1), (0, h), P, Q] :=
      hmin.trans (Nine.OppositeCorners.min_sub _ 1 3 2 4 5 (by decide))
    have hhCost := five_le_of_two_inTriangle t0 hm (insideIII hP hmP hi) (insideIII hQ hmQ hj)
    rw [show sarea (1, 1) (f, 1) (0, h) = (1 - h) * (1 - f) by unfold sarea; ring] at hhCost
    have a := cs_poly hh.le hh'.le hf.le hf'.le (show 0 ≤ 5 * t by linarith only [ht]) hf₁ hhCost
    have hq := pow_le_pow_left₀ (show 0 ≤ 1 - t - 5 * t by linarith only [a.1])
      (show 1 - t - 5 * t ≤ (2 / 5 : ℝ) by linarith only [ht]) 2
    have hp := pow_le_pow_left₀ (show 0 ≤ (1 / 10 : ℝ) by norm_num) ht.le 2
    linarith only [a.2, hq, hp]

/-- Only mixed pairs remain, in one of the two possible orders. -/
theorem Normal.mixed {F : Frame} {S : Support F} (N : Normal S) :
    (CellI N.h N.f N.P ∧ CellII N.h N.f N.Q) ∨
    (CellII N.h N.f N.P ∧ CellI N.h N.f N.Q) ∨
    (CellIII N.h N.f N.P ∧ CellII N.h N.f N.Q) ∨
    (CellII N.h N.f N.P ∧ CellIII N.h N.f N.Q) := by
  have ht : 1 / 10 < S.normalized_threshold := (by norm_num : (1 / 10 : ℝ) < 31 / 299).trans N.threshold_large
  have hmP := N.floor.trans (min_anchor_le N.h N.f N.P N.Q).1
  have hmQ := N.floor.trans (min_anchor_le N.h N.f N.P N.Q).2
  have hm' : S.normalized_threshold / 2 ≤ minTriangleArea (halfSquareConfig N.h N.f N.Q N.P) := by
    rw [min_swap]
    exact N.floor
  have hp := pair_exclusions N.h0 N.h1 N.f0 N.f1 ht N.Umem N.Vmem N.floor
  have hq := pair_exclusions N.h0 N.h1 N.f0 N.f1 ht N.Vmem N.Umem hm'
  rcases cell N.h0 N.h1 N.f0 N.f1 ht N.P N.Umem hmP with p | p | p <;>
    rcases cell N.h0 N.h1 N.f0 N.f1 ht N.Q N.Vmem hmQ with q | q | q
  · exact (hp.2.1 ⟨p, q⟩).elim
  · exact Or.inl ⟨p, q⟩
  · exact (hp.1 ⟨p, q⟩).elim
  · exact Or.inr (Or.inl ⟨p, q⟩)
  · have ht₁ := EndpointCentral.minTriangleArea_lt N.h0 N.h1 N.f0 N.f1 N.Umem N.Vmem p q
    change minTriangleArea (halfSquareConfig N.h N.f N.P N.Q) < 31 / 598 at ht₁
    linarith only [ht₁, N.floor, N.threshold_large]
  · exact Or.inr (Or.inr (Or.inr ⟨p, q⟩))
  · exact (hq.1 ⟨q, p⟩).elim
  · exact Or.inr (Or.inr (Or.inl ⟨p, q⟩))
  · exact (hp.2.2 ⟨p, q⟩).elim

end Heilbronn.Ten.AdjacentCorners.OneTwoFour
