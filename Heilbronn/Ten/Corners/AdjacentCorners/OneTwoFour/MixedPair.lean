module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.CellPairs

/-!
# The common mixed-pair line catalogue
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour

open Nine.OppositeCorners
open Nine.TypeII (HSNormal hsNormal_five_cells)

local notation "t₀" => ((31 : ℝ) / 299)

/-- A cell-I point and a cell-II point, possibly after reflection. -/
structure MixedPair (t : ℝ) where
  h : ℝ
  f : ℝ
  P : Point
  Q : Point
  h0 : 0 < h
  h1 : h < 1
  f0 : 0 < f
  f1 : f < 1
  lower : t₀ ≤ t
  p_mem : P ∈ halfSquare
  q_mem : Q ∈ halfSquare
  p_cell : CellI h f P
  q_cell : CellII h f Q
  floor : t / 2 ≤ minTriangleArea (halfSquareConfig h f P Q)

/-- The remaining line orientation and its two forced occupied triangles. -/
structure PairPlacement {t : ℝ} (M : MixedPair t) : Prop where
  atA : sarea M.P M.Q (0, 0) < 0
  atH : 0 < sarea M.P M.Q (0, M.h)
  atF : 0 < sarea M.P M.Q (M.f, 1)
  atC : 0 < sarea M.P M.Q (1, 1)
  p_inside : InTriangle M.P (0, 0) M.Q (0, M.h)
  q_inside : InTriangle M.Q (0, 0) (1, 1) M.P
  p_depth : 3 * t ≤ M.P.2 - M.P.1
  q_horizontal : 3 * t ≤ M.h * M.Q.1
  weighted : M.h * t ≤ lineK M.h M.P * ((M.P.2 - M.P.1) - t)

namespace MixedPair

variable {t : ℝ} (M : MixedPair t)

theorem t_pos (M : MixedPair t) : 0 < t := (by norm_num : 0 < t₀).trans_le M.lower

theorem p_floor : t / 2 ≤ minTriangleArea (anchorConfig M.h M.f M.P) :=
  M.floor.trans (min_anchor_le M.h M.f M.P M.Q).1

theorem q_floor : t / 2 ≤ minTriangleArea (anchorConfig M.h M.f M.Q) :=
  M.floor.trans (min_anchor_le M.h M.f M.P M.Q).2

theorem h_floor : (149 / 20 : ℝ) * t ≤ M.h := by
  have nP : HSNormal M.h M.f M.P := ⟨M.h0, M.h1, M.f0, M.f1, M.p_mem⟩
  have nQ : HSNormal M.h M.f M.Q := ⟨M.h0, M.h1, M.f0, M.f1, M.q_mem⟩
  have hi := (hsNormal_five_cells nP M.t_pos M.p_floor).2.1 M.p_cell
  have hj := (hsNormal_five_cells nQ M.t_pos M.q_floor).2.2.1 M.q_cell
  have hm : t / 2 ≤ minTriangleArea ![(0, 0), (1, 1), (0, M.h), M.P, M.Q] :=
    M.floor.trans (Nine.OppositeCorners.min_sub _ 0 1 2 4 5 (by decide))
  have k := two_ccw (div_pos M.t_pos (by norm_num)) hi.2 hj.2 hm
  change (4 + 2 * Real.sqrt 3) * (2 * (t / 2)) ≤ sarea (0, 0) (1, 1) (0, M.h) at k
  rw [show sarea (0, 0) (1, 1) (0, M.h) = M.h by unfold sarea; ring] at k
  have h3 : (69 / 40 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ha : (149 / 20 : ℝ) ≤ 4 + 2 * Real.sqrt 3 := by linarith only [h3]
  exact (mul_le_mul_of_nonneg_right ha M.t_pos.le).trans (by linarith only [k])

theorem require_large_h : 3 / 4 < M.h := by linarith only [M.h_floor, M.lower]

theorem require_hf : 3 * t ≤ M.h * M.f :=
  AFH_bound M.p_floor (inTri_AFH M.h0 M.h1 M.f0 M.f1 M.t_pos M.p_mem M.p_floor
    M.p_cell.1 M.p_cell.2.2)

private theorem no_first_sign (hH : 0 < sarea M.P M.Q (0, M.h)) (hC : sarea M.P M.Q (1, 1) < 0) :
    False := by
  obtain ⟨cap, _⟩ := pair_I_II_bounds_of_dE_neg M.h M.f t M.h0 M.h1 M.f0 M.f1 M.t_pos
    M.P M.Q M.p_mem M.q_mem M.floor M.p_cell M.q_cell hH hC
  obtain ⟨-, px, -, pl, -, -, -, -⟩ := anchor_area_bounds M.h M.f t M.h0 M.h1 M.f0 M.f1
    M.t_pos M.P M.p_mem M.p_floor
  have pl' := ge_of_abs_ge pl M.p_cell.1.le
  rw [(lineL_lineK_lineN_eq M.h M.f M.P).1] at pl'
  have pX := mul_le_mul_of_nonneg_right M.h1.le M.p_mem.1
  have pY : 2 * t ≤ M.f * M.P.2 := by linarith only [px, pl', pX]
  let β := 1 - M.f
  have β0 : 0 < β := sub_pos.mpr M.f1
  have g1 := mul_le_mul_of_nonneg_right pY β0.le
  have g2 := mul_le_mul_of_nonneg_right cap M.f0.le
  have sum : t * (2 * β + 3 * M.f) ≤ M.f * β := by
    change 3 * t * M.f ≤ β * (1 - M.P.2) * M.f at g2
    linarith only [g1, g2]
  have cauchy : (49 / 5 : ℝ) * (M.f * β) ≤ 2 * β + 3 * M.f := by
    unfold β
    linarith only [sq_nonneg (M.f - 22 / 49)]
  have C := mul_le_mul_of_nonneg_left cauchy M.t_pos.le
  have p0 := mul_pos M.f0 β0
  have hz : (1 : ℝ) < (49 / 5) * t := by linarith only [M.lower]
  linarith only [C, sum, mul_lt_mul_of_pos_right hz p0]

private theorem no_second_sign (hH : sarea M.P M.Q (0, M.h) < 0) (hF : 0 < sarea M.P M.Q (M.f, 1)) :
    False := by
  let β := 1 - M.f
  have β0 : 0 < β := sub_pos.mpr M.f1
  have f25 : (1 / 4 : ℝ) < M.f := by
    have h := mul_le_mul_of_nonneg_right M.h1.le M.f0.le
    linarith only [h, M.require_hf, M.lower]
  have hb : β ≤ M.h := by unfold β; linarith only [f25, M.require_large_h]
  have hi : InTriangle M.P (0, M.h) M.Q (M.f, 1) := by
    refine ⟨by rw [sarea_swap₁₃]; exact neg_pos.mpr hH, ?_, ?_⟩
    · rw [sarea_cycle M.P M.Q (M.f, 1)]; exact hF
    · rw [sarea_swap₁₂]; exact neg_pos.mpr M.p_cell.2.2
  have mf : t₀ / 2 ≤ minTriangleArea (halfSquareConfig M.h M.f M.P M.Q) :=
    (by linarith only [M.lower] : t₀ / 2 ≤ t / 2).trans M.floor
  have ⟨_, ineq⟩ := inTriangle_HFQ_bounds M.h M.f t₀ M.h0 M.h1 M.f0 M.f1 (by norm_num)
    M.P M.Q M.p_mem M.q_mem mf M.q_cell hi hb
  obtain ⟨-, -, -, -, -, -, -, cap⟩ := anchor_area_bounds M.h M.f t M.h0 M.h1 M.f0 M.f1
    M.t_pos M.P M.p_mem M.p_floor
  have hcap : t₀ ≤ (1 - M.h) * β := M.lower.trans cap
  let g := β * M.f - t₀ * (2 - β)
  have p : 2 * t₀ * β ≤ M.h * g := by unfold g β; linarith only [ineq]
  have g0 : 0 ≤ g := by
    by_contra! hn
    linarith only [p, mul_neg_of_pos_of_neg M.h0 hn, mul_pos (by norm_num : 0 < 2 * t₀) β0]
  have h := mul_le_mul_of_nonneg_right (show M.h * β ≤ β - t₀ by linarith only [hcap]) g0
  have j := mul_le_mul_of_nonneg_right p β0.le
  have hh : β ^ 3 - β ^ 2 + (3 * t₀ + t₀ ^ 2) * β - 2 * t₀ ^ 2 ≤ 0 := by
    have hf : M.f = 1 - β := by unfold β; ring
    unfold g at h j
    rw [hf] at h j
    linarith only [h, j]
  have βlo : (2 / 5 : ℝ) ≤ β := by
    have hp := mul_le_mul_of_nonneg_right (show 1 - M.h ≤ (1 / 4 : ℝ) by
      linarith only [M.require_large_h]) β0.le
    linarith only [hp, hcap]
  let u := β - 2 / 5
  have u0 : 0 ≤ u := sub_nonneg.mpr βlo
  have eq : β ^ 3 - β ^ 2 + (3 * t₀ + t₀ ^ 2) * β - 2 * t₀ ^ 2 =
      u ^ 3 + u ^ 2 / 5 + (3992 / 2235025 : ℝ) * u + 125338 / 11175125 := by unfold u; ring
  linarith only [hh, eq, pow_nonneg u0 3, sq_nonneg u, u0]

/-- Only the third mixed-pair orientation survives geometric clearance. -/
theorem placement : PairPlacement M := by
  obtain ⟨a, f, no⟩ := pair_I_II_signs M.h M.f t M.h0 M.h1 M.f0 M.f1 M.t_pos
    M.P M.Q M.p_mem M.q_mem M.floor M.p_cell M.q_cell
  have hH := abs_sarea_ge M.floor 4 5 2
  have hC := abs_sarea_ge M.floor 4 5 1
  change t ≤ |sarea M.P M.Q (0, M.h)| at hH
  change t ≤ |sarea M.P M.Q (1, 1)| at hC
  have hH0 := ne_zero_of_abs_ge M.t_pos hH
  have hC0 := ne_zero_of_abs_ge M.t_pos hC
  have H : 0 < sarea M.P M.Q (0, M.h) := hH0.lt_or_gt.resolve_left (fun h => M.no_second_sign h f)
  have C : 0 < sarea M.P M.Q (1, 1) := hC0.lt_or_gt.resolve_left (fun h => M.no_first_sign H h)
  obtain ⟨Pw, Px, -, -, PK, -, -, -⟩ := anchor_area_bounds M.h M.f t M.h0 M.h1 M.f0 M.f1
    M.t_pos M.P M.p_mem M.p_floor
  obtain ⟨Qw, Qx, -, -, -, -, -, -⟩ := anchor_area_bounds M.h M.f t M.h0 M.h1 M.f0 M.f1
    M.t_pos M.Q M.q_mem M.q_floor
  have pI : InTriangle M.P (0, 0) M.Q (0, M.h) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [sarea_swap₂₃, ← sarea_cycle (0, 0) M.P M.Q]
      exact neg_pos.mpr a
    · rw [sarea_cycle M.P M.Q (0, M.h)]; exact H
    · have e : sarea (0, M.h) (0, 0) M.P = M.h * M.P.1 := by unfold sarea; ring
      linarith only [e, Px, M.t_pos]
  have qI : InTriangle M.Q (0, 0) (1, 1) M.P := by
    refine ⟨?_, ?_, ?_⟩
    · have e : sarea (0, 0) (1, 1) M.Q = M.Q.2 - M.Q.1 := by unfold sarea; ring
      linarith only [e, Qw, M.t_pos]
    · rw [← sarea_cycle (1, 1) M.P M.Q]
      exact C
    · rw [sarea_swap₂₃]
      exact neg_pos.mpr a
  have hp := three_le_of_inTriangle pI (abs_sarea_ge M.floor 0 5 4)
    (abs_sarea_ge M.floor 5 2 4) (abs_sarea_ge M.floor 2 0 4)
  have hq := three_le_of_inTriangle qI (abs_sarea_ge M.floor 0 1 5)
    (abs_sarea_ge M.floor 1 4 5) (abs_sarea_ge M.floor 4 0 5)
  rw [show sarea (0, 0) M.Q (0, M.h) = M.h * M.Q.1 by unfold sarea; ring] at hp
  rw [show sarea (0, 0) (1, 1) M.P = M.P.2 - M.P.1 by unfold sarea; ring] at hq
  have hk := weighted_identity_bounds M.h t M.t_pos M.P M.Q (M.t_pos.trans_le Pw)
    (ge_of_abs_ge PK M.p_cell.2.1.le) (ge_of_abs_ge hH H.le) (ge_of_abs_ge hC C.le) Qw Px
  have hb := mul_le_mul_of_nonneg_left (sub_le_sub_left Qw (M.P.2 - M.P.1)) M.p_cell.2.1.le
  exact ⟨a, H, f, C, pI, qI, hq, hp, hk.1.trans hb⟩

end MixedPair

end Heilbronn.Ten.AdjacentCorners.OneTwoFour
