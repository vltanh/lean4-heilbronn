module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.TriangleRight
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.AnchorGeometry
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.OccupiedCost

/-!
# The triangular-right coordinate boxes and the three EC cuts
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)
local notation "τ" => ((93 : ℝ) / 2000)
local notation "κ" => ((933 : ℝ) / 125)
local notation "γ" => ((4427 : ℝ) / 500)

variable {F : Frame}

theorem triangular_b_cap (T : TriangleRight F) : F.b < 1 - κ * σ := by
  have bound := right_triangle_wall F
  have k := mul_nonneg (sub_nonneg.mpr F.bottom_lt.le) (show 0 ≤ F.H.2 from (F.right_mem 0).2.2.1)
  linarith only [bound, k, right_triangle_cost T.hull]

theorem triangular_bk_cap (T : TriangleRight F) : F.b * F.H.2 < (167 / 1000) ^ 2 := by
  have h0 : 0 ≤ F.H.2 := (F.right_mem 0).2.2.1
  have h1 : F.H.2 ≤ 1 := (F.right_mem 0).2.2.2
  have a := (right_triangle_cost T.hull).trans_le (right_triangle_wall F)
  have h := sqrt_add_sqrt_le_one F.bottom_pos.le F.bottom_lt.le h0 h1
  have root : (833 / 1000 : ℝ) < Real.sqrt ((1 - F.b) * (1 - F.H.2)) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith only [a]
  have u : Real.sqrt (F.b * F.H.2) < 167 / 1000 := by linarith only [h, root]
  have sq := pow_lt_pow_left₀ u (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  rwa [Real.sq_sqrt (mul_nonneg F.bottom_pos.le h0)] at sq

theorem triangular_l_b_floor (T : TriangleRight F) : (72 / 1000 : ℝ) < F.l ∧ (1 / 10 : ℝ) < F.b := by
  have h := F.signed 1 2 7 (eb_right F 0)
  change σ ≤ sarea F.E F.B F.H at h
  rw [eb_area] at h
  have bk := triangular_bk_cap T
  have H1 : F.H.1 ≤ 1 := (F.right_mem 0).2.1
  have a := mul_le_mul_of_nonneg_left (show F.H.1 - F.b ≤ 1 - σ by linarith only [H1, F.bottom_floor]) F.left_pos.le
  have l : (71 / 1000 : ℝ) < F.l := by linarith only [h, bk, a]
  have b : (1 / 10 : ℝ) < F.b := by
    have c := mul_le_mul_of_nonneg_right (show 1 - F.l ≤ (929 / 1000 : ℝ) by linarith only [l]) F.bottom_pos.le
    linarith only [F.bq_floor,c]
  have c := mul_le_mul_of_nonneg_left (show F.H.1 - F.b ≤ (9 / 10 : ℝ) by linarith only [H1,b]) F.left_pos.le
  exact ⟨by linarith only [h,bk,c],b⟩

theorem triangular_l_cap (T : TriangleRight F) : F.l < 696 / 1000 := by
  have a := mul_le_mul_of_nonneg_right (triangular_b_cap T).le (sub_nonneg.mpr F.left_lt.le)
  linarith only [a,F.bq_floor]

theorem triangle_h_x (T : TriangleRight F) : F.b + κ * σ < F.H.1 := by
  have a := right_triangle_cost T.hull
  unfold rightTriangleArea at a
  rw [F.right_area] at a
  have b := mul_nonneg (sub_nonneg.mpr F.bottom_lt.le) (show 0 ≤ F.H.2 from (F.right_mem 0).2.2.1)
  linarith only [a,b]

theorem triangle_h_height (T : TriangleRight F) : κ * σ < (1 - F.b) * (1 - F.H.2) :=
  (right_triangle_cost T.hull).trans_le (right_triangle_wall F)

theorem triangle_r_height (T : TriangleRight F) : σ ≤ (1 - F.b) * F.R.2 := by
  have h := F.signed 2 7 9 T.hull.r_inside.2.1
  change σ ≤ sarea F.B F.H F.R at h
  unfold Frame.B ptB sarea at h
  have H1 : F.H.1 ≤ 1 := (F.right_mem 0).2.1
  have a := mul_le_mul_of_nonneg_right (show F.H.1 - F.b ≤ 1 - F.b by linarith only [H1])
    (show 0 ≤ F.R.2 from (F.right_mem 2).2.2.1)
  have c := mul_nonneg (show 0 ≤ F.H.2 from (F.right_mem 0).2.2.1)
    (sub_nonneg.mpr (show F.b ≤ F.R.1 from (F.right_x 2).le))
  linarith only [h,a,c]

theorem triangle_r_x (T : TriangleRight F) : F.b + 2 * σ ≤ F.R.1 ∧ F.R.1 ≤ 1 - σ := by
  have h := F.signed 3 2 9 T.hull.r_inside.1
  change σ ≤ sarea F.C F.B F.R at h
  rw [F.right_area] at h
  have c := F.signed 7 3 9 T.hull.r_inside.2.2
  change σ ≤ sarea F.H F.C F.R at c
  have e : sarea F.H F.C F.R = (1 - F.H.2) * (1 - F.R.1) - (1 - F.H.1) * (1 - F.R.2) := by
    unfold Frame.C ptC sarea; ring
  rw [e] at c
  have r : F.R.1 ≤ 1 := (F.right_mem 2).2.1
  have k := mul_nonneg (show 0 ≤ F.H.2 from (F.right_mem 0).2.2.1) (sub_nonneg.mpr r)
  have l := mul_nonneg (sub_nonneg.mpr (show F.H.1 ≤ 1 from (F.right_mem 0).2.1))
    (sub_nonneg.mpr (show F.R.2 ≤ 1 from (F.right_mem 2).2.2.2))
  exact ⟨by linarith only [h, triangle_r_height T],by linarith only [c,k,l]⟩

inductive ECCut
  | zero
  | one
  | two
  | three
  deriving DecidableEq

def ECCut.holds (F : Frame) : ECCut → Prop
  | .zero => sarea F.E F.C F.Y < 0 ∧ sarea F.E F.C F.Z < 0 ∧ sarea F.E F.C F.X < 0
  | .one => 0 < sarea F.E F.C F.Y ∧ sarea F.E F.C F.Z < 0 ∧ sarea F.E F.C F.X < 0
  | .two => 0 < sarea F.E F.C F.Y ∧ 0 < sarea F.E F.C F.Z ∧ sarea F.E F.C F.X < 0
  | .three => 0 < sarea F.E F.C F.Y ∧ 0 < sarea F.E F.C F.Z ∧ 0 < sarea F.E F.C F.X

theorem triangle_ec_zero_false (T : TriangleRight F) (h : ECCut.holds F .zero) : False := by
  obtain ⟨hy,hz,hx⟩ := h
  have fl : τ ≤ minTriangleArea ![F.E,F.B,F.C,F.X,F.Y,F.Z] :=
    min_sub F.floor _ ![1,2,3,4,5,6] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have X := center_below_ec F 0 hx
  have Y := center_below_ec F 1 hy
  have Z := center_below_ec F 2 hz
  have lo := occupied_three (Or.inl X) (Or.inl Y) (Or.inl Z) fl
  rw [abs_of_pos (inTri_pos X), e_b_c_formula] at lo
  have u := mul_le_mul_of_nonneg_right (triangular_l_cap T).le (sub_nonneg.mpr F.bottom_lt.le)
  linarith only [lo, u, triangular_b_cap T]

theorem triangle_ec_cases (T : TriangleRight F) :
    ECCut.holds F .one ∨ ECCut.holds F .two ∨ ECCut.holds F .three := by
  rcases ce_prefix F with hh | hh | hh | hh
  · exact (triangle_ec_zero_false T hh).elim
  · exact Or.inl hh
  · exact Or.inr (Or.inl hh)
  · exact Or.inr (Or.inr hh)

theorem triangle_E1_contact (T : TriangleRight F) (h : ECCut.holds F .one) :
    (559 / 1000 : ℝ) < F.l ∧ (21 / 100 : ℝ) < F.b := by
  obtain ⟨-,hz,hx⟩ := h
  have fl : τ ≤ minTriangleArea ![F.E,F.B,F.C,F.X,F.Z] :=
    min_sub F.floor _ ![1,2,3,4,6] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have xx := center_below_ec F 0 hx
  have zz := center_below_ec F 2 hz
  have lo := occupied_two (Or.inl xx) (Or.inl zz) fl
  rw [abs_of_pos (inTri_pos xx), e_b_c_formula] at lo
  have l : (559 / 1000 : ℝ) < F.l := by
    by_contra! hn
    have a := mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr F.bottom_lt.le)
    linarith only [a,lo,triangular_b_cap T]
  have b : (21 / 100 : ℝ) < F.b := by
    have a := mul_le_mul_of_nonneg_right (show 1 - F.l ≤ 441 / 1000 by linarith only [l]) F.bottom_pos.le
    linarith only [a, F.bq_floor]
  exact ⟨l,b⟩

theorem triangle_E2_contact (F : Frame) (h : ECCut.holds F .two) : F.l ≤ 1 - κ * σ := by
  obtain ⟨hy,hz,-⟩ := h
  have fl : τ ≤ minTriangleArea ![F.D,F.E,F.C,F.Y,F.Z] :=
    min_sub F.floor _ ![0,1,3,5,6] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have yy := center_above_ec F 1 hy
  have zz := center_above_ec F 2 hz
  have lo := occupied_two (Or.inl yy) (Or.inl zz) fl
  rw [abs_of_pos (inTri_pos yy), d_e_c_formula] at lo
  linarith only [lo]

theorem triangle_E3_contact (F : Frame) (h : ECCut.holds F .three) : F.l ≤ 1 - γ * σ := by
  obtain ⟨hy,hz,hx⟩ := h
  have fl : τ ≤ minTriangleArea ![F.D,F.E,F.C,F.X,F.Y,F.Z] :=
    min_sub F.floor _ ![0,1,3,4,5,6] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
  have xx := center_above_ec F 0 hx
  have yy := center_above_ec F 1 hy
  have zz := center_above_ec F 2 hz
  have lo := occupied_three (Or.inl xx) (Or.inl yy) (Or.inl zz) fl
  rw [abs_of_pos (inTri_pos xx), d_e_c_formula] at lo
  linarith only [lo]

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
