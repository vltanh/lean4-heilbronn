module

public import Heilbronn.Geometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The algebraic parameter of the ten-point construction

The two critical points of the defining cubic give the unique real root `g`. The candidate
minimum area `Astar` has both of the formulas in `n10/hand/ATTAINMENT.md`, §1.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten

open Set

/-- The cubic defining the coordinate of the two interior points. -/
def f (x : ℝ) : ℝ := 12 * x ^ 3 - 27 * x ^ 2 + 20 * x - 4

private theorem continuous_f : Continuous f := by unfold f; fun_prop

private theorem deriv_f (x : ℝ) : deriv f x = 2 * (3 * x - 2) * (6 * x - 5) := by
  have h := ((((hasDerivAt_id x).pow 3).const_mul (12 : ℝ)).sub
    (((hasDerivAt_id x).pow 2).const_mul (27 : ℝ))).add
    ((hasDerivAt_id x).const_mul (20 : ℝ))
  calc
    deriv f x = _ := (h.sub_const (4 : ℝ)).deriv
    _ = _ := by simp only [id_eq]; ring

/-- The defining polynomial is strictly increasing up to its first critical point. -/
theorem f_strictMono_left : StrictMonoOn f (Iic (2 / 3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) continuous_f.continuousOn
  intro x hx
  rw [interior_Iic, mem_Iio] at hx
  rw [deriv_f]
  have h := mul_pos_of_neg_of_neg (show 3 * x - 2 < 0 by linarith)
    (show 6 * x - 5 < 0 by linarith)
  linarith

private theorem f_strictAnti_middle : StrictAntiOn f (Icc (2 / 3) (5 / 6)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_f.continuousOn
  intro x hx
  rw [interior_Icc, mem_Ioo] at hx
  rw [deriv_f]
  have h := mul_neg_of_pos_of_neg (show 0 < 3 * x - 2 by linarith [hx.1])
    (show 6 * x - 5 < 0 by linarith [hx.2])
  linarith

private theorem f_strictMono_right : StrictMonoOn f (Ici (5 / 6)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) continuous_f.continuousOn
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  rw [deriv_f]
  have h := mul_pos (show 0 < 3 * x - 2 by linarith) (show 0 < 6 * x - 5 by linarith)
  linarith

private theorem root_exists_between {l h : ℝ} (hlh : l ≤ h) (hl : f l < 0) (hh : 0 < f h) :
    ∃ x, l < x ∧ x < h ∧ f x = 0 := by
  obtain ⟨x, hx, hx0⟩ :=
    intermediate_value_Icc hlh continuous_f.continuousOn (show 0 ∈ Icc (f l) (f h) from
      ⟨hl.le, hh.le⟩)
  have xl : l < x := lt_of_le_of_ne hx.1 (by rintro rfl; rw [hx0] at hl; exact lt_irrefl _ hl)
  have xh : x < h := lt_of_le_of_ne hx.2 (by rintro rfl; rw [hx0] at hh; exact lt_irrefl _ hh)
  exact ⟨x, xl, xh, hx0⟩

/-- The cubic has a zero between the two rational bounds in the construction. -/
theorem exists_root : ∃ x : ℝ, 63 / 200 < x ∧ x < 79 / 250 ∧ f x = 0 :=
  root_exists_between (by norm_num) (by norm_num [f]) (by norm_num [f])

/-- The interior coordinate, the unique real zero of the defining cubic. -/
def g : ℝ := Classical.choose exists_root

theorem g_bounds : 63 / 200 < g ∧ g < 79 / 250 :=
  ⟨(Classical.choose_spec exists_root).1, (Classical.choose_spec exists_root).2.1⟩

theorem g_root : f g = 0 := (Classical.choose_spec exists_root).2.2

theorem g_pos : 0 < g := by linarith [g_bounds.1]

theorem g_lt_third : g < 1 / 3 := by linarith [g_bounds.2]

/-- The defining polynomial has no other real zero. -/
theorem eq_g_of_root {x : ℝ} (hx : f x = 0) : x = g := by
  have hcrit : 0 < f (5 / 6) := by norm_num [f]
  have hx' : x ≤ 2 / 3 := by
    by_contra! h
    by_cases hx6 : x ≤ 5 / 6
    · have hle := f_strictAnti_middle.antitoneOn (show x ∈ Icc (2 / 3) (5 / 6) from
        ⟨h.le, hx6⟩) (show (5 / 6 : ℝ) ∈ Icc (2 / 3) (5 / 6) by norm_num) hx6
      rw [hx] at hle
      exact (not_le_of_gt hcrit) hle
    · have hx6' : 5 / 6 ≤ x := le_of_lt (lt_of_not_ge hx6)
      have hle := f_strictMono_right.monotoneOn (show (5 / 6 : ℝ) ∈ Ici (5 / 6) by simp)
        (show x ∈ Ici (5 / 6) from hx6') hx6'
      rw [hx] at hle
      exact (not_le_of_gt hcrit) hle
  exact f_strictMono_left.injOn hx' (show g ≤ 2 / 3 by linarith [g_lt_third]) (hx.trans g_root.symm)

/-- The smaller boundary coordinate in the ten-point model. -/
def a : ℝ := (1 - g) * (1 - 2 * g)

theorem a_pos : 0 < a := mul_pos (by linarith [g_lt_third]) (by linarith [g_lt_third])

theorem a_lt_one : a < 1 := by
  unfold a
  nlinarith [mul_pos g_pos (show 0 < 1 - g by linarith [g_lt_third]), g_pos]

/-- The minimum triangle area of the ten-point model. -/
def Astar : ℝ := 5 * g ^ 2 / 8 - g ^ 3 / 2

theorem Astar_eq : Astar = (-3 * g ^ 2 + 5 * g - 1) / 6 := by
  unfold Astar
  have h := g_root
  unfold f at h
  linear_combination (-1 / 24 : ℝ) * h

theorem Astar_cubic : 3456 * Astar ^ 3 - 1764 * Astar ^ 2 + 268 * Astar - 9 = 0 := by
  rw [Astar_eq]
  calc
    _ = -f g * (108 * g ^ 3 - 297 * g ^ 2 + 270 * g - 89) / 3 := by unfold f; ring
    _ = 0 := by rw [g_root]; ring

/-- The rational threshold used in the strict exclusion cases is below the candidate area. -/
theorem threshold_lt_Astar : 93 / 2000 < Astar := by
  obtain ⟨x, xl, -, hx⟩ := root_exists_between (l := 789 / 2500) (h := 79 / 250)
    (by norm_num) (by norm_num [f]) (by norm_num [f])
  have hlow : 789 / 2500 < g := by rwa [eq_g_of_root hx] at xl
  have hd := mul_pos (sub_pos.mpr hlow)
    (show 0 < 5 - 3 * (g + 789 / 2500) by linarith [g_lt_third])
  rw [Astar_eq]
  nlinarith [hd]

theorem Astar_pos : 0 < Astar := by linarith [threshold_lt_Astar]

theorem Astar_lt_twentieth : Astar < 1 / 20 := by
  have hd := mul_pos (sub_pos.mpr g_bounds.2)
    (show 0 < 5 - 3 * (g + 79 / 250) by linarith [g_lt_third])
  rw [Astar_eq]
  nlinarith [hd]

/-- A finer lower bound on the doubled candidate area used for corner configurations. -/
theorem fine_threshold_lt_two_Astar : 93073 / 1000000 < 2 * Astar := by
  let r : ℝ := 31561 / 100000
  let c : ℝ := 93073 / 1000000
  have hr : r < g := by
    by_contra! h
    have h' := f_strictMono_left.monotoneOn (show g ≤ 2 / 3 by linarith [g_lt_third])
      (show r ≤ 2 / 3 by norm_num [r]) h
    rw [g_root] at h'
    norm_num [f, r] at h'
  have hfactor : 0 < r * (5 / 4 - g - r) + g * (5 / 4 - g) := by
    have h₁ : 0 < r * (5 / 4 - g - r) := by
      apply mul_pos (by norm_num [r])
      linarith [g_lt_third, show r < 1 / 3 by norm_num [r]]
    have h₂ : 0 < g * (5 / 4 - g) := by
      apply mul_pos g_pos
      linarith [g_lt_third]
    exact add_pos h₁ h₂
  have hrc : c < r ^ 2 * (5 / 4 - r) := by norm_num [r, c]
  unfold Astar
  nlinarith only [hrc, mul_pos (sub_pos.mpr hr) hfactor]

/-- The ten-point model, with indices in the order `A B C D E F G H O P` of the proof. -/
def optimalConfiguration : Fin 10 → Point :=
  ![(0, a), (a, 0), (1 - g / 2, 0), (1, g / 2), (1, 1 - a),
    (1 - a, 1), (g / 2, 1), (0, 1 - g / 2), (g, g), (1 - g, 1 - g)]

end Heilbronn.Ten
