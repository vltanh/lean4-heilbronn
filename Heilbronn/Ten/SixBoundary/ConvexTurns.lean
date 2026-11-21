module

public import Heilbronn.Common.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The quadrant bound for convex turns

This is the quadrant estimate in `NINE_CONVEX_POINTS.md`. The finite
Hölder step is expressed as a cubic product inequality. It applies
both within each quadrant and when the four quadrant estimates are added.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.ConvexTurns

open scoped BigOperators

private theorem cubeRoot_pow (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem cubeRoot_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x * y) ^ (1 / 3 : ℝ) = x ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ) :=
  Real.mul_rpow hx hy

/-- The cubic form of finite Hölder, in which individual inequalities are
combined without needing to choose signs for real roots. -/
theorem cubic_sum_le {n : ℕ} (d x y z : Fin n → ℝ) {s : ℝ} (hs : 0 < s)
    (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (hb : ∀ i, s * d i ^ 3 ≤ x i * y i * z i) :
    s * (∑ i, d i) ^ 3 ≤ (∑ i, x i) * (∑ i, y i) * (∑ i, z i) := by
  have hx0 : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  have hy0 : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => hy i
  have hz0 : 0 ≤ ∑ i, z i := Finset.sum_nonneg fun i _ => hz i
  by_cases hdp : 0 < ∑ i, d i
  · obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hd i)).mp hdp
    have hjp := (mul_pos hs (pow_pos hj 3)).trans_le (hb j)
    have hp₁ : 0 < x j := pos_of_mul_pos_left (pos_of_mul_pos_left hjp (hz j)) (hy j)
    have hp₂ : 0 < y j := pos_of_mul_pos_right (pos_of_mul_pos_left hjp (hz j)) (hx j)
    have hp₃ : 0 < z j := pos_of_mul_pos_right hjp (mul_nonneg (hx j) (hy j))
    let X := ∑ i, x i
    let Y := ∑ i, y i
    let Z := ∑ i, z i
    have hX : 0 < X := hp₁.trans_le (Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ j))
    have hY : 0 < Y := hp₂.trans_le (Finset.single_le_sum (fun i _ => hy i) (Finset.mem_univ j))
    have hZ : 0 < Z := hp₃.trans_le (Finset.single_le_sum (fun i _ => hz i) (Finset.mem_univ j))
    have hXYZ : 0 < X * Y * Z := mul_pos (mul_pos hX hY) hZ
    let q := s / (X * Y * Z)
    have hq : 0 ≤ q := div_nonneg hs.le hXYZ.le
    have hpt (i : Fin n) :
        d i * q ^ (1 / 3 : ℝ) ≤ (1 / 3 : ℝ) * (x i / X) +
          (1 / 3 : ℝ) * (y i / Y) + (1 / 3 : ℝ) * (z i / Z) := by
      have hx' := div_nonneg (hx i) hX.le
      have hy' := div_nonneg (hy i) hY.le
      have hz' := div_nonneg (hz i) hZ.le
      have hdv : q * d i ^ 3 ≤ (x i / X) * (y i / Y) * (z i / Z) := by
        rw [div_mul_div_comm, div_mul_div_comm]
        change s / (X * Y * Z) * d i ^ 3 ≤ x i * y i * z i / (X * Y * Z)
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (hb i) hXYZ.le
      have hr := Real.rpow_le_rpow (mul_nonneg hq (pow_nonneg (hd i) 3)) hdv
        (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have hroot : ((d i) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = d i := by
        rw [one_div]
        exact Real.pow_rpow_inv_natCast (hd i) (by decide : (3 : ℕ) ≠ 0)
      rw [cubeRoot_mul _ _ hq (pow_nonneg (hd i) _),
        hroot,
        cubeRoot_mul _ _ (mul_nonneg hx' hy') hz', cubeRoot_mul _ _ hx' hy'] at hr
      have ham := Real.geom_mean_le_arith_mean3_weighted
        (w₁ := (1 / 3 : ℝ)) (w₂ := (1 / 3 : ℝ)) (w₃ := (1 / 3 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) hx' hy' hz' (by norm_num)
      rw [mul_comm] at hr
      exact hr.trans ham
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hpt i
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div,
      ← Finset.sum_div] at hsum
    change (∑ i, d i) * q ^ (1 / 3 : ℝ) ≤
      (1 / 3 : ℝ) * (X / X) + (1 / 3 : ℝ) * (Y / Y) + (1 / 3 : ℝ) * (Z / Z) at hsum
    rw [div_self hX.ne', div_self hY.ne', div_self hZ.ne'] at hsum
    have he : (∑ i, d i) * q ^ (1 / 3 : ℝ) ≤ 1 := by linarith only [hsum]
    have hpow := pow_le_pow_left₀ (mul_nonneg hdp.le (Real.rpow_nonneg hq _)) he 3
    rw [mul_pow, one_pow, cubeRoot_pow q hq] at hpow
    change s * (∑ i, d i) ^ 3 ≤ X * Y * Z
    apply (div_le_one hXYZ).mp
    convert hpow using 1
    dsimp only [q]
    ring
  · have hd0 : (∑ i, d i) = 0 := le_antisymm (le_of_not_gt hdp)
      (Finset.sum_nonneg fun i _ => hd i)
    rw [hd0]
    exact le_of_eq_of_le (by ring) (mul_nonneg (mul_nonneg hx0 hy0) hz0)

abbrev cross (u v : Point) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The horizontal and vertical trapezoid integrals over a quadrant chain. -/
def travel {n : ℕ} (v : Fin (n + 1) → Point) (d : Fin n → ℝ) (p : Point → ℝ) : ℝ :=
  ∑ i, d i * (p (v i.castSucc) + p (v i.succ)) / 2

/-- Within a quadrant, integrate the per-turn cube-root weights against the
parameter lengths of the interpolated edge chain. -/
theorem quadrant_weighted {n : ℕ} (v : Fin (n + 1) → Point) (d weights : Fin n → ℝ) {s : ℝ}
    (hs : 0 < s) (hd : ∀ i, 0 < d i) (hw : ∀ i, 0 ≤ weights i)
    (hv : ∀ i, 0 ≤ (v i).1 ∧ 0 ≤ (v i).2 ∧ 0 < (v i).1 + (v i).2)
    (hfirst : (v 0).2 = 0) (hlast : (v (Fin.last n)).1 = 0)
    (hc : ∀ i, d i * s * (weights i)^3 ≤ cross (v i.castSucc) (v i.succ)) :
    s * (∑ i, d i * weights i) ^ 3 ≤ 4 * travel v d Prod.fst * travel v d Prod.snd := by
  have hn : n ≠ 0 := by
    rintro rfl
    have hh := hv 0
    have h := hlast
    change (v 0).1 = 0 at h
    linarith only [hh.2.2, hfirst, h]
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let X := travel v d Prod.fst
  let Y := travel v d Prod.snd
  have hx : 0 < X := by
    apply (Finset.sum_pos_iff_of_nonneg (fun j _ => by positivity [(hd j).le, (hv j.castSucc).1,
      (hv j.succ).1])).2
    refine ⟨i, Finset.mem_univ _, ?_⟩
    have hx₀ : 0 < (v i.castSucc).1 := by
      have h := (hv 0).2.2
      change 0 < (v 0).1 + (v 0).2 at h
      have h0 : i.castSucc = 0 := rfl
      rw [h0]
      linarith only [h, hfirst]
    exact div_pos (mul_pos (hd i) (add_pos_of_pos_of_nonneg hx₀ (hv i.succ).1)) (by norm_num)
  have hy : 0 < Y := by
    apply (Finset.sum_pos_iff_of_nonneg (fun j _ => by positivity [(hd j).le, (hv j.castSucc).2.1,
      (hv j.succ).2.1])).2
    let j := Fin.last (n - 1)
    have hN : n - 1 + 1 = n := by omega
    let k : Fin n := j.cast hN
    refine ⟨k, Finset.mem_univ _, ?_⟩
    have hk : k.succ = Fin.last n := by
      apply Fin.ext
      change (n - 1) + 1 = n
      exact hN
    have hy₀ : 0 < (v k.succ).2 := by
      rw [hk]
      linarith only [(hv (Fin.last n)).2.2, hlast]
    exact div_pos (mul_pos (hd k) (add_pos_of_nonneg_of_pos (hv k.castSucc).2.1 hy₀)) (by norm_num)
  let a : ℝ := 1 / X
  let b : ℝ := 1 / Y
  have ha : 0 < a := div_pos one_pos hx
  have hb : 0 < b := div_pos one_pos hy
  let L (w : Point) := a * w.1 + b * w.2
  have hL (j : Fin (n + 1)) : 0 < L (v j) := by
    obtain ⟨hu, hw, hsum⟩ := hv j
    by_cases hp : 0 < (v j).1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha hp) (mul_nonneg hb.le hw)
    · have hq : 0 < (v j).2 := by linarith only [hsum, le_of_not_gt hp]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hu) (mul_pos hb hq)
  let M (j : Fin n) := d j * (L (v j.castSucc) + L (v j.succ)) / 2
  let N (j : Fin n) := cross (v j.castSucc) (v j.succ) / (L (v j.castSucc) * L (v j.succ))
  have hM (j : Fin n) : 0 ≤ M j :=
    (div_pos (mul_pos (hd j) (add_pos (hL _) (hL _))) (by norm_num)).le
  have hN (j : Fin n) : 0 ≤ N j :=
    div_nonneg ((mul_nonneg (mul_pos (hd j) hs).le (pow_nonneg (hw j) 3)).trans (hc j))
      (mul_nonneg (hL _).le (hL _).le)
  have ht (j : Fin n) : a * N j =
      (v j.succ).2 / L (v j.succ) - (v j.castSucc).2 / L (v j.castSucc) := by
    change a * (cross (v j.castSucc) (v j.succ) / (L (v j.castSucc) * L (v j.succ))) = _
    field_simp [(hL j.castSucc).ne', (hL j.succ).ne']
    dsimp [L]
    ring
  have htel {T : Fin (n + 1) → ℝ} : ∑ j : Fin n, (T j.succ - T j.castSucc) =
      T (Fin.last n) - T 0 := by
    rw [Finset.sum_sub_distrib]
    have h := Fin.sum_univ_succ T
    rw [Fin.sum_univ_castSucc T] at h
    linarith only [h]
  have hsumN : ∑ j, N j = X * Y := by
    have hh : a * (∑ j, N j) =
        (v (Fin.last n)).2 / L (v (Fin.last n)) - (v 0).2 / L (v 0) := by
      rw [Finset.mul_sum]
      simp_rw [ht]
      exact htel (T := fun j => (v j).2 / L (v j))
    have hlastpos : 0 < (v (Fin.last n)).2 := by linarith only [(hv (Fin.last n)).2.2, hlast]
    have hlast' : (v (Fin.last n)).2 / L (v (Fin.last n)) = 1 / b := by
      dsimp only [L]
      rw [hlast, mul_zero, zero_add]
      field_simp
    rw [hlast', hfirst, zero_div, sub_zero] at hh
    change (1 / X) * (∑ j, N j) = 1 / (1 / Y) at hh
    field_simp at hh
    linarith only [hh]
  have hsumM : ∑ j, M j = 2 := by
    have hpoint (j : Fin n) : M j = a * (d j * ((v j.castSucc).1 + (v j.succ).1) / 2) +
        b * (d j * ((v j.castSucc).2 + (v j.succ).2) / 2) := by
      dsimp [M, L]
      ring
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change (1 / X) * X + (1 / Y) * Y = 2
    rw [div_mul_cancel₀ _ hx.ne', div_mul_cancel₀ _ hy.ne']
    norm_num
  have hbnd (j : Fin n) : s * (d j * weights j) ^ 3 ≤ M j * M j * N j := by
    let u := v j.castSucc
    let w := v j.succ
    have hAM : L u * L w ≤ ((L u + L w) / 2) ^ 2 := by nlinarith only [sq_nonneg (L u - L w)]
    calc
      s * (d j * weights j) ^ 3 = d j ^ 2 * (d j * s * (weights j)^3) := by ring
      _ ≤ d j ^ 2 * cross u w := mul_le_mul_of_nonneg_left (hc j) (sq_nonneg _)
      _ = d j ^ 2 * (L u * L w) * N j := by
        change _ = d j ^ 2 * (L u * L w) * (cross u w / (L u * L w))
        have hu : L u ≠ 0 := (hL j.castSucc).ne'
        have hw : L w ≠ 0 := (hL j.succ).ne'
        field_simp [hu, hw]
      _ ≤ d j ^ 2 * ((L u + L w) / 2) ^ 2 * N j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAM (sq_nonneg _)) (hN j)
      _ = M j * M j * N j := by dsimp only [M, u, w]; ring
  have hh := cubic_sum_le (fun j => d j * weights j) M M N hs
    (fun j => mul_nonneg (hd j).le (hw j)) hM hM hN hbnd
  rw [hsumM, hsumN] at hh
  change s * (∑ j, d j * weights j) ^ 3 ≤ 4 * X * Y
  nlinarith only [hh]

/-- Within one quadrant, the cubic bound for the sum of the parameter
lengths follows from telescoping the normalized vertical coordinate. -/
theorem quadrant {n : ℕ} (v : Fin (n + 1) → Point) (d : Fin n → ℝ) {s : ℝ}
    (hs : 0 < s) (hd : ∀ i, 0 < d i)
    (hv : ∀ i, 0 ≤ (v i).1 ∧ 0 ≤ (v i).2 ∧ 0 < (v i).1 + (v i).2)
    (hfirst : (v 0).2 = 0) (hlast : (v (Fin.last n)).1 = 0)
    (hc : ∀ i, d i * s ≤ cross (v i.castSucc) (v i.succ)) :
    s * (∑ i, d i) ^ 3 ≤ 4 * travel v d Prod.fst * travel v d Prod.snd := by
  simpa only [one_pow,mul_one] using
    quadrant_weighted v d (fun _ => 1) hs hd (fun _ => zero_le_one) hv hfirst hlast
      (fun i => by simpa only [one_pow,mul_one] using hc i)

end Heilbronn.Ten.SixBoundary.ConvexTurns
