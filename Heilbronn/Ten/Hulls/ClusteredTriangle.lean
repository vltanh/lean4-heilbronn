module

public import Heilbronn.Common.AreaHull
public import Heilbronn.Nine.Corners.CornerFamilies.SixPoint

/-!
# Clustered triples in an actual triangle

The proof of CLUSTERED_TRIANGLE.md first sends the outer triangle to the
triangle with vertices (0,1), (0,0), (1,0). A point whose occupied fan
has two further points is then constrained by the two-interior-point
area bound. Opposite signs of the two doubled areas at the origin
violate a scalar bound. Equal signs put both points in the explicit
triangle cut out by three area inequalities.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.ClusteredTriangle

open Nine.CornerFamilies

local notation "σ" => ((93 : ℝ) / 1000)
private abbrev A : Point := (0, 1)
private abbrev B : Point := (0, 0)
private abbrev C : Point := (1, 0)

private def b (u h : ℝ) (X : Point) : ℝ := (1 - h) * X.1 + u * X.2
private def c (u h : ℝ) (X : Point) : ℝ := -h * X.1 + u * X.2

private theorem b_sub_c (u h : ℝ) (X : Point) : b u h X - c u h X = X.1 := by
  unfold b c
  ring

private theorem hcornerA (u h : ℝ) (X : Point) : sarea A (u, h) X = b u h X - u := by
  unfold b sarea; ring

private theorem hcornerB (u h : ℝ) (X : Point) : sarea B (u, h) X = c u h X := by
  unfold c sarea; ring

private theorem hcornerCA (X : Point) : sarea C A X = 1 - X.1 - X.2 := by
  unfold sarea; ring

/-- The three actual triangle inequalities on the positive side of BP. -/
private theorem positive_wedge {u h : ℝ} {X : Point} (hX : InTriangle X C A (u, h))
    (hCA : σ ≤ |sarea C A X|) (hAP : σ ≤ |sarea A (u, h) X|)
    (hBP : σ ≤ c u h X) :
    X.1 + X.2 ≤ 1 - σ ∧ u + σ ≤ b u h X ∧ σ ≤ c u h X := by
  rw [abs_of_pos hX.1, hcornerCA] at hCA
  rw [abs_of_pos hX.2.1, hcornerA] at hAP
  exact ⟨by linarith only [hCA], by linarith only [hAP], hBP⟩

private theorem wedge_identity (u h : ℝ) (X : Point) :
    u * (X.1 + X.2) = (u + h) * b u h X + (1 - u - h) * c u h X := by
  unfold b c; ring

private theorem positive_cost {u h : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ u + h) (hw : 0 ≤ 1 - u - h)
    {X : Point} (hx : X.1 + X.2 ≤ 1 - σ) (hb : u + σ ≤ b u h X) (hc : σ ≤ c u h X) :
    σ ≤ u * (1 - u - h - σ) := by
  linarith only [wedge_identity u h X, mul_le_mul_of_nonneg_left hx hu,
    mul_le_mul_of_nonneg_left hb hq, mul_le_mul_of_nonneg_left hc hw]

/-- The two signs together are too expensive for the given sum of the coordinates of P. -/
private theorem opposite_contradiction {u h : ℝ} (hq0 : u + h ≤ 6143 / 20000)
    (hu : σ ≤ u * (1 - u - h - σ)) (hh : σ ≤ h * (1 - u - h - σ)) : False := by
  have key := mul_nonneg (sub_nonneg.mpr hq0)
    (show 0 ≤ 1 - σ - 6143 / 20000 - (u + h) by linarith only [hq0])
  nlinarith only [key, hu, hh]

private def v1 (u h : ℝ) : Point :=
  (u - (u * (1 - u - h - σ) - σ) / (1 - u - h),
    1 - σ - u + (u * (1 - u - h - σ) - σ) / (1 - u - h))

private def v2 (u h : ℝ) : Point :=
  (u + (u * (1 - u - h - σ) - σ) / (u + h),
    1 - σ - u - (u * (1 - u - h - σ) - σ) / (u + h))

private def v3 (u h : ℝ) : Point := (u, h + σ / u)

private theorem wedge_hull {u h : ℝ} (hu : 0 < u) (hq : 0 < u + h) (hw : 0 < 1 - u - h)
    (ht : 0 < u * (1 - u - h - σ) - σ) {X : Point}
    (hx : X.1 + X.2 ≤ 1 - σ) (hb : u + σ ≤ b u h X) (hc : σ ≤ c u h X) :
    X ∈ convexHull ℝ ({v1 u h, v3 u h, v2 u h} : Set Point) := by
  let q := u + h
  let w := 1 - u - h
  let T := u * (1 - u - h - σ) - σ
  have e12 : sarea (v1 u h) (v2 u h) X = T / (q * w) * (X.1 + X.2 - (1 - σ)) := by
    dsimp [v1, v2, q, w, T, sarea]
    field_simp [hq.ne', hw.ne']
    ring
  have e23 : sarea (v2 u h) (v3 u h) X = -T / (u * q) * (c u h X - σ) := by
    dsimp [v2, v3, q, T, sarea, c]
    field_simp [hq.ne', hu.ne']
    ring
  have e31 : sarea (v3 u h) (v1 u h) X = -T / (u * w) * (b u h X - (u + σ)) := by
    dsimp [v3, v1, w, T, sarea, b]
    field_simp [hw.ne', hu.ne']
    ring
  have e13 : sarea (v1 u h) (v3 u h) (v2 u h) = T ^ 2 / (u * q * w) := by
    dsimp [v1, v2, v3, q, w, T, sarea]
    field_simp [hq.ne', hw.ne', hu.ne']
    ring
  have q0 : 0 < q := hq
  have w0 : 0 < w := hw
  have T0 : 0 < T := ht
  apply mem_convexHull_of_sarea (by rw [e13]; positivity)
  · rw [sarea_swap₁₂, e23]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr T0.le) (mul_pos hu q0).le) (sub_nonneg.mpr hc))
  · rw [sarea_swap₁₂, e12]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg T0.le (mul_pos q0 w0).le) (by linarith only [hx]))
  · rw [sarea_swap₁₂, e31]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr T0.le) (mul_pos hu w0).le) (sub_nonneg.mpr hb))

/-- The cubic in the last area comparison lies below its chord between σ and 1/4. -/
private theorem cubic_negative {u : ℝ} (hu : σ ≤ u) (hu' : u ≤ 1 / 4) :
    -u ^ 3 + (1 - 2 * σ) * u ^ 2 + (σ ^ 2 - 2 * σ) * u + σ ^ 2 < 0 := by
  let N := fun x : ℝ => -x ^ 3 + (1 - 2 * σ) * x ^ 2 + (σ ^ 2 - 2 * σ) * x + σ ^ 2
  have e : (1 / 4 - σ) * N u - ((1 / 4 - u) * N σ + (u - σ) * N (1 / 4)) =
      (1 / 4 - σ) * (u - σ) * (u - 1 / 4) * (1 - 2 * σ - u - σ - 1 / 4) := by
    dsimp [N]; ring
  have hc : 0 ≤ 1 - 2 * σ - u - σ - 1 / 4 := by linarith only [hu']
  have key := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4 - σ) (sub_nonneg.mpr hu))
      (sub_nonpos.mpr hu')) hc
  have hle : (1 / 4 - σ) * N u ≤ (1 / 4 - u) * N σ + (u - σ) * N (1 / 4) :=
    sub_nonpos.mp (e ▸ key)
  have hn : (1 / 4 - u) * N σ + (u - σ) * N (1 / 4) < 0 := by
    have hb : N σ < (-1 / 4000 : ℝ) := by norm_num [N]
    have hc : N (1 / 4) < (-1 / 4000 : ℝ) := by norm_num [N]
    have hm1 := mul_le_mul_of_nonneg_left hb.le (sub_nonneg.mpr hu')
    have hm2 := mul_le_mul_of_nonneg_left hc.le (sub_nonneg.mpr hu)
    linarith only [hm1, hm2]
  exact neg_of_mul_neg_right (hle.trans_lt hn) (by norm_num)

/-- The three distinct vertex pairs have absolute area less than the threshold,
when the candidate P is in the narrow support range. -/
private theorem wedgeVertexBounds {u h : ℝ} (hu : σ ≤ u) (hu' : u ≤ 1 / 4) (hh : σ ≤ h)
    (hw : 0 < 1 - u - h) (ht : 0 < u * (1 - u - h - σ) - σ) :
    |sarea A (v1 u h) (v2 u h)| < σ ∧ |sarea A (v1 u h) (v3 u h)| < σ ∧
      |sarea A (v2 u h) (v3 u h)| < σ := by
  let q := u + h
  let w := 1 - u - h
  let T := u * (1 - u - h - σ) - σ
  have u0 : 0 < u := by linarith only [hu]
  have q0 : 0 < q := by dsimp [q]; linarith only [hu, hh]
  have w0 : 0 < w := hw
  have t0 : 0 < T := ht
  have e12 : sarea A (v1 u h) (v2 u h) = σ * T / (q * w) := by
    dsimp [sarea, v1, v2, q, w, T]
    field_simp [q0.ne', w0.ne']
    ring
  have e13 : sarea A (v1 u h) (v3 u h) = -(σ * T / (u * w)) := by
    dsimp [sarea, v1, v3, w, T]
    field_simp [u0.ne', w0.ne']
    ring
  have e23 : sarea A (v2 u h) (v3 u h) = -((u - σ) * T / (u * q)) := by
    dsimp [sarea, v2, v3, q, T]
    field_simp [u0.ne', q0.ne']
    ring
  have hul : T < u * w := by dsimp [T, w]; linarith only [u0]
  have hql : u * w ≤ q * w :=
    mul_le_mul_of_nonneg_right (by dsimp [q]; linarith only [hh]) w0.le
  have l12 : σ * T / (q * w) < σ := by
    rw [div_lt_iff₀ (mul_pos q0 w0)]
    exact mul_lt_mul_of_pos_left (hul.trans_le hql) (by norm_num)
  have l13 : σ * T / (u * w) < σ := by
    rw [div_lt_iff₀ (mul_pos u0 w0)]
    exact mul_lt_mul_of_pos_left hul (by norm_num)
  have l23 : (u - σ) * T / (u * q) < σ := by
    have uS : 0 < u + σ := by linarith only [u0]
    have bpos : 0 < u * (1 - σ) - σ := by
      dsimp [T, w, q] at *
      nlinarith only [t0, mul_pos u0 q0]
    have hqlo : u + σ ≤ q := by dsimp [q]; linarith only [hh]
    have ha : (u * (1 - σ) - σ) / q ≤ (u * (1 - σ) - σ) / (u + σ) :=
      div_le_div_of_nonneg_left bpos.le uS hqlo
    calc
      _ = (u - σ) / u * ((u * (1 - σ) - σ) / q - u) := by
        dsimp [T, w, q]; field_simp [u0.ne', q0.ne']; ring
      _ ≤ (u - σ) / u * ((u * (1 - σ) - σ) / (u + σ) - u) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right ha _) (div_nonneg (sub_nonneg.mpr hu) u0.le)
      _ = (u - σ) * (u * (1 - u - 2 * σ) - σ) / (u * (u + σ)) := by
        field_simp [u0.ne', uS.ne']; ring
      _ < σ := by
        rw [div_lt_iff₀ (mul_pos u0 uS)]
        linarith only [cubic_negative hu hu']
  rw [e12, e13, e23, abs_neg, abs_neg]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hu) t0.le) (mul_pos u0 q0).le)]
  exact ⟨l12, l13, l23⟩

private theorem same_positive {u h : ℝ} {Q R : Point} (hu : σ ≤ u) (hu' : u ≤ 1 / 4)
    (hh : σ ≤ h) (hw : 0 < 1 - u - h)
    (hx : Q.1 + Q.2 ≤ 1 - σ) (hb : u + σ ≤ b u h Q) (hc : σ ≤ c u h Q)
    (hy : R.1 + R.2 ≤ 1 - σ) (hb' : u + σ ≤ b u h R) (hc' : σ ≤ c u h R)
    (harea : σ ≤ |sarea A Q R|) : False := by
  have u0 : 0 < u := by linarith only [hu]
  have q0 : 0 < u + h := by linarith only [hu, hh]
  have ht : 0 ≤ u * (1 - u - h - σ) - σ :=
    sub_nonneg.mpr (positive_cost u0.le q0.le hw.le hx hb hc)
  rcases ht.eq_or_lt with ht | ht
  · have at_vertex (X : Point) (hx : X.1 + X.2 ≤ 1 - σ)
        (hb : u + σ ≤ b u h X) (hc : σ ≤ c u h X) :
        X = v3 u h := by
      have gap : (u + h) * (b u h X - (u + σ)) + (1 - u - h) * (c u h X - σ) ≤ 0 := by
        have hx' := mul_le_mul_of_nonneg_left hx u0.le
        linarith only [hx', wedge_identity u h X, ht]
      have eb : b u h X = u + σ := by
        apply le_antisymm _ hb
        by_contra! hb'
        linarith only [gap, mul_pos q0 (sub_pos.mpr hb'),
          mul_nonneg hw.le (sub_nonneg.mpr hc)]
      have ec : c u h X = σ := by
        apply le_antisymm _ hc
        by_contra! hc'
        linarith only [gap, mul_pos hw (sub_pos.mpr hc'),
          mul_nonneg q0.le (sub_nonneg.mpr hb)]
      have ex : X.1 = u := by linarith only [b_sub_c u h X, eb, ec]
      have ey : X.2 = h + σ / u := by
        unfold c at ec
        rw [ex] at ec
        field_simp [u0.ne']
        linarith only [ec]
      exact Prod.ext ex ey
    rw [at_vertex Q hx hb hc, at_vertex R hy hb' hc', sarea_self₂₃, abs_zero] at harea
    norm_num at harea
  · have hQ := wedge_hull u0 q0 hw ht hx hb hc
    have hR := wedge_hull u0 q0 hw ht hy hb' hc'
    obtain ⟨h12, h13, h23⟩ := wedgeVertexBounds hu hu' hh hw ht
    let cmax := max 0 (max |sarea A (v1 u h) (v2 u h)| (max |sarea A (v1 u h) (v3 u h)|
      |sarea A (v2 u h) (v3 u h)|))
    have hcmax : cmax < σ := by dsimp [cmax]; exact max_lt (by norm_num) (max_lt h12 (max_lt h13 h23))
    have hv (x y : Point) (hx : x ∈ ({v1 u h, v3 u h, v2 u h} : Set Point))
        (hy : y ∈ ({v1 u h, v3 u h, v2 u h} : Set Point)) : |sarea A x y| ≤ cmax := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        (try simp only [sarea_self₂₃, abs_zero]) <;>
        first
        | exact le_max_left _ _
        | exact le_max_of_le_right (le_max_left _ _)
        | exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
        | exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
        | rw [sarea_swap₂₃, abs_neg]
          first
          | exact le_max_of_le_right (le_max_left _ _)
          | exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
          | exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
    have hab : |sarea A Q R| ≤ cmax := by
      apply abs_sarea_le_convexHull hR
      intro r hr
      rw [sarea_swap₂₃ A r Q, abs_neg]
      apply abs_sarea_le_convexHull hQ
      intro q hq
      exact hv r q hr hq
    exact (not_lt_of_ge (harea.trans hab)) hcmax

private def swapPoint (X : Point) : Point := (X.2, X.1)

private theorem sarea_swapPoint (X Y Z : Point) :
    sarea (swapPoint X) (swapPoint Y) (swapPoint Z) = -sarea X Y Z := by
  unfold sarea swapPoint
  ring

private theorem in_swapPoint {X U V W : Point} (h : InTriangle X U V W) :
    InTriangle (swapPoint X) (swapPoint W) (swapPoint V) (swapPoint U) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sarea_swapPoint, sarea_swap₁₂]
    simpa using h.2.1
  · rw [sarea_swapPoint, sarea_swap₁₂]
    simpa using h.1
  · rw [sarea_swapPoint, sarea_swap₁₂]
    simpa using h.2.2

private theorem min_swapPoint (P Q R : Point) :
    minTriangleArea ![A, B, C, swapPoint P, swapPoint Q, swapPoint R] =
      minTriangleArea ![A, B, C, P, Q, R] := by
  let g : SquareSymmetry := ⟨true, false, false⟩
  have he : ![A, B, C, swapPoint P, swapPoint Q, swapPoint R] =
      (g.apply ∘ ![A, B, C, P, Q, R]) ∘ Equiv.swap (0 : Fin 6) 2 := by
    funext i
    fin_cases i <;> rfl
  rw [he, minTriangleArea_comp_perm, SquareSymmetry.minTriangleArea_comp]

private theorem positive_case {u h : ℝ} {Q R : Point} (hP : InTriangle (u, h) A B C)
    (hQ : InTriangle Q C A (u, h)) (hR : InTriangle R C A (u, h))
    (hm : σ / 2 ≤ minTriangleArea ![A, B, C, (u, h), Q, R])
    (hQP : σ ≤ c u h Q) : False := by
  have hu : σ ≤ u := by
    have hu := sarea_ge_of_le_min_of_pos (by norm_num) hm 0 1 3 hP.1
    change 2 * (σ / 2) ≤ sarea A B (u, h) at hu
    have e : sarea A B (u, h) = u := by simp [sarea]
    rw [e] at hu
    linarith only [hu]
  have hh : σ ≤ h := by
    have hh := sarea_ge_of_le_min_of_pos (by norm_num) hm 1 2 3 hP.2.1
    change 2 * (σ / 2) ≤ sarea B C (u, h) at hh
    have e : sarea B C (u, h) = h := by simp [sarea]
    rw [e] at hh
    linarith only [hh]
  have hW : 0 < 1 - u - h := by simpa [hcornerCA] using hP.2.2
  have hb5 : σ / 2 ≤ minTriangleArea ![C, A, (u, h), Q, R] :=
    min_sub' hm _ ![2, 0, 3, 4, 5] ![1, 0, 0, 2, 3, 4] (by decide)
      (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
  have hgamma := two_ccw (by norm_num) hQ hR hb5
  rw [hcornerCA] at hgamma
  change (4 + 2 * Real.sqrt 3) * (2 * (σ / 2)) ≤ 1 - u - h at hgamma
  have hsqrt : (69 / 40 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsum : u + h ≤ 6143 / 20000 := by linarith only [hgamma, hsqrt]
  have hu' : u ≤ 1 / 4 := by linarith only [hh, hsum]
  obtain ⟨hx, hb, hc⟩ := positive_wedge hQ (Nine.OppositeCorners.abs_sarea_ge hm 2 0 4)
    (Nine.OppositeCorners.abs_sarea_ge hm 0 3 4) hQP
  have hr : σ ≤ |c u h R| := by
    rw [← hcornerB]
    exact Nine.OppositeCorners.abs_sarea_ge hm 1 3 5
  rcases le_abs'.mp hr with hRneg | hRpos
  · have hr' : InTriangle (swapPoint R) C A (h, u) := inTri_rot (in_swapPoint hR)
    have m' : σ / 2 ≤ minTriangleArea ![A, B, C, (h, u), swapPoint Q, swapPoint R] := by
      change σ / 2 ≤ minTriangleArea ![A, B, C, swapPoint (u, h), swapPoint Q, swapPoint R]
      rwa [min_swapPoint]
    have ep : c h u (swapPoint R) = -c u h R := by unfold c swapPoint; ring
    obtain ⟨hy, hb', hc'⟩ := positive_wedge hr' (Nine.OppositeCorners.abs_sarea_ge m' 2 0 5)
      (Nine.OppositeCorners.abs_sarea_ge m' 0 3 5) (by rw [ep]; linarith only [hRneg])
    exact opposite_contradiction hsum
      (positive_cost (by linarith only [hu]) (by linarith only [hu, hh]) hW.le hx hb hc)
      (by have e := positive_cost (by linarith only [hh] : 0 ≤ h) (by linarith only [hu, hh])
            (by linarith only [hW]) hy hb' hc'; linarith only [e])
  · obtain ⟨hy, hb', hc'⟩ := positive_wedge hR (Nine.OppositeCorners.abs_sarea_ge hm 2 0 5)
      (Nine.OppositeCorners.abs_sarea_ge hm 0 3 5) hRpos
    exact same_positive hu hu' hh hW hx hb hc hy hb' hc' (Nine.OppositeCorners.abs_sarea_ge hm 0 4 5)

private theorem normalized {P Q R : Point} (hP : InTriangle P A B C)
    (hQ : InTriangle Q C A P) (hR : InTriangle R C A P)
    (hm : σ / 2 ≤ minTriangleArea ![A, B, C, P, Q, R]) : False := by
  obtain ⟨u, h⟩ := P
  have hpq : σ ≤ |c u h Q| := by
    rw [← hcornerB]
    exact Nine.OppositeCorners.abs_sarea_ge hm 1 3 4
  rcases le_abs'.mp hpq with hneg | hpos
  · have hP' : InTriangle (h, u) A B C := in_swapPoint hP
    have hQ' : InTriangle (swapPoint Q) C A (h, u) := inTri_rot (in_swapPoint hQ)
    have hR' : InTriangle (swapPoint R) C A (h, u) := inTri_rot (in_swapPoint hR)
    have hm' : σ / 2 ≤ minTriangleArea ![A, B, C, (h, u), swapPoint Q, swapPoint R] := by
      change σ / 2 ≤ minTriangleArea ![A, B, C, swapPoint (u, h), swapPoint Q, swapPoint R]
      rwa [min_swapPoint]
    have e : c h u (swapPoint Q) = -c u h Q := by unfold c swapPoint; ring
    exact positive_case hP' hQ' hR' hm' (by rw [e]; linarith only [hneg])
  · exact positive_case hP hQ hR hm hpos

private theorem inside_affine_nonzero {U V W X : Point} {a b c d e f : ℝ}
    (hdet : a * d - b * c ≠ 0) (hx : InsideTriangle X U V W) :
    InsideTriangle (affineMap a b c d e f X) (affineMap a b c d e f U)
      (affineMap a b c d e f V) (affineMap a b c d e f W) := by
  let M := affineMap a b c d e f
  have flip {U V W : Point} (hneg : a * d - b * c < 0) (h : InTriangle X U V W) :
      InTriangle (M X) (M U) (M W) (M V) := by
    unfold InTriangle M
    simp only [sarea_affineMap, sarea_swap₁₂ W U X, sarea_swap₁₂ V W X, sarea_swap₁₂ U V X]
    exact ⟨mul_pos_of_neg_of_neg hneg (neg_neg_of_pos h.2.2),
      mul_pos_of_neg_of_neg hneg (neg_neg_of_pos h.2.1),
      mul_pos_of_neg_of_neg hneg (neg_neg_of_pos h.1)⟩
  rcases hdet.lt_or_gt with hd | hd <;> rcases hx with h | h
  · exact Or.inr (flip hd h)
  · exact Or.inl (flip hd h)
  · exact Or.inl (h.affine hd)
  · exact Or.inr (h.affine hd)

/-- The normalized exclusion transported back to a triangle with a chosen
occupied fan on the edge WU. -/
private theorem same_fan_bound {U V W P Q R : Point} (hP : InsideTriangle P U V W)
    (hQ : InsideTriangle Q W U P) (hR : InsideTriangle R W U P) :
    minTriangleArea ![U, V, W, P, Q, R] < σ * triangleArea U V W := by
  by_contra! hm
  let D := sarea U V W
  have hD : D ≠ 0 := by
    rcases hP with h | h
    · exact (inTri_pos h).ne'
    · have hneg := inTri_pos h
      rw [sarea_swap₂₃] at hneg
      exact (neg_pos.mp hneg).ne
  let a := -(V.2 - U.2) / D
  let b := (V.1 - U.1) / D
  let c := -(W.2 - V.2) / D
  let d := (W.1 - V.1) / D
  let e := ((V.2 - U.2) * U.1 - (V.1 - U.1) * U.2) / D
  let f := ((W.2 - V.2) * V.1 - (W.1 - V.1) * V.2) / D
  let M := affineMap a b c d e f
  have map_coord (X : Point) : M X = (sarea U V X / D, sarea V W X / D) := by
    dsimp [M, affineMap, a, b, c, d, e, f, sarea]
    ext <;> simp only <;> field_simp [hD] <;> ring
  have det : a * d - b * c = 1 / D := by
    dsimp [a, b, c, d]
    field_simp [hD]
    dsimp [D, sarea]
    ring
  have hU : M U = A := by
    rw [map_coord, sarea_self₁₃, sarea_cycle U V W, div_self hD, zero_div]
  have hV : M V = B := by rw [map_coord, sarea_self₂₃, sarea_self₁₃, zero_div]
  have hW : M W = C := by rw [map_coord, sarea_self₂₃, div_self hD, zero_div]
  have tra {X U V W : Point} (hx : InsideTriangle X U V W) :
      InsideTriangle (M X) (M U) (M V) (M W) :=
    inside_affine_nonzero (by rw [det]; exact one_div_ne_zero hD) hx
  have hP' := tra hP
  rw [hU, hV, hW] at hP'
  have hP'' : InTriangle (M P) A B C := inside_ccw hP' (by norm_num [sarea])
  have hQ' := tra hQ
  have hR' := tra hR
  rw [hW, hU] at hQ' hR'
  apply normalized hP'' (inside_ccw hQ' hP''.2.2) (inside_ccw hR' hP''.2.2)
  have eq : ![A, B, C, M P, M Q, M R] = M ∘ ![U, V, W, P, Q, R] := by
    funext i
    fin_cases i <;> simp [hU, hV, hW]
  have haeq : σ / 2 = |1 / D| * (σ * triangleArea U V W) := by
    rw [triangleArea_eq, abs_div, abs_one]
    change σ / 2 = 1 / |D| * (σ * (|D| / 2))
    field_simp [abs_ne_zero.mpr hD]
  rw [eq]
  change σ / 2 ≤ minTriangleArea (affineMap a b c d e f ∘ _)
  rw [minTriangleArea_affineMap, det, haeq]
  exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)

/-- A clustered center in one of the three fan triangles gives the bound. -/
private theorem center_bound {U V W P Q R : Point} (hP : InsideTriangle P U V W)
    (hfan : ¬ FanSplit U V W P Q R) :
    minTriangleArea ![U, V, W, P, Q, R] < σ * triangleArea U V W := by
  rcases not_fanSplit hfan with h | h | h
  · have e := same_fan_bound (U := V) (V := W) (W := U) (inside_rot.mp hP) h.1 h.2
    rw [triangleArea_cycle] at e
    exact (min_sub' (le_refl _) _ ![1, 2, 0, 3, 4, 5] ![2, 0, 1, 3, 4, 5] (by decide)
      (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)).trans_lt e
  · have e := same_fan_bound (U := W) (V := U) (W := V) (inside_rot.mp (inside_rot.mp hP)) h.1 h.2
    rw [triangleArea_cycle V W U, triangleArea_cycle U V W] at e
    exact (min_sub' (le_refl _) _ ![2, 0, 1, 3, 4, 5] ![1, 2, 0, 3, 4, 5] (by decide)
      (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)).trans_lt e
  · exact same_fan_bound hP h.1 h.2

/-- A clustered triple of interior points forces a triangle of area less than
93/1000 times the area of the containing triangle. -/
theorem minTriangleArea_lt_of_clustered {U V W X Y Z : Point}
    (hX : InsideTriangle X U V W) (hY : InsideTriangle Y U V W) (hZ : InsideTriangle Z U V W)
    (hclustered : ¬ Distributed U V W X Y Z) :
    minTriangleArea ![U, V, W, X, Y, Z] < (93 / 1000) * triangleArea U V W := by
  by_cases hx : FanSplit U V W X Y Z
  · by_cases hy : FanSplit U V W Y Z X
    · have hz : ¬ FanSplit U V W Z X Y := fun hz => hclustered ⟨hX, hY, hZ, hx, hy, hz⟩
      exact (min_sub' (le_refl _) _ ![0, 1, 2, 5, 3, 4] ![0, 1, 2, 4, 5, 3] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)).trans_lt (center_bound hZ hz)
    · exact (min_sub' (le_refl _) _ ![0, 1, 2, 4, 5, 3] ![0, 1, 2, 5, 3, 4] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)).trans_lt (center_bound hY hy)
  · exact center_bound hX hx

end Heilbronn.Ten.ClusteredTriangle
