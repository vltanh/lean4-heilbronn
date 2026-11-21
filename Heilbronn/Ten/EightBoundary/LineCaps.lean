module

public import Heilbronn.Ten.EightBoundary.BoundaryBounds
public import Heilbronn.Nine.Hulls.QuadrilateralHull
public import Heilbronn.Nine.TypeII.TypeII.EndpointTriangle

/-!
# Short caps of the interior-point line

The cap bounds from `n10/hand/N8_OP_LINE_CAPS.md`. A cap with one cut-off
boundary vertex uses the two-interior-point triangle inequality. The same-side
two-vertex cap uses the quadrilateral inequality. The two-vertex cap at a
corner is contained in a triangle to which the six-point endpoint theorem
applies.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary

open Heilbronn.Nine.QuadrilateralHull
open Heilbronn.Nine.EightBoundary (octagon)

private def boundaryIndex (i : Fin 8) : Fin 10 := Fin.castLE (by decide) i

private theorem eightConfig_boundaryIndex {a b c d e f g h : ℝ} {O P : Point} (i : Fin 8) :
    eightConfig a b c d e f g h O P (boundaryIndex i) = octagon a b c d e f g h i := by
  fin_cases i <;> rfl

private def earIndices (i : Fin 8) : Fin 5 → Fin 10 :=
  ![boundaryIndex (i - 1), boundaryIndex i, boundaryIndex (i + 1), 8, 9]

private theorem earIndices_inj : ∀ i, Function.Injective (earIndices i) := by
  show ∀ (i : Fin 8) (u v : Fin 5), earIndices i u = earIndices i v → u = v
  decide +kernel

private def earOffset (a b c d e f g h : ℝ) : Fin 8 → ℝ :=
  ![b, a, d, 1 - c, 1 - f, 1 - e, 1 - h, g]

private def earSpan (a b c d e f g h : ℝ) : Fin 8 → ℝ :=
  ![h - a, c - b, c - b, e - d, e - d, f - g, f - g, h - a]

private theorem mem_earOffset (a b c d e f g h : ℝ) (i : Fin 8) :
    earOffset a b c d e f g h i ∈ cornerOffsets a b c d e f g h := by
  fin_cases i <;> simp [earOffset, cornerOffsets]

private theorem mem_earSpan (a b c d e f g h : ℝ) (i : Fin 8) :
    earSpan a b c d e f g h i ∈ sideSpans a b c d e f g h := by
  fin_cases i <;> simp [earSpan, sideSpans]

private theorem ear_sarea (a b c d e f g h : ℝ) (i : Fin 8) :
    let V := octagon a b c d e f g h
    sarea (V (i - 1)) (V i) (V (i + 1)) =
      earOffset a b c d e f g h i * earSpan a b c d e f g h i := by
  fin_cases i <;> norm_num [octagon, sarea, Fin.sub_def, Fin.add_def, earOffset, earSpan] <;> ring

private theorem ear_min {a b c d e f g h : ℝ} {O P : Point}
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P)) (i : Fin 8) :
    let V := octagon a b c d e f g h
    93 / 2000 ≤ minTriangleArea ![V (i - 1), V i, V (i + 1), O, P] := by
  apply min_sub hmin _ (earIndices i) (by decide) (earIndices_inj i)
  intro u
  fin_cases u
  · exact (eightConfig_boundaryIndex (i - 1)).symm
  · exact (eightConfig_boundaryIndex i).symm
  · exact (eightConfig_boundaryIndex (i + 1)).symm
  · rfl
  · rfl

/-- No actual octagon ear can contain both interior points. -/
theorem not_two_in_ear {a b c d e f g h : ℝ} {O P : Point}
    (B : BoundaryBounds a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (i : Fin 8) :
    let V := octagon a b c d e f g h
    InsideTriangle O (V (i - 1)) (V i) (V (i + 1)) →
      InsideTriangle P (V (i - 1)) (V i) (V (i + 1)) → False := by
  let V := octagon a b c d e f g h
  change InsideTriangle O (V (i - 1)) (V i) (V (i + 1)) →
    InsideTriangle P (V (i - 1)) (V i) (V (i + 1)) → False
  intro hO hP
  have hsub := ear_min hmin i
  have hγ := twoInteriorPointLemma _ _ _ _ _ hO hP _ (by norm_num) hsub
  have hspan := B.spans _ (mem_earSpan a b c d e f g h i)
  have hoff := B.offsets _ (mem_earOffset a b c d e f g h i)
  have hprod₀ : 0 ≤ earOffset a b c d e f g h i * earSpan a b c d e f g h i :=
    mul_nonneg (by linarith only [hoff.1]) (by linarith only [hspan.1])
  have hprod : earOffset a b c d e f g h i * earSpan a b c d e f g h i ≤ 31657 / 55000 := by
    calc
      _ ≤ 31657 / 55000 * 1 := mul_le_mul hoff.2 (by linarith only [hspan.2])
        (by linarith only [hspan.1]) (by norm_num)
      _ = _ := mul_one _
  rw [triangleArea_eq, ear_sarea, abs_of_nonneg hprod₀] at hγ
  have hroot : (3 / 2 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith only [hγ, hprod, hroot]

/-- The ear exclusion also applies to membership in the closed triangle, since the
positive area assumption rules out all three edges for either point. -/
theorem not_two_in_closed_ear {a b c d e f g h : ℝ} {O P : Point}
    (B : BoundaryBounds a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (i : Fin 8) :
    let V := octagon a b c d e f g h
    O ∈ convexHull ℝ ({V (i - 1), V i, V (i + 1)} : Set Point) →
      P ∈ convexHull ℝ ({V (i - 1), V i, V (i + 1)} : Set Point) → False := by
  let V := octagon a b c d e f g h
  change O ∈ convexHull ℝ ({V (i - 1), V i, V (i + 1)} : Set Point) →
    P ∈ convexHull ℝ ({V (i - 1), V i, V (i + 1)} : Set Point) → False
  intro hO hP
  have hτ : 0 ≤ sarea (V (i - 1)) (V i) (V (i + 1)) := by
    rw [ear_sarea]
    have hspan := B.spans _ (mem_earSpan a b c d e f g h i)
    have hoff := B.offsets _ (mem_earOffset a b c d e f g h i)
    exact mul_nonneg (by linarith only [hoff.1]) (by linarith only [hspan.1])
  have harea := ear_min hmin i
  have hpos : 0 < minTriangleArea ![V (i - 1), V i, V (i + 1), O, P] :=
    lt_of_lt_of_le (by norm_num) harea
  obtain ⟨o₁, o₂, o₃, -⟩ := sarea_nonneg_of_mem_convexHull hτ hO
  obtain ⟨p₁, p₂, p₃, -⟩ := sarea_nonneg_of_mem_convexHull hτ hP
  exact not_two_in_ear B hmin i
    (Or.inl ⟨lt_of_le_of_ne o₃ (sarea_ne_zero_of_min_pos hpos 0 1 3).symm,
      lt_of_le_of_ne o₁ (sarea_ne_zero_of_min_pos hpos 1 2 3).symm,
      lt_of_le_of_ne o₂ (sarea_ne_zero_of_min_pos hpos 2 0 3).symm⟩)
    (Or.inl ⟨lt_of_le_of_ne p₃ (sarea_ne_zero_of_min_pos hpos 0 1 4).symm,
      lt_of_le_of_ne p₁ (sarea_ne_zero_of_min_pos hpos 1 2 4).symm,
      lt_of_le_of_ne p₂ (sarea_ne_zero_of_min_pos hpos 2 0 4).symm⟩)

private theorem same_side_scalar_lt {T : ℝ} (hT : 0 < T) (hT' : T < 1) :
    1 + T + boundaryThreshold - boundaryThreshold / T -
      4 * boundaryThreshold / (1 - T) < 8 * boundaryThreshold := by
  have hD : 0 < 1 - T := sub_pos.mpr hT'
  let z := T - 1 / 2
  have hfactor : 0 ≤ z ^ 2 * (z + 1 / 2) :=
    mul_nonneg (sq_nonneg _) (by dsimp [z]; linarith)
  have hpoly : 0 < T ^ 3 - 7 * boundaryThreshold * T ^ 2 +
      (10 * boundaryThreshold - 1) * T + boundaryThreshold := by
    dsimp [z] at hfactor
    dsimp [boundaryThreshold]
    nlinarith only [hfactor, sq_nonneg (T - 1 / 2 + 29 / 698)]
  have he :
      (8 * boundaryThreshold -
        (1 + T + boundaryThreshold - boundaryThreshold / T -
          4 * boundaryThreshold / (1 - T))) * (T * (1 - T)) =
        T ^ 3 - 7 * boundaryThreshold * T ^ 2 +
          (10 * boundaryThreshold - 1) * T + boundaryThreshold := by
    field_simp [hT.ne', hD.ne']
    ring
  rw [← he] at hpoly
  exact sub_pos.mp (pos_of_mul_pos_left hpoly (mul_nonneg hT.le hD.le))

/-- The doubled area of the left same-side cap ABGH is smaller than
eight times the doubled area threshold. -/
theorem same_side_cap_area_lt {a b c d e f g h : ℝ}
    (B : BoundaryBounds a b c d e f g h) :
    2 * quadArea (0, a) (b, 0) (g, 1) (0, h) < 8 * boundaryThreshold := by
  obtain ⟨ha, hL, hh, hb, hJ, hc, hd, hR, he, hg, hT, hf⟩ := B.anchors
  let s := boundaryThreshold
  let X := c - b
  let Y := f - g
  let R := e - d
  have hX : 0 < X := sub_pos.mpr hJ
  have hY : 0 < Y := sub_pos.mpr hT
  have hR₀ : 0 < R := sub_pos.mpr hR
  have hs : 0 < s := by norm_num [s]
  have ha' : s / X ≤ a := (div_le_iff₀ hX).2 B.ears.t2
  have hb' : s / X ≤ d := (div_le_iff₀ hX).2 B.ears.t3
  have he' : s / Y ≤ 1 - e := (div_le_iff₀ hY).2 B.ears.t6
  have hh' : s / Y ≤ 1 - h := (div_le_iff₀ hY).2 B.ears.t7
  let T := 1 - s / X - s / Y
  have hRT : R ≤ T := by dsimp [R, T]; linarith only [hb', he']
  have hT₀ : 0 < T := hR₀.trans_le hRT
  have hT₁ : T < 1 := by dsimp [T]; linarith only [div_pos hs hX, div_pos hs hY]
  have hc' : s / T ≤ 1 - c := (div_le_iff₀ hT₀).2 <|
    B.ears.t4.trans (mul_le_mul_of_nonneg_left hRT (sub_nonneg.mpr hc.le))
  have hf' : s / T ≤ 1 - f := (div_le_iff₀ hT₀).2 <|
    B.ears.t5.trans (mul_le_mul_of_nonneg_left hRT (sub_nonneg.mpr hf.le))
  have hb'' : b ≤ 1 - X - s / T := by dsimp [X]; linarith only [hc']
  have hg'' : g ≤ 1 - Y - s / T := by dsimp [Y]; linarith only [hf']
  have hp := mul_le_mul hb'' (show 1 - a ≤ 1 - s / X by linarith)
    (show 0 ≤ 1 - a by linarith) (hb.le.trans hb'')
  have hq := mul_le_mul hg'' (show h ≤ 1 - s / Y by linarith) (by linarith : 0 ≤ h)
    (hg.le.trans hg'')
  have heW : 2 * quadArea (0, a) (b, 0) (g, 1) (0, h) = b * (1 - a) + g * h := by
    unfold quadArea sarea
    ring
  have hcalc :
      (1 - X - s / T) * (1 - s / X) + (1 - Y - s / T) * (1 - s / Y) =
        1 + T - X - Y + s - s / T := by
    have ht' : (s / T) * (1 - s / X - s / Y) = s := div_mul_cancel₀ _ hT₀.ne'
    have hx' : s / X * X = s := div_mul_cancel₀ _ hX.ne'
    have hy' : s / Y * Y = s := div_mul_cancel₀ _ hY.ne'
    change _ = 1 + (1 - s / X - s / Y) - X - Y + s - s / T
    nlinarith only [ht', hx', hy']
  have ham_identity : ((1 - T) * (X + Y) - 4 * s) * (X * Y) = s * (X - Y) ^ 2 := by
    dsimp only [T]
    field_simp [hX.ne', hY.ne']
    ring
  have ham : 4 * s / (1 - T) ≤ X + Y := by
    apply (div_le_iff₀ (sub_pos.mpr hT₁)).2
    have ham_nonneg := mul_nonneg hs.le (sq_nonneg (X - Y))
    rw [← ham_identity] at ham_nonneg
    have hh := nonneg_of_mul_nonneg_left ham_nonneg (mul_pos hX hY)
    nlinarith only [hh]
  calc
    2 * quadArea (0, a) (b, 0) (g, 1) (0, h) = b * (1 - a) + g * h := heW
    _ ≤ 1 + T - X - Y + s - s / T := hcalc ▸ add_le_add hp hq
    _ ≤ 1 + T + s - s / T - 4 * s / (1 - T) := by linarith only [ham]
    _ < 8 * boundaryThreshold := same_side_scalar_lt hT₀ hT₁

private theorem left_cap_convex {a b c d e f g h : ℝ} (hA : EightAnchors a b c d e f g h) :
    ConvexQuad (0, a) (b, 0) (g, 1) (0, h) := by
  obtain ⟨ha, hL, hh, hb, hJ, hc, hd, hR, he, hg, hT, hf⟩ := hA
  have hh₀ : 0 < h := ha.trans hL
  have ha₁ : a < 1 := hL.trans hh
  change 0 < sarea (0, a) (b, 0) (g, 1) ∧ 0 < sarea (b, 0) (g, 1) (0, h) ∧
    0 < sarea (g, 1) (0, h) (0, a) ∧ 0 < sarea (0, h) (0, a) (b, 0)
  simp only [sarea]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [mul_pos hb (sub_pos.mpr ha₁), mul_pos ha hg]
  · nlinarith only [mul_pos hb (sub_pos.mpr hh), mul_pos hg hh₀]
  · nlinarith only [mul_pos hg (sub_pos.mpr hL)]
  · nlinarith only [mul_pos hb (sub_pos.mpr hL)]

/-- The quadrilateral at the left side cannot contain both interior points. -/
theorem not_two_in_same_side_cap {a b c d e f g h : ℝ} {O P : Point}
    (B : BoundaryBounds a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (hO : InClosedQuad O (0, a) (b, 0) (g, 1) (0, h))
    (hP : InClosedQuad P (0, a) (b, 0) (g, 1) (0, h)) : False := by
  have hsub : 93 / 2000 ≤ minTriangleArea ![(0, a), (b, 0), (g, 1), (0, h), O, P] :=
    min_sub hmin _ ![0, 1, 6, 7, 8, 9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  have hγ := (minTriangleArea_six_le_quadArea_div_eight (left_cap_convex B.anchors) hO hP).1
  have hW := same_side_cap_area_lt B
  dsimp [boundaryThreshold] at hW
  linarith only [hsub, hγ, hW]

private theorem upperLeft_area_le {a b c d e f g h : ℝ}
    (B : BoundaryBounds a b c d e f g h) :
    triangleArea (0, a) (f, 1) (0, 1) ≤ (1 - boundaryThreshold) ^ 2 / 2 := by
  obtain ⟨ha, hL, hh, hb, hJ, hc, hd, hR, he, hg, hT, hf⟩ := B.anchors
  have ha' := (B.offsets a (by simp [cornerOffsets])).1
  have hf' := (B.offsets (1 - f) (by simp [cornerOffsets])).1
  have hl : sarea (0, a) (f, 1) (0, 1) = f * (1 - a) := by simp [sarea]
  have hf₀ : 0 ≤ f := (hg.trans hT).le
  have ha₀ : 0 ≤ 1 - a := sub_nonneg.mpr ((hL.trans hh).le)
  rw [triangleArea_eq, hl, abs_of_nonneg (mul_nonneg hf₀ ha₀)]
  have hp : f * (1 - a) ≤ (1 - boundaryThreshold) ^ 2 := by
    rw [sq]
    dsimp [boundaryThreshold]
    exact mul_le_mul (by linarith only [hf']) (by linarith only [ha']) ha₀ (by norm_num)
  exact div_le_div_of_nonneg_right hp (by norm_num)

private theorem upperLeft_cap_subset {a b c d e f g h : ℝ}
    (hAnchors : EightAnchors a b c d e f g h) :
    ({(f, 1), (g, 1), (0, h), (0, a)} : Set Point) ⊆
      convexHull ℝ ({(0, a), (f, 1), (0, 1)} : Set Point) := by
  let K : Set Point := convexHull ℝ ({(0, a), (f, 1), (0, 1)} : Set Point)
  have hA : (0, a) ∈ K := subset_convexHull ℝ _ (by simp)
  have hF : (f, 1) ∈ K := subset_convexHull ℝ _ (by simp)
  have hCorner : (0, 1) ∈ K := subset_convexHull ℝ _ (by simp)
  obtain ⟨ha, hL, hh, hb, hJ, hc, hd, hR, he, hg, hT, hf⟩ := hAnchors
  have hcv : Convex ℝ K := convex_convexHull ℝ _
  have ha₁ : a < 1 := hL.trans hh
  have hf₀ : 0 < f := hg.trans hT
  have hH : (0, h) ∈ K := by
    have hm : AffineMap.lineMap ((0, a) : Point) (0, 1) ((h - a) / (1 - a)) ∈ K :=
      hcv.lineMap_mem hA hCorner ⟨div_nonneg (sub_nonneg.mpr hL.le) (sub_nonneg.mpr ha₁.le),
        (div_le_iff₀ (sub_pos.mpr ha₁)).2 (by linarith)⟩
    have heq : AffineMap.lineMap ((0, a) : Point) (0, 1) ((h - a) / (1 - a)) = (0, h) := by
      ext <;> simp [AffineMap.lineMap_apply]
      field_simp
      ring
    rwa [heq] at hm
  have hG : (g, 1) ∈ K := by
    have hm : AffineMap.lineMap ((0, 1) : Point) (f, 1) (g / f) ∈ K :=
      hcv.lineMap_mem hCorner hF ⟨div_nonneg hg.le hf₀.le,
        (div_le_iff₀ hf₀).2 (by linarith)⟩
    have heq : AffineMap.lineMap ((0, 1) : Point) (f, 1) (g / f) = (g, 1) := by
      ext <;> simp [AffineMap.lineMap_apply]
      field_simp
    rwa [heq] at hm
  intro P hP
  simp at hP
  rcases hP with rfl | rfl | rfl | rfl
  exacts [hF, hG, hH, hA]

/-- The virtual upper-left corner triangle containing four actual contacts
cannot contain both interior points. -/
theorem not_two_in_upperLeft_corner_triangle {a b c d e f g h : ℝ} {O P : Point}
    (B : BoundaryBounds a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (hO : O ∈ convexHull ℝ ({(0, a), (f, 1), (0, 1)} : Set Point))
    (hP : P ∈ convexHull ℝ ({(0, a), (f, 1), (0, 1)} : Set Point)) : False := by
  have hH := upperLeft_cap_subset B.anchors (show (0, h) ∈
    ({(f, 1), (g, 1), (0, h), (0, a)} : Set Point) by simp)
  have hG := upperLeft_cap_subset B.anchors (show (g, 1) ∈
    ({(f, 1), (g, 1), (0, h), (0, a)} : Set Point) by simp)
  obtain ⟨ha, hL, hh, hb, hJ, hc, hd, hR, he, hg, hT, hf⟩ := B.anchors
  have hpos : 0 < sarea (0, a) (f, 1) (0, 1) := by
    simpa [sarea] using mul_pos (hg.trans hT) (sub_pos.mpr (hL.trans hh))
  have hsub : 93 / 2000 ≤ minTriangleArea ![(0, a), (f, 1), (0, h), (g, 1), O, P] :=
    min_sub hmin _ ![0, 5, 7, 6, 8, 9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl)
  have hW := upperLeft_area_le B
  dsimp [boundaryThreshold] at hW
  rcases Heilbronn.Nine.TypeII.sixPoint_pos hpos hH hG hO hP with h | h
  · linarith only [hsub, h,
      mul_le_mul_of_nonneg_left hW (by norm_num : (0 : ℝ) ≤ 7 / 64)]
  · have hr : (559 / 250 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hΓ := mul_le_mul_of_nonneg_left hsub Heilbronn.Nine.TypeII.Γsix_pos.le
    unfold Heilbronn.Nine.TypeII.Γsix at hΓ h
    linarith only [hW, h, hΓ, hr]

/-- The quadrilateral of the four upper-left contacts cannot contain both
interior points. -/
theorem not_two_in_corner_cap {a b c d e f g h : ℝ} {O P : Point}
    (B : BoundaryBounds a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (hO : O ∈ convexHull ℝ ({(f, 1), (g, 1), (0, h), (0, a)} : Set Point))
    (hP : P ∈ convexHull ℝ ({(f, 1), (g, 1), (0, h), (0, a)} : Set Point)) : False := by
  have hsub := convexHull_min (upperLeft_cap_subset B.anchors)
    (convex_convexHull ℝ ({(0, a), (f, 1), (0, 1)} : Set Point))
  exact not_two_in_upperLeft_corner_triangle B hmin (hsub hO) (hsub hP)

end Heilbronn.Ten.EightBoundary
