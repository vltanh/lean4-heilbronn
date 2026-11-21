module

public import Heilbronn.Ten.OneCorner.Setting
public import Heilbronn.Ten.SixBoundary.SidePair
import Heilbronn.Nine.C1.ZeroLower

/-!
# Side-cap pairs at one corner

A larger bottom intercept identifies the outer member of a side pair.
The resulting support triangle puts the other member in cell I, in the
counterclockwise order `D,O` for the actual endpoints. The same
argument gives the containment needed when three points occupy one cap.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner

open Nine.SixBoundary (transpose triangleArea_transpose)
open Nine.QuadrilateralHull (InQuad)

local notation "s" => (93 / 1000 : ℝ)

theorem anchors_transpose {h c d f : ℝ} (hA : C1Anchors h c d f) :
    C1Anchors c h f d := by
  obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := hA
  exact ⟨hf, hfc, hc, hd, hdh, hh⟩

theorem unitSquare_transpose {P : Point} (hP : P ∈ unitSquare) : transpose P ∈ unitSquare :=
  ⟨hP.2.2.1, hP.2.2.2, hP.1, hP.2.1⟩

/-- The diagonal symmetry exchanges the exterior side caps. -/
def Cell.transpose : Cell → Cell
  | .right => .left
  | .left => .right
  | k => k

theorem Cell.transpose_transpose (k : Cell) : k.transpose.transpose = k := by cases k <;> rfl

/-- Anchor relabelling for transposing a one-corner configuration. -/
def anchorSwap : Equiv.Perm (Fin 10) := Equiv.swap 1 4 * Equiv.swap 2 3

theorem config_transpose (h c d f : ℝ) (X : Fin 5 → Point) :
    config c h f d (transpose ∘ X) = transpose ∘ (config h c d f X ∘ anchorSwap) := by
  funext i
  fin_cases i <;> rfl

theorem minTriangleArea_transpose (h c d f : ℝ) (X : Fin 5 → Point) :
    minTriangleArea (config c h f d (transpose ∘ X)) = minTriangleArea (config h c d f X) := by
  rw [config_transpose, minTriangleArea_comp_of_area _ _ triangleArea_transpose,
    minTriangleArea_comp_perm]

theorem inCell_transpose {h c d f : ℝ} {P : Point} {k : Cell} (hP : InCell h c d f P k) :
    InCell c h f d (transpose P) k.transpose := by
  cases k <;> simp only [InCell, Cell.transpose, InQuad, InTriangle,
    Nine.SixBoundary.transpose, sarea] at hP ⊢
  all_goals
    first
    | obtain ⟨h₁, h₂, h₃, h₄⟩ := hP
      exact ⟨by linarith only [h₁,h₂,h₃,h₄], by linarith only [h₁,h₂,h₃,h₄],
        by linarith only [h₁,h₂,h₃,h₄], by linarith only [h₁,h₂,h₃,h₄]⟩
    | obtain ⟨h₁, h₂, h₃⟩ := hP
      exact ⟨by linarith only [h₁,h₂,h₃], by linarith only [h₁,h₂,h₃],
        by linarith only [h₁,h₂,h₃]⟩
    | linarith only [hP]

theorem cellCount_transpose (h c d f : ℝ) (X : Fin 5 → Point) (k : Cell) :
    cellCount c h f d (transpose ∘ X) k.transpose = cellCount h c d f X k := by
  have he : cellLabels c h f d (transpose ∘ X) k.transpose = cellLabels h c d f X k := by
    ext i
    simp only [mem_cellLabels]
    constructor
    · intro hp
      have ht := inCell_transpose hp
      rw [Cell.transpose_transpose] at ht
      exact ht
    · exact inCell_transpose
  exact congrArg Finset.card he

section
variable {h c d f : ℝ} {X : Fin 5 → Point}

/-- The virtual right cap contains all its points, including those on the outer square edges. -/
theorem right_cap_mem {P : Point} (hA : C1Anchors h c d f) (hP : P ∈ unitSquare)
    (hp : InCell h c d f P .right) : P ∈ convexHull ℝ ({(1,d), (c,0), (1,0)} : Set Point) := by
  obtain ⟨hd, _, _, _, _, hc⟩ := hA
  change sarea (c,0) (1,d) P < 0 at hp
  apply mem_convexHull_of_sarea
  · unfold sarea
    nlinarith only [mul_pos hd (sub_pos.mpr hc)]
  · unfold sarea
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc.le) hP.2.2.1]
  · unfold sarea
    nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hP.2.1)]
  · rw [sarea_swap₁₂ (c,0) (1,d)]
    linarith only [hp]

/-- The virtual left cap contains all its points in the closed square. -/
theorem left_cap_mem {P : Point} (hA : C1Anchors h c d f) (hP : P ∈ unitSquare)
    (hp : InCell h c d f P .left) : P ∈ convexHull ℝ ({(0,h), (f,1), (0,1)} : Set Point) := by
  obtain ⟨_, _, hh, hf, _, _⟩ := hA
  change sarea (f,1) (0,h) P < 0 at hp
  apply mem_convexHull_of_sarea
  · unfold sarea
    nlinarith only [mul_pos hf (sub_pos.mpr hh)]
  · unfold sarea
    nlinarith only [mul_nonneg hf.le (sub_nonneg.mpr hP.2.2.2)]
  · unfold sarea
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh.le) hP.1]
  · rw [sarea_swap₁₂ (f,1) (0,h)]
    linarith only [hp]

/-- The virtual top cap also uses closed square edges. -/
theorem top_cap_mem {P : Point} (hA : C1Anchors h c d f) (hP : P ∈ unitSquare)
    (hp : InCell h c d f P .top) : P ∈ convexHull ℝ ({(1,d), (f,1), (1,1)} : Set Point) :=
  Nine.C1ZeroLower.top_mem_hull hA hP hp

/-- An injective selection of anchors and free points inherits the minimum area. -/
theorem min_selected {m n : ℕ} {t : ℝ} (hmn : 3 ≤ m + n)
    (hmin : t ≤ minTriangleArea (config h c d f X)) (A : Fin m → Fin 5) (U : Fin n → Fin 5)
    (hA : Function.Injective A) (hU : Function.Injective U) (Q : Fin (m+n) → Point)
    (hQ : ∀ i, Q i = config h c d f X (Fin.append (Fin.castAdd 5 ∘ A) (freeIndex ∘ U) i)) :
    t ≤ minTriangleArea Q := by
  refine min_sub hmin Q _ hmn (Fin.append_injective_iff.mpr ⟨?_, ?_, ?_⟩) hQ
  · intro i j hij
    apply hA
    have hv : (A i).val = (A j).val := congrArg (fun k : Fin 10 => k.val) hij
    exact Fin.ext hv
  · intro i j hij
    apply hU
    have hv := congrArg Fin.val hij
    change 5 + (U i).val = 5 + (U j).val at hv
    exact Fin.ext (by omega)
  · intro i j hij
    have hv := congrArg Fin.val hij
    change (A i).val = 5 + (U j).val at hv
    omega

/-- The anchor and free labels are disjoint. -/
theorem anchor_ne_free (j : Fin 10) (hj : j.val < 5) (i : Fin 5) : j ≠ freeIndex i := by
  intro h
  have hv := congrArg Fin.val h
  change j.val = 5 + i.val at hv
  omega

/-- Selecting free labels preserves distinctness. -/
theorem freeIndex_ne {i j : Fin 5} (hij : i ≠ j) : freeIndex i ≠ freeIndex j := by
  intro h
  have hv := congrArg Fin.val h
  change 5 + i.val = 5 + j.val at hv
  exact hij (Fin.ext (by omega))

/-- A positive orientation converts the minimum area to a signed clearance. -/
theorem signed_clearance {n : ℕ} {P : Fin n → Point}
    (hmin : 93 / 2000 ≤ minTriangleArea P)
    (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hpos : 0 < sarea (P i) (P j) (P k)) : s ≤ sarea (P i) (P j) (P k) := by
  have h := two_le_abs (area_of_le_min hmin i j k hij hjk hik)
  rw [abs_of_pos hpos] at h
  linarith only [h]

/-- Both single-contact coordinates are between the doubled clearance and its complement. -/
theorem exterior_anchor_bounds (hA : C1Anchors h c d f)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X)) :
    s ≤ d ∧ s ≤ f ∧ d ≤ 1 - s ∧ f ≤ 1 - s := by
  obtain ⟨hd, hdh, hh, hf, hfc, hc⟩ := hA
  have hOCD : s ≤ sarea (0,0) (c,0) (1,d) :=
    signed_clearance hmin 0 1 2 (by decide) (by decide) (by decide) (by
      change 0 < sarea (0,0) (c,0) (1,d)
      unfold sarea
      nlinarith only [mul_pos (hf.trans_le hfc) hd])
  have hOFH : s ≤ sarea (0,0) (f,1) (0,h) :=
    signed_clearance hmin 0 3 4 (by decide) (by decide) (by decide) (by
      change 0 < sarea (0,0) (f,1) (0,h)
      unfold sarea
      nlinarith only [mul_pos hf (hd.trans_le hdh)])
  have hCDF : s ≤ sarea (c,0) (1,d) (f,1) :=
    signed_clearance hmin 1 2 3 (by decide) (by decide) (by decide) (by
      change 0 < sarea (c,0) (1,d) (f,1)
      unfold sarea
      nlinarith only [hc, mul_nonneg hd.le (sub_nonneg.mpr hfc)])
  have hDFH : s ≤ sarea (1,d) (f,1) (0,h) :=
    signed_clearance hmin 2 3 4 (by decide) (by decide) (by decide) (by
      change 0 < sarea (1,d) (f,1) (0,h)
      unfold sarea
      nlinarith only [hh, mul_nonneg hf.le (sub_nonneg.mpr hdh)])
  unfold sarea at hOCD hOFH hCDF hDFH
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [hOCD, mul_nonneg hd.le (sub_nonneg.mpr hc.le)]
  · nlinarith only [hOFH, mul_nonneg hf.le (sub_nonneg.mpr hh.le)]
  · nlinarith only [hDFH, mul_nonneg (sub_nonneg.mpr (hfc.trans hc.le)) (sub_nonneg.mpr hdh)]
  · nlinarith only [hCDF, mul_nonneg (sub_nonneg.mpr (hdh.trans hh.le)) (sub_nonneg.mpr hfc)]

/-- A right-cap point lies below both the right contact and the line from
the occupied corner to that contact. -/
theorem right_point_coordinates {P : Point} (hA : C1Anchors h c d f)
    (hP : P ∈ unitSquare) (hp : InCell h c d f P .right) :
    P.2 < d ∧ sarea (0,0) (1,d) P < 0 := by
  obtain ⟨hd, _, _, hf, hfc, hc⟩ := hA
  have hce : (1-c) * P.2 < d * (P.1-c) := by simpa [InCell, sarea] using hp
  have hce' := hce.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right hP.2.1 c) hd.le)
  have hy : P.2 < d :=
    lt_of_mul_lt_mul_left (by simpa only [mul_comm d (1-c)] using hce') (sub_nonneg.mpr hc.le)
  refine ⟨hy, ?_⟩
  unfold sarea
  nlinarith only [hce, mul_nonneg (hf.trans_le hfc).le (sub_nonneg.mpr hy.le)]

/-- The side-cap triangle with the right and bottom contacts has positive clearance. -/
theorem right_point_signed
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    (i : Fin 5) (hi : InCell h c d f (X i) .right) :
    s ≤ sarea (1,d) (c,0) (X i) := by
  have hu : 0 < sarea (1,d) (c,0) (X i) := by
    rw [sarea_swap₁₂ (c,0) (1,d)]
    exact neg_pos.mpr hi
  have hs := signed_clearance hmin 2 1 (freeIndex i) (by decide)
    (anchor_ne_free _ (by decide) _) (anchor_ne_free _ (by decide) _) (by
      rw [config_freeIndex]
      exact hu)
  rw [config_freeIndex] at hs
  exact hs

/-- An occupied right cap constrains the outer intercept and the side contact. -/
theorem right_cap_support (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    (i : Fin 5) (hi : InCell h c d f (X i) .right) :
    s ≤ c * d * ((X i).1 - c) ∧ s ≤ d * c * (1-c) ∧ 4*s ≤ d := by
  have hc' := right_point_signed hmin i hi
  have hy := (coord_clearance hA hX hmin i).2
  obtain ⟨hd, _, _, hf, hfc, hc⟩ := hA
  have hc0 := hf.trans_le hfc
  unfold sarea at hc'
  have hu : s ≤ c * d * ((X i).1 - c) := by
    nlinarith only [mul_le_mul_of_nonneg_right hc' hc0.le,
      mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hc.le)]
  have hv : s ≤ d * c * (1-c) := by
    nlinarith only [hu, mul_le_mul_of_nonneg_left (sub_le_sub_right (hX i).2.1 c)
      (mul_nonneg hd.le hc0.le)]
  exact ⟨hu, hv, by nlinarith only [hv, mul_nonneg hd.le (sq_nonneg (c-1/2))]⟩

/-- The corresponding support restrictions for an occupied left cap. -/
theorem left_cap_support (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    (i : Fin 5) (hi : InCell h c d f (X i) .left) :
    s ≤ h * f * ((X i).2 - h) ∧ s ≤ f * h * (1-h) ∧ 4*s ≤ f := by
  have hm : 93 / 2000 ≤ minTriangleArea (config c h f d (transpose ∘ X)) := by
    rw [minTriangleArea_transpose]
    exact hmin
  exact right_cap_support (anchors_transpose hA) (fun j => unitSquare_transpose (hX j))
    hm i (inCell_transpose hi)

private theorem right_line_nonzero
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {i j : Fin 5} (hij : i ≠ j) : sarea (1,d) (X i) (X j) ≠ 0 := by
  have hs := sarea_ne_zero_of_min_pos ((by norm_num : (0 : ℝ) < 93 / 2000).trans_le hmin)
    2 (freeIndex i) (freeIndex j) (anchor_ne_free _ (by decide) _) (freeIndex_ne hij)
    (anchor_ne_free _ (by decide) _)
  rw [config_freeIndex, config_freeIndex] at hs
  exact hs

/-- When the line from the right contact to the first cap point has the
larger bottom intercept, the second point is strictly inside both
triangles cut out by that first point. -/
theorem right_pair_ordered (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {i j : Fin 5} (hij : i ≠ j)
    (hi : InCell h c d f (X i) .right) (hj : InCell h c d f (X j) .right)
    (hline : sarea (1,d) (X i) (X j) < 0) :
    InTriangle (X j) (1,d) (c,0) (X i) ∧ InTriangle (X j) (1,d) (0,0) (X i) ∧
      (4 + 2 * Real.sqrt 3) * s ≤ d ∧ 3*s ≤ sarea (1,d) (c,0) (X i) ∧
      3*s ≤ d * (1-c) ∧ s*(1+2*c) ≤ d*c*(1-c) := by
  have hyi := (right_point_coordinates hA (hX i) hi).1
  have hyj := (right_point_coordinates hA (hX j) hj).2
  have hy := (coord_clearance hA hX hmin i).2
  have ⟨hd, hdh, hh, hf, hfc, hc⟩ := hA
  have hy0 : 0 < (X i).2 :=
    pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < s).trans_le hy) (hf.trans_le hfc).le
  obtain ⟨p, hsupport, hp, hp1⟩ := Nine.C1ZeroLower.right_support hA (hX i).2.1 hy0
    (sub_pos.mpr hyi) (hX j) hi hyj hline
  have harea : sarea (1,d) (0,0) (p,0) ≤ d := by
    unfold sarea
    nlinarith only [mul_le_mul_of_nonneg_left hp1 hd.le]
  have harea1 : sarea (1,d) (0,0) (p,0) ≤ 1 := harea.trans (hdh.trans hh.le)
  have hinj : Function.Injective ![i,j] := by
    rw [← List.nodup_ofFn]
    simp [List.ofFn_succ,hij]
  have hs : 93 / 2000 ≤ minTriangleArea ![(1,d), (0,0), (c,0), X i, X j] :=
    min_selected (m := 3) (n := 2) (by decide) hmin ![2,0,1] ![i,j]
      (by decide) hinj _ (by
        rw [Fin.forall_fin_add]
        constructor
        · intro k
          rw [Fin.append_left]
          fin_cases k <;> rfl
        · intro k
          rw [Fin.append_right, Function.comp_apply, config_freeIndex]
          fin_cases k <;> rfl)
  let Q : Fin 5 → Point := ![(1,d), (0,0), X i, (c,0), X j]
  have hrel : Q = ![(1,d), (0,0), (c,0), X i, X j] ∘ Equiv.swap (2 : Fin 5) 3 := by
    funext k
    fin_cases k <;> rfl
  have hm : 93 / 2000 ≤ minTriangleArea Q := by rw [hrel, minTriangleArea_comp_perm]; exact hs
  have hside : 0 < sarea (1,d) (c,0) (X j) := by
    rw [sarea_swap₁₂ (c,0) (1,d)]
    exact neg_pos.mpr hj
  obtain ⟨hC, hO, hcost⟩ := SixBoundary.support_cellI hsupport harea1 hm hside
  have h₁ := signed_clearance hm 0 3 4 (by decide) (by decide) (by decide) hC.1
  have h₂ := signed_clearance hm 3 2 4 (by decide) (by decide) (by decide) hC.2.1
  have h₃ := signed_clearance hm 2 0 4 (by decide) (by decide) (by decide) hC.2.2
  change s ≤ sarea (1,d) (c,0) (X j) at h₁
  change s ≤ sarea (c,0) (X i) (X j) at h₂
  change s ≤ sarea (X i) (1,d) (X j) at h₃
  have hcap : 3*s ≤ sarea (1,d) (c,0) (X i) := by
    have hsum := sarea_add_sarea_add_sarea (1,d) (c,0) (X i) (X j)
    linarith only [hsum,h₁,h₂,h₃]
  refine ⟨hC,hO,hcost.trans harea,hcap,?_,?_⟩
  · unfold sarea at hcap
    nlinarith only [hcap, mul_nonneg (sub_nonneg.mpr hc.le) (hX i).2.2.1,
      mul_le_mul_of_nonneg_left (sub_le_sub_right (hX i).2.1 c) hd.le]
  · unfold sarea at hcap
    have hmul := mul_le_mul_of_nonneg_right hcap (hf.trans_le hfc).le
    have hmul' := mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hc.le)
    have hx := mul_le_mul_of_nonneg_left (sub_le_sub_right (hX i).2.1 c)
      (mul_nonneg hd.le (hf.trans_le hfc).le)
    nlinarith only [hmul,hmul',hx]

/-- A pair in the right cap has one outer vertex and the stated support costs. -/
theorem right_pair (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {i j : Fin 5} (hij : i ≠ j)
    (hi : InCell h c d f (X i) .right) (hj : InCell h c d f (X j) .right) :
    ∃ u v : Fin 5, ((u=i ∧ v=j) ∨ (u=j ∧ v=i)) ∧
      InTriangle (X v) (1,d) (c,0) (X u) ∧ InTriangle (X v) (1,d) (0,0) (X u) ∧
      (4 + 2 * Real.sqrt 3) * s ≤ d ∧ 3*s ≤ sarea (1,d) (c,0) (X u) ∧
      3*s ≤ d*(1-c) ∧ s*(1+2*c) ≤ d*c*(1-c) := by
  rcases lt_or_gt_of_ne (right_line_nonzero hmin hij) with hline | hline
  · exact ⟨i,j,Or.inl ⟨rfl,rfl⟩,right_pair_ordered hA hX hmin hij hi hj hline⟩
  · refine ⟨j,i,Or.inr ⟨rfl,rfl⟩,right_pair_ordered hA hX hmin hij.symm hj hi ?_⟩
    rw [sarea_swap₂₃]
    exact neg_neg_of_pos hline

private theorem inTriangle_transpose_reverse {P A B C : Point} (hp : InTriangle P A B C) :
    InTriangle (transpose P) (transpose B) (transpose A) (transpose C) := by
  obtain ⟨e₁,e₂,e₃⟩ := hp
  unfold InTriangle sarea Nine.SixBoundary.transpose at *
  exact ⟨by linarith only [e₁], by linarith only [e₃], by linarith only [e₂]⟩

/-- The transposed support construction for a pair in the left cap. -/
theorem left_pair (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {i j : Fin 5} (hij : i ≠ j)
    (hi : InCell h c d f (X i) .left) (hj : InCell h c d f (X j) .left) :
    ∃ u v : Fin 5, ((u=i ∧ v=j) ∨ (u=j ∧ v=i)) ∧
      InTriangle (X v) (0,h) (f,1) (X u) ∧ InTriangle (X v) (0,0) (f,1) (X u) ∧
      (4 + 2 * Real.sqrt 3) * s ≤ f ∧ 3*s ≤ sarea (0,h) (f,1) (X u) ∧
      3*s ≤ f*(1-h) ∧ s*(1+2*h) ≤ f*h*(1-h) := by
  have hm : 93 / 2000 ≤ minTriangleArea (config c h f d (transpose ∘ X)) := by
    rw [minTriangleArea_transpose]
    exact hmin
  obtain ⟨u,v,hord,hF,hO,hcost,harea,hcap,hs⟩ :=
    right_pair (anchors_transpose hA) (fun j => unitSquare_transpose (hX j)) hm hij
      (inCell_transpose hi) (inCell_transpose hj)
  refine ⟨u,v,hord,inTriangle_transpose_reverse hF,inTriangle_transpose_reverse hO,hcost,?_,hcap,hs⟩
  change 3*s ≤ sarea (1,f) (h,0) (transpose (X u)) at harea
  unfold sarea at harea ⊢
  unfold Nine.SixBoundary.transpose at harea
  nlinarith only [harea]

private def intercept (d : ℝ) (P : Point) : ℝ :=
  (d * P.1 - P.2) / (d - P.2)

private theorem right_line_of_intercept_le
    (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {i j : Fin 5} (hij : i ≠ j) (hi : InCell h c d f (X i) .right)
    (hj : InCell h c d f (X j) .right) (hint : intercept d (X j) ≤ intercept d (X i)) :
    sarea (1,d) (X i) (X j) < 0 := by
  have hi' := sub_pos.mpr (right_point_coordinates hA (hX i) hi).1
  have hj' := sub_pos.mpr (right_point_coordinates hA (hX j) hj).1
  have he : d * sarea (1,d) (X i) (X j) = (d - (X i).2) * (d - (X j).2) *
      (intercept d (X j) - intercept d (X i)) := by
    unfold intercept sarea
    field_simp [hi'.ne',hj'.ne']
    ring
  have hnp : sarea (1,d) (X i) (X j) ≤ 0 := by
    by_contra! hpos
    have hu : 0 < d * sarea (1,d) (X i) (X j) := mul_pos hA.1 hpos
    rw [he] at hu
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hi'.le hj'.le) (sub_nonpos.mpr hint))) hu
  exact lt_of_le_of_ne hnp (right_line_nonzero hmin hij)

private theorem right_triangle_upper (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X)) (i : Fin 5) :
    sarea (1,d) (c,0) (X i) < 21 / 50 := by
  have hd := (exterior_anchor_bounds hA hmin).2.2.1
  have hy := (coord_clearance hA hX hmin i).2
  obtain ⟨hd0, _, _, hf, hfc, hc⟩ := hA
  have hc0 := hf.trans_le hfc
  let q := s / c
  have hq : q ≤ (X i).2 := (div_le_iff₀ hc0).mpr (by nlinarith only [hy])
  have hq0 : 0 ≤ q := div_nonneg (by norm_num) hc0.le
  have hqc : c*q = s := by
    dsimp only [q]
    rw [mul_div, mul_comm c, mul_div_cancel_right₀ _ hc0.ne']
  have hu : sarea (1,d) (c,0) (X i) ≤ (1-c) * (1-s-q) := by
    unfold sarea
    nlinarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right (hX i).2.1 c) hd0.le,
      mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hc.le),
      mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hc.le)]
  have hs : 58 / 100 < (1-s)*c + q := by
    by_contra! ht
    have hpow := pow_le_pow_left₀ (add_nonneg (mul_nonneg (by norm_num) hc0.le) hq0) ht 2
    have hprod : ((1-s)*c)*q = s*(1-s) := by linear_combination (1-s)*hqc
    nlinarith only [hpow, hprod, sq_nonneg ((1-s)*c-q)]
  nlinarith only [hu, hs, hqc]

private theorem side_cost_gt : (347 / 500 : ℝ) < (4 + 2 * Real.sqrt 3) * s := by
  have hroot : (433 / 250 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [hroot]

private theorem right_triple_ordered_false (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : InCell h c d f (X i) .right)
    (hj : InCell h c d f (X j) .right) (hk : InCell h c d f (X k) .right)
    (hij' : intercept d (X j) ≤ intercept d (X i))
    (hik' : intercept d (X k) ≤ intercept d (X i)) : False := by
  have hj' := (right_pair_ordered hA hX hmin hij hi hj
    (right_line_of_intercept_le hA hX hmin hij hi hj hij')).1
  have hk' := (right_pair_ordered hA hX hmin hik hi hk
    (right_line_of_intercept_le hA hX hmin hik hi hk hik')).1
  have hs : 93 / 2000 ≤ minTriangleArea ![(1,d), (c,0), X i, X j, X k] :=
    min_selected (m := 2) (n := 3) (by decide) hmin ![2,1] ![i,j,k]
      (by decide) (by rw [← List.nodup_ofFn]; simp [List.ofFn_succ,hij,hik,hjk]) _ (by
        rw [Fin.forall_fin_add]
        constructor
        · intro l
          rw [Fin.append_left]
          fin_cases l <;> rfl
        · intro l
          rw [Fin.append_right, Function.comp_apply, config_freeIndex]
          fin_cases l <;> rfl)
  have hcost := twoInteriorPointLemma (1,d) (c,0) (X i) (X j) (X k)
    (Or.inl hj') (Or.inl hk') (93 / 2000) (by norm_num) hs
  rw [triangleArea_eq, abs_of_pos (inTri_pos hj')] at hcost
  linarith only [hcost, side_cost_gt, right_triangle_upper hA hX hmin i]

/-- Three distinct points cannot occupy the right cap. -/
theorem not_three_right (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : InCell h c d f (X i) .right)
    (hj : InCell h c d f (X j) .right) (hk : InCell h c d f (X k) .right) : False := by
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image ({i,j,k} : Finset (Fin 5))
    (intercept d ∘ X) (by simp)
  have hi' := hmax i (by simp)
  have hj' := hmax j (by simp)
  have hk' := hmax k (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact right_triple_ordered_false hA hX hmin hij hik hjk hi hj hk hj' hk'
  · exact right_triple_ordered_false hA hX hmin hij.symm hjk hik hj hi hk hi' hk'
  · exact right_triple_ordered_false hA hX hmin hik.symm hjk.symm hij hk hi hj hi' hj'

/-- Three distinct points cannot occupy the left cap. -/
theorem not_three_left (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : InCell h c d f (X i) .left)
    (hj : InCell h c d f (X j) .left) (hk : InCell h c d f (X k) .left) : False := by
  have hm : 93 / 2000 ≤ minTriangleArea (config c h f d (transpose ∘ X)) := by
    rw [minTriangleArea_transpose]
    exact hmin
  exact not_three_right (anchors_transpose hA) (fun j => unitSquare_transpose (hX j))
    hm hij hik hjk (inCell_transpose hi) (inCell_transpose hj) (inCell_transpose hk)

/-- Two points in the top cap impose the four-point endpoint area cost. -/
theorem top_pair_area (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {i j : Fin 5} (hij : i ≠ j)
    (hi : InCell h c d f (X i) .top) (hj : InCell h c d f (X j) .top) :
    3*s ≤ (1-d)*(1-f) := by
  have hm : 93 / 2000 ≤ minTriangleArea ![(1,d), (f,1), X i, X j] :=
    min_selected (m := 2) (n := 2) (by decide) hmin ![2,3] ![i,j]
      (by decide) (by rw [← List.nodup_ofFn]; simp [List.ofFn_succ,hij]) _ (by
        rw [Fin.forall_fin_add]
        constructor
        · intro l
          rw [Fin.append_left]
          fin_cases l <;> rfl
        · intro l
          rw [Fin.append_right, Function.comp_apply, config_freeIndex]
          fin_cases l <;> rfl)
  have ht := (Nine.TypeII.fourPointEndpointLemma (1,d) (f,1) (1,1) (X i) (X j)
    (top_cap_mem hA (hX i) hi) (top_cap_mem hA (hX j) hj)).1
  have hd1 := hA.2.1.trans_lt hA.2.2.1
  have hf1 := hA.2.2.2.2.1.trans_lt hA.2.2.2.2.2
  rw [triangleArea_eq, show sarea (1,d) (f,1) (1,1) = -((1-d)*(1-f)) by unfold sarea; ring,
    abs_neg, abs_of_pos (mul_pos (sub_pos.mpr hd1) (sub_pos.mpr hf1))] at ht
  linarith only [hm, ht]

/-- Two points below the anchor diagonal impose the two-interior-point cost. -/
theorem lower_pair_area (hA : C1Anchors h c d f)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {i j : Fin 5} (hij : i ≠ j)
    (hi : InCell h c d f (X i) .lower) (hj : InCell h c d f (X j) .lower) :
    (4 + 2 * Real.sqrt 3) * s ≤ h*c := by
  have hm : 93 / 2000 ≤ minTriangleArea ![(0,0), (c,0), (0,h), X i, X j] :=
    min_selected (m := 3) (n := 2) (by decide) hmin ![0,1,4] ![i,j]
      (by decide) (by rw [← List.nodup_ofFn]; simp [List.ofFn_succ,hij]) _ (by
        rw [Fin.forall_fin_add]
        constructor
        · intro l
          rw [Fin.append_left]
          fin_cases l <;> rfl
        · intro l
          rw [Fin.append_right, Function.comp_apply, config_freeIndex]
          fin_cases l <;> rfl)
  have hs := twoInteriorPointLemma (0,0) (c,0) (0,h) (X i) (X j)
    (Or.inl (hi : InTriangle (X i) (0,0) (c,0) (0,h))) (Or.inl hj) (93 / 2000) (by norm_num) hm
  have hh0 := hA.1.trans_le hA.2.1
  have hc0 := hA.2.2.2.1.trans_le hA.2.2.2.2.1
  rw [triangleArea_eq, show sarea (0,0) (c,0) (0,h) = h*c by unfold sarea; ring,
    abs_of_pos (mul_pos hh0 hc0)] at hs
  linarith only [hs]

/-- A right pair cannot coexist with two points in the lower anchor triangle. -/
theorem not_two_right_two_lower (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {i j k l : Fin 5} (hij : i ≠ j) (hkl : k ≠ l)
    (hi : InCell h c d f (X i) .right) (hj : InCell h c d f (X j) .right)
    (hk : InCell h c d f (X k) .lower) (hl : InCell h c d f (X l) .lower) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,hr⟩ := right_pair hA hX hmin hij hi hj
  have hz := side_cost_gt.trans_le (lower_pair_area hA hmin hkl hk hl)
  obtain ⟨hd,hdh,hh,hf,hfc,hc⟩ := hA
  have hc0 := hf.trans_le hfc
  have hh0 := hd.trans_le hdh
  let z := h*c
  have hzc : z ≤ c := by
    simpa [z] using mul_le_mul_of_nonneg_right hh.le hc0.le
  have hq : z ^ 2 - (1-2*s)*z + s ≤ 0 := by
    have h₁ := mul_le_mul_of_nonneg_right hdh (mul_nonneg hc0.le (sub_nonneg.mpr hc.le))
    have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_left hzc 1) (mul_nonneg hh0.le hc0.le)
    have h₃ := mul_le_mul_of_nonneg_left hzc (by norm_num : (0:ℝ) ≤ 2*s)
    dsimp only [z] at *
    nlinarith only [hr,h₁,h₂,h₃]
  have hz' : 347 / 500 < z := hz
  have hmono : 0 ≤ (z-347/500)*(z+347/500-(1-2*s)) :=
    mul_nonneg (sub_nonneg.mpr hz'.le) (by linarith only [hz'])
  nlinarith only [hq,hmono]

/-- A right pair cannot coexist with two points in the top cap. -/
theorem not_two_right_two_top (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {i j k l : Fin 5} (hij : i ≠ j) (hkl : k ≠ l)
    (hi : InCell h c d f (X i) .right) (hj : InCell h c d f (X j) .right)
    (hk : InCell h c d f (X k) .top) (hl : InCell h c d f (X l) .top) : False := by
  obtain ⟨_,_,_,_,_,hr,_,_,_⟩ := right_pair hA hX hmin hij hi hj
  have hright := side_cost_gt.trans_le hr
  have htop := top_pair_area hA hX hmin hkl hk hl
  have hfb := (exterior_anchor_bounds hA hmin).2.1
  have hf1 := hA.2.2.2.2.1.trans_lt hA.2.2.2.2.2
  have hu := mul_le_mul (sub_le_sub_left hright.le 1) (sub_le_sub_left hfb 1)
    (sub_nonneg.mpr hf1.le) (by norm_num : (0:ℝ) ≤ 1-347/500)
  linarith only [htop,hu]

/-- A left pair also rules out a lower pair. -/
theorem not_two_left_two_lower (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {i j k l : Fin 5} (hij : i ≠ j) (hkl : k ≠ l)
    (hi : InCell h c d f (X i) .left) (hj : InCell h c d f (X j) .left)
    (hk : InCell h c d f (X k) .lower) (hl : InCell h c d f (X l) .lower) : False := by
  have hm : 93 / 2000 ≤ minTriangleArea (config c h f d (transpose ∘ X)) := by
    rw [minTriangleArea_transpose]
    exact hmin
  exact not_two_right_two_lower (anchors_transpose hA) (fun j => unitSquare_transpose (hX j))
    hm hij hkl (inCell_transpose hi) (inCell_transpose hj) (inCell_transpose hk) (inCell_transpose hl)

/-- A left pair also rules out a top pair. -/
theorem not_two_left_two_top (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {i j k l : Fin 5} (hij : i ≠ j) (hkl : k ≠ l)
    (hi : InCell h c d f (X i) .left) (hj : InCell h c d f (X j) .left)
    (hk : InCell h c d f (X k) .top) (hl : InCell h c d f (X l) .top) : False := by
  have hm : 93 / 2000 ≤ minTriangleArea (config c h f d (transpose ∘ X)) := by
    rw [minTriangleArea_transpose]
    exact hmin
  exact not_two_right_two_top (anchors_transpose hA) (fun j => unitSquare_transpose (hX j))
    hm hij hkl (inCell_transpose hi) (inCell_transpose hj) (inCell_transpose hk) (inCell_transpose hl)

end

end Heilbronn.Ten.OneCorner
