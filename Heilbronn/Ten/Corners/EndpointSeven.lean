module

public import Heilbronn.Ten.Corners.Endpoint
import Heilbronn.Common.AreaHull
public import Heilbronn.Nine.Corners.CornerFamilies.SixPoint

/-!
# Three free points in the anchored half-square

The point placements, strip bounds, and two final area estimates follow
Sections 5–9 of THREE_CORNERS.md.
The threshold is the same rational threshold used in the eight-point endpoint
argument.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EndpointSeven

open Nine.OppositeCorners
open Nine.CornerFamilies

private def s : ℝ := 93 / 1000

private theorem s_pos : 0 < s := by norm_num [s]

private theorem t_pos : (0 : ℝ) < 93 / 2000 := by norm_num

/-- The four support anchors followed by three free points. -/
def config (h f : ℝ) (X Y Z : Point) : Fin 7 → Point :=
  ![(0, 0), (1, 1), (0, h), (f, 1), X, Y, Z]

private theorem anchor_bounds_left {h f : ℝ} {X Y Z : Point}
    (hm : 93 / 2000 ≤ minTriangleArea (config h f X Y Z)) :
    93 / 2000 ≤ minTriangleArea (anchorConfig h f X) :=
  min_sub' hm _ ![0, 1, 2, 3, 4] ![0, 1, 2, 3, 4, 0, 0] (by decide)
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

private theorem anchor_bounds_middle {h f : ℝ} {X Y Z : Point}
    (hm : 93 / 2000 ≤ minTriangleArea (config h f X Y Z)) :
    93 / 2000 ≤ minTriangleArea (anchorConfig h f Y) :=
  min_sub' hm _ ![0, 1, 2, 3, 5] ![0, 1, 2, 3, 0, 4, 0] (by decide)
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

private theorem anchor_bounds_right {h f : ℝ} {X Y Z : Point}
    (hm : 93 / 2000 ≤ minTriangleArea (config h f X Y Z)) :
    93 / 2000 ≤ minTriangleArea (anchorConfig h f Z) :=
  min_sub' hm _ ![0, 1, 2, 3, 6] ![0, 1, 2, 3, 0, 0, 4] (by decide)
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

private theorem anchor_bound_s {h f : ℝ} {X : Point}
    (hm : 93 / 2000 ≤ minTriangleArea (anchorConfig h f X)) :
    s / 2 ≤ minTriangleArea (anchorConfig h f X) := by
  unfold s
  linarith only [hm]

/-- Reflection across x+y=1 exchanges the two diagonal endpoints and the
other two support anchors, interchanging h with 1-f. -/
theorem min_reflect (h f : ℝ) (X Y Z : Point) :
    minTriangleArea (config (1 - f) (1 - h) (rho X) (rho Y) (rho Z)) =
      minTriangleArea (config h f X Y Z) := by
  have eq : config (1 - f) (1 - h) (rho X) (rho Y) (rho Z) =
      (affineMap 0 (-1) (-1) 0 1 1 ∘ config h f X Y Z) ∘
        (Equiv.swap (0 : Fin 7) 1 * Equiv.swap (2 : Fin 7) 3) := by
    funext i
    simp only [Function.comp, ← rho_eq_affineMap]
    fin_cases i <;> simp [config, rho, Equiv.swap_apply_of_ne_of_ne]
  rw [eq, minTriangleArea_comp_perm, minTriangleArea_affineMap]
  norm_num

private theorem not_I_I {h f : ℝ} (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    {X Y Z : Point} (hX : X ∈ halfSquare) (hY : Y ∈ halfSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (config h f X Y Z))
    (hXI : CellI h f X) (hYI : CellI h f Y) : False := by
  have mX := anchor_bound_s (anchor_bounds_left hm)
  have mY := anchor_bound_s (anchor_bounds_middle hm)
  have iX := inTri_AFH hh hh1 hf hf1 s_pos hX mX hXI.1 hXI.2.2
  have iY := inTri_AFH hh hh1 hf hf1 s_pos hY mY hYI.1 hYI.2.2
  have m5 : 93 / 2000 ≤ minTriangleArea ![(0, 0), (f, 1), (0, h), X, Y] :=
    min_sub' hm _ ![0, 3, 2, 4, 5] ![0, 0, 2, 1, 3, 4, 0] (by decide)
      (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
  have h2 := two_ccw t_pos iX iY m5
  have e : sarea (0, 0) (f, 1) (0, h) = h * f := by unfold sarea; ring
  rw [e] at h2
  have hflo : (3441 / 5000 : ℝ) ≤ h * f := by linarith only [h2, sqrt3_gt]
  obtain ⟨-, -, -, -, -, -, -, hab⟩ := anchor_area_bounds h f s hh hh1 hf hf1 s_pos X hX mX
  unfold s at hab
  have key := (cs_poly hh.le hh1.le hf.le hf1.le (by norm_num) hflo hab).2
  norm_num at key

private theorem not_I_II_II {h f : ℝ} (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    {X Y Z : Point} (hX : X ∈ halfSquare) (hY : Y ∈ halfSquare) (hZ : Z ∈ halfSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (config h f X Y Z))
    (hXI : CellI h f X) (hYII : CellII h f Y) (hZII : CellII h f Z) : False := by
  have mX := anchor_bound_s (anchor_bounds_left hm)
  have hlarge := AFH_bound mX (inTri_AFH hh hh1 hf hf1 s_pos hX mX hXI.1 hXI.2.2)
  have hXin := Endpoint.in_AEF hh hh1 hf hf1 hY (anchor_bounds_middle hm) hYII.1
  have hYin := Endpoint.in_AEF hh hh1 hf hf1 hZ (anchor_bounds_right hm) hZII.1
  have m5 : 93 / 2000 ≤ minTriangleArea ![(0, 0), (1, 1), (f, 1), Y, Z] :=
    min_sub' hm _ ![0, 1, 3, 5, 6] ![0, 1, 0, 2, 0, 3, 4] (by decide)
      (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
  have h2 := two_ccw t_pos hXin hYin m5
  have e : sarea (0, 0) (1, 1) (f, 1) = 1 - f := by unfold sarea; ring
  rw [e] at h2
  set β := 1 - f
  have blo : (11 / 16 : ℝ) ≤ β := by linarith only [h2, sqrt3_gt]
  have bpos : 0 ≤ β := by linarith
  obtain ⟨-, -, -, -, -, -, -, hab⟩ := anchor_area_bounds h f s hh hh1 hf hf1 s_pos X hX mX
  have k1 := mul_le_mul_of_nonneg_right hlarge bpos
  have k2 := mul_le_mul_of_nonneg_right hab hf.le
  have hsum : s * (1 + 2 * β) ≤ β * (1 - β) := by dsimp [β] at *; nlinarith only [k1, k2]
  have hgap := mul_nonneg (sub_nonneg.mpr blo) (show 0 ≤ β + 11 / 16 + 2 * s - 1 by
    unfold s; linarith only [blo])
  unfold s at hsum hgap
  nlinarith only [hsum, hgap]

/-- The ordinate above the diagonal is controlled by the left support height when
that height is at most the reflected top support width. -/
theorem height_bound {h f : ℝ} (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    (hle : h ≤ 1 - f) {X : Point} (hX : X ∈ halfSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (anchorConfig h f X)) (hII : CellII h f X) :
    X.2 - X.1 ≤ h - (93 / 1000) / (1 - h) := by
  change X.2 - X.1 ≤ h - s / (1 - h)
  obtain ⟨-, -, -, -, hK, hN, -, -⟩ :=
    anchor_area_bounds h f s hh hh1 hf hf1 s_pos X hX (anchor_bound_s hm)
  have hK' := ge_of_abs_ge hK hII.2.1.le
  have hN' := le_neg_of_abs_ge hN hII.2.2.le
  obtain ⟨-, eK, eN⟩ := lineL_lineK_lineN_eq h f X
  rw [eK] at hK'
  rw [eN] at hN'
  set β := 1 - f
  have bpos : 0 < β := by linarith
  have k1 := mul_le_mul_of_nonneg_left hK' (sub_nonneg.mpr hle)
  have k2 := mul_le_mul_of_nonneg_left hN' hh.le
  have hprod : 0 ≤ β * ((1 - h) * (h - (X.2 - X.1)) - s) := by
    dsimp [β]
    linarith only [k1, k2]
  have hb : 0 ≤ (1 - h) * (h - (X.2 - X.1)) - s :=
    nonneg_of_mul_nonneg_right hprod bpos
  have hbound : s / (1 - h) ≤ h - (X.2 - X.1) := by
    rw [div_le_iff₀ (sub_pos.mpr hh1)]
    nlinarith only [hb]
  linarith only [hbound]

/-- The bound on height decreases past any lower support height whose remaining
square is at most the area threshold. -/
private theorem height_bound_mono {l h : ℝ} (hl : l ≤ h) (hh : h < 1)
    (hs : (1 - l) ^ 2 ≤ s) :
    h - s / (1 - h) ≤ l - s / (1 - l) := by
  have h₁ : 0 < 1 - h := by linarith
  have l₁ : 0 < 1 - l := by linarith
  have hh' : (1 - h) * (1 - l) ≤ s := by
    calc
      (1 - h) * (1 - l) ≤ (1 - l) ^ 2 := by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right (sub_le_sub_left hl 1) l₁.le
      _ ≤ s := hs
  have identity :
      (l - s / (1 - l)) - (h - s / (1 - h)) =
        (h - l) * (s - (1 - h) * (1 - l)) / ((1 - h) * (1 - l)) := by
    field_simp [h₁.ne', l₁.ne']
    ring
  exact sub_nonneg.mp (identity ▸ div_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh'))
    (mul_pos h₁ l₁).le)

/-- At the rational threshold each of h and 1-f is smaller than 9/10. -/
private theorem anchor_ceiling {h f : ℝ} (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    (hp : s ≤ h * f) (hq : s ≤ (1 - h) * (1 - f)) : h < 9 / 10 ∧ 1 - f < 9 / 10 := by
  have hhq : s ≤ h * (1 - h) := by
    linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hh1.le),
      mul_le_mul_of_nonneg_right hq hh.le]
  have hfq : s ≤ (1 - f) * f := by
    linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hf1.le),
      mul_le_mul_of_nonneg_right hq hf.le]
  unfold s at hhq hfq
  constructor
  · by_contra! hc
    nlinarith only [hhq, hc, sq_nonneg (h - 9 / 10)]
  · by_contra! hc
    nlinarith only [hfq, hc, sq_nonneg (1 - f - 9 / 10)]

/-- The upper ordinate of the universal strip in the three-point central cell. -/
def maxHeight : ℝ := 21055479 / 70780000

/-- The left edge of the enlarged trapezoid at ordinate w. -/
def stripLeft (w : ℝ) : ℝ := ((93 / 1000) + w) / (9 / 10) - w

/-- The right edge of the enlarged trapezoid at ordinate w. -/
def stripRight (w : ℝ) : ℝ := 1 - ((93 / 1000) + w) / (9 / 10)

/-- A cell-II point in the strip above the diagonal. -/
theorem strip_bound {h f : ℝ} (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    (hle : h ≤ 1 - f) (hl : 16461 / 20000 ≤ h) {X : Point} (hX : X ∈ halfSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (anchorConfig h f X)) (hII : CellII h f X) :
    let w := X.2 - X.1
    93 / 1000 ≤ w ∧ w ≤ maxHeight ∧ stripLeft w ≤ X.1 ∧ X.1 ≤ stripRight w := by
  obtain ⟨hw, -, -, hL, hK, -, hp, hq⟩ :=
    anchor_area_bounds h f s hh hh1 hf hf1 s_pos X hX (anchor_bound_s hm)
  obtain ⟨u1, u2⟩ := anchor_ceiling hh hh1 hf hf1 hp hq
  have hb : X.2 - X.1 ≤ h - s / (1 - h) := height_bound hh hh1 hf hf1 hle hX hm hII
  have hwmax := hb.trans (height_bound_mono hl hh1 (by norm_num [s]))
  norm_num [maxHeight, s] at hwmax
  refine ⟨hw, by unfold maxHeight; linarith only [hwmax], ?_, ?_⟩
  · have k := le_neg_of_abs_ge hL hII.1.le
    rw [(lineL_lineK_lineN_eq h f X).1] at k
    have hyle := mul_le_mul_of_nonneg_right u2.le (hX.1.trans hX.2.1)
    unfold stripLeft
    unfold s at k
    linarith only [k, hyle]
  · have k := ge_of_abs_ge hK hII.2.1.le
    rw [(lineL_lineK_lineN_eq h f X).2.1] at k
    have hyle := mul_le_mul_of_nonneg_right u1.le (sub_nonneg.mpr (hX.2.1.trans hX.2.2))
    unfold stripRight
    unfold s at k
    linarith only [k, hyle]

private def stripWidth (w : ℝ) : ℝ := stripRight w - stripLeft w

private theorem stripWidth_pos {w : ℝ} (hw : w ≤ maxHeight) : 0 < stripWidth w := by
  unfold stripWidth stripRight stripLeft
  unfold maxHeight at hw
  linarith only [hw]

/-- Shear the trapezoid's left edge to the vertical axis after taking w=y-x. -/
private def stripCoord (X : Point) : Point := (X.1 - stripLeft (X.2 - X.1), X.2 - X.1)

private theorem sarea_stripCoord (X Y Z : Point) :
    sarea (stripCoord X) (stripCoord Y) (stripCoord Z) = sarea X Y Z := by
  unfold stripCoord stripLeft sarea
  ring

private def stripVerts (l : ℝ) : Fin 4 → Point :=
  ![(0, l), (stripWidth l, l), (0, maxHeight), (stripWidth maxHeight, maxHeight)]

/-- A horizontal slice of the trapezoid interpolates the two horizontal edges. -/
private theorem mem_stripHull {l : ℝ} (hl : l < maxHeight) {X : Point}
    (hw₀ : l ≤ X.2) (hw₁ : X.2 ≤ maxHeight) (hx₀ : 0 ≤ X.1) (hx₁ : X.1 ≤ stripWidth X.2) :
    X ∈ convexHull ℝ (Set.range (stripVerts l)) := by
  let H := convexHull ℝ (Set.range (stripVerts l))
  have hconv : Convex ℝ H := convex_convexHull ℝ _
  have hv (i : Fin 4) : stripVerts l i ∈ H := subset_convexHull ℝ _ ⟨i, rfl⟩
  set t := (X.2 - l) / (maxHeight - l)
  set r := X.1 / stripWidth X.2
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hw₀) (sub_pos.mpr hl).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hl)).mpr (by linarith)
  have hr : 0 ≤ r := div_nonneg hx₀ (stripWidth_pos hw₁).le
  have hr1 : r ≤ 1 := (div_le_one (stripWidth_pos hw₁)).mpr hx₁
  have hbi : (1-r) • stripVerts l 0 + r • stripVerts l 1 ∈ H :=
    hconv (hv 0) (hv 1) (sub_nonneg.mpr hr1) hr (by ring)
  have hti : (1-r) • stripVerts l 2 + r • stripVerts l 3 ∈ H :=
    hconv (hv 2) (hv 3) (sub_nonneg.mpr hr1) hr (by ring)
  have h := hconv hbi hti (sub_nonneg.mpr ht1) ht (by ring)
  have hY : (1 - t) * l + t * maxHeight = X.2 := by
    dsimp [t]
    field_simp [sub_ne_zero.mpr hl.ne']
    ring
  have hX : r * stripWidth X.2 = X.1 :=
    div_mul_cancel₀ X.1 (stripWidth_pos hw₁).ne'
  convert h using 1
  ext
  · change X.1 = (1 - t) * ((1 - r) * 0 + r * stripWidth l) +
      t * ((1 - r) * 0 + r * stripWidth maxHeight)
    rw [← hX, ← hY]
    unfold stripWidth stripRight stripLeft
    ring
  · change X.2 = (1 - t) * ((1 - r) * l + r * l) +
      t * ((1 - r) * maxHeight + r * maxHeight)
    rw [← hY]
    ring

/-- The closed trapezoid area bound when two points are above 3σ. Each coordinate
enters the determinant affinely, so only the vertices of the two clipped trapezoids
and of the full trapezoid are needed. -/
private theorem area_high_pair {X Y Z : Point}
    (hx : X ∈ convexHull ℝ (Set.range (stripVerts (279 / 1000))))
    (hy : Y ∈ convexHull ℝ (Set.range (stripVerts (279 / 1000))))
    (hz : Z ∈ convexHull ℝ (Set.range (stripVerts (93 / 1000)))) :
    |sarea X Y Z| ≤ 6546592741 / 70780000000 := by
  apply abs_sarea_le_convexHull hz
  rintro z ⟨k, rfl⟩
  rw [sarea_cycle (stripVerts (93 / 1000) k) X Y]
  apply abs_sarea_le_convexHull hy
  rintro y ⟨j, rfl⟩
  rw [sarea_cycle (stripVerts (279 / 1000) j) (stripVerts (93 / 1000) k) X]
  apply abs_sarea_le_convexHull hx
  rintro x ⟨i, rfl⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [stripVerts, stripWidth, stripRight, stripLeft, maxHeight, sarea, abs_le]

private theorem min_swap_xy (h f : ℝ) (X Y Z : Point) :
    minTriangleArea (config h f Y X Z) = minTriangleArea (config h f X Y Z) := by
  have eq : config h f Y X Z = config h f X Y Z ∘ Equiv.swap (4 : Fin 7) 5 := by
    funext i
    fin_cases i <;> rfl
  rw [eq, minTriangleArea_comp_perm]

private theorem min_swap_yz (h f : ℝ) (X Y Z : Point) :
    minTriangleArea (config h f X Z Y) = minTriangleArea (config h f X Y Z) := by
  have eq : config h f X Z Y = config h f X Y Z ∘ Equiv.swap (5 : Fin 7) 6 := by
    funext i
    fin_cases i <;> rfl
  rw [eq, minTriangleArea_comp_perm]

private theorem min_swap_xz (h f : ℝ) (X Y Z : Point) :
    minTriangleArea (config h f Z Y X) = minTriangleArea (config h f X Y Z) := by
  have eq : config h f Z Y X = config h f X Y Z ∘ Equiv.swap (4 : Fin 7) 6 := by
    funext i
    fin_cases i <;> rfl
  rw [eq, minTriangleArea_comp_perm]

private theorem no_I_left {h f : ℝ} (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    {X Y Z : Point} (hX : X ∈ halfSquare) (hY : Y ∈ halfSquare) (hZ : Z ∈ halfSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (config h f X Y Z)) : ¬ CellI h f X := by
  intro hx
  have mX := anchor_bounds_left hm
  have mY := anchor_bounds_middle hm
  have mZ := anchor_bounds_right hm
  rcases Endpoint.three_cells_cover hh hh1 hf hf1 hY mY with hy | hy | hy
  · exact not_I_I hh hh1 hf hf1 hX hY hm hx hy
  · rcases Endpoint.three_cells_cover hh hh1 hf hf1 hZ mZ with hz | hz | hz
    · exact not_I_I hh hh1 hf hf1 hX hZ (by rwa [min_swap_yz]) hx hz
    · exact not_I_II_II hh hh1 hf hf1 hX hY hZ hm hx hy hz
    · exact Endpoint.not_I_III hh hh1 hf hf1 hX hZ mX mZ hx hz
  · exact Endpoint.not_I_III hh hh1 hf hf1 hX hY mX mY hx hy

private theorem cellII_left {h f : ℝ} (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    {X Y Z : Point} (hX : X ∈ halfSquare) (hY : Y ∈ halfSquare) (hZ : Z ∈ halfSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (config h f X Y Z)) : CellII h f X := by
  rcases Endpoint.three_cells_cover hh hh1 hf hf1 hX (anchor_bounds_left hm) with hx | hx | hx
  · exact (no_I_left hh hh1 hf hf1 hX hY hZ hm hx).elim
  · exact hx
  · have hX' := (rho_symmetry h f X Y Z).1.mpr hX
    have hY' := (rho_symmetry h f Y X Z).1.mpr hY
    have hZ' := (rho_symmetry h f Z X Y).1.mpr hZ
    have hI := (rho_symmetry h f X Y Z).2.2.2.2.2.1.mp hx
    exact (no_I_left (by linarith) (by linarith) (by linarith) (by linarith)
      hX' hY' hZ' (by rwa [min_reflect]) hI).elim

/-- At the ten-point threshold, all three free points of the half-square
normal form must lie in cell II. -/
theorem all_central {h f : ℝ} (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    {X Y Z : Point} (hX : X ∈ halfSquare) (hY : Y ∈ halfSquare) (hZ : Z ∈ halfSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (config h f X Y Z)) :
    CellII h f X ∧ CellII h f Y ∧ CellII h f Z :=
  ⟨cellII_left hh hh1 hf hf1 hX hY hZ hm,
    cellII_left hh hh1 hf hf1 hY hX hZ (by rwa [min_swap_xy]),
    cellII_left hh hh1 hf hf1 hZ hY hX (by rwa [min_swap_xz])⟩

private theorem small_height_area {X Y Z : Point} (hX : X ∈ halfSquare) (hY : Y ∈ halfSquare)
    (hZ : Z ∈ halfSquare) (hx : s ≤ X.2 - X.1) (hy : s ≤ Y.2 - Y.1) (hz : s ≤ Z.2 - Z.1)
    (hx' : X.2 - X.1 ≤ 424359 / 3145000) (hy' : Y.2 - Y.1 ≤ 424359 / 3145000)
    (hz' : Z.2 - Z.1 ≤ 424359 / 3145000) : triangleArea X Y Z < 93 / 2000 := by
  let d : ℝ := 424359 / 3145000 - s
  have hd : 0 < d := by norm_num [d, s]
  let M := affineMap 1 0 (-1 / d) (1 / d) 0 (-s / d)
  have hM (P : Point) (hp : P ∈ halfSquare) (h₁ : s ≤ P.2 - P.1) (h₂ : P.2 - P.1 ≤ 424359 / 3145000) :
      M P ∈ unitSquare := by
    have e : M P = (P.1, (P.2 - P.1 - s) / d) := by
      ext
      · simp [M, affineMap]
      · simp [M, affineMap]
        ring
    rw [e]
    refine ⟨hp.1, hp.2.1.trans hp.2.2, div_nonneg (by linarith only [h₁]) hd.le, ?_⟩
    exact (div_le_one hd).2 (by unfold d; linarith only [h₂])
  have hab := triangleArea_le_half_of_mem_unitSquare _ _ _ (hM X hX hx hx') (hM Y hY hy hy') (hM Z hZ hz hz')
  dsimp only [M] at hab
  rw [triangleArea_affineMap] at hab
  simp only [one_mul, zero_mul, sub_zero, abs_of_pos (one_div_pos.mpr hd)] at hab
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hd] at hab
  norm_num [d, s] at hab
  linarith only [hab]

private theorem ae_height_of_inside {h : ℝ} {X Y Z : Point}
    (hm : 93 / 2000 ≤ minTriangleArea ![(0, 0), (1, 1), (0, h), X, Y, Z])
    (hZ : InsideTriangle Z (0, 0) (1, 1) X)
    (hX : InTriangle X (0, 0) (1, 1) (0, h)) :
    279 / 1000 ≤ X.2 - X.1 := by
  have hi := inside_ccw hZ hX.1
  have hm' : s / 2 ≤ minTriangleArea ![(0, 0), (1, 1), (0, h), X, Y, Z] := by
    unfold s
    linarith only [hm]
  have a₁ : s ≤ |sarea (0, 0) (1, 1) Z| := abs_sarea_ge hm' 0 1 5
  have a₂ : s ≤ |sarea (1, 1) X Z| := abs_sarea_ge hm' 1 3 5
  have a₃ : s ≤ |sarea X (0, 0) Z| := abs_sarea_ge hm' 3 0 5
  have key := three_le_of_inTriangle hi a₁ a₂ a₃
  have e : sarea (0, 0) (1, 1) X = X.2 - X.1 := by unfold sarea; ring
  rw [e] at key
  unfold s at key
  linarith only [key]

private theorem central_case {h f : ℝ} (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    (hle : h ≤ 1 - f) {X Y Z : Point} (hX : X ∈ halfSquare) (hY : Y ∈ halfSquare) (hZ : Z ∈ halfSquare)
    (hm : 93 / 2000 ≤ minTriangleArea (config h f X Y Z)) : False := by
  obtain ⟨cX, cY, cZ⟩ := all_central hh hh1 hf hf1 hX hY hZ hm
  have mX := anchor_bounds_left hm
  have mY := anchor_bounds_middle hm
  have mZ := anchor_bounds_right hm
  have iX := Endpoint.in_AEH hh hh1 hf hf1 hX mX cX.2.1
  have iY := Endpoint.in_AEH hh hh1 hf hf1 hY mY cY.2.1
  have iZ := Endpoint.in_AEH hh hh1 hf hf1 hZ mZ cZ.2.1
  let A : Point := (0, 0)
  let E : Point := (1, 1)
  let H : Point := (0, h)
  have hm6 : 93 / 2000 ≤ minTriangleArea ![A, E, H, X, Y, Z] :=
    min_sub' hm _ ![0, 1, 2, 4, 5, 6] ![0, 1, 2, 0, 3, 4, 5] (by decide)
      (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
  have he : sarea A E H = h := by simp [A, E, H, sarea]
  have hΓ := six_core t_pos iX iY iZ hm6
  rw [he] at hΓ
  have hsqrt : (67 / 30 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hl : (16461 / 20000 : ℝ) ≤ h := by linarith only [hsqrt, hΓ]
  have sx := strip_bound hh hh1 hf hf1 hle hl hX mX cX
  have sy := strip_bound hh hh1 hf hf1 hle hl hY mY cY
  have sz := strip_bound hh hh1 hf hf1 hle hl hZ mZ cZ
  by_cases hd : Distributed A E H X Y Z
  · let V : Fin 3 → Point := ![X, Y, Z]
    obtain ⟨σ, hσZ, hσX⟩ := exists_mesh_labelling A E H X Y Z hd (t_pos.trans_le hm6)
    let X' := V (σ 0)
    let Y' := V (σ 1)
    let Z' := V (σ 2)
    have sort_min : 93 / 2000 ≤ minTriangleArea ![A, E, H, X', Y', Z'] := by
      let map : Fin 6 → Fin 6 := Fin.append (Fin.castAdd 3) (Fin.natAdd 3 ∘ σ)
      have hinj : Function.Injective map := Fin.append_injective_iff.mpr
        ⟨Fin.castAdd_injective 3 3, (Fin.natAdd_injective 3 3).comp σ.injective, fun i j h => by
          have ev := congrArg Fin.val h
          simp only [Fin.val_castAdd, Function.comp_apply, Fin.val_natAdd] at ev
          omega⟩
      have hf (i : Fin 3) : V i = (![A, E, H, X, Y, Z] : Fin 6 → Point) (Fin.natAdd 3 i) := by
        fin_cases i <;> rfl
      exact min_sub hm6 _ map (by decide) hinj (fun i => by
        fin_cases i
        exacts [rfl, rfl, rfl, hf (σ 0), hf (σ 1), hf (σ 2)])
    have dsp (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
        Distributed A E H (V i) (V j) (V k) := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        first
        | exact (hij rfl).elim
        | exact (hjk rfl).elim
        | exact (hik rfl).elim
        | exact hd
        | exact distributed_cyc hd
        | exact distributed_cyc (distributed_cyc hd)
        | exact distributed_swap hd
        | exact distributed_cyc (distributed_swap hd)
        | exact distributed_cyc (distributed_cyc (distributed_swap hd))
    have hd' : Distributed A E H X' Y' Z' := dsp _ _ _ (σ.injective.ne (by decide : (0 : Fin 3) ≠ 1))
      (σ.injective.ne (by decide : (1 : Fin 3) ≠ 2)) (σ.injective.ne (by decide : (0 : Fin 3) ≠ 2))
    have hmesh := meshLabelled_of_distributed A E H X' Y' Z'
      (he.symm ▸ hh) hd' (t_pos.trans_le sort_min) hσZ hσX
    have h1 := ae_height_of_inside sort_min hmesh.2.2.2.2.2.2 (inside_ccw hd'.1 (he.symm ▸ hh))
    have h2 : 279 / 1000 ≤ Y'.2 - Y'.1 := ae_height_of_inside
      (min_sub' sort_min _ ![0, 1, 2, 4, 3, 5] ![0, 1, 2, 4, 3, 5] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl))
      hσZ (inside_ccw hd'.2.1 (he.symm ▸ hh))
    have allStrip (i : Fin 3) :
        93 / 1000 ≤ (V i).2 - (V i).1 ∧ (V i).2 - (V i).1 ≤ maxHeight ∧
        stripLeft ((V i).2 - (V i).1) ≤ (V i).1 ∧ (V i).1 ≤ stripRight ((V i).2 - (V i).1) := by
      fin_cases i
      exacts [sx, sy, sz]
    have mkHull (l : ℝ) (hl : l < maxHeight) (i : Fin 3) (hlo : l ≤ (V i).2 - (V i).1) :
        stripCoord (V i) ∈ convexHull ℝ (Set.range (stripVerts l)) := by
      obtain ⟨-, hhigh, hleft, hright⟩ := allStrip i
      exact mem_stripHull hl hlo hhigh (sub_nonneg.mpr hleft) (sub_le_sub_right hright _)
    have area := area_high_pair
      (mkHull (279 / 1000) (by norm_num [maxHeight]) (σ 0) h1)
      (mkHull (279 / 1000) (by norm_num [maxHeight]) (σ 1) h2)
      (mkHull (93 / 1000) (by norm_num [maxHeight]) (σ 2) (allStrip (σ 2)).1)
    rw [sarea_stripCoord] at area
    have hlow : (93 / 1000 : ℝ) ≤ |sarea X' Y' Z'| := abs_sarea_ge
      (by linarith only [sort_min] : (93 / 1000 : ℝ) / 2 ≤ minTriangleArea ![A, E, H, X', Y', Z']) 3 4 5
    change |sarea X' Y' Z'| ≤ (6546592741 : ℝ) / 70780000000 at area
    linarith only [hlow, area]
  · have kc := triangleArea_ge_of_not_distributed A E H X Y Z (Or.inl iX) (Or.inl iY) (Or.inl iZ)
      _ t_pos hm6 hd
    rw [triangleArea_eq, abs_of_pos (he.symm ▸ hh), he] at kc
    have hl' : (4371 / 5000 : ℝ) ≤ h := by linarith only [kc, sqrt3_gt]
    have high (P : Point) (hp : P ∈ halfSquare)
        (hpmin : 93 / 2000 ≤ minTriangleArea (anchorConfig h f P)) (hc : CellII h f P) :
        P.2 - P.1 ≤ 424359 / 3145000 := by
      have hab : P.2 - P.1 ≤ h - s / (1 - h) := height_bound hh hh1 hf hf1 hle hp hpmin hc
      have r := hab.trans (height_bound_mono hl' hh1 (by norm_num [s]))
      norm_num [s] at r
      linarith only [r]
    have hu := small_height_area hX hY hZ sx.1 sy.1 sz.1
      (high X hX mX cX) (high Y hY mY cY) (high Z hZ mZ cZ)
    exact (not_lt_of_ge (area_of_le_min hm6 3 4 5)) hu

/-- The anchored upper half-square configuration with three free points
has least area below the rational threshold. -/
theorem minTriangleArea_lt (h f : ℝ) (hh : 0 < h) (hh1 : h < 1) (hf : 0 < f) (hf1 : f < 1)
    (X Y Z : Point) (hX : X ∈ halfSquare) (hY : Y ∈ halfSquare) (hZ : Z ∈ halfSquare) :
    minTriangleArea (config h f X Y Z) < 93 / 2000 := by
  by_contra! hm
  rcases le_total h (1 - f) with hle | hle
  · exact central_case hh hh1 hf hf1 hle hX hY hZ hm
  · exact central_case (h := 1 - f) (f := 1 - h) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      ((rho_symmetry h f X Y Z).1.mpr hX) ((rho_symmetry h f Y Z X).1.mpr hY)
      ((rho_symmetry h f Z X Y).1.mpr hZ) (by rwa [min_reflect])

/-- A normalized half-square containing seven points has least triangle area below 93/2000. -/
theorem halfSquare_seven : Endpoint.HalfSquareExclusion 7 := by
  intro Q hQ a e p q ha he h f hp hq hh hh1 hf hf1 hae hpa hpe hqa hqe hpq
  let R := (((Finset.univ : Finset (Fin 7)).erase a).erase e |>.erase p).erase q
  have hc : R.card = 3 := by
    simp only [R]
    rw [Finset.card_erase_of_mem (by simp [hqa, hqe, hpq.symm]),
      Finset.card_erase_of_mem (by simp [hpa, hpe]),
      Finset.card_erase_of_mem (by simp [hae.symm]), Finset.card_erase_of_mem (by simp)]
    decide
  obtain ⟨x, y, z, hxy, hxz, hyz, hR⟩ := Finset.card_eq_three.mp hc
  have hdisj (i : Fin 7) (hi : i ∈ R) : i ≠ q ∧ i ≠ p ∧ i ≠ e ∧ i ≠ a := by
    simpa only [R, Finset.mem_erase, Finset.mem_univ, and_true] using hi
  obtain ⟨hxq, hxp, hxe, hxa⟩ := hdisj x (by simp [hR])
  obtain ⟨hyq, hyp, hye, hya⟩ := hdisj y (by simp [hR])
  obtain ⟨hzq, hzp, hze, hza⟩ := hdisj z (by simp [hR])
  have hinj : Function.Injective ![a, e, p, q, x, y, z] := by
    rw [← List.nodup_ofFn]
    simp [List.ofFn_succ]
    tauto
  have hsub : minTriangleArea Q ≤ minTriangleArea (config h f (Q x) (Q y) (Q z)) :=
    min_sub (le_refl _) _ ![a, e, p, q, x, y, z] (by decide) hinj (fun i => by
      fin_cases i <;> simp [config, ha, he, hp, hq])
  exact hsub.trans_lt (minTriangleArea_lt h f hh hh1 hf hf1 _ _ _ (hQ x) (hQ y) (hQ z))

/-- Seven points in the lower half-square including both diagonal endpoints
have least triangle area below 93/2000. -/
theorem endpoint_seven (P : Fin 7 → Point) (hP : ∀ i, P i ∈ lowerTriangle)
    (a c : Fin 7) (ha : P a = (0, 0)) (hc : P c = (1, 1)) :
    minTriangleArea P < 93 / 2000 :=
  Endpoint.endpoint_of_halfSquare (by decide) halfSquare_seven P hP a c ha hc

end Heilbronn.Ten.EndpointSeven
