module

public import Heilbronn.Common.Basic
public import Heilbronn.Ten.Construction.Parameters

/-!
# The triangle areas of the ten-point model

The 32 signed representatives and their quadratic gaps are those of
`n10/hand/ATTAINMENT.md`, §3. Transposition and half-turn account for all the other triples.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.Construction

local notation "A" => (0 : Fin 10)
local notation "B" => (1 : Fin 10)
local notation "C" => (2 : Fin 10)
local notation "D" => (3 : Fin 10)
local notation "E" => (4 : Fin 10)
local notation "F" => (5 : Fin 10)
local notation "G" => (6 : Fin 10)
local notation "H" => (7 : Fin 10)
local notation "O" => (8 : Fin 10)
local notation "P" => (9 : Fin 10)

private theorem root_mul_g : f g * g = 0 := by rw [g_root, zero_mul]

/-- The sixteen tight triangles in the order of the four orbits in
`n10/hand/LOCAL_RIGIDITY.md`. Each triple is oriented to have positive determinant. -/
def activeTriangles : Fin 16 → Fin 10 × Fin 10 × Fin 10 :=
  ![(A, D, O), (B, O, G), (C, F, P), (E, H, P),
    (A, O, E), (A, E, P), (B, F, O), (B, P, F),
    (A, G, H), (B, C, D), (C, D, E), (F, G, H),
    (A, O, P), (B, P, O), (E, P, O), (F, O, P)]

/-- Each of the sixteen positively oriented active triangles has determinant `2 Astar`. -/
theorem sarea_activeTriangles (i : Fin 16) :
    sarea (optimalConfiguration (activeTriangles i).1)
      (optimalConfiguration (activeTriangles i).2.1)
      (optimalConfiguration (activeTriangles i).2.2) = 2 * Astar := by
  have hg := g_root
  have hg' := root_mul_g
  unfold f at hg hg'
  fin_cases i <;>
    norm_num [activeTriangles, optimalConfiguration, sarea, Matrix.cons_val, a, Astar] <;>
    nlinarith only [hg, hg']

private abbrev Labels := Fin 10 × Fin 10 × Fin 10

private def labelsArea (t : Labels) : ℝ :=
  triangleArea (optimalConfiguration t.1) (optimalConfiguration t.2.1)
    (optimalConfiguration t.2.2)

private structure GapRow where
  /-- The representative oriented to have positive determinant. -/
  labels : Labels
  quadratic : ℤ
  linear : ℤ
  constant : ℤ
  /-- The left endpoint minimizes this row's gap on the root interval. -/
  minAtLower : Bool

private def gapTable : Fin 32 → GapRow :=
  ![⟨(A, B, C), 32, -46, 12, false⟩,
    ⟨(A, B, D), 50, -74, 20, false⟩,
    ⟨(A, B, E), 70, -100, 28, false⟩,
    ⟨(A, B, O), 53, -80, 20, false⟩,
    ⟨(A, B, P), 29, -40, 12, false⟩,
    ⟨(A, C, D), 18, -28, 8, false⟩,
    ⟨(A, C, E), 6, -18, 12, false⟩,
    ⟨(A, C, G), 6, -18, 12, false⟩,
    ⟨(A, C, F), 26, -44, 20, false⟩,
    ⟨(A, C, H), 0, -10, 8, false⟩,
    ⟨(A, D, P), 0, -10, 8, false⟩,
    ⟨(A, C, O), 9, -14, 4, false⟩,
    ⟨(C, D, O), 9, -14, 4, false⟩,
    ⟨(A, C, P), 9, -24, 12, false⟩,
    ⟨(A, D, E), -12, 10, 4, true⟩,
    ⟨(A, D, H), -12, 10, 4, true⟩,
    ⟨(A, D, G), -6, 2, 8, false⟩,
    ⟨(A, F, G), -32, 36, -4, true⟩,
    ⟨(A, O, F), 41, -60, 16, false⟩,
    ⟨(A, O, G), -3, 6, 0, true⟩,
    ⟨(A, P, G), 21, -44, 16, false⟩,
    ⟨(C, P, H), 21, -44, 16, false⟩,
    ⟨(A, O, H), -12, 20, -4, true⟩,
    ⟨(A, P, H), 12, -30, 12, false⟩,
    ⟨(C, D, G), 6, -8, 4, false⟩,
    ⟨(C, G, O), 24, -50, 16, false⟩,
    ⟨(C, P, O), 24, -50, 16, false⟩,
    ⟨(C, H, O), 27, -56, 16, false⟩,
    ⟨(A, D, O), 0, 0, 0, false⟩,
    ⟨(A, O, E), 0, 0, 0, false⟩,
    ⟨(A, G, H), 0, 0, 0, false⟩,
    ⟨(A, O, P), 0, 0, 0, false⟩]

private def GapRow.eval (r : GapRow) (x : ℝ) : ℝ :=
  (r.quadratic : ℝ) * x ^ 2 + (r.linear : ℝ) * x + (r.constant : ℝ)

private abbrev lower : ℝ := 63 / 200
private abbrev upper : ℝ := 79 / 250

private def GapRow.endpoint (r : GapRow) : ℝ :=
  if r.minAtLower then lower else upper

private theorem affine_nonneg (m b : ℝ) (hl : 0 ≤ m * lower + b) (hh : 0 ≤ m * upper + b) :
    0 ≤ m * g + b := by
  obtain hm | hm := le_total 0 m
  · calc
      0 ≤ (m * lower + b) + m * (g - lower) :=
        add_nonneg hl (mul_nonneg hm (sub_nonneg.mpr g_bounds.1.le))
      _ = m * g + b := by ring
  · calc
      0 ≤ (m * upper + b) + (-m) * (upper - g) :=
        add_nonneg hh (mul_nonneg (neg_nonneg.mpr hm) (sub_nonneg.mpr g_bounds.2.le))
      _ = m * g + b := by ring

/-- The secant slope from the selected endpoint, with the sign
chosen so that its endpoint tests are nonnegative. -/
private def GapRow.slope (r : GapRow) (x : ℝ) : ℝ :=
  (if r.minAtLower then 1 else -1) *
    ((r.quadratic : ℝ) * (x + r.endpoint) + (r.linear : ℝ))

private theorem GapRow.eval_endpoint_le (r : GapRow)
    (hl : 0 ≤ r.slope lower) (hh : 0 ≤ r.slope upper) : r.eval r.endpoint ≤ r.eval g := by
  cases h : r.minAtLower with
  | false =>
    simp only [GapRow.slope, GapRow.endpoint, h, Bool.false_eq_true, ↓reduceIte, neg_mul,
      one_mul] at hl hh
    have hs := affine_nonneg (-(r.quadratic : ℝ))
      (-(r.quadratic : ℝ) * upper - (r.linear : ℝ)) (by linarith) (by linarith)
    simp only [GapRow.eval, GapRow.endpoint, h, Bool.false_eq_true, ↓reduceIte]
    apply sub_nonneg.mp
    convert mul_nonneg (sub_nonneg.mpr g_bounds.2.le) hs using 1
    ring
  | true =>
    simp only [GapRow.slope, GapRow.endpoint, h, ↓reduceIte, one_mul] at hl hh
    have hs := affine_nonneg (r.quadratic : ℝ)
      ((r.quadratic : ℝ) * lower + (r.linear : ℝ)) (by linarith) (by linarith)
    simp only [GapRow.eval, GapRow.endpoint, h, ↓reduceIte]
    apply sub_nonneg.mp
    convert mul_nonneg (sub_nonneg.mpr g_bounds.1.le) hs using 1
    ring

private theorem gapTable_endpoint_le (i : Fin 32) :
    (gapTable i).eval (gapTable i).endpoint ≤ (gapTable i).eval g := by
  apply GapRow.eval_endpoint_le <;>
    fin_cases i <;> norm_num [gapTable, Matrix.cons_val, GapRow.slope, GapRow.endpoint]

private theorem gapTable_endpoint_nonneg (i : Fin 32) :
    0 ≤ (gapTable i).eval (gapTable i).endpoint := by
  fin_cases i <;> norm_num [gapTable, Matrix.cons_val, GapRow.eval, GapRow.endpoint]

private theorem gapTable_endpoint_pos (i : Fin 32) (hi : (i : ℕ) < 28) :
    0 < (gapTable i).eval (gapTable i).endpoint := by
  fin_cases i <;> norm_num [gapTable, Matrix.cons_val, GapRow.eval, GapRow.endpoint] at *

private theorem gapTable_signedArea (i : Fin 32) :
    let t := (gapTable i).labels
    sarea (optimalConfiguration t.1) (optimalConfiguration t.2.1) (optimalConfiguration t.2.2) / 2 =
      Astar + (gapTable i).eval g / 24 := by
  have hg := g_root
  have hg' := root_mul_g
  unfold f at hg hg'
  fin_cases i <;>
    norm_num [gapTable, optimalConfiguration, sarea, Matrix.cons_val, a, Astar, GapRow.eval] <;>
    nlinarith only [hg, hg']

private theorem labelsArea_gapTable (i : Fin 32) :
    labelsArea (gapTable i).labels = Astar + (gapTable i).eval g / 24 := by
  have hs := gapTable_signedArea i
  have hp := (gapTable_endpoint_nonneg i).trans (gapTable_endpoint_le i)
  unfold labelsArea
  rwa [triangleArea_eq, abs_of_pos (by linarith [Astar_pos])]

/-! ### Symmetries and coverage of the table -/

private def transposeLabel : Fin 10 → Fin 10 :=
  ![B, A, H, G, F, E, D, C, O, P]

private def halfTurnLabel : Fin 10 → Fin 10 :=
  ![E, F, G, H, A, B, C, D, P, O]

private def symmetryLabel : Fin 4 → (Fin 10 → Fin 10) :=
  ![id, transposeLabel, halfTurnLabel, transposeLabel ∘ halfTurnLabel]

private def modelSymmetry : Fin 4 → SquareSymmetry :=
  ![⟨false, false, false⟩, ⟨true, false, false⟩, ⟨false, true, true⟩, ⟨true, true, true⟩]

private theorem optimalConfiguration_symmetry (s : Fin 4) (i : Fin 10) :
    optimalConfiguration (symmetryLabel s i) = (modelSymmetry s).apply (optimalConfiguration i) := by
  fin_cases s <;> fin_cases i <;>
    simp [symmetryLabel, transposeLabel, halfTurnLabel, modelSymmetry, SquareSymmetry.apply,
      optimalConfiguration, Matrix.cons_val, Function.comp]

private def mapLabels (σ : Fin 10 → Fin 10) (t : Labels) : Labels :=
  (σ t.1, σ t.2.1, σ t.2.2)

private theorem labelsArea_map (s : Fin 4) (t : Labels) :
    labelsArea (mapLabels (symmetryLabel s) t) = labelsArea t := by
  unfold labelsArea mapLabels
  simp only [optimalConfiguration_symmetry, SquareSymmetry.triangleArea_apply]

/-- Sort three labels by their positions in the model. -/
def sortLabels (t : Fin 10 × Fin 10 × Fin 10) : Fin 10 × Fin 10 × Fin 10 :=
  let (i, j, k) := t
  if i ≤ j then
    if j ≤ k then (i, j, k) else if i ≤ k then (i, k, j) else (k, i, j)
  else
    if i ≤ k then (j, i, k) else if j ≤ k then (j, k, i) else (k, j, i)

private theorem labelsArea_sort (t : Labels) : labelsArea (sortLabels t) = labelsArea t := by
  rcases t with ⟨i, j, k⟩
  simp only [sortLabels]
  repeat' split
  all_goals
    unfold labelsArea
    first
    | rfl
    | exact triangleArea_swap₂₃ _ _ _
    | exact triangleArea_cycle _ _ _
    | exact triangleArea_swap₁₂ _ _ _
    | exact (triangleArea_cycle _ _ _).symm
    | exact triangleArea_swap₁₃ _ _ _

private def coveredLabels : List Labels :=
  (List.ofFn fun s : Fin 4 =>
    List.ofFn fun i : Fin 32 => sortLabels (mapLabels (symmetryLabel s) (gapTable i).labels)).flatten

private theorem mem_coveredLabels {t : Labels} (ht : t ∈ coveredLabels) :
    ∃ (s : Fin 4) (i : Fin 32), sortLabels (mapLabels (symmetryLabel s) (gapTable i).labels) = t := by
  obtain ⟨ts, hts, ht⟩ := List.mem_flatten.1 ht
  obtain ⟨s, rfl⟩ := List.mem_ofFn.1 hts
  obtain ⟨i, hi⟩ := List.mem_ofFn.1 ht
  exact ⟨s, i, hi⟩

/-- Exhaustiveness of the four images of each of the 32 representatives. -/
private theorem coveredLabels_complete :
    ∀ i j k : Fin 10, i < j → j < k → (i, j, k) ∈ coveredLabels := by
  decide +kernel

/-- Every triangle in the model has area at least the advertised minimum. -/
theorem le_area (i j k : Fin 10) (hij : i < j) (hjk : j < k) :
    Astar ≤ triangleArea (optimalConfiguration i) (optimalConfiguration j)
      (optimalConfiguration k) := by
  obtain ⟨s, r, hr⟩ := mem_coveredLabels (coveredLabels_complete i j k hij hjk)
  change Astar ≤ labelsArea (i, j, k)
  rw [← hr, labelsArea_sort, labelsArea_map, labelsArea_gapTable]
  linarith [(gapTable_endpoint_nonneg r).trans (gapTable_endpoint_le r)]

private theorem zeroGap_in_activeOrbits :
    ∀ (s : Fin 4) (r : Fin 32), 28 ≤ (r : ℕ) →
      ∃ i : Fin 16, sortLabels (activeTriangles i) =
        sortLabels (mapLabels (symmetryLabel s) (gapTable r).labels) := by
  decide +kernel

/-- The active triangle list contains sixteen distinct unordered triples. -/
theorem activeTriangles_distinct :
    Function.Injective (fun i => sortLabels (activeTriangles i)) := by
  show ∀ i j : Fin 16, sortLabels (activeTriangles i) = sortLabels (activeTriangles j) → i = j
  decide +kernel

/-- The sixteen active triples are exactly the triangles attaining the minimum area. -/
theorem area_eq_Astar_iff (i j k : Fin 10) (hij : i < j) (hjk : j < k) :
    triangleArea (optimalConfiguration i) (optimalConfiguration j) (optimalConfiguration k) =
      Astar ↔ ∃ t : Fin 16, sortLabels (activeTriangles t) = (i, j, k) := by
  change labelsArea (i, j, k) = Astar ↔ _
  constructor
  · intro heq
    obtain ⟨s, r, hr⟩ := mem_coveredLabels (coveredLabels_complete i j k hij hjk)
    rw [← hr, labelsArea_sort, labelsArea_map, labelsArea_gapTable] at heq
    have hir : 28 ≤ (r : ℕ) := by
      by_contra! h
      linarith [(gapTable_endpoint_pos r h).trans_le (gapTable_endpoint_le r)]
    obtain ⟨t, ht⟩ := zeroGap_in_activeOrbits s r hir
    exact ⟨t, ht.trans hr⟩
  · rintro ⟨t, ht⟩
    rw [← ht, labelsArea_sort]
    unfold labelsArea
    rw [triangleArea_eq, sarea_activeTriangles, abs_of_pos (by linarith [Astar_pos])]
    ring

end Heilbronn.Ten.Construction
