module

public import Heilbronn.Common.Config

/-!
# Boundary normalization of a maximizer

This is the normalization shared by the nine- and ten-point proofs. The square is a
minimum-area enclosing parallelogram for a positive-area maximizer. Every side is contacted
and the projection intervals of opposite contact sets overlap. Feasible shears produce a
double side in each opposite pair. The adjacent-corner shear creates a contact below the
top-left corner if both top corners are occupied.

The case-specific relabellings into named anchor configurations are in `Nine/Normalization`
and `Ten/Normalization`.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Normalization

variable {n : ℕ}

/-- A configuration lies in the square and has largest least triangle area. -/
def IsMaximizer (P : Fin n → Point) : Prop :=
  (∀ i, P i ∈ unitSquare) ∧
    ∀ Q : Fin n → Point, (∀ i, Q i ∈ unitSquare) → minTriangleArea Q ≤ minTriangleArea P

/-- Each pair of opposite contact intervals meets. The first pair of conditions concerns
bottom and top contacts, and the second concerns left and right contacts. -/
def ContactOverlap (P : Fin n → Point) : Prop :=
  (∃ i j, (P i).2 = 0 ∧ (P j).2 = 1 ∧ (P i).1 ≤ (P j).1) ∧
  (∃ i j, (P i).2 = 0 ∧ (P j).2 = 1 ∧ (P j).1 ≤ (P i).1) ∧
  (∃ i j, (P i).1 = 0 ∧ (P j).1 = 1 ∧ (P i).2 ≤ (P j).2) ∧
  (∃ i j, (P i).1 = 0 ∧ (P j).1 = 1 ∧ (P j).2 ≤ (P i).2)

/-! ### Normalization moves -/

/-- The determinant-one shear `(x, y) ↦ (x + t(y - ℓ), y)`. It fixes every point of the line
`y = ℓ`, keeps every `y`-coordinate, and preserves every triangle area. -/
def shearX (t ℓ : ℝ) (p : Point) : Point := (p.1 + t * (p.2 - ℓ), p.2)

/-- The transposed determinant-one shear `(x, y) ↦ (x, y + t(x - ℓ))`. -/
def shearY (t ℓ : ℝ) (p : Point) : Point := (p.1, p.2 + t * (p.1 - ℓ))

/-- One move of the normalization: a feasible shear (the configuration and its image both lie
in the square), a square symmetry, or a relabelling. -/
inductive NormStep {n : ℕ} : (Fin n → Point) → (Fin n → Point) → Prop
  /-- A feasible shear `shearX t ℓ`. -/
  | xShear {P : Fin n → Point} (t ℓ : ℝ) (hP : ∀ i, P i ∈ unitSquare)
      (hQ : ∀ i, shearX t ℓ (P i) ∈ unitSquare) : NormStep P (shearX t ℓ ∘ P)
  /-- A feasible shear `shearY t ℓ`. -/
  | yShear {P : Fin n → Point} (t ℓ : ℝ) (hP : ∀ i, P i ∈ unitSquare)
      (hQ : ∀ i, shearY t ℓ (P i) ∈ unitSquare) : NormStep P (shearY t ℓ ∘ P)
  /-- A symmetry of the square. -/
  | symmetry (P : Fin n → Point) (g : SquareSymmetry) : NormStep P (g.apply ∘ P)
  /-- A relabelling of the points. -/
  | relabel (P : Fin n → Point) (σ : Equiv.Perm (Fin n)) : NormStep P (P ∘ σ)

/-- `Q` is obtained from `P` by finitely many feasible shears, square symmetries and
relabellings. -/
def Normalizes : (Fin n → Point) → (Fin n → Point) → Prop := Relation.ReflTransGen NormStep

/-- The point `c` (in practice a corner of the square) is a point of the configuration. -/
def Occupied (P : Fin n → Point) (c : Point) : Prop := ∃ i, P i = c

/-! ### Auxiliary facts: shears, symmetries, relabellings -/

theorem shearX_apply (t ℓ : ℝ) (p : Point) : shearX t ℓ p = (p.1 + t * (p.2 - ℓ), p.2) := rfl

theorem shearY_apply (t ℓ : ℝ) (p : Point) : shearY t ℓ p = (p.1, p.2 + t * (p.1 - ℓ)) := rfl

theorem shearX_eq_affineMap (t ℓ : ℝ) : shearX t ℓ = affineMap 1 t 0 1 (-(t * ℓ)) 0 := by
  funext p; simp only [shearX, affineMap]; ext <;> ring

theorem shearY_eq_affineMap (t ℓ : ℝ) : shearY t ℓ = affineMap 1 0 t 1 0 (-(t * ℓ)) := by
  funext p; simp only [shearY, affineMap]; ext <;> ring

/-- A shear keeps the least triangle area. -/
theorem minTriangleArea_shearX {n : ℕ} (t ℓ : ℝ) (P : Fin n → Point) :
    minTriangleArea (shearX t ℓ ∘ P) = minTriangleArea P := by
  rw [shearX_eq_affineMap, minTriangleArea_affineMap]; simp

/-- A shear keeps the least triangle area. -/
theorem minTriangleArea_shearY {n : ℕ} (t ℓ : ℝ) (P : Fin n → Point) :
    minTriangleArea (shearY t ℓ ∘ P) = minTriangleArea P := by
  rw [shearY_eq_affineMap, minTriangleArea_affineMap]; simp

theorem isMaximizer_shearX {P : Fin n → Point} (hP : IsMaximizer P) {t ℓ : ℝ}
    (h : ∀ i, shearX t ℓ (P i) ∈ unitSquare) : IsMaximizer (shearX t ℓ ∘ P) :=
  ⟨h, fun Q hQ => by rw [minTriangleArea_shearX]; exact hP.2 Q hQ⟩

theorem isMaximizer_shearY {P : Fin n → Point} (hP : IsMaximizer P) {t ℓ : ℝ}
    (h : ∀ i, shearY t ℓ (P i) ∈ unitSquare) : IsMaximizer (shearY t ℓ ∘ P) :=
  ⟨h, fun Q hQ => by rw [minTriangleArea_shearY]; exact hP.2 Q hQ⟩

/-- A square symmetry keeps maximizers. -/
theorem isMaximizer_symm {P : Fin n → Point} (hP : IsMaximizer P) (g : SquareSymmetry) :
    IsMaximizer (g.apply ∘ P) :=
  ⟨fun i => g.apply_mem (hP.1 i), fun Q hQ => by
    rw [SquareSymmetry.minTriangleArea_comp]; exact hP.2 Q hQ⟩

/-- A relabelling keeps maximizers. -/
theorem isMaximizer_perm {P : Fin n → Point} (hP : IsMaximizer P) (σ : Equiv.Perm (Fin n)) :
    IsMaximizer (P ∘ σ) :=
  ⟨fun i => hP.1 (σ i), fun Q hQ => by rw [minTriangleArea_comp_perm]; exact hP.2 Q hQ⟩

/-- Positive least area requires at least three indices. -/
theorem three_le_of_min_pos {P : Fin n → Point} (hpos : 0 < minTriangleArea P) : 3 ≤ n := by
  by_contra! hn
  have : IsEmpty (Triple n) := ⟨fun t => by have := t.1.2.2.2; omega⟩
  rw [minTriangleArea_def, Real.iInf_of_isEmpty] at hpos
  exact (lt_irrefl _ hpos)

/-- Three distinct labels exist in any positive-area configuration. -/
private theorem exists_three_indices {P : Fin n → Point} (hpos : 0 < minTriangleArea P) :
    ∃ i j k : Fin n, i ≠ j ∧ j ≠ k ∧ i ≠ k := by
  have hn := three_le_of_min_pos hpos
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;>
    intro h <;> have := congrArg Fin.val h <;> simp only at this <;> omega

/-- A positive-area configuration cannot lie on one vertical line. -/
theorem not_forall_fst_eq {P : Fin n → Point} (hpos : 0 < minTriangleArea P) (u : ℝ) :
    ¬ ∀ i, (P i).1 = u := by
  intro h
  obtain ⟨i, j, k, hij, hjk, hik⟩ := exists_three_indices hpos
  apply sarea_ne_zero_of_min_pos hpos i j k hij hjk hik
  simp [sarea, h]

/-- A positive-area configuration cannot lie on one horizontal line. -/
theorem not_forall_snd_eq {P : Fin n → Point} (hpos : 0 < minTriangleArea P) (u : ℝ) :
    ¬ ∀ i, (P i).2 = u := by
  intro h
  obtain ⟨i, j, k, hij, hjk, hik⟩ := exists_three_indices hpos
  apply sarea_ne_zero_of_min_pos hpos i j k hij hjk hik
  simp [sarea, h]

/-- Two equal points make the triangle with any third point degenerate. -/
theorem injective_of_min_pos {P : Fin n → Point} (hpos : 0 < minTriangleArea P) :
    Function.Injective P := by
  intro i j h
  by_contra hij
  obtain ⟨a, b, c, hab, hbc, hac⟩ := exists_three_indices hpos
  have hk : ∃ k, k ≠ i ∧ k ≠ j := by
    by_contra hc
    have hmem (k : Fin n) : k = i ∨ k = j := by
      by_cases hki : k = i
      · exact Or.inl hki
      · exact Or.inr (by_contra fun hkj => hc ⟨k, hki, hkj⟩)
    rcases hmem a with h₁ | h₁ <;> rcases hmem b with h₂ | h₂ <;>
      rcases hmem c with h₃ | h₃ <;> (subst_vars; contradiction)
  obtain ⟨k, hki, hkj⟩ := hk
  apply sarea_ne_zero_of_min_pos hpos i j k hij hkj.symm hki.symm
  simp [sarea, h]

/-- A positive function on a finite type has a positive lower bound. -/
theorem exists_pos_le {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ β > 0, ∀ i, β ≤ f i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨f i, hf i, fun j => hi j (Finset.mem_univ j)⟩

/-! ### No feasible expansion -/

/-- No feasible affine expansion: `P` lies in the square, and every affine map sending all points
of `P` into the square has absolute determinant at most one (the square is a minimum-area
parallelogram containing `conv P`). This is the only consequence of maximality that the
normalization uses (`abs_det_le_one_of_isMaximizer`); it also holds for the image of an arbitrary
configuration under the affine map that sends a minimum-area enclosing parallelogram onto the
square. -/
def NoExpand (P : Fin n → Point) : Prop :=
  (∀ i, P i ∈ unitSquare) ∧ ∀ a b c d e f : ℝ,
    (∀ i, affineMap a b c d e f (P i) ∈ unitSquare) → |a * d - b * c| ≤ 1

/-- The composite of two affine maps. -/
theorem affineMap_comp (a b c d e f a' b' c' d' e' f' : ℝ) (p : Point) :
    affineMap a' b' c' d' e' f' (affineMap a b c d e f p) =
      affineMap (a' * a + b' * c) (a' * b + b' * d) (c' * a + d' * c) (c' * b + d' * d)
        (a' * e + b' * f + e') (c' * e + d' * f + f') p := by
  simp only [affineMap]; ext <;> ring

theorem det_comp (a b c d a' b' c' d' : ℝ) :
    (a' * a + b' * c) * (c' * b + d' * d) - (a' * b + b' * d) * (c' * a + d' * c) =
      (a' * d' - b' * c') * (a * d - b * c) := by ring

/-- An affine map of absolute determinant one keeps `NoExpand`. -/
theorem NoExpand.affine {P : Fin n → Point} (h : NoExpand P) {a b c d e f : ℝ}
    (hdet : |a * d - b * c| = 1) (hQ : ∀ i, affineMap a b c d e f (P i) ∈ unitSquare) :
    NoExpand (affineMap a b c d e f ∘ P) := by
  refine ⟨hQ, fun a' b' c' d' e' f' hT => ?_⟩
  have := h.2 _ _ _ _ _ _ fun i => by rw [← affineMap_comp]; exact hT i
  rwa [det_comp, abs_mul, hdet, mul_one] at this

/-- Every symmetry of the square is an affine map of absolute determinant one. -/
theorem symm_exists_affineMap (g : SquareSymmetry) :
    ∃ a b c d e f : ℝ, |a * d - b * c| = 1 ∧ g.apply = affineMap a b c d e f := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩
  · exact ⟨1, 0, 0, 1, 0, 0, by norm_num, by
      funext p; simp only [SquareSymmetry.apply, affineMap, Bool.false_eq_true, ↓reduceIte]
      ext <;> ring⟩
  · exact ⟨1, 0, 0, -1, 0, 1, by norm_num, by
      funext p; simp only [SquareSymmetry.apply, affineMap, Bool.false_eq_true, ↓reduceIte]
      ext <;> ring⟩
  · exact ⟨-1, 0, 0, 1, 1, 0, by norm_num, by
      funext p; simp only [SquareSymmetry.apply, affineMap, Bool.false_eq_true, ↓reduceIte]
      ext <;> ring⟩
  · exact ⟨-1, 0, 0, -1, 1, 1, by norm_num, by
      funext p; simp only [SquareSymmetry.apply, affineMap, Bool.false_eq_true, ↓reduceIte]
      ext <;> ring⟩
  · exact ⟨0, 1, 1, 0, 0, 0, by norm_num, by
      funext p; simp only [SquareSymmetry.apply, affineMap, Bool.false_eq_true, ↓reduceIte]
      ext <;> ring⟩
  · exact ⟨0, 1, -1, 0, 0, 1, by norm_num, by
      funext p; simp only [SquareSymmetry.apply, affineMap, Bool.false_eq_true, ↓reduceIte]
      ext <;> ring⟩
  · exact ⟨0, -1, 1, 0, 1, 0, by norm_num, by
      funext p; simp only [SquareSymmetry.apply, affineMap, Bool.false_eq_true, ↓reduceIte]
      ext <;> ring⟩
  · exact ⟨0, -1, -1, 0, 1, 1, by norm_num, by
      funext p; simp only [SquareSymmetry.apply, affineMap, ↓reduceIte]
      ext <;> ring⟩

theorem NoExpand.symm {P : Fin n → Point} (h : NoExpand P) (g : SquareSymmetry) :
    NoExpand (g.apply ∘ P) := by
  obtain ⟨a, b, c, d, e, f, hdet, hg⟩ := symm_exists_affineMap g
  have hQ : ∀ i, affineMap a b c d e f (P i) ∈ unitSquare := fun i => by
    rw [← hg]; exact g.apply_mem (h.1 i)
  rw [hg]; exact h.affine hdet hQ

theorem NoExpand.perm {P : Fin n → Point} (h : NoExpand P) (σ : Equiv.Perm (Fin n)) :
    NoExpand (P ∘ σ) :=
  ⟨fun i => h.1 (σ i), fun a b c d e f hT => h.2 a b c d e f fun i => by
    simpa using hT (σ.symm i)⟩

theorem NoExpand.shearX {P : Fin n → Point} (h : NoExpand P) {t ℓ : ℝ}
    (hQ : ∀ i, shearX t ℓ (P i) ∈ unitSquare) : NoExpand (shearX t ℓ ∘ P) := by
  rw [shearX_eq_affineMap] at hQ ⊢; exact h.affine (by norm_num) hQ

theorem NoExpand.shearY {P : Fin n → Point} (h : NoExpand P) {t ℓ : ℝ}
    (hQ : ∀ i, shearY t ℓ (P i) ∈ unitSquare) : NoExpand (shearY t ℓ ∘ P) := by
  rw [shearY_eq_affineMap] at hQ ⊢; exact h.affine (by norm_num) hQ

theorem noExpand_of_normalizes {P Q : Fin n → Point} (hP : NoExpand P) (h : Normalizes P Q) :
    NoExpand Q := by
  induction h with
  | refl => exact hP
  | tail _ hs ih =>
    cases hs with
    | xShear t ℓ _ hQ => exact ih.shearX hQ
    | yShear t ℓ _ hQ => exact ih.shearY hQ
    | symmetry g => exact ih.symm g
    | relabel σ => exact ih.perm σ

theorem isMaximizer_of_normalizes {P Q : Fin n → Point} (hP : IsMaximizer P)
    (h : Normalizes P Q) : IsMaximizer Q := by
  induction h with
  | refl => exact hP
  | tail _ hs ih =>
    cases hs with
    | xShear t ℓ _ hQ => exact isMaximizer_shearX ih hQ
    | yShear t ℓ _ hQ => exact isMaximizer_shearY ih hQ
    | symmetry g => exact isMaximizer_symm ih g
    | relabel σ => exact isMaximizer_perm ih σ

theorem minTriangleArea_of_normalizes {P Q : Fin n → Point} (h : Normalizes P Q) :
    minTriangleArea Q = minTriangleArea P := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    cases hs with
    | xShear t ℓ _ hQ => rw [minTriangleArea_shearX, ih]
    | yShear t ℓ _ hQ => rw [minTriangleArea_shearY, ih]
    | symmetry g => rw [SquareSymmetry.minTriangleArea_comp, ih]
    | relabel σ => rw [minTriangleArea_comp_perm, ih]

theorem comp_affine_rep {P Q : Fin n → Point} {a b c d e f : ℝ} {σ : Equiv.Perm (Fin n)}
    (hdet : |a * d - b * c| = 1) (hQ : ∀ i, Q i = affineMap a b c d e f (P (σ i)))
    {a' b' c' d' e' f' : ℝ} (hdet' : |a' * d' - b' * c'| = 1) :
    ∃ (A B C D E F : ℝ) (τ : Equiv.Perm (Fin n)), |A * D - B * C| = 1 ∧
      ∀ i, affineMap a' b' c' d' e' f' (Q i) = affineMap A B C D E F (P (τ i)) :=
  ⟨a' * a + b' * c, a' * b + b' * d, c' * a + d' * c, c' * b + d' * d, a' * e + b' * f + e',
    c' * e + d' * f + f', σ, by rw [det_comp, abs_mul, hdet', hdet, mul_one], fun i => by
    rw [hQ, affineMap_comp]⟩

/-- A normalization is a relabelling of an affine image of absolute determinant one. -/
theorem normalizes_affine {P Q : Fin n → Point} (h : Normalizes P Q) :
    ∃ (a b c d e f : ℝ) (σ : Equiv.Perm (Fin n)), |a * d - b * c| = 1 ∧
      ∀ i, Q i = affineMap a b c d e f (P (σ i)) := by
  induction h with
  | refl => exact ⟨1, 0, 0, 1, 0, 0, 1, by norm_num, fun i => by simp [affineMap]⟩
  | tail _ hs ih =>
    obtain ⟨a, b, c, d, e, f, σ, hdet, hQ⟩ := ih
    cases hs with
    | xShear t ℓ _ _ =>
      obtain ⟨A, B, C, D, E, F, τ, h₁, h₂⟩ := comp_affine_rep hdet hQ (a' := 1) (b' := t)
        (c' := 0) (d' := 1) (e' := -(t * ℓ)) (f' := 0) (by norm_num)
      exact ⟨A, B, C, D, E, F, τ, h₁, fun i => by
        rw [Function.comp_apply, shearX_eq_affineMap, h₂]⟩
    | yShear t ℓ _ _ =>
      obtain ⟨A, B, C, D, E, F, τ, h₁, h₂⟩ := comp_affine_rep hdet hQ (a' := 1) (b' := 0)
        (c' := t) (d' := 1) (e' := 0) (f' := -(t * ℓ)) (by norm_num)
      exact ⟨A, B, C, D, E, F, τ, h₁, fun i => by
        rw [Function.comp_apply, shearY_eq_affineMap, h₂]⟩
    | symmetry g =>
      obtain ⟨a', b', c', d', e', f', hg, hga⟩ := symm_exists_affineMap g
      obtain ⟨A, B, C, D, E, F, τ, h₁, h₂⟩ := comp_affine_rep hdet hQ hg
      exact ⟨A, B, C, D, E, F, τ, h₁, fun i => by rw [Function.comp_apply, hga, h₂]⟩
    | relabel τ =>
      exact ⟨a, b, c, d, e, f, σ * τ, hdet, fun i => by
        rw [Function.comp_apply, hQ]; rfl⟩

/-! ### The minimum-area enclosing parallelogram -/

/-- **The square is a minimum-area parallelogram containing `conv P`.** If the affine map
`(x, y) ↦ (ax + by + e, cx + dy + f)` sends every point of a maximizer `P` of positive least area
into the square, then `|ad - bc| ≤ 1`. The preimage of the square is an enclosing parallelogram of
area `1/|ad - bc|`, and a larger determinant would multiply every triangle area by more than one
(an affine map multiplies the least area by `|det|`, `minTriangleArea_affineMap`). -/
theorem abs_det_le_one_of_isMaximizer {P : Fin n → Point} (hP : IsMaximizer P)
    (hpos : 0 < minTriangleArea P) {a b c d e f : ℝ}
    (hT : ∀ i, affineMap a b c d e f (P i) ∈ unitSquare) : |a * d - b * c| ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have h1 := hP.2 (affineMap a b c d e f ∘ P) hT
  rw [minTriangleArea_affineMap] at h1
  nlinarith [mul_lt_mul_of_pos_right hlt hpos]

/-- A positive-area maximizer has no feasible expansion. -/
theorem noExpand_of_isMaximizer {P : Fin n → Point} (hP : IsMaximizer P)
    (hpos : 0 < minTriangleArea P) : NoExpand P :=
  ⟨hP.1, fun _ _ _ _ _ _ hT => abs_det_le_one_of_isMaximizer hP hpos hT⟩

/-- Some point has `x = 0` and some point has `x = 1`: otherwise the affine stretch
`x ↦ (x - x_min)/(x_max - x_min)` has determinant greater than one and keeps the points in the
square. -/
theorem exists_fst_eq_zero_one_of_noExpand {P : Fin n → Point} (hP : NoExpand P)
    (hpos : 0 < minTriangleArea P) : (∃ i, (P i).1 = 0) ∧ (∃ i, (P i).1 = 1) := by
  have hn := three_le_of_min_pos hpos
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_min_image Finset.univ (fun i => (P i).1) Finset.univ_nonempty
  obtain ⟨i₁, -, hi₁⟩ :=
    Finset.exists_max_image Finset.univ (fun i => (P i).1) Finset.univ_nonempty
  have hm : ∀ j, (P i₀).1 ≤ (P j).1 := fun j => hi₀ j (Finset.mem_univ _)
  have hM : ∀ j, (P j).1 ≤ (P i₁).1 := fun j => hi₁ j (Finset.mem_univ _)
  have h0 : 0 ≤ (P i₀).1 := (hP.1 i₀).1
  have h1 : (P i₁).1 ≤ 1 := (hP.1 i₁).2.1
  have hlt : (P i₀).1 < (P i₁).1 := by
    by_contra hle
    push Not at hle
    exact not_forall_fst_eq hpos (P i₀).1 fun j => le_antisymm ((hM j).trans hle) (hm j)
  have hw : 1 ≤ (P i₁).1 - (P i₀).1 := by
    by_contra hw
    push Not at hw
    set m := (P i₀).1
    set w := (P i₁).1 - (P i₀).1 with hw_def
    have hw0 : 0 < w := by linarith
    have key := hP.2 (1 / w) 0 0 1 (-m / w) 0 fun i => ?_
    · rw [mul_one, mul_zero, sub_zero, abs_of_pos (by positivity), div_le_one hw0] at key
      linarith
    · have hi := hP.1 i
      have e1 : 1 / w * (P i).1 + 0 * (P i).2 + -m / w = ((P i).1 - m) / w := by ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [affineMap, e1]; exact div_nonneg (by linarith [hm i]) hw0.le
      · simp only [affineMap, e1]; exact (div_le_one hw0).2 (by linarith [hM i])
      · simp only [affineMap]; linarith [hi.2.2.1]
      · simp only [affineMap]; linarith [hi.2.2.2]
  exact ⟨⟨i₀, by linarith⟩, ⟨i₁, by linarith⟩⟩

/-- Some point has `y = 0` and some point has `y = 1` (the transpose of
`exists_fst_eq_zero_one_of_noExpand`). -/
theorem exists_snd_eq_zero_one_of_noExpand {P : Fin n → Point} (hP : NoExpand P)
    (hpos : 0 < minTriangleArea P) : (∃ i, (P i).2 = 0) ∧ (∃ i, (P i).2 = 1) := by
  have h := exists_fst_eq_zero_one_of_noExpand (hP.symm ⟨true, false, false⟩)
    (by rwa [SquareSymmetry.minTriangleArea_comp])
  simpa [SquareSymmetry.apply] using h

/-- Every side of the square contains a point of a configuration of positive least area with
no feasible expansion. -/
theorem side_contacts_of_noExpand {P : Fin n → Point} (hP : NoExpand P)
    (hpos : 0 < minTriangleArea P) :
    (∃ i, (P i).1 = 0) ∧ (∃ i, (P i).2 = 0) ∧ (∃ i, (P i).1 = 1) ∧ (∃ i, (P i).2 = 1) := by
  obtain ⟨h1, h3⟩ := exists_fst_eq_zero_one_of_noExpand hP hpos
  obtain ⟨h2, h4⟩ := exists_snd_eq_zero_one_of_noExpand hP hpos
  exact ⟨h1, h2, h3, h4⟩

/-- One half of the overlap property: some bottom point is weakly left of some top point.
Otherwise every bottom point is strictly right of every top point, `b₋ > t₊`, and the affine map
`(x, y) ↦ (x, (y + β(x - b₋))/(1 - β(b₋ - t₊)))`, for small `β > 0`, keeps the points in the
square and has determinant `1/(1 - β(b₋ - t₊)) > 1`. -/
theorem exists_bottom_le_top_of_noExpand {P : Fin n → Point} (hP : NoExpand P)
    (hpos : 0 < minTriangleArea P) : ∃ i j, (P i).2 = 0 ∧ (P j).2 = 1 ∧ (P i).1 ≤ (P j).1 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨-, ⟨ib, hib⟩, -, ⟨it, hit⟩⟩ := side_contacts_of_noExpand hP hpos
  obtain ⟨i₀, hi₀m, hi₀⟩ := Finset.exists_min_image (Finset.univ.filter fun i => (P i).2 = 0)
    (fun i => (P i).1) ⟨ib, by simp [hib]⟩
  obtain ⟨j₀, hj₀m, hj₀⟩ := Finset.exists_max_image (Finset.univ.filter fun i => (P i).2 = 1)
    (fun i => (P i).1) ⟨it, by simp [hit]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀m hj₀m hi₀ hj₀
  set b := (P i₀).1 with hb
  set t := (P j₀).1 with ht
  have htb : t < b := hcon i₀ j₀ hi₀m hj₀m
  let : Nonempty (Fin n) := ⟨ib⟩
  obtain ⟨β₀, hβ₀, hβ₀le⟩ := exists_pos_le (fun k => min (if 0 < (P k).2 then (P k).2 else 1)
    (if (P k).2 < 1 then 1 - (P k).2 else 1)) (fun k => by
      apply lt_min <;> split_ifs <;> linarith)
  set β := min β₀ (1 / 2) with hβ_def
  have hβ0 : 0 < β := lt_min hβ₀ (by norm_num)
  have hβ1 : β ≤ 1 / 2 := min_le_right _ _
  have hββ₀ : β ≤ β₀ := min_le_left _ _
  have hβy : ∀ k, 0 < (P k).2 → β ≤ (P k).2 := fun k hk => by
    have := hβ₀le k
    simp only [hk, ↓reduceIte] at this
    linarith [min_le_left (P k).2 (if (P k).2 < 1 then 1 - (P k).2 else 1)]
  have hβy' : ∀ k, (P k).2 < 1 → β ≤ 1 - (P k).2 := fun k hk => by
    have := hβ₀le k
    simp only [hk, ↓reduceIte] at this
    linarith [min_le_right (if 0 < (P k).2 then (P k).2 else 1) (1 - (P k).2)]
  have hb1 : b ≤ 1 := (hP.1 i₀).2.1
  have ht0 : 0 ≤ t := (hP.1 j₀).1
  set δ := b - t with hδ_def
  have hδ : 0 < δ := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hD : 0 < 1 - β * δ := by nlinarith
  have hD1 : 1 - β * δ < 1 := by nlinarith [mul_pos hβ0 hδ]
  have key := hP.2 1 0 (β / (1 - β * δ)) (1 / (1 - β * δ)) 0 (-(β * b) / (1 - β * δ)) fun k => ?_
  · rw [one_mul, zero_mul, sub_zero, abs_of_pos (by positivity), div_le_one hD] at key
    linarith
  · have hk := hP.1 k
    have e1 : β / (1 - β * δ) * (P k).1 + 1 / (1 - β * δ) * (P k).2 + -(β * b) / (1 - β * δ)
        = (β * (P k).1 + (P k).2 - β * b) / (1 - β * δ) := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [affineMap]; linarith [hk.1]
    · simp only [affineMap]; linarith [hk.2.1]
    · simp only [affineMap, e1]
      apply div_nonneg _ hD.le
      rcases hk.2.2.1.eq_or_lt with h | h
      · have := hi₀ k h.symm
        nlinarith [mul_nonneg hβ0.le (sub_nonneg.2 this)]
      · have := hβy k h
        nlinarith [mul_le_mul_of_nonneg_left (show b - (P k).1 ≤ 1 by linarith [hk.1]) hβ0.le]
    · simp only [affineMap, e1]
      rw [div_le_one hD]
      rcases hk.2.2.2.lt_or_eq with h | h
      · have := hβy' k h
        nlinarith [mul_le_mul_of_nonneg_left (show (P k).1 - t ≤ 1 by linarith [hk.2.1])
          hβ0.le]
      · have := hj₀ k h
        nlinarith [mul_nonneg hβ0.le (sub_nonneg.2 this)]

/-- **Opposite contact intervals overlap in projection.** The `x`-ranges of the bottom and top
contacts meet, and so do the `y`-ranges of the left and right contacts (`ContactOverlap`). If,
say, the bottom interval lay strictly left of the top one, the tilt `v = y - αx` with small
`α > 0` would give an enclosing parallelogram of area `1 + α(b₊ - t₋) < 1`. -/
theorem contactOverlap_of_noExpand {P : Fin n → Point} (hP : NoExpand P)
    (hpos : 0 < minTriangleArea P) : ContactOverlap P := by
  have hpos' : ∀ g : SquareSymmetry, 0 < minTriangleArea (g.apply ∘ P) := fun g => by
    rwa [SquareSymmetry.minTriangleArea_comp]
  refine ⟨exists_bottom_le_top_of_noExpand hP hpos, ?_, ?_, ?_⟩
  · obtain ⟨i, j, h1, h2, h3⟩ :=
      exists_bottom_le_top_of_noExpand (hP.symm ⟨false, true, false⟩) (hpos' _)
    simp only [Function.comp, SquareSymmetry.apply, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3
    exact ⟨i, j, h1, h2, by linarith⟩
  · obtain ⟨i, j, h1, h2, h3⟩ :=
      exists_bottom_le_top_of_noExpand (hP.symm ⟨true, false, false⟩) (hpos' _)
    simp only [Function.comp, SquareSymmetry.apply, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3
    exact ⟨i, j, h1, h2, by linarith⟩
  · obtain ⟨i, j, h1, h2, h3⟩ :=
      exists_bottom_le_top_of_noExpand (hP.symm ⟨true, true, false⟩) (hpos' _)
    simp only [Function.comp, SquareSymmetry.apply, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3
    exact ⟨i, j, h1, h2, by linarith⟩

/-- Opposite contact intervals of a maximizer of positive least area overlap in projection
(`contactOverlap_of_noExpand`). -/
theorem contactOverlap_of_isMaximizer {P : Fin n → Point} (hP : IsMaximizer P)
    (hpos : 0 < minTriangleArea P) : ContactOverlap P :=
  contactOverlap_of_noExpand (noExpand_of_isMaximizer hP hpos) hpos

/-! ### Adjacent occupied corners -/

/-- The limiting horizontal shear about the top edge brings a point below that edge
onto the left edge. A specified bottom contact bounds the shear parameter. -/
theorem exists_top_fixed_left_shear {P : Fin n → Point} (hP : ∀ i, P i ∈ unitSquare)
    (j : Fin n) (hj : (P j).2 = 0) :
    ∃ s, 0 ≤ s ∧ s ≤ (P j).1 ∧ (∀ i, shearX s 1 (P i) ∈ unitSquare) ∧
      ∃ k, (shearX s 1 (P k)).1 = 0 ∧ (P k).2 < 1 := by
  classical
  obtain ⟨k, hkm, hk⟩ := Finset.exists_min_image (Finset.univ.filter fun i => (P i).2 < 1)
    (fun i => (P i).1 / (1 - (P i).2)) ⟨j, by simp [hj]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkm hk
  let s := (P k).1 / (1 - (P k).2)
  have hs : 0 ≤ s := div_nonneg (hP k).1 (by linarith)
  refine ⟨s, hs, ?_, ?_, k, ?_, hkm⟩
  · simpa [hj] using hk j (by simp [hj])
  · intro i
    obtain ⟨hx0, hx1, hy0, hy1⟩ := hP i
    rw [shearX_apply]
    refine ⟨?_, ?_, hy0, hy1⟩
    · rcases hy1.lt_or_eq with h | h
      · have hle : s ≤ (P i).1 / (1 - (P i).2) := hk i h
        rw [le_div_iff₀ (by linarith)] at hle
        linarith
      · simp [h, hx0]
    · linarith [mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hy1)]
  · simp only [shearX_apply, s]
    field_simp
    ring

/-- The adjacent-corner shear keeps the two top corners and produces a left contact below them. -/
theorem exists_adjacent_shear_of_noExpand {P : Fin n → Point} (hP : NoExpand P)
    (hpos : 0 < minTriangleArea P) (hD : Occupied P (0, 1)) (hC : Occupied P (1, 1))
    (_hL : ¬ ∃ k, (P k).1 = 0 ∧ (P k).2 < 1) :
    ∃ s, (∀ i, shearX s 1 (P i) ∈ unitSquare) ∧
      Occupied (shearX s 1 ∘ P) (0, 1) ∧ Occupied (shearX s 1 ∘ P) (1, 1) ∧
      ∃ k, (shearX s 1 (P k)).1 = 0 ∧ (shearX s 1 (P k)).2 < 1 := by
  obtain ⟨iD, hiD⟩ := hD
  obtain ⟨iC, hiC⟩ := hC
  obtain ⟨-, ⟨j, hj⟩, -, -⟩ := side_contacts_of_noExpand hP hpos
  obtain ⟨s, -, -, hfeas, k, hkx, hky⟩ := exists_top_fixed_left_shear hP.1 j hj
  exact ⟨s, hfeas, ⟨iD, by simp [hiD, shearX_apply]⟩, ⟨iC, by simp [hiC, shearX_apply]⟩,
    k, hkx, hky⟩

/-! ### Sides and incidences -/

/-- The four sides of the unit square. -/
inductive Side
  | left
  | bottom
  | right
  | top

/-- `S.Contains p`: the point `p` lies on the line of side `S` (`x = 0`, `y = 0`, `x = 1` or
`y = 1`; for points of the square, on the side itself). -/
def Side.Contains : Side → Point → Prop
  | .left, p => p.1 = 0
  | .bottom, p => p.2 = 0
  | .right, p => p.1 = 1
  | .top, p => p.2 = 1

/-- The boundary incidences of `P`: the pairs `(i, S)` with `P i` on side `S`. A corner point
gives two incidences, so there are at most eight for a configuration of positive least area. -/
def incidences (P : Fin n → Point) : Set (Fin n × Side) := {x | x.2.Contains (P x.1)}

/-- Side `S` carries two distinct points of `P`. -/
def TwoContacts (P : Fin n → Point) (S : Side) : Prop :=
  ∃ i j, i ≠ j ∧ S.Contains (P i) ∧ S.Contains (P j)

/-! ### The contact-increasing shear -/

/-- The one-dimensional core of `exists_contact_shear_of_noExpand`. Coordinates `x k ∈ [0,1]` are moved to
`x k + t (y k - ℓ)`; the points with `x k ∈ {0, 1}` have `y k = ℓ` and do not move, and some
`y k ≠ ℓ`. The largest feasible `t > 0` keeps every coordinate in `[0,1]` and sends some
`x k ∉ {0, 1}` to `0` or `1`. -/
theorem shear_core (x y : Fin n → ℝ) (ℓ : ℝ) (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1)
    (hb : ∀ k, (x k = 0 ∨ x k = 1) → y k = ℓ) (hne : ∃ k, y k ≠ ℓ) :
    ∃ t, (∀ k, 0 ≤ x k + t * (y k - ℓ) ∧ x k + t * (y k - ℓ) ≤ 1) ∧
      ∃ k, x k ≠ 0 ∧ x k ≠ 1 ∧ (x k + t * (y k - ℓ) = 0 ∨ x k + t * (y k - ℓ) = 1) := by
  classical
  obtain ⟨k₁, hk₁⟩ := hne
  let bd : Fin n → ℝ := fun k => if ℓ < y k then (1 - x k) / (y k - ℓ) else x k / (ℓ - y k)
  obtain ⟨k₀, hk₀m, hk₀⟩ := Finset.exists_min_image (Finset.univ.filter fun k => y k ≠ ℓ) bd
    ⟨k₁, by simp [hk₁]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₀m hk₀
  have hint : ∀ k, y k ≠ ℓ → 0 < x k ∧ x k < 1 := fun k hk =>
    ⟨lt_of_le_of_ne (hx k).1 fun h => hk (hb k (Or.inl h.symm)),
      lt_of_le_of_ne (hx k).2 fun h => hk (hb k (Or.inr h))⟩
  have hbd : ∀ k, y k ≠ ℓ → 0 < bd k := fun k hk => by
    obtain ⟨h1, h2⟩ := hint k hk
    simp only [bd]
    split_ifs with h
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos h1 (by have := lt_of_le_of_ne (not_lt.1 h) hk; linarith)
  have ht : 0 < bd k₀ := hbd k₀ hk₀m
  refine ⟨bd k₀, fun k => ?_, k₀, ne_of_gt (hint k₀ hk₀m).1, ne_of_lt (hint k₀ hk₀m).2, ?_⟩
  · rcases lt_trichotomy (y k) ℓ with h | h | h
    · have hle := hk₀ k h.ne
      simp only [bd, not_lt.2 h.le, ↓reduceIte] at hle
      rw [le_div_iff₀ (by linarith)] at hle
      constructor <;> nlinarith [(hx k).1, (hx k).2]
    · rw [h, sub_self, mul_zero, add_zero]; exact hx k
    · have hle := hk₀ k h.ne'
      simp only [bd, h, ↓reduceIte] at hle
      rw [le_div_iff₀ (by linarith)] at hle
      constructor <;> nlinarith [(hx k).1, (hx k).2]
  · simp only [bd]
    split_ifs with h
    · right
      rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.2 h))]; ring
    · left
      have h' : y k₀ < ℓ := lt_of_le_of_ne (not_lt.1 h) hk₀m
      have e : y k₀ - ℓ = -(ℓ - y k₀) := by ring
      rw [e, mul_neg, div_mul_cancel₀ _ (ne_of_gt (sub_pos.2 h'))]; ring

/-- **The contact-increasing shear.** Let `P` be a configuration of positive least area with no
feasible expansion.
* If `P` has exactly one point `L = (0, ℓ)` on the left side and exactly one point `R = (1, r)` on
  the right side (so `r = ℓ` by overlap), the shear `F_t(x, y) = (x + t(y - ℓ), y)` at the finite
  positive endpoint `t₊` of its feasible interval keeps every point in the square and every
  boundary incidence, and creates a new left or right incidence.
* The analogous assertion holds for the bottom and top sides, with the transposed shear
  `(x, y) ↦ (x, y + t(x - ℓ))`. -/
theorem exists_contact_shear_of_noExpand {P : Fin n → Point} (hP : NoExpand P) (hpos : 0 < minTriangleArea P) :
    ((∃! i, (P i).1 = 0) → (∃! i, (P i).1 = 1) →
      ∃ t ℓ : ℝ, (∀ i, shearX t ℓ (P i) ∈ unitSquare) ∧
        incidences P ⊆ incidences (shearX t ℓ ∘ P) ∧
        ∃ i, (P i).1 ≠ 0 ∧ (P i).1 ≠ 1 ∧
          ((shearX t ℓ (P i)).1 = 0 ∨ (shearX t ℓ (P i)).1 = 1)) ∧
    ((∃! i, (P i).2 = 0) → (∃! i, (P i).2 = 1) →
      ∃ t ℓ : ℝ, (∀ i, shearY t ℓ (P i) ∈ unitSquare) ∧
        incidences P ⊆ incidences (shearY t ℓ ∘ P) ∧
        ∃ i, (P i).2 ≠ 0 ∧ (P i).2 ≠ 1 ∧
          ((shearY t ℓ (P i)).2 = 0 ∨ (shearY t ℓ (P i)).2 = 1)) := by
  obtain ⟨hov1, hov2, hov3, hov4⟩ := contactOverlap_of_noExpand hP hpos
  refine ⟨fun hL hR => ?_, fun hB hT => ?_⟩
  · obtain ⟨iL, hiL, huL⟩ := hL
    obtain ⟨iR, hiR, huR⟩ := hR
    obtain ⟨i3, j3, h3a, h3b, h3c⟩ := hov3
    obtain ⟨i4, j4, h4a, h4b, h4c⟩ := hov4
    rw [huL i3 h3a, huR j3 h3b] at h3c
    rw [huL i4 h4a, huR j4 h4b] at h4c
    have hb : ∀ k, ((P k).1 = 0 ∨ (P k).1 = 1) → (P k).2 = (P iL).2 := by
      rintro k (h | h)
      · rw [huL k h]
      · rw [huR k h]; exact le_antisymm h4c h3c
    obtain ⟨t, hfeas, k, hk0, hk1, hk⟩ := shear_core (fun k => (P k).1) (fun k => (P k).2)
      (P iL).2 (fun k => ⟨(hP.1 k).1, (hP.1 k).2.1⟩) hb
      (by by_contra h; push Not at h; exact not_forall_snd_eq hpos _ h)
    have hfeas' : ∀ i, shearX t (P iL).2 (P i) ∈ unitSquare := fun i =>
      ⟨(hfeas i).1, (hfeas i).2, (hP.1 i).2.2.1, (hP.1 i).2.2.2⟩
    refine ⟨t, (P iL).2, hfeas', ?_, k, hk0, hk1, hk⟩
    rintro ⟨i, S⟩ hi
    change S.Contains (P i) at hi
    change S.Contains (shearX t (P iL).2 (P i))
    cases S <;> simp only [Side.Contains, shearX_apply] at hi ⊢
    · rw [hb i (Or.inl hi), sub_self, mul_zero, add_zero, hi]
    · exact hi
    · rw [hb i (Or.inr hi), sub_self, mul_zero, add_zero, hi]
    · exact hi
  · obtain ⟨iB, hiB, huB⟩ := hB
    obtain ⟨iT, hiT, huT⟩ := hT
    obtain ⟨i1, j1, h1a, h1b, h1c⟩ := hov1
    obtain ⟨i2, j2, h2a, h2b, h2c⟩ := hov2
    rw [huB i1 h1a, huT j1 h1b] at h1c
    rw [huB i2 h2a, huT j2 h2b] at h2c
    have hb : ∀ k, ((P k).2 = 0 ∨ (P k).2 = 1) → (P k).1 = (P iB).1 := by
      rintro k (h | h)
      · rw [huB k h]
      · rw [huT k h]; exact le_antisymm h2c h1c
    obtain ⟨t, hfeas, k, hk0, hk1, hk⟩ := shear_core (fun k => (P k).2) (fun k => (P k).1)
      (P iB).1 (fun k => ⟨(hP.1 k).2.2.1, (hP.1 k).2.2.2⟩) hb
      (by by_contra h; push Not at h; exact not_forall_fst_eq hpos _ h)
    have hfeas' : ∀ i, shearY t (P iB).1 (P i) ∈ unitSquare := fun i =>
      ⟨(hP.1 i).1, (hP.1 i).2.1, (hfeas i).1, (hfeas i).2⟩
    refine ⟨t, (P iB).1, hfeas', ?_, k, hk0, hk1, hk⟩
    rintro ⟨i, S⟩ hi
    change S.Contains (P i) at hi
    change S.Contains (shearY t (P iB).1 (P i))
    cases S <;> simp only [Side.Contains, shearY_apply] at hi ⊢
    · exact hi
    · rw [hb i (Or.inl hi), sub_self, mul_zero, add_zero, hi]
    · exact hi
    · rw [hb i (Or.inr hi), sub_self, mul_zero, add_zero, hi]

/-- The contact-increasing shear (`exists_contact_shear_of_noExpand`) for a maximizer of positive least area;
the sheared configuration is again a maximizer. -/
theorem exists_contact_shear {P : Fin n → Point} (hP : IsMaximizer P) (hpos : 0 < minTriangleArea P) :
    ((∃! i, (P i).1 = 0) → (∃! i, (P i).1 = 1) →
      ∃ t ℓ : ℝ, (∀ i, shearX t ℓ (P i) ∈ unitSquare) ∧ IsMaximizer (shearX t ℓ ∘ P) ∧
        incidences P ⊆ incidences (shearX t ℓ ∘ P) ∧
        ∃ i, (P i).1 ≠ 0 ∧ (P i).1 ≠ 1 ∧
          ((shearX t ℓ (P i)).1 = 0 ∨ (shearX t ℓ (P i)).1 = 1)) ∧
    ((∃! i, (P i).2 = 0) → (∃! i, (P i).2 = 1) →
      ∃ t ℓ : ℝ, (∀ i, shearY t ℓ (P i) ∈ unitSquare) ∧ IsMaximizer (shearY t ℓ ∘ P) ∧
        incidences P ⊆ incidences (shearY t ℓ ∘ P) ∧
        ∃ i, (P i).2 ≠ 0 ∧ (P i).2 ≠ 1 ∧
          ((shearY t ℓ (P i)).2 = 0 ∨ (shearY t ℓ (P i)).2 = 1)) := by
  obtain ⟨h1, h2⟩ := exists_contact_shear_of_noExpand (noExpand_of_isMaximizer hP hpos) hpos
  refine ⟨fun hL hR => ?_, fun hB hT => ?_⟩
  · obtain ⟨t, ℓ, hf, hinc, k, hk⟩ := h1 hL hR
    exact ⟨t, ℓ, hf, isMaximizer_shearX hP hf, hinc, k, hk⟩
  · obtain ⟨t, ℓ, hf, hinc, k, hk⟩ := h2 hB hT
    exact ⟨t, ℓ, hf, isMaximizer_shearY hP hf, hinc, k, hk⟩

/-- A contacted side with more than one contact carries two distinct points. -/
theorem twoContacts_of_not_unique {P : Fin n → Point} {S : Side} (h : ∃ i, S.Contains (P i))
    (hu : ¬ ∃! i, S.Contains (P i)) : TwoContacts P S := by
  obtain ⟨i, hi⟩ := h
  by_contra hc
  exact hu ⟨i, hi, fun j hj => by_contra fun hji => hc ⟨j, i, hji, hj, hi⟩⟩

/-- One horizontal shear, when needed, produces a double vertical side. -/
theorem exists_leftRight_twoContacts_of_noExpand {P : Fin n → Point} (hP : NoExpand P)
    (hpos : 0 < minTriangleArea P) :
    ∃ Q, Normalizes P Q ∧ (TwoContacts Q .left ∨ TwoContacts Q .right) := by
  obtain ⟨hl, -, hr, -⟩ := side_contacts_of_noExpand hP hpos
  by_cases hu : (∃! i, (P i).1 = 0) ∧ (∃! i, (P i).1 = 1)
  · obtain ⟨t, ℓ, hfeas, hinc, k, hk0, hk1, hk⟩ := (exists_contact_shear_of_noExpand hP hpos).1 hu.1 hu.2
    refine ⟨shearX t ℓ ∘ P, .single (.xShear t ℓ hP.1 hfeas), ?_⟩
    obtain ⟨iL, hiL, -⟩ := hu.1
    obtain ⟨iR, hiR, -⟩ := hu.2
    rcases hk with hk | hk
    · left
      exact ⟨k, iL, by rintro rfl; exact hk0 hiL, hk,
        hinc (show (iL, Side.left) ∈ incidences P from hiL)⟩
    · right
      exact ⟨k, iR, by rintro rfl; exact hk1 hiR, hk,
        hinc (show (iR, Side.right) ∈ incidences P from hiR)⟩
  · refine ⟨P, .refl, ?_⟩
    rw [not_and_or] at hu
    rcases hu with hu | hu
    · exact Or.inl (twoContacts_of_not_unique hl hu)
    · exact Or.inr (twoContacts_of_not_unique hr hu)
/-- One vertical shear, when needed, produces a double horizontal side and keeps every
first coordinate. -/
theorem exists_bottomTop_twoContacts_of_noExpand {P : Fin n → Point} (hP : NoExpand P)
    (hpos : 0 < minTriangleArea P) :
    ∃ Q, Normalizes P Q ∧ (∀ i, (Q i).1 = (P i).1) ∧
      (TwoContacts Q .bottom ∨ TwoContacts Q .top) := by
  obtain ⟨-, hb, -, ht⟩ := side_contacts_of_noExpand hP hpos
  by_cases hu : (∃! i, (P i).2 = 0) ∧ (∃! i, (P i).2 = 1)
  · obtain ⟨t, ℓ, hfeas, hinc, k, hk0, hk1, hk⟩ := (exists_contact_shear_of_noExpand hP hpos).2 hu.1 hu.2
    refine ⟨shearY t ℓ ∘ P, .single (.yShear t ℓ hP.1 hfeas), fun _ => rfl, ?_⟩
    obtain ⟨iB, hiB, -⟩ := hu.1
    obtain ⟨iT, hiT, -⟩ := hu.2
    rcases hk with hk | hk
    · left
      exact ⟨k, iB, by rintro rfl; exact hk0 hiB, hk,
        hinc (show (iB, Side.bottom) ∈ incidences P from hiB)⟩
    · right
      exact ⟨k, iT, by rintro rfl; exact hk1 hiT, hk,
        hinc (show (iT, Side.top) ∈ incidences P from hiT)⟩
  · refine ⟨P, .refl, fun _ => rfl, ?_⟩
    rw [not_and_or] at hu
    rcases hu with hu | hu
    · exact Or.inl (twoContacts_of_not_unique hb hu)
    · exact Or.inr (twoContacts_of_not_unique ht hu)

/-- At most two shears give a side with two contacts in each opposite pair. -/
theorem exists_twoContacts_of_noExpand {P : Fin n → Point} (hP : NoExpand P)
    (hpos : 0 < minTriangleArea P) :
    ∃ Q : Fin n → Point, Normalizes P Q ∧
      (TwoContacts Q .left ∨ TwoContacts Q .right) ∧
      (TwoContacts Q .bottom ∨ TwoContacts Q .top) := by
  obtain ⟨P₁, hPP₁, hLR⟩ := exists_leftRight_twoContacts_of_noExpand hP hpos
  obtain ⟨Q, hP₁Q, hx, hBT⟩ := exists_bottomTop_twoContacts_of_noExpand
    (noExpand_of_normalizes hP hPP₁) (by rwa [minTriangleArea_of_normalizes hPP₁])
  refine ⟨Q, hPP₁.trans hP₁Q, ?_, hBT⟩
  rcases hLR with ⟨i, j, hij, hi, hj⟩ | ⟨i, j, hij, hi, hj⟩
  · exact Or.inl ⟨i, j, hij, (hx i).trans hi, (hx j).trans hj⟩
  · exact Or.inr ⟨i, j, hij, (hx i).trans hi, (hx j).trans hj⟩

/-- `exists_twoContacts_of_noExpand` for a maximizer of positive least area: the normalized `Q` is again
a maximizer, with the same least area. -/
theorem exists_twoContacts {P : Fin n → Point} (hP : IsMaximizer P) (hpos : 0 < minTriangleArea P) :
    ∃ Q : Fin n → Point, Normalizes P Q ∧ IsMaximizer Q ∧
      minTriangleArea Q = minTriangleArea P ∧
      (TwoContacts Q .left ∨ TwoContacts Q .right) ∧
      (TwoContacts Q .bottom ∨ TwoContacts Q .top) := by
  obtain ⟨Q, hPQ, h1, h2⟩ := exists_twoContacts_of_noExpand (noExpand_of_isMaximizer hP hpos) hpos
  exact ⟨Q, hPQ, isMaximizer_of_normalizes hP hPQ, minTriangleArea_of_normalizes hPQ, h1, h2⟩

/-! ### The three forms without adjacent occupied corners -/

/-- Interval selection for a pair of opposite sides. The contacts of the two sides are the
indices with `A i`, respectively `B i`, at positions `u i` along the sides. If the two contact
ranges overlap and one side has two distinct positions, then one side has two contacts `i, j`
with `u i < u j` and the other side a contact `k` with `u i ≤ u k ≤ u j`. -/
theorem interval_select (u : Fin n → ℝ) (A B : Fin n → Prop)
    (h1 : ∃ i j, A i ∧ B j ∧ u i ≤ u j) (h2 : ∃ i j, A i ∧ B j ∧ u j ≤ u i)
    (h3 : (∃ i j, A i ∧ A j ∧ u i < u j) ∨ (∃ i j, B i ∧ B j ∧ u i < u j)) :
    (∃ i j k, A i ∧ A j ∧ B k ∧ u i < u j ∧ u i ≤ u k ∧ u k ≤ u j) ∨
      (∃ i j k, B i ∧ B j ∧ A k ∧ u i < u j ∧ u i ≤ u k ∧ u k ≤ u j) := by
  classical
  obtain ⟨i1, j1, hA1, hB1, hu1⟩ := h1
  obtain ⟨i2, j2, hA2, hB2, hu2⟩ := h2
  obtain ⟨amin, haminm, hamin⟩ :=
    Finset.exists_min_image (Finset.univ.filter A) u ⟨i1, by simp [hA1]⟩
  obtain ⟨amax, hamaxm, hamax⟩ :=
    Finset.exists_max_image (Finset.univ.filter A) u ⟨i1, by simp [hA1]⟩
  obtain ⟨bmin, hbminm, hbmin⟩ :=
    Finset.exists_min_image (Finset.univ.filter B) u ⟨j1, by simp [hB1]⟩
  obtain ⟨bmax, hbmaxm, hbmax⟩ :=
    Finset.exists_max_image (Finset.univ.filter B) u ⟨j1, by simp [hB1]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at haminm hamaxm hbminm hbmaxm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hamin hamax hbmin hbmax
  have k1 : u amin ≤ u bmax := (hamin i1 hA1).trans (hu1.trans (hbmax j1 hB1))
  have k2 : u bmin ≤ u amax := (hbmin j2 hB2).trans (hu2.trans (hamax i2 hA2))
  by_cases c1 : u amin < u amax ∧ u amin ≤ u bmin
  · exact Or.inl ⟨amin, amax, bmin, haminm, hamaxm, hbminm, c1.1, c1.2, k2⟩
  · refine Or.inr ⟨bmin, bmax, amin, hbminm, hbmaxm, haminm, ?_, ?_, k1⟩
    · by_cases c2 : u amin < u amax
      · have : u bmin < u amin := lt_of_not_ge fun h => c1 ⟨c2, h⟩
        linarith
      · rcases h3 with ⟨i, j, hi, hj, hij⟩ | ⟨i, j, hi, hj, hij⟩
        · exact absurd (((hamin i hi).trans_lt hij).trans_le (hamax j hj)) c2
        · exact ((hbmin i hi).trans_lt hij).trans_le (hbmax j hj)
    · by_cases c2 : u amin < u amax
      · exact le_of_lt (lt_of_not_ge fun h => c1 ⟨c2, h⟩)
      · exact k2.trans (not_lt.1 c2)

/-- No corner of the square is a point of the configuration. -/
def NoCorner (P : Fin n → Point) : Prop :=
  ∀ i, ¬ (((P i).1 = 0 ∨ (P i).1 = 1) ∧ ((P i).2 = 0 ∨ (P i).2 = 1))

theorem noCorner_of_not_occupied {P : Fin n → Point}
    (h : ¬ Occupied P (0, 0) ∧ ¬ Occupied P (1, 0) ∧ ¬ Occupied P (0, 1) ∧
      ¬ Occupied P (1, 1)) : NoCorner P := by
  rintro i ⟨h1 | h1, h2 | h2⟩
  · exact h.1 ⟨i, Prod.ext h1 h2⟩
  · exact h.2.2.1 ⟨i, Prod.ext h1 h2⟩
  · exact h.2.1 ⟨i, Prod.ext h1 h2⟩
  · exact h.2.2.2 ⟨i, Prod.ext h1 h2⟩

/-- A square symmetry permutes the corners. -/
theorem noCorner_symm {P : Fin n → Point} (g : SquareSymmetry) (h : NoCorner P) :
    NoCorner (g.apply ∘ P) := by
  rintro i ⟨h1, h2⟩
  apply h i
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp only [Function.comp, SquareSymmetry.apply, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> refine ⟨?_, ?_⟩ <;>
    first | (left; linarith) | (right; linarith)

/-- The inverse of a square symmetry. -/
def symInv (g : SquareSymmetry) : SquareSymmetry :=
  ⟨g.swap, if g.swap then g.flipY else g.flipX, if g.swap then g.flipX else g.flipY⟩

theorem symInv_apply_apply (g : SquareSymmetry) (p : Point) :
    (symInv g).apply (g.apply p) = p := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> simp [symInv, SquareSymmetry.apply]

theorem apply_symInv_apply (g : SquareSymmetry) (p : Point) :
    g.apply ((symInv g).apply p) = p := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> simp [symInv, SquareSymmetry.apply]

/-- The composition of two square symmetries. -/
def symComp (g h : SquareSymmetry) : SquareSymmetry :=
  ⟨xor g.swap h.swap, xor g.flipX (if g.swap then h.flipY else h.flipX),
    xor g.flipY (if g.swap then h.flipX else h.flipY)⟩

theorem symComp_apply (g h : SquareSymmetry) (p : Point) :
    (symComp g h).apply p = g.apply (h.apply p) := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> rcases h with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [symComp, SquareSymmetry.apply]

theorem continuous_symm_apply (g : SquareSymmetry) : Continuous g.apply := by
  rcases g with ⟨_ | _, _ | _, _ | _⟩ <;> unfold SquareSymmetry.apply <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem occupied_symm {M : Fin n → Point} (g : SquareSymmetry) {c c' : Point}
    (hc : g.apply c = c') (h : Occupied M c) : Occupied (g.apply ∘ M) c' := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by simp only [Function.comp_apply, hi, hc]⟩

theorem not_occupied_symm {M : Fin n → Point} (g : SquareSymmetry) {c c' : Point}
    (hc : g.apply c = c') (h : ¬ Occupied M c) : ¬ Occupied (g.apply ∘ M) c' := by
  rintro ⟨i, hi⟩
  refine h ⟨i, ?_⟩
  have := congrArg (symInv g).apply (hi.trans hc.symm)
  simpa only [Function.comp_apply, symInv_apply_apply] using this

/-- Relabelling keeps exactly the same points occupied. -/
theorem occupied_comp_perm_iff {P : Fin n → Point} (σ : Equiv.Perm (Fin n)) (q : Point) :
    Occupied (P ∘ σ) q ↔ Occupied P q := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨σ i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨σ.symm i, by simpa using hi⟩

end Heilbronn.Normalization
