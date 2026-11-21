module

public import Heilbronn.Ten.EightBoundary.LineCatalogue
public import Heilbronn.Ten.EightBoundary.LineCaps

/-!
# Chords of the eight-contact octagon

Common area identities, support half-planes of the boundary vertices, and
the capacity bounds transported by a rotation.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary

open Heilbronn.Nine.RadialCatalogue
open Heilbronn.Nine.QuadrilateralHull (InClosedQuad)

theorem point_edge_ne_zero {a b c d e f g h : ℝ} {O P : Point}
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    {i j : Fin 8} (hij : i ≠ j) :
    sarea (octagon a b c d e f g h i) (octagon a b c d e f g h j) O ≠ 0 ∧
    sarea (octagon a b c d e f g h i) (octagon a b c d e f g h j) P ≠ 0 := by
  let left : Fin 8 → Fin 10 := fun k => Fin.castLE (by decide) k
  have hinj : Function.Injective left := Fin.castLE_injective _
  have hn (k : Fin 8) : left k ≠ 8 ∧ left k ≠ 9 := by
    have h₁ := k.isLt
    constructor <;> intro h₂ <;> have h₃ := congrArg Fin.val h₂
    · change k.val = 8 at h₃; omega
    · change k.val = 9 at h₃; omega
  have hpos := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 93 / 2000) hmin
  have ho := sarea_ne_zero_of_min_pos hpos (left i) (left j) 8 (hinj.ne hij) (hn j).1 (hn i).1
  have hp := sarea_ne_zero_of_min_pos hpos (left i) (left j) 9 (hinj.ne hij) (hn j).2 (hn i).2
  dsimp only [left] at ho hp
  rw [eightConfig_castLE, eightConfig_castLE] at ho hp
  exact ⟨ho, hp⟩

/-- The change in a chord determinant along the line is the difference
of the two line determinants at the chord endpoints. -/
theorem chord_change (A B O P : Point) :
    sarea A B P - sarea A B O = sarea O P A - sarea O P B := by
  unfold sarea
  ring

theorem positive_of_hull {A B X : Point} {S : Set Point}
    (hX : X ∈ convexHull ℝ S) (hS : ∀ Y ∈ S, 0 ≤ sarea A B Y)
    (hNZ : sarea A B X ≠ 0) : 0 < sarea A B X :=
  lt_of_le_of_ne (sarea_nonneg_of_hull hX hS) hNZ.symm

theorem outside_arc_nonneg {V : Fin 8 → Point} (hV : IsConvexPolygon V)
    {i j k : Fin 8} (hij : i < j) (hk : k ≤ i ∨ j ≤ k) :
    0 ≤ sarea (V i) (V j) (V k) := by
  rcases hk with hk | hk
  · rcases hk.lt_or_eq with hlt | rfl
    · rw [sarea_cycle]; exact (hV _ _ _ hlt hij).le
    · simp [sarea_self₁₃]
  · rcases hk.lt_or_eq with hlt | rfl
    · exact (hV _ _ _ hij hlt).le
    · simp [sarea_self₂₃]

private theorem virtual_corner_membership {a f : ℝ} {X : Point}
    (ha : a < 1) (hf : 0 < f) (hX : X ∈ unitSquare)
    (hAF : 0 ≤ sarea (0, a) (f, 1) X) :
    X ∈ convexHull ℝ ({(0, a), (f, 1), (0, 1)} : Set Point) := by
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := hX
  apply mem_convexHull_of_sarea
  · simpa [sarea] using mul_pos hf (sub_pos.mpr ha)
  · simp only [sarea]
    nlinarith only [mul_nonneg hf.le (sub_nonneg.mpr hy₁)]
  · simp only [sarea]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha.le) hx₀]
  · exact hAF

theorem not_two_on_corner_side_AF {a b c d e f g h : ℝ} {O P : Point}
    (hA : EightAnchors a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (hO : O ∈ unitSquare) (hP : P ∈ unitSquare)
    (hAO : 0 ≤ sarea (0, a) (f, 1) O) (hAP : 0 ≤ sarea (0, a) (f, 1) P) : False := by
  have bounds := boundaryBounds_of_min hA hmin
  obtain ⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, hg, hgf, hf⟩ := hA
  exact not_two_in_upperLeft_corner_triangle bounds hmin
    (virtual_corner_membership (hah.trans hh) (hg.trans hgf) hO hAO)
    (virtual_corner_membership (hah.trans hh) (hg.trans hgf) hP hAP)

theorem not_two_on_corner_side_rotated {a b c d e f g h : ℝ} {O P : Point}
    (hA : EightAnchors a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (hO : O ∈ unitSquare) (hP : P ∈ unitSquare) (r : Fin 4) :
    let A := octagon a b c d e f g h (labelPerm false r 0)
    let F := octagon a b c d e f g h (labelPerm false r 5)
    0 ≤ sarea A F O → 0 ≤ sarea A F P → False := by
  dsimp only
  intro hAO hAP
  obtain ⟨a', b', c', d', e', f', g', h', σ, hA', hV', hcomp⟩ :=
    eightConfig_symmetry false false r (O := O) (Q := P) hA
  let φ := symOf false r
  have hmin' : 93 / 2000 ≤ minTriangleArea (eightConfig a' b' c' d' e' f' g' h' (φ.apply O) (φ.apply P)) := by
    change 93 / 2000 ≤ minTriangleArea
      (eightConfig a' b' c' d' e' f' g' h' ((symOf false r).apply O) ((symOf false r).apply P))
    simp only [Bool.false_eq_true, ↓reduceIte] at hcomp
    rwa [hcomp, SquareSymmetry.minTriangleArea_comp, minTriangleArea_comp_perm]
  have hside {X : Point}
      (h : 0 ≤ sarea (octagon a b c d e f g h (labelPerm false r 0))
        (octagon a b c d e f g h (labelPerm false r 5)) X) :
      0 ≤ sarea (0, a') (f', 1) (φ.apply X) := by
    change 0 ≤ sarea (octagon a' b' c' d' e' f' g' h' 0)
      (octagon a' b' c' d' e' f' g' h' 5) ((symOf false r).apply X)
    rw [hV' 0, hV' 5, symOf_sarea]
    simpa using h
  exact not_two_on_corner_side_AF hA' hmin' (φ.apply_mem hO) (φ.apply_mem hP)
    (hside hAO) (hside hAP)

/-- No rotated same-side cap can contain both interior points. -/
theorem not_two_in_same_side_cap_rotated {a b c d e f g h : ℝ} {O P : Point}
    (hA : EightAnchors a b c d e f g h)
    (hmin : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O P))
    (r : Fin 4) :
    let U := fun i => octagon a b c d e f g h (labelPerm false r i)
    InClosedQuad O (U 0) (U 1) (U 6) (U 7) →
    InClosedQuad P (U 0) (U 1) (U 6) (U 7) → False := by
  dsimp only
  intro hO hP
  obtain ⟨a', b', c', d', e', f', g', h', σ, hA', hV', hcomp⟩ :=
    eightConfig_symmetry false false r (O := O) (Q := P) hA
  let φ := symOf false r
  have hmin' : 93 / 2000 ≤ minTriangleArea (eightConfig a' b' c' d' e' f' g' h' (φ.apply O) (φ.apply P)) := by
    change 93 / 2000 ≤ minTriangleArea
      (eightConfig a' b' c' d' e' f' g' h' ((symOf false r).apply O) ((symOf false r).apply P))
    simp only [Bool.false_eq_true, ↓reduceIte] at hcomp
    rwa [hcomp, SquareSymmetry.minTriangleArea_comp, minTriangleArea_comp_perm]
  let V' := octagon a' b' c' d' e' f' g' h'
  let U := fun i => octagon a b c d e f g h (labelPerm false r i)
  have hside {X : Point} (hX : InClosedQuad X (U 0) (U 1) (U 6) (U 7)) :
      InClosedQuad ((symOf false r).apply X) (0, a') (b', 0) (g', 1) (0, h') := by
    change 0 ≤ sarea (V' 0) (V' 1) ((symOf false r).apply X) ∧
        0 ≤ sarea (V' 1) (V' 6) ((symOf false r).apply X) ∧
        0 ≤ sarea (V' 6) (V' 7) ((symOf false r).apply X) ∧
        0 ≤ sarea (V' 7) (V' 0) ((symOf false r).apply X)
    dsimp only [V']
    rw [hV' 0, hV' 1, hV' 6, hV' 7]
    simpa only [InClosedQuad, U, symOf_sarea, Bool.false_eq_true, ↓reduceIte, one_mul] using hX
  exact not_two_in_same_side_cap (boundaryBounds_of_min hA' hmin') hmin' (hside hO) (hside hP)

end Heilbronn.Ten.EightBoundary
