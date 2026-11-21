module

public import Heilbronn.Ten.Normalization.ContactCatalogue
public import Heilbronn.Nine.SixBoundary.Setting

/-!
# The six-contact normal form

The first six labels are the normalized anchors in the order used for
nine points. The remaining four labels index the free points. The
regions have the orientations in `n10/hand/N6_PLACEMENTS.md`.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary

open Normalization
open Nine.SixBoundary (InLowerQuad InUpperQuad transpose triangleArea_transpose)

/-- The six normalized anchors followed by four free points. -/
def sixConfig (a h b c e f : ℝ) (X : Fin 4 → Point) : Fin 10 → Point :=
  nConfig a h b c e f (X 0) (X 1) (X 2) (X 3)

/-- The actual label of a free point in cyclic-contact coordinates. -/
def freeIndex (i : Fin 4) : Fin 10 := Fin.natAdd 6 i

theorem freeIndex_injective : Function.Injective freeIndex := by
  intro i j hij
  have he := congrArg Fin.val hij
  change 6 + i.val = 6 + j.val at he
  exact Fin.ext (by omega)

@[simp] theorem sixConfig_freeIndex (a h b c e f : ℝ) (X : Fin 4 → Point) (i : Fin 4) :
    sixConfig a h b c e f X (freeIndex i) = X i := by
  fin_cases i <;> rfl

theorem freeIndex_ne_anchor (i : Fin 4) {j : Fin 10} (hj : j.val < 6) : freeIndex i ≠ j := by
  intro he
  have h := congrArg Fin.val he
  change 6 + i.val = j.val at h
  omega

/-- In normalized family N6 the four free points are all strictly inside the square. -/
theorem exists_sixConfig_of_isN6 {P : Fin 10 → Point} (hP : IsN6 P) :
    ∃ (a h b c e f : ℝ) (X : Fin 4 → Point),
      NAnchors a h b c e f ∧ (∀ i, InOpenSquare (X i)) ∧ P = sixConfig a h b c e f X := by
  classical
  obtain ⟨hN, hcard⟩ := hP
  obtain ⟨a, h, b, c, e, f, W, X, Y, Z, hA, hW, hX, hY, hZ, _, rfl⟩ := hN
  let P := nConfig a h b c e f W X Y Z
  let S : Finset (Fin 10) := {0, 1, 2, 3, 4, 5}
  have hsub : S ⊆ boundaryContacts P := by
    intro i hi
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_boundaryContacts]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have heq : S = boundaryContacts P := Finset.eq_of_subset_of_card_le hsub (by
    change (boundaryContacts P).card = 6 at hcard
    rw [hcard]
    decide)
  let U : Fin 4 → Point := ![W, X, Y, Z]
  have hU (i : Fin 4) : U i ∈ unitSquare := by
    fin_cases i <;> first | exact hW | exact hX | exact hY | exact hZ
  have hu (i : Fin 4) : P (freeIndex i) = U i := by
    fin_cases i <;> rfl
  have hnot (i : Fin 4) : freeIndex i ∉ boundaryContacts P := by
    rw [← heq]
    fin_cases i <;> decide
  refine ⟨a, h, b, c, e, f, U, hA, fun i => ?_, rfl⟩
  rw [← hu i]
  exact (notMem_boundaryContacts_iff (by rw [hu]; exact hU i)).1 (hnot i)

/-- The five possible cells of a free point. -/
inductive Cell
  | lower | upper | right | top | left
  deriving DecidableEq

instance : Fintype Cell :=
  ⟨{.lower, .upper, .right, .top, .left}, by intro x; cases x <;> decide⟩

/-- The two actual quadrilaterals and the three exterior corner triangles,
all with counterclockwise orientations. -/
def InCell (a h b c e f : ℝ) (X : Point) : Cell → Prop
  | .lower => InLowerQuad a h b c X
  | .upper => InUpperQuad h c e f X
  | .right => InTriangle X (1, e) (c, 0) (1, 0)
  | .top => InTriangle X (f, 1) (1, e) (1, 1)
  | .left => InTriangle X (0, h) (f, 1) (0, 1)

/-- Transposing the square exchanges the left and right caps. -/
def Cell.transpose : Cell → Cell
  | .right => .left
  | .left => .right
  | x => x

theorem Cell.transpose_transpose (u : Cell) : u.transpose.transpose = u := by cases u <;> rfl

theorem anchors_transpose {a h b c e f : ℝ} (hA : NAnchors a h b c e f) :
    NAnchors b c a h f e := by
  obtain ⟨ha, hah, hh, hb, hbc, hc, hae, heh, hbf, hfc⟩ := hA
  exact ⟨hb, hbc, hc, ha, hah, hh, hbf, hfc, hae, heh⟩

def anchorSwap : Equiv.Perm (Fin 10) :=
  Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 4 5

theorem sixConfig_transpose (a h b c e f : ℝ) (X : Fin 4 → Point) :
    sixConfig b c a h f e (transpose ∘ X) =
      transpose ∘ (sixConfig a h b c e f X ∘ anchorSwap) := by
  funext i
  fin_cases i <;> rfl

theorem minTriangleArea_transpose (a h b c e f : ℝ) (X : Fin 4 → Point) :
    minTriangleArea (sixConfig b c a h f e (transpose ∘ X)) =
      minTriangleArea (sixConfig a h b c e f X) := by
  rw [sixConfig_transpose, minTriangleArea_comp_of_area _ _ triangleArea_transpose,
    minTriangleArea_comp_perm]

theorem inCell_transpose {a h b c e f : ℝ} {X : Point} {u : Cell}
    (hu : InCell a h b c e f X u) :
    InCell b c a h f e (transpose X) u.transpose := by
  cases u <;> simp [InCell, Cell.transpose, InLowerQuad, InUpperQuad, InTriangle,
    Nine.SixBoundary.transpose] at hu ⊢
  all_goals
    first
    | obtain ⟨e₁, e₂, e₃, e₄⟩ := hu
      unfold sarea at *
      exact ⟨by linarith only [e₁,e₂,e₃,e₄], by linarith only [e₁,e₂,e₃,e₄],
        by linarith only [e₁,e₂,e₃,e₄], by linarith only [e₁,e₂,e₃,e₄]⟩
    | obtain ⟨e₁, e₂, e₃⟩ := hu
      unfold sarea at *
      exact ⟨by linarith only [e₁,e₂,e₃], by linarith only [e₁,e₂,e₃],
        by linarith only [e₁,e₂,e₃]⟩

end Heilbronn.Ten.SixBoundary
