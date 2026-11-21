module

public import Heilbronn.Ten.Setup.Families

/-!
# Six, seven, or eight boundary contacts

In corner-free family N, the left and bottom sides each carry two anchors. The right
and top sides carry one or two points each. No boundary point is counted on two
sides. This is the catalogue in §6 of `n10/hand/NORMALIZATION.md`.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten

open Normalization

/-- The indices of points on a given side of the square. -/
def sideContacts (P : Fin 10 → Point) (S : Side) : Finset (Fin 10) := by
  classical
  exact Finset.univ.filter fun i => S.Contains (P i)

@[simp]
theorem mem_sideContacts {P : Fin 10 → Point} {S : Side} {i : Fin 10} :
    i ∈ sideContacts P S ↔ S.Contains (P i) := by
  classical
  simp [sideContacts]

/-- The indices of all boundary points of a square configuration. -/
def boundaryContacts (P : Fin 10 → Point) : Finset (Fin 10) :=
  (sideContacts P .left ∪ sideContacts P .bottom) ∪
    (sideContacts P .right ∪ sideContacts P .top)

@[simp]
theorem mem_boundaryContacts {P : Fin 10 → Point} {i : Fin 10} :
    i ∈ boundaryContacts P ↔
      (P i).1 = 0 ∨ (P i).2 = 0 ∨ (P i).1 = 1 ∨ (P i).2 = 1 := by
  simp [boundaryContacts, Side.Contains]

/-- The indices of the points in the open square and the boundary indices partition
a configuration in the closed square. -/
theorem notMem_boundaryContacts_iff {P : Fin 10 → Point} {i : Fin 10}
    (hi : P i ∈ unitSquare) : i ∉ boundaryContacts P ↔ InOpenSquare (P i) := by
  rw [mem_boundaryContacts]
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hi
  constructor
  · intro hn
    exact ⟨lt_of_le_of_ne hx0 (fun h => hn (Or.inl h.symm)),
      lt_of_le_of_ne hx1 (fun h => hn (Or.inr (Or.inr (Or.inl h)))),
      lt_of_le_of_ne hy0 (fun h => hn (Or.inr (Or.inl h.symm))),
      lt_of_le_of_ne hy1 (fun h => hn (Or.inr (Or.inr (Or.inr h))))⟩
  · rintro ⟨hx0, hx1, hy0, hy1⟩ (h | h | h | h) <;> linarith

/-- Three points on the same side would give a degenerate triangle. -/
theorem card_sideContacts_le_two {P : Fin 10 → Point} (hpos : 0 < minTriangleArea P) (S : Side) :
    (sideContacts P S).card ≤ 2 := by
  by_contra! h
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.1 h
  simp only [mem_sideContacts] at hi hj hk
  apply sarea_ne_zero_of_min_pos hpos i j k hij hjk hik
  cases S <;> simp [Side.Contains] at hi hj hk <;> simp [sarea, hi, hj, hk]

/-- In the absence of corners different sides have disjoint contact sets. -/
theorem disjoint_sideContacts {P : Fin 10 → Point} (hnc : NoCorner P) {S T : Side} (hST : S ≠ T) :
    Disjoint (sideContacts P S) (sideContacts P T) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  simp only [mem_sideContacts] at hi hj
  cases S <;> cases T <;> simp_all only [Side.Contains, ne_eq, not_true_eq_false] <;>
    first
    | linarith
    | exact hnc i ⟨by tauto, by tauto⟩

/-- With no corners, the boundary count is the sum of the four side counts. -/
theorem card_boundaryContacts_eq_add {P : Fin 10 → Point} (hnc : NoCorner P) :
    (boundaryContacts P).card =
      (sideContacts P .left).card + (sideContacts P .bottom).card +
        ((sideContacts P .right).card + (sideContacts P .top).card) := by
  rw [boundaryContacts, Finset.card_union_of_disjoint ?_,
    Finset.card_union_of_disjoint (disjoint_sideContacts hnc (by nofun : Side.left ≠ Side.bottom)),
    Finset.card_union_of_disjoint (disjoint_sideContacts hnc (by nofun : Side.right ≠ Side.top))]
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  exact ⟨⟨disjoint_sideContacts hnc (by nofun), disjoint_sideContacts hnc (by nofun)⟩,
    ⟨disjoint_sideContacts hnc (by nofun), disjoint_sideContacts hnc (by nofun)⟩⟩

/-- The normalized corner-free configurations with six boundary contacts. -/
def IsN6 (P : Fin 10 → Point) : Prop := IsN P ∧ (boundaryContacts P).card = 6

/-- The normalized corner-free configurations with seven boundary contacts. -/
def IsN7 (P : Fin 10 → Point) : Prop := IsN P ∧ (boundaryContacts P).card = 7

/-- The normalized corner-free configurations with eight boundary contacts. -/
def IsN8 (P : Fin 10 → Point) : Prop := IsN P ∧ (boundaryContacts P).card = 8

/-- In family N, the left and bottom sides have two contacts and the right and top
sides have one or two. -/
theorem side_counts_of_isN {P : Fin 10 → Point} (hP : IsN P) (hpos : 0 < minTriangleArea P) :
    (sideContacts P .left).card = 2 ∧ (sideContacts P .bottom).card = 2 ∧
      ((sideContacts P .right).card = 1 ∨ (sideContacts P .right).card = 2) ∧
      ((sideContacts P .top).card = 1 ∨ (sideContacts P .top).card = 2) := by
  obtain ⟨a, h, b, c, d, f, W, X, Y, Z, -, -, -, -, -, -, rfl⟩ := hP
  have hlo := card_sideContacts_le_two hpos .left
  have hbo := card_sideContacts_le_two hpos .bottom
  have hro := card_sideContacts_le_two hpos .right
  have hto := card_sideContacts_le_two hpos .top
  have hl : 2 ≤ (sideContacts (nConfig a h b c d f W X Y Z) .left).card :=
    Finset.Nontrivial.two_le_card ⟨0, by simp; rfl, 1, by simp; rfl, by decide⟩
  have hb : 2 ≤ (sideContacts (nConfig a h b c d f W X Y Z) .bottom).card :=
    Finset.Nontrivial.two_le_card ⟨2, by simp; rfl, 3, by simp; rfl, by decide⟩
  have hr : 0 < (sideContacts (nConfig a h b c d f W X Y Z) .right).card :=
    Finset.card_pos.2 ⟨4, by simp; rfl⟩
  have ht : 0 < (sideContacts (nConfig a h b c d f W X Y Z) .top).card :=
    Finset.card_pos.2 ⟨5, by simp; rfl⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **Three-type catalogue.** A positive-area configuration in family N has precisely six,
seven, or eight boundary contacts. -/
theorem boundary_catalogue {P : Fin 10 → Point} (hP : IsN P) (hpos : 0 < minTriangleArea P) :
    IsN6 P ∨ IsN7 P ∨ IsN8 P := by
  have hnc : NoCorner P := by
    obtain ⟨a, h, b, c, d, f, W, X, Y, Z, -, -, -, -, -, hnc, -⟩ := hP
    exact hnc
  obtain ⟨hleft, hbottom, hright, htop⟩ := side_counts_of_isN hP hpos
  have hcard := card_boundaryContacts_eq_add hnc
  rcases hright with hr | hr <;> rcases htop with ht | ht <;>
    simp only [hleft, hbottom, hr, ht] at hcard
  · exact Or.inl ⟨hP, hcard⟩
  · exact Or.inr (Or.inl ⟨hP, hcard⟩)
  · exact Or.inr (Or.inl ⟨hP, hcard⟩)
  · exact Or.inr (Or.inr ⟨hP, hcard⟩)

end Heilbronn.Ten
