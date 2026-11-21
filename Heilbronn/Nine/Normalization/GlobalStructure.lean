module

public import Heilbronn.Nine.Normalization.BoundaryReduction
public import Heilbronn.Nine.Local.Chamber
public import Heilbronn.Nine.Construction
public import Heilbronn.Common.NormalizationReversal

/-! # The global boundary normalization

A maximizer of nine points with positive least area is brought, by feasible shears, square
symmetries and relabellings, into one of the five families N, C1, C2, Type II, Type III
(`Setup/Families.lean`), and optimality transfers back along the normalization. The normalization
is proved under `BoundaryReduction.NoExpand` (`exists_contact_shear_of_noExpand`, `exists_twoContacts_of_noExpand`,
`exists_family_of_noExpand`), so that it also applies to configurations that are not maximizers
(`Heilbronn/Nine/Hulls/GlobalCapacity.lean`); the maximizer statements are corollaries.

**Setting.** A configuration `P` of nine points with positive least area and no feasible
expansion, for instance a maximizer. It has every side contacted and the projection-overlap
property (`BoundaryReduction.side_contacts_of_noExpand`,
`BoundaryReduction.contactOverlap_of_noExpand`).

**Definitions.**
* `Side`: the four sides of the square. `Side.Contains S p` means `p` lies on side `S`.
* `incidences P`: the boundary incidences, the pairs `(i, S)` with `P i` on side `S`. A corner
  point has two.
* `TwoContacts P S`: side `S` carries two distinct points of `P`.

**Results.**
* `exists_contact_shear`: with exactly one point on each of the left and right sides (respectively bottom and
  top), a feasible determinant-one shear keeps every incidence and creates a new left or right
  (respectively bottom or top) incidence.
* `exists_twoContacts`: after at most two such shears, each pair of opposite sides has a side with two
  contacts.
* `exists_isN_of_no_corner`, `exists_isC1_of_one_corner`, `exists_isC2_of_opposite_corners`: with no, one or two opposite
  occupied corners, a square symmetry and a relabelling put the configuration in family N, C1 or
  C2 (`Setup/Families.lean`).
* `isOptimal_of_normalizes` (equality transfer): if a configuration normalizes to an optimal configuration, it is
  itself optimal.
* `normalize`: every positive-area maximizer normalizes to a maximizer `Q` with the same least area,
  the overlap property, and `Q` in N, C1, C2, Type II or Type III; moreover `Q` optimal implies `P`
  optimal.

**Hypotheses.**
* The selections use only the overlap property and, for N, positive least area (distinct points)
  and the two-contact sides. They are stated under exactly these hypotheses (C1 and C2 do not need
  positive least area).
* `normalize` states the existence of the normalized maximizer `Q`, with the normalization recorded
  (`Normalizes P Q`). It includes the equality transfer (`IsOptimal Q → IsOptimal P`, from
  `isOptimal_of_normalizes`), so that the assembly can use `normalize` directly, and `ContactOverlap Q` for all five
  families (it holds for every positive-area maximizer, `BoundaryReduction.contactOverlap_of_isMaximizer`).
* `isOptimal_of_normalizes` uses only that every shear of the normalization is feasible, which `NormStep` records,
  and that an optimal configuration has least area `A₀`. `P` need not be a maximizer.

**Proof notes.** `normalize` applies `exists_twoContacts` (at most two shears of `exists_contact_shear`), then, by the
occupied corners, either the adjacent-corner shear (after the square symmetry that moves the
adjacent pair to the top) or the selections N, C1, C2 (after the square symmetry that moves the
occupied corners to `(0,0)` and `(1,1)`). `isOptimal_of_normalizes` runs backwards along `Normalizes`: relabellings
and square symmetries keep optimality (`isOptimal_of_perm`, `isOptimal_of_symm`), and a feasible
shear `P ↦ P + v` with optimal image is trivial (`isOptimal_of_segment`): the configurations
`P + s v`, `0 ≤ s ≤ 1`, stay in the square with least area `A₀`, so the strict local optimality
`Chamber.strict_local_max` forces `P + s v = P + v` for `s < 1` close to `1`.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Nine.GlobalStructure

open BoundaryReduction

/-! ### Shared contact geometry -/

export Heilbronn.Normalization
  (Side incidences TwoContacts injective_of_min_pos shear_core exists_contact_shear_of_noExpand
    exists_contact_shear twoContacts_of_not_unique exists_twoContacts_of_noExpand exists_twoContacts
    interval_select NoCorner noCorner_of_not_occupied noCorner_symm symInv symInv_apply_apply
    apply_symInv_apply symComp symComp_apply continuous_symm_apply occupied_symm not_occupied_symm)

namespace Side
export Heilbronn.Normalization.Side (left bottom right top Contains)
end Side

/-- Six indices on the sides of a corner-free configuration, in the positions of family N, give
family N after a relabelling. -/
theorem isN_of_indices {Q : Fin 9 → Point} (hQ : ∀ i, Q i ∈ unitSquare) (hnc : NoCorner Q)
    {iA iH iB iC iD iF : Fin 9} (hA : (Q iA).1 = 0) (hH : (Q iH).1 = 0) (hB : (Q iB).2 = 0)
    (hC : (Q iC).2 = 0) (hD : (Q iD).1 = 1) (hF : (Q iF).2 = 1)
    (h1 : (Q iA).2 < (Q iH).2) (h2 : (Q iB).1 < (Q iC).1) (h3 : (Q iA).2 ≤ (Q iD).2)
    (h4 : (Q iD).2 ≤ (Q iH).2) (h5 : (Q iB).1 ≤ (Q iF).1) (h6 : (Q iF).1 ≤ (Q iC).1) :
    ∃ σ : Equiv.Perm (Fin 9), IsN (Q ∘ σ) := by
  have a0 : 0 < (Q iA).2 :=
    lt_of_le_of_ne (hQ iA).2.2.1 fun h => hnc iA ⟨Or.inl hA, Or.inl h.symm⟩
  have h1' : (Q iH).2 < 1 := lt_of_le_of_ne (hQ iH).2.2.2 fun h => hnc iH ⟨Or.inl hH, Or.inr h⟩
  have b0 : 0 < (Q iB).1 :=
    lt_of_le_of_ne (hQ iB).1 fun h => hnc iB ⟨Or.inl h.symm, Or.inl hB⟩
  have c1 : (Q iC).1 < 1 := lt_of_le_of_ne (hQ iC).2.1 fun h => hnc iC ⟨Or.inr h, Or.inl hC⟩
  obtain ⟨σ, s0, s1, s2, s3, s4, s5⟩ := exists_perm₆ (a := iA) (b := iH) (c := iB) (d := iC)
    (e := iD) (f := iF)
    (by rintro rfl; linarith) (by rintro rfl; exact hnc iA ⟨Or.inl hA, Or.inl hB⟩)
    (by rintro rfl; exact hnc iA ⟨Or.inl hA, Or.inl hC⟩) (by rintro rfl; linarith)
    (by rintro rfl; exact hnc iA ⟨Or.inl hA, Or.inr hF⟩)
    (by rintro rfl; exact hnc iH ⟨Or.inl hH, Or.inl hB⟩)
    (by rintro rfl; exact hnc iH ⟨Or.inl hH, Or.inl hC⟩) (by rintro rfl; linarith)
    (by rintro rfl; exact hnc iH ⟨Or.inl hH, Or.inr hF⟩) (by rintro rfl; linarith)
    (by rintro rfl; exact hnc iB ⟨Or.inr hD, Or.inl hB⟩) (by rintro rfl; linarith)
    (by rintro rfl; exact hnc iC ⟨Or.inr hD, Or.inl hC⟩) (by rintro rfl; linarith)
    (by rintro rfl; exact hnc iD ⟨Or.inr hD, Or.inr hF⟩)
  refine ⟨σ, (Q iA).2, (Q iH).2, (Q iB).1, (Q iC).1, (Q iD).2, (Q iF).1, Q (σ 6), Q (σ 7),
    Q (σ 8), ⟨a0, h1, h1', b0, h2, c1, h3, h4, h5, h6⟩, hQ _, hQ _, hQ _, ?_⟩
  funext i
  fin_cases i <;> simp [nConfig, s0, s1, s2, s3, s4, s5] <;> ext <;> simp [hA, hH, hB, hC, hD, hF]

/-- **Selection of family N.** No corner is occupied. If the configuration has
positive least area and the overlap property, and each pair of opposite sides has a side with two
contacts, then after a square symmetry (the reflections putting the double sides on the left and
at the bottom) and a relabelling it is in family N: `A=(0,a), H=(0,h), B=(b,0), C=(c,0), D=(1,d),
F=(f,1)` with `0<a<h<1, 0<b<c<1, a≤d≤h, b≤f≤c` and three arbitrary points. -/
theorem exists_isN_of_no_corner {P : Fin 9 → Point} (hP : ∀ i, P i ∈ unitSquare)
    (hpos : 0 < minTriangleArea P) (hov : ContactOverlap P)
    (hcorner : ¬ Occupied P (0, 0) ∧ ¬ Occupied P (1, 0) ∧ ¬ Occupied P (0, 1) ∧
      ¬ Occupied P (1, 1))
    (hLR : TwoContacts P .left ∨ TwoContacts P .right)
    (hBT : TwoContacts P .bottom ∨ TwoContacts P .top) :
    ∃ (g : SquareSymmetry) (σ : Equiv.Perm (Fin 9)), IsN (g.apply ∘ P ∘ σ) := by
  have hinj := injective_of_min_pos hpos
  have hnc := noCorner_of_not_occupied hcorner
  obtain ⟨hov1, hov2, hov3, hov4⟩ := hov
  have LR := interval_select (fun k => (P k).2) (fun k => (P k).1 = 0) (fun k => (P k).1 = 1)
    hov3 hov4 (by
      rcases hLR with ⟨i, j, hij, hi, hj⟩ | ⟨i, j, hij, hi, hj⟩
      · left
        have : (P i).2 ≠ (P j).2 := fun h =>
          hij (hinj (Prod.ext ((show (P i).1 = 0 from hi).trans (show (P j).1 = 0 from hj).symm) h))
        rcases this.lt_or_gt with h | h
        · exact ⟨i, j, hi, hj, h⟩
        · exact ⟨j, i, hj, hi, h⟩
      · right
        have : (P i).2 ≠ (P j).2 := fun h =>
          hij (hinj (Prod.ext ((show (P i).1 = 1 from hi).trans (show (P j).1 = 1 from hj).symm) h))
        rcases this.lt_or_gt with h | h
        · exact ⟨i, j, hi, hj, h⟩
        · exact ⟨j, i, hj, hi, h⟩)
  have BT := interval_select (fun k => (P k).1) (fun k => (P k).2 = 0) (fun k => (P k).2 = 1)
    hov1 hov2 (by
      rcases hBT with ⟨i, j, hij, hi, hj⟩ | ⟨i, j, hij, hi, hj⟩
      · left
        have : (P i).1 ≠ (P j).1 := fun h =>
          hij (hinj (Prod.ext h ((show (P i).2 = 0 from hi).trans (show (P j).2 = 0 from hj).symm)))
        rcases this.lt_or_gt with h | h
        · exact ⟨i, j, hi, hj, h⟩
        · exact ⟨j, i, hj, hi, h⟩
      · right
        have : (P i).1 ≠ (P j).1 := fun h =>
          hij (hinj (Prod.ext h ((show (P i).2 = 1 from hi).trans (show (P j).2 = 1 from hj).symm)))
        rcases this.lt_or_gt with h | h
        · exact ⟨i, j, hi, hj, h⟩
        · exact ⟨j, i, hj, hi, h⟩)
  have hsq : ∀ g : SquareSymmetry, ∀ i, (g.apply ∘ P) i ∈ unitSquare := fun g i =>
    g.apply_mem (hP i)
  rcases LR with ⟨i, j, k, hi, hj, hk, hij, hik, hkj⟩ | ⟨i, j, k, hi, hj, hk, hij, hik, hkj⟩ <;>
    rcases BT with ⟨i', j', k', hi', hj', hk', hij', hik', hkj'⟩ |
      ⟨i', j', k', hi', hj', hk', hij', hik', hkj'⟩
  · refine ⟨⟨false, false, false⟩,
      isN_of_indices (Q := SquareSymmetry.apply ⟨false, false, false⟩ ∘ P)
      (iA := i) (iH := j) (iB := i') (iC := j') (iD := k) (iF := k') (hsq _)
      (noCorner_symm _ hnc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [Function.comp_apply, SquareSymmetry.apply, Bool.false_eq_true, ↓reduceIte] <;>
      linarith
  · refine ⟨⟨false, false, true⟩,
      isN_of_indices (Q := SquareSymmetry.apply ⟨false, false, true⟩ ∘ P)
      (iA := j) (iH := i) (iB := i') (iC := j') (iD := k) (iF := k') (hsq _)
      (noCorner_symm _ hnc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [Function.comp_apply, SquareSymmetry.apply, Bool.false_eq_true, ↓reduceIte] <;>
      linarith
  · refine ⟨⟨false, true, false⟩,
      isN_of_indices (Q := SquareSymmetry.apply ⟨false, true, false⟩ ∘ P)
      (iA := i) (iH := j) (iB := j') (iC := i') (iD := k) (iF := k') (hsq _)
      (noCorner_symm _ hnc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [Function.comp_apply, SquareSymmetry.apply, Bool.false_eq_true, ↓reduceIte] <;>
      linarith
  · refine ⟨⟨false, true, true⟩,
      isN_of_indices (Q := SquareSymmetry.apply ⟨false, true, true⟩ ∘ P)
      (iA := j) (iH := i) (iB := j') (iC := i') (iD := k) (iF := k') (hsq _)
      (noCorner_symm _ hnc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [Function.comp_apply, SquareSymmetry.apply, Bool.false_eq_true, ↓reduceIte] <;>
      linarith

/-- **Selection of family C1.** Exactly one occupied corner, `(0,0)`.
By overlap both incident sides carry a second contact `C = (c,0)`, `H = (0,h)`. With `f` the least
top `x`-coordinate and `d` the least right `y`-coordinate, a relabelling puts the configuration in
family C1: `O=(0,0), C, D=(1,d), F=(f,1), H` with `0<d≤h<1, 0<f≤c<1` and four arbitrary points. -/
theorem exists_isC1_of_one_corner {P : Fin 9 → Point} (hP : ∀ i, P i ∈ unitSquare)
    (hov : ContactOverlap P) (h00 : Occupied P (0, 0))
    (hcorner : ¬ Occupied P (1, 0) ∧ ¬ Occupied P (0, 1) ∧ ¬ Occupied P (1, 1)) :
    ∃ σ : Equiv.Perm (Fin 9), IsC1 (P ∘ σ) := by
  obtain ⟨iO, hiO⟩ := h00
  obtain ⟨h10, h01, h11⟩ := hcorner
  obtain ⟨-, ⟨iC, iF, hC, hF, hcf⟩, -, ⟨iH, iD, hH, hD, hdh⟩⟩ := hov
  have hO1 : (P iO).1 = 0 := by rw [hiO]
  have hO2 : (P iO).2 = 0 := by rw [hiO]
  have f0 : 0 < (P iF).1 := lt_of_le_of_ne (hP iF).1 fun h => h01 ⟨iF, Prod.ext h.symm hF⟩
  have c1 : (P iC).1 < 1 := lt_of_le_of_ne (hP iC).2.1 fun h => h10 ⟨iC, Prod.ext h hC⟩
  have d0 : 0 < (P iD).2 := lt_of_le_of_ne (hP iD).2.2.1 fun h => h10 ⟨iD, Prod.ext hD h.symm⟩
  have h1 : (P iH).2 < 1 := lt_of_le_of_ne (hP iH).2.2.2 fun h => h01 ⟨iH, Prod.ext hH h⟩
  obtain ⟨σ, s0, s1, s2, s3, s4⟩ := exists_perm₅ (a := iO) (b := iC) (c := iD) (d := iF) (e := iH)
    (by rintro rfl; linarith) (by rintro rfl; linarith) (by rintro rfl; linarith)
    (by rintro rfl; linarith) (by rintro rfl; linarith) (by rintro rfl; linarith)
    (by rintro rfl; linarith) (by rintro rfl; linarith) (by rintro rfl; linarith)
    (by rintro rfl; linarith)
  refine ⟨σ, (P iH).2, (P iC).1, (P iD).2, (P iF).1, P (σ 5), P (σ 6), P (σ 7), P (σ 8),
    ⟨d0, hdh, h1, f0, hcf, c1⟩, hP _, hP _, hP _, hP _, ?_⟩
  funext i
  fin_cases i <;> simp [c1Config, s0, s1, s2, s3, s4, hiO] <;> ext <;> simp [hC, hD, hF, hH]

/-- **Selection of family C2.** Exactly the two opposite corners `(0,0)` and
`(1,1)` are occupied. By overlap every side carries a second contact, and intersecting the
intervals `[0,h], [d,1]` and `[0,c], [f,1]` gives `0<d≤h<1, 0<f≤c<1`. A relabelling puts the
configuration in family C2: `A=(0,0), E=(1,1), H=(0,h), C=(c,0), D=(1,d), F=(f,1)` and three
arbitrary points. -/
theorem exists_isC2_of_opposite_corners {P : Fin 9 → Point} (hP : ∀ i, P i ∈ unitSquare)
    (hov : ContactOverlap P) (h00 : Occupied P (0, 0))
    (h11 : Occupied P (1, 1)) (hcorner : ¬ Occupied P (1, 0) ∧ ¬ Occupied P (0, 1)) :
    ∃ σ : Equiv.Perm (Fin 9), IsC2 (P ∘ σ) := by
  obtain ⟨iA, hiA⟩ := h00
  obtain ⟨iE, hiE⟩ := h11
  obtain ⟨h10, h01⟩ := hcorner
  obtain ⟨-, ⟨iC, iF, hC, hF, hcf⟩, -, ⟨iH, iD, hH, hD, hdh⟩⟩ := hov
  have hA1 : (P iA).1 = 0 := by rw [hiA]
  have hA2 : (P iA).2 = 0 := by rw [hiA]
  have hE1 : (P iE).1 = 1 := by rw [hiE]
  have hE2 : (P iE).2 = 1 := by rw [hiE]
  have f0 : 0 < (P iF).1 := lt_of_le_of_ne (hP iF).1 fun h => h01 ⟨iF, Prod.ext h.symm hF⟩
  have c1 : (P iC).1 < 1 := lt_of_le_of_ne (hP iC).2.1 fun h => h10 ⟨iC, Prod.ext h hC⟩
  have d0 : 0 < (P iD).2 := lt_of_le_of_ne (hP iD).2.2.1 fun h => h10 ⟨iD, Prod.ext hD h.symm⟩
  have h1 : (P iH).2 < 1 := lt_of_le_of_ne (hP iH).2.2.2 fun h => h01 ⟨iH, Prod.ext hH h⟩
  obtain ⟨σ, s0, s1, s2, s3, s4, s5⟩ := exists_perm₆ (a := iA) (b := iE) (c := iH) (d := iC)
    (e := iD) (f := iF)
    (by rintro rfl; linarith) (by rintro rfl; linarith) (by rintro rfl; linarith)
    (by rintro rfl; linarith) (by rintro rfl; linarith) (by rintro rfl; linarith)
    (by rintro rfl; linarith) (by rintro rfl; linarith) (by rintro rfl; linarith)
    (by rintro rfl; linarith) (by rintro rfl; linarith) (by rintro rfl; linarith)
    (by rintro rfl; linarith) (by rintro rfl; linarith) (by rintro rfl; linarith)
  refine ⟨σ, (P iH).2, (P iC).1, (P iD).2, (P iF).1, P (σ 6), P (σ 7), P (σ 8),
    ⟨d0, hdh, h1, f0, hcf, c1⟩, hP _, hP _, hP _, ?_⟩
  funext i
  fin_cases i <;> simp [c2Config, s0, s1, s2, s3, s4, s5, hiA, hiE] <;> ext <;>
    simp [hC, hD, hF, hH]

/-! ### Equality transfer -/

/-- Optimality is invariant under relabelling. -/
theorem isOptimal_of_perm {P : Fin 9 → Point} (σ : Equiv.Perm (Fin 9))
    (h : IsOptimal (P ∘ σ)) : IsOptimal P :=
  Normalization.congruent_of_perm σ h

/-- Optimality is invariant under the symmetries of the square. -/
theorem isOptimal_of_symm {P : Fin 9 → Point} (g : SquareSymmetry)
    (h : IsOptimal (g.apply ∘ P)) : IsOptimal P :=
  Normalization.congruent_of_symm g h

/-- An optimal configuration has least area `A₀`. -/
theorem minTriangleArea_of_isOptimal {P : Fin 9 → Point} (h : IsOptimal P) :
    minTriangleArea P = A₀ := by
  rw [(show Congruent P optimalConfiguration from h).minTriangleArea_eq,
    minTriangleArea_optimalConfiguration, A₀]

private theorem model_locallyIsolated : Normalization.LocallyIsolated optimalConfiguration := by
  obtain ⟨ε, hε, c, hc, hloc⟩ := Chamber.strict_local_max
  refine ⟨ε, hε, fun P hP hd hm => ?_⟩
  rw [minTriangleArea_optimalConfiguration, ← A₀] at hm
  have hbound := hloc P hP hd
  have hn := dist_nonneg (x := P) (y := optimalConfiguration)
  apply dist_eq_zero.mp
  by_contra hne
  have hpos := lt_of_le_of_ne hn (Ne.symm hne)
  nlinarith only [hbound, hm, mul_pos hc hpos]

/-- The core of the equality transfer along an area-preserving segment. -/
theorem isOptimal_of_segment {P : Fin 9 → Point} (hP : ∀ i, P i ∈ unitSquare)
    (v : Fin 9 → Point) (hv : ∀ i, P i + v i ∈ unitSquare)
    (harea : ∀ s : ℝ, minTriangleArea (fun i => P i + s • v i) = minTriangleArea P)
    (hopt : IsOptimal (fun i => P i + v i)) : IsOptimal P :=
  Normalization.congruent_of_segment model_locallyIsolated hP v hv harea hopt

theorem isOptimal_of_shearX {P : Fin 9 → Point} (hP : ∀ i, P i ∈ unitSquare) {t ℓ : ℝ}
    (hQ : ∀ i, shearX t ℓ (P i) ∈ unitSquare) (hopt : IsOptimal (shearX t ℓ ∘ P)) :
    IsOptimal P :=
  Normalization.congruent_of_shearX model_locallyIsolated hP hQ hopt

theorem isOptimal_of_shearY {P : Fin 9 → Point} (hP : ∀ i, P i ∈ unitSquare) {t ℓ : ℝ}
    (hQ : ∀ i, shearY t ℓ (P i) ∈ unitSquare) (hopt : IsOptimal (shearY t ℓ ∘ P)) :
    IsOptimal P :=
  Normalization.congruent_of_shearY model_locallyIsolated hP hQ hopt

/-- One normalization step transfers optimality backwards. -/
theorem isOptimal_of_normStep {P P' : Fin 9 → Point} (h : NormStep P P') (hopt : IsOptimal P') :
    IsOptimal P :=
  Normalization.congruent_of_normStep model_locallyIsolated h hopt

/-- **Equality transfer.** Strict local optimality makes each feasible shear on a
normalization ending at an optimal configuration constant. -/
theorem isOptimal_of_normalizes {P Q : Fin 9 → Point} (hPQ : Normalizes P Q) (hQ : IsOptimal Q) :
    IsOptimal P :=
  Normalization.congruent_of_normalizes model_locallyIsolated hPQ hQ

/-! ### Exhaustiveness -/

/-- The five normalized families. -/
def InFamily (Q : Fin 9 → Point) : Prop :=
  IsN Q ∨ IsC1 Q ∨ IsC2 Q ∨ IsTypeII Q ∨ IsTypeIII Q

/-- `P` normalizes to the maximizer `Q`, of the same least area, in one of the five families. -/
def Reaches (P Q : Fin 9 → Point) : Prop :=
  Normalizes P Q ∧ IsMaximizer Q ∧ minTriangleArea Q = minTriangleArea P ∧ InFamily Q

/-- `P` normalizes to `Q` in one of the five families (no maximality). -/
def ReachesF (P Q : Fin 9 → Point) : Prop := Normalizes P Q ∧ InFamily Q

theorem reachesF_of_symm {M : Fin 9 → Point} (g : SquareSymmetry)
    (h : ∃ Q, ReachesF (g.apply ∘ M) Q) : ∃ Q, ReachesF M Q := by
  obtain ⟨Q, h1, h4⟩ := h
  exact ⟨Q, Relation.ReflTransGen.head (NormStep.symmetry M g) h1, h4⟩

theorem reachesF_of_perm {M : Fin 9 → Point} (σ : Equiv.Perm (Fin 9))
    (h : InFamily (M ∘ σ)) : ∃ Q, ReachesF M Q :=
  ⟨M ∘ σ, .single (.relabel M σ), h⟩

/-- Every configuration of positive least area with no feasible expansion normalizes to a
configuration in one of the five families: `exists_twoContacts_of_noExpand`, then the adjacent-corner
shear (`BoundaryReduction.exists_typeII_or_typeIII_of_noExpand`) or the selections
`exists_isN_of_no_corner`, `exists_isC1_of_one_corner`, `exists_isC2_of_opposite_corners` after a square symmetry. -/
theorem exists_family_of_noExpand {P : Fin 9 → Point} (hP : NoExpand P)
    (hpos : 0 < minTriangleArea P) : ∃ Q, ReachesF P Q := by
  obtain ⟨M, hPM, hLR, hBT⟩ := exists_twoContacts_of_noExpand hP hpos
  have hM := noExpand_of_normalizes hP hPM
  have hposM : 0 < minTriangleArea M := by rw [minTriangleArea_of_normalizes hPM]; exact hpos
  suffices h : ∃ Q, ReachesF M Q by
    obtain ⟨Q, h1, h4⟩ := h
    exact ⟨Q, hPM.trans h1, h4⟩
  have hov := contactOverlap_of_noExpand hM hposM
  have hMg : ∀ g : SquareSymmetry, NoExpand (g.apply ∘ M) := hM.symm
  have hposg : ∀ g : SquareSymmetry, 0 < minTriangleArea (g.apply ∘ M) := fun g => by
    rw [SquareSymmetry.minTriangleArea_comp]; exact hposM
  have hovg : ∀ g : SquareSymmetry, ContactOverlap (g.apply ∘ M) := fun g =>
    contactOverlap_of_noExpand (hMg g) (hposg g)
  have adj : ∀ (g : SquareSymmetry) (c c' : Point), g.apply c = (0, 1) → g.apply c' = (1, 1) →
      Occupied M c → Occupied M c' → ∃ Q, ReachesF M Q := by
    intro g c c' hc hc' h h'
    apply reachesF_of_symm g
    obtain ⟨Q, hQ1, hQ4⟩ := exists_typeII_or_typeIII_of_noExpand (hMg g) (hposg g)
      (occupied_symm g hc h) (occupied_symm g hc' h')
    exact ⟨Q, hQ1, Or.inr (Or.inr (Or.inr hQ4))⟩
  have c1via : ∀ (g : SquareSymmetry) (c : Point), g.apply c = (0, 0) → Occupied M c →
      ¬ Occupied (g.apply ∘ M) (1, 0) → ¬ Occupied (g.apply ∘ M) (0, 1) →
      ¬ Occupied (g.apply ∘ M) (1, 1) → ∃ Q, ReachesF M Q := by
    intro g c hc h h1 h2 h3
    apply reachesF_of_symm g
    obtain ⟨σ, hσ⟩ := exists_isC1_of_one_corner (hMg g).1 (hovg g) (occupied_symm g hc h) ⟨h1, h2, h3⟩
    exact reachesF_of_perm σ (Or.inr (Or.inl hσ))
  by_cases hT : Occupied M (0, 1) ∧ Occupied M (1, 1)
  · exact adj ⟨false, false, false⟩ (0, 1) (1, 1) (by norm_num [SquareSymmetry.apply])
      (by norm_num [SquareSymmetry.apply]) hT.1 hT.2
  by_cases hBo : Occupied M (0, 0) ∧ Occupied M (1, 0)
  · exact adj ⟨false, false, true⟩ (0, 0) (1, 0) (by norm_num [SquareSymmetry.apply])
      (by norm_num [SquareSymmetry.apply]) hBo.1 hBo.2
  by_cases hLe : Occupied M (0, 0) ∧ Occupied M (0, 1)
  · exact adj ⟨true, false, true⟩ (0, 0) (0, 1) (by norm_num [SquareSymmetry.apply])
      (by norm_num [SquareSymmetry.apply]) hLe.1 hLe.2
  by_cases hRi : Occupied M (1, 0) ∧ Occupied M (1, 1)
  · exact adj ⟨true, false, false⟩ (1, 0) (1, 1) (by norm_num [SquareSymmetry.apply])
      (by norm_num [SquareSymmetry.apply]) hRi.1 hRi.2
  by_cases c00 : Occupied M (0, 0) <;> by_cases c11 : Occupied M (1, 1)
  · -- two opposite corners `(0,0)`, `(1,1)`: family C2
    have c10 : ¬ Occupied M (1, 0) := fun h => hBo ⟨c00, h⟩
    have c01 : ¬ Occupied M (0, 1) := fun h => hLe ⟨c00, h⟩
    obtain ⟨σ, hσ⟩ := exists_isC2_of_opposite_corners hM.1 hov c00 c11 ⟨c10, c01⟩
    exact reachesF_of_perm σ (Or.inr (Or.inr (Or.inl hσ)))
  · -- the single corner `(0,0)`: family C1
    have c10 : ¬ Occupied M (1, 0) := fun h => hBo ⟨c00, h⟩
    have c01 : ¬ Occupied M (0, 1) := fun h => hLe ⟨c00, h⟩
    obtain ⟨σ, hσ⟩ := exists_isC1_of_one_corner hM.1 hov c00 ⟨c10, c01, c11⟩
    exact reachesF_of_perm σ (Or.inr (Or.inl hσ))
  · -- the single corner `(1,1)`: the half-turn and family C1
    have c10 : ¬ Occupied M (1, 0) := fun h => hRi ⟨h, c11⟩
    have c01 : ¬ Occupied M (0, 1) := fun h => hT ⟨h, c11⟩
    exact c1via ⟨false, true, true⟩ (1, 1) (by norm_num [SquareSymmetry.apply]) c11
      (not_occupied_symm _ (by norm_num [SquareSymmetry.apply]) c01)
      (not_occupied_symm _ (by norm_num [SquareSymmetry.apply]) c10)
      (not_occupied_symm _ (by norm_num [SquareSymmetry.apply]) c00)
  · by_cases c10 : Occupied M (1, 0) <;> by_cases c01 : Occupied M (0, 1)
    · -- two opposite corners `(1,0)`, `(0,1)`: the reflection `x ↦ 1 - x` and family C2
      apply reachesF_of_symm ⟨false, true, false⟩
      obtain ⟨σ, hσ⟩ := exists_isC2_of_opposite_corners (hMg ⟨false, true, false⟩).1 (hovg _)
        (occupied_symm _ (by norm_num [SquareSymmetry.apply]) c10)
        (occupied_symm _ (by norm_num [SquareSymmetry.apply]) c01)
        ⟨not_occupied_symm _ (by norm_num [SquareSymmetry.apply]) c00,
          not_occupied_symm _ (by norm_num [SquareSymmetry.apply]) c11⟩
      exact reachesF_of_perm σ (Or.inr (Or.inr (Or.inl hσ)))
    · -- the single corner `(1,0)`: the reflection `x ↦ 1 - x` and family C1
      exact c1via ⟨false, true, false⟩ (1, 0) (by norm_num [SquareSymmetry.apply]) c10
        (not_occupied_symm _ (by norm_num [SquareSymmetry.apply]) c00)
        (not_occupied_symm _ (by norm_num [SquareSymmetry.apply]) c11)
        (not_occupied_symm _ (by norm_num [SquareSymmetry.apply]) c01)
    · -- the single corner `(0,1)`: the reflection `y ↦ 1 - y` and family C1
      exact c1via ⟨false, false, true⟩ (0, 1) (by norm_num [SquareSymmetry.apply]) c01
        (not_occupied_symm _ (by norm_num [SquareSymmetry.apply]) c11)
        (not_occupied_symm _ (by norm_num [SquareSymmetry.apply]) c00)
        (not_occupied_symm _ (by norm_num [SquareSymmetry.apply]) c10)
    · -- no occupied corner: family N
      obtain ⟨g, σ, hσ⟩ := exists_isN_of_no_corner hM.1 hposM hov ⟨c00, c10, c01, c11⟩ hLR hBT
      exact reachesF_of_symm g (reachesF_of_perm σ (Or.inl hσ))

/-- Every positive-area maximizer normalizes to a maximizer of the same least area in one of the
five families (`exists_family_of_noExpand`). -/
theorem exists_reaches {P : Fin 9 → Point} (hP : IsMaximizer P) (hpos : 0 < minTriangleArea P) :
    ∃ Q, Reaches P Q := by
  obtain ⟨Q, hPQ, hfam⟩ := exists_family_of_noExpand (noExpand_of_isMaximizer hP hpos) hpos
  exact ⟨Q, hPQ, isMaximizer_of_normalizes hP hPQ, minTriangleArea_of_normalizes hPQ, hfam⟩

/-- **Normalization of a maximizer.** Every positive-area maximizer `P` normalizes (by
feasible shears, square symmetries and relabellings) to a maximizer `Q` with the same least area
and the overlap property, lying in one of the five families N, C1, C2, Type II, Type III. Moreover
`Q` optimal implies `P` optimal (`isOptimal_of_normalizes`). Hence an upper bound proved on the five families holds
for all configurations. -/
theorem normalize {P : Fin 9 → Point} (hP : IsMaximizer P) (hpos : 0 < minTriangleArea P) :
    ∃ Q : Fin 9 → Point, Normalizes P Q ∧ (∀ i, Q i ∈ unitSquare) ∧ IsMaximizer Q ∧
      minTriangleArea Q = minTriangleArea P ∧ (IsOptimal Q → IsOptimal P) ∧
      ContactOverlap Q ∧
      (IsN Q ∨ IsC1 Q ∨ IsC2 Q ∨ IsTypeII Q ∨ IsTypeIII Q) := by
  obtain ⟨Q, hPQ, hQ, hmin, hfam⟩ := exists_reaches hP hpos
  exact ⟨Q, hPQ, hQ.1, hQ, hmin, isOptimal_of_normalizes hPQ, contactOverlap_of_isMaximizer hQ (by rw [hmin]; exact hpos), hfam⟩

end Heilbronn.Nine.GlobalStructure
