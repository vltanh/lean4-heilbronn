module

public import Heilbronn.Ten.Normalization.BoundaryReduction
public import Heilbronn.Ten.Normalization.ContactCatalogue

/-!
# Exhaustive normalization for ten points

A maximizer of positive least triangle area normalizes by square symmetries,
relabellings, and feasible area-preserving shears. Projection overlap chooses the
anchors of families N, C1, and C2. Adjacent corners give Type II or Type III.
See `n10/hand/NORMALIZATION.md`, §§2–5.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.GlobalStructure

open Normalization BoundaryReduction

/-- Six indices on the sides of a corner-free configuration, in the positions of family N, give
family N after a relabelling. -/
theorem isN_of_indices {Q : Fin 10 → Point} (hQ : ∀ i, Q i ∈ unitSquare) (hnc : NoCorner Q)
    {iA iH iB iC iD iF : Fin 10} (hA : (Q iA).1 = 0) (hH : (Q iH).1 = 0) (hB : (Q iB).2 = 0)
    (hC : (Q iC).2 = 0) (hD : (Q iD).1 = 1) (hF : (Q iF).2 = 1)
    (h1 : (Q iA).2 < (Q iH).2) (h2 : (Q iB).1 < (Q iC).1) (h3 : (Q iA).2 ≤ (Q iD).2)
    (h4 : (Q iD).2 ≤ (Q iH).2) (h5 : (Q iB).1 ≤ (Q iF).1) (h6 : (Q iF).1 ≤ (Q iC).1) :
    ∃ σ : Equiv.Perm (Fin 10), IsN (Q ∘ σ) := by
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
    Q (σ 8), Q (σ 9), ⟨a0, h1, h1', b0, h2, c1, h3, h4, h5, h6⟩, hQ _, hQ _, hQ _, hQ _,
    fun i => hnc (σ i), ?_⟩
  funext i
  fin_cases i <;> simp [nConfig, s0, s1, s2, s3, s4, s5] <;> ext <;> simp [hA, hH, hB, hC, hD, hF]

/-- **Selection of family N.** No corner is occupied. If the configuration has
positive least area and the overlap property, and each pair of opposite sides has a side with two
contacts, then after a square symmetry (the reflections putting the double sides on the left and
at the bottom) and a relabelling it is in family N: `A=(0,a), H=(0,h), B=(b,0), C=(c,0), D=(1,d),
F=(f,1)` with `0<a<h<1, 0<b<c<1, a≤d≤h, b≤f≤c` and four arbitrary points. -/
theorem exists_isN_of_no_corner {P : Fin 10 → Point} (hP : ∀ i, P i ∈ unitSquare)
    (hpos : 0 < minTriangleArea P) (hov : ContactOverlap P)
    (hcorner : ¬ Occupied P (0, 0) ∧ ¬ Occupied P (1, 0) ∧ ¬ Occupied P (0, 1) ∧
      ¬ Occupied P (1, 1))
    (hLR : TwoContacts P .left ∨ TwoContacts P .right)
    (hBT : TwoContacts P .bottom ∨ TwoContacts P .top) :
    ∃ (g : SquareSymmetry) (σ : Equiv.Perm (Fin 10)), IsN (g.apply ∘ P ∘ σ) := by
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
family C1: `O=(0,0), C, D=(1,d), F=(f,1), H` with `0<d≤h<1, 0<f≤c<1` and five arbitrary points. -/
theorem exists_isC1_of_one_corner {P : Fin 10 → Point} (hP : ∀ i, P i ∈ unitSquare)
    (hov : ContactOverlap P) (h00 : Occupied P (0, 0))
    (hcorner : ¬ Occupied P (1, 0) ∧ ¬ Occupied P (0, 1) ∧ ¬ Occupied P (1, 1)) :
    ∃ σ : Equiv.Perm (Fin 10), IsC1 (P ∘ σ) := by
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
    P (σ 9), ⟨d0, hdh, h1, f0, hcf, c1⟩, hP _, hP _, hP _, hP _, hP _,
    fun h => h10 ((occupied_comp_perm_iff σ _).1 h),
    fun h => h01 ((occupied_comp_perm_iff σ _).1 h),
    fun h => h11 ((occupied_comp_perm_iff σ _).1 h), ?_⟩
  funext i
  fin_cases i <;> simp [c1Config, s0, s1, s2, s3, s4, hiO] <;> ext <;> simp [hC, hD, hF, hH]

/-- **Selection of family C2.** Exactly the two opposite corners `(0,0)` and
`(1,1)` are occupied. By overlap every side carries a second contact, and intersecting the
intervals `[0,h], [d,1]` and `[0,c], [f,1]` gives `0<d≤h<1, 0<f≤c<1`. A relabelling puts the
configuration in family C2: `A=(0,0), E=(1,1), H=(0,h), C=(c,0), D=(1,d), F=(f,1)` and three
arbitrary points. -/
theorem exists_isC2_of_opposite_corners {P : Fin 10 → Point} (hP : ∀ i, P i ∈ unitSquare)
    (hov : ContactOverlap P) (h00 : Occupied P (0, 0))
    (h11 : Occupied P (1, 1)) (hcorner : ¬ Occupied P (1, 0) ∧ ¬ Occupied P (0, 1)) :
    ∃ σ : Equiv.Perm (Fin 10), IsC2 (P ∘ σ) := by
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
    P (σ 9), ⟨d0, hdh, h1, f0, hcf, c1⟩, hP _, hP _, hP _, hP _,
    fun h => h10 ((occupied_comp_perm_iff σ _).1 h),
    fun h => h01 ((occupied_comp_perm_iff σ _).1 h), ?_⟩
  funext i
  fin_cases i <;> simp [c2Config, s0, s1, s2, s3, s4, s5, hiA, hiE] <;> ext <;>
    simp [hC, hD, hF, hH]

/-! ### Exhaustiveness -/

/-- The five normalized families. -/
def InFamily (Q : Fin 10 → Point) : Prop :=
  IsN Q ∨ IsC1 Q ∨ IsC2 Q ∨ IsTypeII Q ∨ IsTypeIII Q

/-- `P` normalizes to the maximizer `Q`, of the same least area, in one of the five families. -/
def Reaches (P Q : Fin 10 → Point) : Prop :=
  Normalizes P Q ∧ IsMaximizer Q ∧ minTriangleArea Q = minTriangleArea P ∧ InFamily Q

/-- `P` normalizes to `Q` in one of the five families (no maximality). -/
def ReachesF (P Q : Fin 10 → Point) : Prop := Normalizes P Q ∧ InFamily Q

theorem reachesF_of_symm {M : Fin 10 → Point} (g : SquareSymmetry)
    (h : ∃ Q, ReachesF (g.apply ∘ M) Q) : ∃ Q, ReachesF M Q := by
  obtain ⟨Q, h1, h4⟩ := h
  exact ⟨Q, Relation.ReflTransGen.head (NormStep.symmetry M g) h1, h4⟩

theorem reachesF_of_perm {M : Fin 10 → Point} (σ : Equiv.Perm (Fin 10))
    (h : InFamily (M ∘ σ)) : ∃ Q, ReachesF M Q :=
  ⟨M ∘ σ, .single (.relabel M σ), h⟩

/-- Choose the corner family if a corner is occupied, or select the ordered
N anchors from overlapping contact intervals with a double side in each pair. -/
private theorem classify_of_noExpand {M : Fin 10 → Point} (hM : NoExpand M)
    (hposM : 0 < minTriangleArea M)
    (hDouble : NoCorner M → (TwoContacts M .left ∨ TwoContacts M .right) ∧
      (TwoContacts M .bottom ∨ TwoContacts M .top)) : ∃ Q, ReachesF M Q := by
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
      have hc := noCorner_of_not_occupied ⟨c00, c10, c01, c11⟩
      obtain ⟨hLR, hBT⟩ := hDouble hc
      obtain ⟨g, σ, hσ⟩ := exists_isN_of_no_corner hM.1 hposM hov ⟨c00, c10, c01, c11⟩ hLR hBT
      exact reachesF_of_symm g (reachesF_of_perm σ (Or.inl hσ))

/-- At most two contact-increasing shears in the corner-free case. Stop
as soon as a corner appears, then apply the corner selection. -/
theorem exists_family_of_noExpand {P : Fin 10 → Point} (hP : NoExpand P)
    (hpos : 0 < minTriangleArea P) : ∃ Q, ReachesF P Q := by
  by_cases hnc : NoCorner P
  · obtain ⟨R, hPR, hLR⟩ := exists_leftRight_twoContacts_of_noExpand hP hpos
    have hR := noExpand_of_normalizes hP hPR
    have hrpos : 0 < minTriangleArea R := by rwa [minTriangleArea_of_normalizes hPR]
    by_cases hncR : NoCorner R
    · obtain ⟨M, hRM, hx, hBT⟩ := exists_bottomTop_twoContacts_of_noExpand hR hrpos
      have hM := noExpand_of_normalizes hR hRM
      have hmpos : 0 < minTriangleArea M := by rwa [minTriangleArea_of_normalizes hRM]
      have hLR' : TwoContacts M .left ∨ TwoContacts M .right := by
        rcases hLR with ⟨i, j, hij, hi, hj⟩ | ⟨i, j, hij, hi, hj⟩
        · exact Or.inl ⟨i, j, hij, (hx i).trans hi, (hx j).trans hj⟩
        · exact Or.inr ⟨i, j, hij, (hx i).trans hi, (hx j).trans hj⟩
      obtain ⟨Q, hMQ, hfam⟩ := classify_of_noExpand hM hmpos fun _ => ⟨hLR', hBT⟩
      exact ⟨Q, hPR.trans (hRM.trans hMQ), hfam⟩
    · obtain ⟨Q, hRQ, hfam⟩ := classify_of_noExpand hR hrpos fun h => (hncR h).elim
      exact ⟨Q, hPR.trans hRQ, hfam⟩
  · exact classify_of_noExpand hP hpos fun h => (hnc h).elim

/-- Every positive-area maximizer normalizes to a maximizer of the same least area in one of the
five families (`exists_family_of_noExpand`). -/
theorem exists_reaches {P : Fin 10 → Point} (hP : IsMaximizer P) (hpos : 0 < minTriangleArea P) :
    ∃ Q, Reaches P Q := by
  obtain ⟨Q, hPQ, hfam⟩ := exists_family_of_noExpand (noExpand_of_isMaximizer hP hpos) hpos
  exact ⟨Q, hPQ, isMaximizer_of_normalizes hP hPQ, minTriangleArea_of_normalizes hPQ, hfam⟩


/-- **Normalization of a maximizer.** A positive-area maximizer normalizes to a maximizer
with the same least area, the projection-overlap property, and one of the five named
anchor patterns. -/
theorem normalize {P : Fin 10 → Point} (hP : Ten.IsMaximizer P)
    (hpos : 0 < minTriangleArea P) :
    ∃ Q : Fin 10 → Point, Normalizes P Q ∧ Ten.IsMaximizer Q ∧
      minTriangleArea Q = minTriangleArea P ∧ ContactOverlap Q ∧ InFamily Q := by
  obtain ⟨Q, hPQ, hQ, hmin, hfam⟩ := exists_reaches hP hpos
  exact ⟨Q, hPQ, hQ, hmin, contactOverlap_of_isMaximizer hQ (by rwa [hmin]), hfam⟩

end Heilbronn.Ten.GlobalStructure
