module

public import Heilbronn.Ten.Normalization.ContactCatalogue

/-!
# Eight boundary contacts in cyclic order

Section 1 of `n10/hand/N8_COMPLETE.md`. The four sides each have two
points. Ordering each pair and labeling the two remaining interior points
gives the canonical eight-contact coordinates.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary

open Normalization

/-- The strict orders of the contacts on the left, bottom, right, and top sides. -/
def EightAnchors (a b c d e f g h : ℝ) : Prop :=
  0 < a ∧ a < h ∧ h < 1 ∧ 0 < b ∧ b < c ∧ c < 1 ∧
    0 < d ∧ d < e ∧ e < 1 ∧ 0 < g ∧ g < f ∧ f < 1

/-- The eight cyclic contacts, followed by the two interior points. -/
def eightConfig (a b c d e f g h : ℝ) (O P : Point) : Fin 10 → Point :=
  ![(0, a), (b, 0), (c, 0), (1, d), (1, e), (f, 1), (g, 1), (0, h), O, P]

private theorem exists_ordered_pair {S : Finset (Fin 10)} (hS : S.card = 2)
    (φ : Fin 10 → ℝ) (hφ : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → φ i ≠ φ j) :
    ∃ i j, i ∈ S ∧ j ∈ S ∧ φ i < φ j := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hS
  rcases lt_or_gt_of_ne (hφ i (by simp) j (by simp) hij) with hi | hj
  · exact ⟨i, j, by simp, by simp, hi⟩
  · exact ⟨j, i, by simp, by simp, hj⟩

/-- A positive-area corner-free configuration with eight boundary points can be
relabelled in strict cyclic order, with two points in the open square. -/
theorem exists_perm_eq_eightConfig_of_contacts (P : Fin 10 → Point)
    (hP : ∀ i, P i ∈ unitSquare) (hpos : 0 < minTriangleArea P)
    (hnc : NoCorner P) (hbd : (boundaryContacts P).card = 8) :
    ∃ (a b c d e f g h : ℝ) (O Q : Point) (σ : Equiv.Perm (Fin 10)),
      EightAnchors a b c d e f g h ∧ InOpenSquare O ∧ InOpenSquare Q ∧
      P ∘ σ = eightConfig a b c d e f g h O Q := by
  classical
  have hl := card_sideContacts_le_two hpos .left
  have hb := card_sideContacts_le_two hpos .bottom
  have hr := card_sideContacts_le_two hpos .right
  have ht := card_sideContacts_le_two hpos .top
  have hsum := card_boundaryContacts_eq_add hnc
  have hleft : (sideContacts P .left).card = 2 := by omega
  have hbottom : (sideContacts P .bottom).card = 2 := by omega
  have hright : (sideContacts P .right).card = 2 := by omega
  have htop : (sideContacts P .top).card = 2 := by omega
  have hinj := injective_of_min_pos hpos
  have sep₁ (i j : Fin 10) (h : (P i).2 = (P j).2) (hij : i ≠ j) :
      (P i).1 ≠ (P j).1 := fun e => hij (hinj (Prod.ext e h))
  have sep₂ (i j : Fin 10) (h : (P i).1 = (P j).1) (hij : i ≠ j) :
      (P i).2 ≠ (P j).2 := fun e => hij (hinj (Prod.ext h e))
  obtain ⟨iA, iH, hA, hH, hAH⟩ := exists_ordered_pair hleft (fun i => (P i).2) (by
    intro i hi j hj hij
    simp only [mem_sideContacts, Side.Contains] at hi hj
    exact sep₂ i j (hi.trans hj.symm) hij)
  obtain ⟨iB, iC, hB, hC, hBC⟩ := exists_ordered_pair hbottom (fun i => (P i).1) (by
    intro i hi j hj hij
    simp only [mem_sideContacts, Side.Contains] at hi hj
    exact sep₁ i j (hi.trans hj.symm) hij)
  obtain ⟨iD, iE, hD, hE, hDE⟩ := exists_ordered_pair hright (fun i => (P i).2) (by
    intro i hi j hj hij
    simp only [mem_sideContacts, Side.Contains] at hi hj
    exact sep₂ i j (hi.trans hj.symm) hij)
  obtain ⟨iG, iF, hG, hF, hGF⟩ := exists_ordered_pair htop (fun i => (P i).1) (by
    intro i hi j hj hij
    simp only [mem_sideContacts, Side.Contains] at hi hj
    exact sep₁ i j (hi.trans hj.symm) hij)
  have hcomp : (boundaryContacts P)ᶜ.card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hbd]
  obtain ⟨iO, iQ, hOQ, hOQmem⟩ := Finset.card_eq_two.1 hcomp
  have hOmem : iO ∈ (boundaryContacts P)ᶜ := by rw [hOQmem]; simp
  have hQmem : iQ ∈ (boundaryContacts P)ᶜ := by rw [hOQmem]; simp
  have hOin : InOpenSquare (P iO) :=
    (notMem_boundaryContacts_iff (hP iO)).1 (Finset.mem_compl.1 hOmem)
  have hQin : InOpenSquare (P iQ) :=
    (notMem_boundaryContacts_iff (hP iQ)).1 (Finset.mem_compl.1 hQmem)
  simp only [mem_sideContacts, Side.Contains] at hA hH hB hC hD hE hG hF
  have alongVertical (i : Fin 10) (hi : (P i).1 = 0 ∨ (P i).1 = 1) :
      0 < (P i).2 ∧ (P i).2 < 1 :=
    ⟨lt_of_le_of_ne (hP i).2.2.1 fun hh => hnc i ⟨hi, Or.inl hh.symm⟩,
      lt_of_le_of_ne (hP i).2.2.2 fun hh => hnc i ⟨hi, Or.inr hh⟩⟩
  have alongHorizontal (i : Fin 10) (hi : (P i).2 = 0 ∨ (P i).2 = 1) :
      0 < (P i).1 ∧ (P i).1 < 1 :=
    ⟨lt_of_le_of_ne (hP i).1 (fun hh => hnc i ⟨Or.inl hh.symm, hi⟩),
      lt_of_le_of_ne (hP i).2.1 (fun hh => hnc i ⟨Or.inr hh, hi⟩)⟩
  let a := (P iA).2
  let b := (P iB).1
  let c := (P iC).1
  let d := (P iD).2
  let e := (P iE).2
  let f := (P iF).1
  let g := (P iG).1
  let h := (P iH).2
  let O := P iO
  let Q := P iQ
  have hord : EightAnchors a b c d e f g h :=
    ⟨(alongVertical iA (Or.inl hA)).1, hAH, (alongVertical iH (Or.inl hH)).2,
      (alongHorizontal iB (Or.inl hB)).1, hBC, (alongHorizontal iC (Or.inl hC)).2,
      (alongVertical iD (Or.inr hD)).1, hDE, (alongVertical iE (Or.inr hE)).2,
      (alongHorizontal iG (Or.inr hG)).1, hGF, (alongHorizontal iF (Or.inr hF)).2⟩
  let σf : Fin 10 → Fin 10 := ![iA, iB, iC, iD, iE, iF, iG, iH, iO, iQ]
  have hval : ∀ k, P (σf k) = eightConfig a b c d e f g h O Q k := by
    intro k
    fin_cases k
    exacts [Prod.ext hA rfl, Prod.ext rfl hB, Prod.ext rfl hC, Prod.ext hD rfl,
      Prod.ext hE rfl, Prod.ext rfl hF, Prod.ext rfl hG, Prod.ext hH rfl, rfl, rfl]
  have hσinj : Function.Injective σf := by
    intro i j hij
    have hm := (hval i).symm.trans ((congrArg P hij).trans (hval j))
    rcases hord with ⟨ha, hah, hh, hb, hbc, hc, hd, hde, he, hg, hgf, hf⟩
    have hO : InOpenSquare O := hOin
    have hQ : InOpenSquare Q := hQin
    obtain ⟨o₁, o₂, o₃, o₄⟩ := hO
    obtain ⟨q₁, q₂, q₃, q₄⟩ := hQ
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (hOQ hij).elim
    | exact (hOQ hij.symm).elim
    | exfalso
      have hx := congrArg Prod.fst hm
      have hy := congrArg Prod.snd hm
      simp [eightConfig] at hx hy
      all_goals linarith only [hx, hy, ha, hah, hh, hb, hbc, hc, hd, hde, he, hg, hgf, hf,
        o₁, o₂, o₃, o₄, q₁, q₂, q₃, q₄]
  exact ⟨a, b, c, d, e, f, g, h, O, Q, Equiv.ofBijective σf hσinj.bijective_of_finite,
    hord, hOin, hQin, funext hval⟩

/-- A normalized eight-contact configuration has the same cyclic normal form. -/
theorem exists_perm_eq_eightConfig (P : Fin 10 → Point) (hP : ∀ i, P i ∈ unitSquare)
    (hpos : 0 < minTriangleArea P) (h8 : IsN8 P) :
    ∃ (a b c d e f g h : ℝ) (O Q : Point) (σ : Equiv.Perm (Fin 10)),
      EightAnchors a b c d e f g h ∧ InOpenSquare O ∧ InOpenSquare Q ∧
      P ∘ σ = eightConfig a b c d e f g h O Q := by
  obtain ⟨hN, hbd⟩ := h8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnc, _⟩ := hN
  exact exists_perm_eq_eightConfig_of_contacts P hP hpos hnc hbd

end Heilbronn.Ten.EightBoundary
