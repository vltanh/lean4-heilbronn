module

public import Heilbronn.Ten.Normalization.ContactCatalogue
public import Heilbronn.Ten.Construction.Parameters
public import Heilbronn.Common.NormalizationReversal
public import Heilbronn.Nine.SevenBoundary.Setting

/-!
# Seven contacts and three interior points

The unique single side of the normalized family N7 can be put on top.
The three double sides are ordered, and the two opposite-support
projections give the overlaps in `n10/hand/N7_CENTRAL_COMPLETION_PARENT.md`, §1.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary

open Normalization

/-- The seven contacts of the ten-point proof, with the two vertical overlaps. -/
def SevenAnchors (a h b c d e f : ℝ) : Prop :=
  Nine.SevenBoundary.SevenAnchors a h b c d e f ∧ a ≤ e ∧ d ≤ h

/-- The seven contacts in the nine-point order, followed by the three free points. -/
def sevenConfig (a h b c d e f : ℝ) (X Y Z : Point) : Fin 10 → Point :=
  ![(0, a), (0, h), (b, 0), (c, 0), (1, d), (1, e), (f, 1), X, Y, Z]

private theorem order_pair {P : Fin 10 → Point} (inj : Function.Injective P)
    {S : Side} (hcard : (sideContacts P S).card = 2) (φ : Point → ℝ)
    (hsep : ∀ {X Y}, S.Contains X → S.Contains Y → φ X = φ Y → X = Y) :
    ∃ i j, S.Contains (P i) ∧ S.Contains (P j) ∧ φ (P i) < φ (P j) := by
  obtain ⟨i, j, hn, he⟩ := Finset.card_eq_two.mp hcard
  have hi : S.Contains (P i) := mem_sideContacts.mp (he.symm ▸ Finset.mem_insert_self ..)
  have hj : S.Contains (P j) := mem_sideContacts.mp (he.symm ▸ Finset.mem_insert_of_mem (by simp))
  rcases lt_or_gt_of_ne (fun heq => hn (inj (hsep hi hj heq))) with h | h
  · exact ⟨i, j, hi, hj, h⟩
  · exact ⟨j, i, hj, hi, h⟩

private theorem on_vertical {P : Fin 10 → Point} (hP : ∀ i, P i ∈ unitSquare) (hnc : NoCorner P)
    {i : Fin 10} (h : (P i).1 = 0 ∨ (P i).1 = 1) : 0 < (P i).2 ∧ (P i).2 < 1 :=
  ⟨lt_of_le_of_ne (hP i).2.2.1 (fun he => hnc i ⟨h, Or.inl he.symm⟩),
    lt_of_le_of_ne (hP i).2.2.2 (fun he => hnc i ⟨h, Or.inr he⟩)⟩

private theorem on_horizontal {P : Fin 10 → Point} (hP : ∀ i, P i ∈ unitSquare) (hnc : NoCorner P)
    {i : Fin 10} (h : (P i).2 = 0 ∨ (P i).2 = 1) : 0 < (P i).1 ∧ (P i).1 < 1 :=
  ⟨lt_of_le_of_ne (hP i).1 (fun he => hnc i ⟨Or.inl he.symm, h⟩),
    lt_of_le_of_ne (hP i).2.1 (fun he => hnc i ⟨Or.inr he, h⟩)⟩

private theorem eq_sevenConfig {P : Fin 10 → Point} (hP : ∀ i, P i ∈ unitSquare)
    (hnc : NoCorner P) (hpos : 0 < minTriangleArea P) (hov : ContactOverlap P)
    (hl : (sideContacts P .left).card = 2) (hb : (sideContacts P .bottom).card = 2)
    (hr : (sideContacts P .right).card = 2) (ht : (sideContacts P .top).card = 1) :
    ∃ (a h b c d e f : ℝ) (X Y Z : Point) (σ : Equiv.Perm (Fin 10)),
      SevenAnchors a h b c d e f ∧ InOpenSquare X ∧ InOpenSquare Y ∧ InOpenSquare Z ∧
        P ∘ σ = sevenConfig a h b c d e f X Y Z := by
  classical
  have inj := injective_of_min_pos hpos
  obtain ⟨A, H, hA, hH, hAH⟩ := order_pair inj hl Prod.snd
    (fun hx hy h => Prod.ext (hx.trans hy.symm) h)
  obtain ⟨B, C, hB, hC, hBC⟩ := order_pair inj hb Prod.fst
    (fun hx hy h => Prod.ext h (hx.trans hy.symm))
  obtain ⟨D, E, hD, hE, hDE⟩ := order_pair inj hr Prod.snd
    (fun hx hy h => Prod.ext (hx.trans hy.symm) h)
  obtain ⟨F, hF⟩ := Finset.card_eq_one.mp ht
  have hFtop : (P F).2 = 1 := (mem_sideContacts (P := P) (S := .top) (i := F)).mp
    (hF.symm ▸ Finset.mem_singleton_self F)
  have ha := (on_vertical hP hnc (Or.inl hA)).1
  have hh := (on_vertical hP hnc (Or.inl hH)).2
  have hb₀ := (on_horizontal hP hnc (Or.inl hB)).1
  have hc := (on_horizontal hP hnc (Or.inl hC)).2
  have hd := (on_vertical hP hnc (Or.inr hD)).1
  have he := (on_vertical hP hnc (Or.inr hE)).2
  obtain ⟨hf, hf₁⟩ := on_horizontal hP hnc (Or.inr hFtop)
  have hexact {S : Side} {i j : Fin 10} (hS : (sideContacts P S).card = 2)
      (hi : S.Contains (P i)) (hj : S.Contains (P j)) (hne : i ≠ j) :
      sideContacts P S = {i, j} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_sideContacts] using
        And.intro hi hj
    · rw [hS, Finset.card_pair hne]
  have hL := hexact hl hA hH (fun h => (lt_irrefl _ (h ▸ hAH)))
  have hJ := hexact hb hB hC (fun h => (lt_irrefl _ (h ▸ hBC)))
  have hR := hexact hr hD hE (fun h => (lt_irrefl _ (h ▸ hDE)))
  have bottomRange {k : Fin 10} (hk : (P k).2 = 0) :
      (P B).1 ≤ (P k).1 ∧ (P k).1 ≤ (P C).1 := by
    have hm : k ∈ sideContacts P .bottom := mem_sideContacts.mpr hk
    rw [hJ, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact ⟨le_rfl, hBC.le⟩
    · exact ⟨hBC.le, le_rfl⟩
  have leftRange {k : Fin 10} (hk : (P k).1 = 0) :
      (P A).2 ≤ (P k).2 ∧ (P k).2 ≤ (P H).2 := by
    have hm : k ∈ sideContacts P .left := mem_sideContacts.mpr hk
    rw [hL, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact ⟨le_rfl, hAH.le⟩
    · exact ⟨hAH.le, le_rfl⟩
  have rightRange {k : Fin 10} (hk : (P k).1 = 1) :
      (P D).2 ≤ (P k).2 ∧ (P k).2 ≤ (P E).2 := by
    have hm : k ∈ sideContacts P .right := mem_sideContacts.mpr hk
    rw [hR, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact ⟨le_rfl, hDE.le⟩
    · exact ⟨hDE.le, le_rfl⟩
  have topLabel {k : Fin 10} (hk : (P k).2 = 1) : k = F := by
    have hm : k ∈ sideContacts P .top := mem_sideContacts.mpr hk
    rwa [hF, Finset.mem_singleton] at hm
  obtain ⟨⟨i, j, hBi, hTj, hij⟩, ⟨k, l, hBk, hTl, hkl⟩,
    ⟨u, v, hLu, hRv, huv⟩, ⟨s, t, hLs, hRt, hst⟩⟩ := hov
  have hbf : (P B).1 ≤ (P F).1 := (bottomRange hBi).1.trans ((topLabel hTj) ▸ hij)
  have hfc : (P F).1 ≤ (P C).1 := by
    rw [topLabel hTl] at hkl
    exact hkl.trans (bottomRange hBk).2
  have hae : (P A).2 ≤ (P E).2 := (leftRange hLu).1.trans (huv.trans (rightRange hRv).2)
  have hdh : (P D).2 ≤ (P H).2 := (rightRange hRt).1.trans (hst.trans (leftRange hLs).2)
  have hInteriorCard : (boundaryContacts P)ᶜ.card = 3 := by
    rw [Finset.card_compl, Fintype.card_fin, card_boundaryContacts_eq_add hnc, hl, hb, hr, ht]
  obtain ⟨X, hX, Y, hY, Z, hZ, hXY, hXZ, hYZ⟩ :=
    Finset.two_lt_card.mp (show 2 < (boundaryContacts P)ᶜ.card by rw [hInteriorCard]; decide)
  have ins (k : Fin 10) (hk : k ∈ (boundaryContacts P)ᶜ) : InOpenSquare (P k) :=
    (notMem_boundaryContacts_iff (hP k)).mp (Finset.mem_compl.mp hk)
  let T := sevenConfig (P A).2 (P H).2 (P B).1 (P C).1 (P D).2 (P E).2 (P F).1 (P X) (P Y) (P Z)
  let σ : Fin 10 → Fin 10 := ![A, H, B, C, D, E, F, X, Y, Z]
  have hσ : ∀ i, P (σ i) = T i := by
    intro i
    fin_cases i
    exacts [Prod.ext hA rfl, Prod.ext hH rfl, Prod.ext rfl hB, Prod.ext rfl hC,
      Prod.ext hD rfl, Prod.ext hE rfl, Prod.ext rfl hFtop, rfl, rfl, rfl]
  have hσinj : Function.Injective σ := by
    intro i j h
    have e := (hσ i).symm.trans ((congrArg P h).trans (hσ j))
    obtain ⟨x₀, x₁, x₂, x₃⟩ := ins X hX
    obtain ⟨y₀, y₁, y₂, y₃⟩ := ins Y hY
    obtain ⟨z₀, z₁, z₂, z₃⟩ := ins Z hZ
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (hXY h).elim
    | exact (hXY h.symm).elim
    | exact (hXZ h).elim
    | exact (hXZ h.symm).elim
    | exact (hYZ h).elim
    | exact (hYZ h.symm).elim
    | exfalso
      have hx := congrArg Prod.fst e
      have hy := congrArg Prod.snd e
      simp [T, sevenConfig] at hx hy
      all_goals linarith only [hx, hy, ha, hh, hb₀, hc, hd, he, hf, hf₁, hAH, hBC, hDE,
        x₀, x₁, x₂, x₃, y₀, y₁, y₂, y₃, z₀, z₁, z₂, z₃]
  exact ⟨_, _, _, _, _, _, _, _, _, _, Equiv.ofBijective σ hσinj.bijective_of_finite,
    ⟨⟨ha, hAH, hh, hb₀, hBC, hc, hd, hDE, he, hbf, hfc⟩, hae, hdh⟩,
    ins X hX, ins Y hY, ins Z hZ, funext hσ⟩

/-- A corner-free normalized seven-contact configuration has the canonical
seven anchors and three interior points, after a square symmetry and relabeling. -/
theorem exists_sevenConfig {P : Fin 10 → Point} (hP : IsN7 P)
    (hSq : ∀ i, P i ∈ unitSquare) (hpos : 0 < minTriangleArea P) (hov : ContactOverlap P) :
    ∃ (a h b c d e f : ℝ) (X Y Z : Point), SevenAnchors a h b c d e f ∧
      InOpenSquare X ∧ InOpenSquare Y ∧ InOpenSquare Z ∧
      Congruent P (sevenConfig a h b c d e f X Y Z) := by
  obtain ⟨hN, h7⟩ := hP
  have hnc : NoCorner P := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn, _⟩ := hN
    exact hn
  obtain ⟨hL, hB, hR, hT⟩ := side_counts_of_isN hN hpos
  have hsum := card_boundaryContacts_eq_add hnc
  rw [h7, hL, hB] at hsum
  by_cases hr : (sideContacts P .right).card = 2
  · obtain ⟨a,h,b,c,d,e,f,X,Y,Z,σ,ha,hX,hY,hZ,hσ⟩ :=
      eq_sevenConfig hSq hnc hpos hov hL hB hr (by omega)
    exact ⟨a,h,b,c,d,e,f,X,Y,Z,ha,hX,hY,hZ,
      ⟨⟨false,false,false⟩, σ, fun i => congrFun hσ i⟩⟩
  · have hr₁ : (sideContacts P .right).card = 1 := hR.resolve_right hr
    have ht₂ : (sideContacts P .top).card = 2 := by omega
    let g : SquareSymmetry := ⟨true, false, false⟩
    let R := g.apply ∘ P
    have hP' : ∀ i, R i ∈ unitSquare := fun i => g.apply_mem (hSq i)
    have hrp : 0 < minTriangleArea R := by dsimp [R]; rwa [SquareSymmetry.minTriangleArea_comp]
    have hnc' : NoCorner R := noCorner_symm g hnc
    have hov' : ContactOverlap R := ⟨hov.2.2.1, hov.2.2.2, hov.1, hov.2.1⟩
    have totals : sideContacts R .left = sideContacts P .bottom ∧
        sideContacts R .bottom = sideContacts P .left ∧
        sideContacts R .right = sideContacts P .top ∧ sideContacts R .top = sideContacts P .right := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> rw [mem_sideContacts, mem_sideContacts] <;> rfl
    obtain ⟨a,h,b,c,d,e,f,X,Y,Z,σ,ha,hX,hY,hZ,hσ⟩ :=
      eq_sevenConfig hP' hnc' hrp hov' (totals.1.symm ▸ hB) (totals.2.1.symm ▸ hL)
        (totals.2.2.1.symm ▸ ht₂) (totals.2.2.2.symm ▸ hr₁)
    refine ⟨a,h,b,c,d,e,f,X,Y,Z,ha,hX,hY,hZ,⟨g, σ, fun i => ?_⟩⟩
    have he := congrArg g.apply (congrFun hσ i)
    change g.apply (g.apply (P (σ i))) = _ at he
    simpa [g, SquareSymmetry.apply] using he

/-- The strict seven-contact exclusion, in canonical coordinates. -/
def SevenContactExclusion : Prop :=
  ∀ (a h b c d e f : ℝ) (X Y Z : Point), SevenAnchors a h b c d e f →
    InOpenSquare X → InOpenSquare Y → InOpenSquare Z →
      minTriangleArea (sevenConfig a h b c d e f X Y Z) < Astar

end Heilbronn.Ten.SevenBoundary
