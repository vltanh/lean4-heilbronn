module

public import Heilbronn.Nine.Setup.Families
public import Heilbronn.Common.Normalization

/-! # The boundary reduction of a maximizer

A maximizer `P` of nine points in the square (`IsMaximizer`, `Setup/Families.lean`) with positive
least area contacts every side of the square, and its opposite contact intervals overlap in
projection. If two adjacent corners are occupied, feasible shears, square symmetries and
relabellings bring it to Type II or Type III. The normalization of
`Heilbronn/Nine/Normalization/GlobalStructure.lean` starts from these facts.

**Normalization moves.**
* `shearX t ℓ` is the determinant-one shear `(x, y) ↦ (x + t(y - ℓ), y)` and `shearY t ℓ` its
  transpose `(x, y) ↦ (x, y + t(x - ℓ))`. The contact-increasing shears of
  `GlobalStructure.exists_contact_shear_of_noExpand` are of this form, and so is the adjacent-corner shear
  `ψ(x, y) = (x - s(1 - y), y)` (`= shearX s 1`).
* `NormStep P Q`: `Q` comes from `P` by one feasible shear (`P` and its image both in the square),
  one square symmetry, or one relabelling. `Normalizes` is its reflexive-transitive closure.
* `Occupied P c`: some point of `P` is `c` (used for the corners).

**Results.**
* `abs_det_le_one_of_isMaximizer`: an affine map that sends every point of `P` into the square has
  absolute determinant at most one (the square is a minimum-area parallelogram containing
  `conv P`).
* `side_contacts_of_noExpand`: every side of the square contains a point of `P`.
* `contactOverlap_of_isMaximizer`: the projection-overlap property `ContactOverlap P`.
* `exists_typeII_or_typeIII_of_noExpand`: if the corners `(0,1)` and `(1,1)` are occupied, feasible
  shears, square symmetries and relabellings give a configuration of Type II or Type III.

**Proof notes.** The minimum-area enclosing parallelogram is never formed. Each use is one
explicit affine map of determinant greater than one that keeps the points in the square, which
`abs_det_le_one_of_isMaximizer` (from `minTriangleArea_affineMap` and maximality) rules out: the stretch
`x ↦ (x - x_min)/(x_max - x_min)` for the side contacts (`exists_fst_eq_zero_one_of_noExpand`),
and the tilt `(x, y) ↦ (x, (y + β(x - b₋))/(1 - β(b₋ - t₊)))` with `β > 0` below every nonzero
distance of a point to the top or bottom side for the overlap
(`exists_bottom_le_top_of_noExpand`). The other three overlap conditions and the `y`-contacts
follow by square symmetries. The relabellings that put named points first come from
`Equiv.Perm.exists_extending_pair` (`exists_perm₃` … `exists_perm₆`).

**No feasible expansion.** Maximality is used only through `abs_det_le_one_of_isMaximizer`. The
lemmas are proved under the weaker hypothesis `NoExpand P` (the points are in the square and no
affine map of absolute determinant above one keeps them there), as `*_of_noExpand`, and the
maximizer statements are their corollaries (`noExpand_of_isMaximizer`). `NoExpand` passes along
normalizations (`noExpand_of_normalizes`), and a normalization is a relabelling of an affine
image of absolute determinant one (`normalizes_affine`). `Heilbronn/Nine/Hulls/GlobalCapacity.lean`
uses this to normalize the image of an arbitrary configuration under the affine map that sends a
minimum-area enclosing parallelogram onto the square.

**Adjacent occupied corners.** A configuration of Type II needs a bottom contact `(b, 0)` with
`0 < b < 1`. When the only bottom contact is the corner `(1,0)` (three occupied corners), or the
existing left contact is `(0,0)`, the configuration is of Type III, but only after a square
symmetry and a relabelling into the order `(0,0), (0,1), (1,1)` of `typeIIIConfig`. The
conclusion therefore allows symmetries and relabellings (`Normalizes`), not only the shear `ψ`.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Nine.BoundaryReduction

/-! ### Shared normalization moves -/

export Heilbronn.Normalization
  (shearX shearY NormStep Normalizes Occupied shearX_apply shearY_apply
    shearX_eq_affineMap shearY_eq_affineMap minTriangleArea_shearX minTriangleArea_shearY
    isMaximizer_shearX isMaximizer_shearY isMaximizer_symm isMaximizer_perm
    not_forall_fst_eq not_forall_snd_eq exists_pos_le NoExpand affineMap_comp det_comp
    symm_exists_affineMap noExpand_of_normalizes isMaximizer_of_normalizes
    minTriangleArea_of_normalizes comp_affine_rep normalizes_affine abs_det_le_one_of_isMaximizer
    noExpand_of_isMaximizer exists_fst_eq_zero_one_of_noExpand exists_snd_eq_zero_one_of_noExpand
    side_contacts_of_noExpand exists_bottom_le_top_of_noExpand contactOverlap_of_noExpand
    contactOverlap_of_isMaximizer)

namespace NormStep
export Heilbronn.Normalization.NormStep (xShear yShear symmetry relabel)
end NormStep

namespace NoExpand
export Heilbronn.Normalization.NoExpand (affine symm perm shearX shearY)
end NoExpand

/-- Distinct indices can be moved to the first places by a relabelling. -/
theorem exists_perm_of_injective {k : ℕ} (hk : k ≤ 9) (f : Fin k → Fin 9)
    (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin 9), ∀ m : Fin k, σ (Fin.castLE hk m) = f m :=
  Equiv.Perm.exists_extending_pair _ _ (Fin.castLE_injective hk) hf

theorem exists_perm₃ {a b c : Fin 9} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : Equiv.Perm (Fin 9), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_injective (k := 3) (by norm_num) ![a, b, c] (by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
  exact ⟨σ, hσ 0, hσ 1, hσ 2⟩

theorem exists_perm₄ {a b c d : Fin 9} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm (Fin 9), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_injective (k := 4) (by norm_num) ![a, b, c, d] (by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
  exact ⟨σ, hσ 0, hσ 1, hσ 2, hσ 3⟩

theorem exists_perm₅ {a b c d e : Fin 9} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ∃ σ : Equiv.Perm (Fin 9), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d ∧ σ 4 = e := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_injective (k := 5) (by norm_num) ![a, b, c, d, e] (by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
  exact ⟨σ, hσ 0, hσ 1, hσ 2, hσ 3, hσ 4⟩

theorem exists_perm₆ {a b c d e f : Fin 9} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (haf : a ≠ f) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    ∃ σ : Equiv.Perm (Fin 9), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d ∧ σ 4 = e ∧ σ 5 = f := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_injective (k := 6) (by norm_num) ![a, b, c, d, e, f] (by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
  exact ⟨σ, hσ 0, hσ 1, hσ 2, hσ 3, hσ 4, hσ 5⟩

/-! ### Adjacent occupied corners -/

/-- Adjacent occupied corners `(0,1)` and `(1,1)` with a left contact `(0, λ)`, `λ < 1`, already
present: the configuration is of Type III if `(0,0)` is occupied; of Type II if some bottom
contact `(b, 0)` has `0 < b < 1`; and otherwise `(1,0)` is occupied and the reflection
`x ↦ 1 - x` gives Type III. -/
theorem adjacent_of_left_of_noExpand {P : Fin 9 → Point} (hP : NoExpand P)
    (hpos : 0 < minTriangleArea P) (hD : Occupied P (0, 1)) (hC : Occupied P (1, 1))
    (hL : ∃ k, (P k).1 = 0 ∧ (P k).2 < 1) :
    ∃ Q : Fin 9 → Point, Normalizes P Q ∧ (IsTypeII Q ∨ IsTypeIII Q) := by
  obtain ⟨iD, hiD⟩ := hD
  obtain ⟨iC, hiC⟩ := hC
  obtain ⟨k, hk1, hk2⟩ := hL
  have hDC : iD ≠ iC := ne_of_apply_ne P (by rw [hiD, hiC]; norm_num)
  by_cases h00 : Occupied P (0, 0)
  · -- Type III directly
    obtain ⟨iA, hiA⟩ := h00
    obtain ⟨σ, h0, h1, h2⟩ := exists_perm₃ (ne_of_apply_ne P (by rw [hiA, hiD]; norm_num))
      (ne_of_apply_ne P (by rw [hiA, hiC]; norm_num)) hDC
    refine ⟨P ∘ σ, Relation.ReflTransGen.single (NormStep.relabel P σ), Or.inr ?_⟩
    refine ⟨P (σ 3), P (σ 4), P (σ 5), P (σ 6), P (σ 7), P (σ 8), hP.1 _, hP.1 _, hP.1 _,
      hP.1 _, hP.1 _, hP.1 _, ?_⟩
    funext i
    fin_cases i <;> simp [typeIIIConfig, h0, h1, h2, hiA, hiD, hiC]
  have hlam : 0 < (P k).2 := lt_of_le_of_ne (hP.1 k).2.2.1 fun h =>
    h00 ⟨k, Prod.ext hk1 h.symm⟩
  by_cases hB : ∃ j, (P j).2 = 0 ∧ 0 < (P j).1 ∧ (P j).1 < 1
  · -- Type II directly
    obtain ⟨j, hj0, hj1, hj2⟩ := hB
    have hDk : iD ≠ k := ne_of_apply_ne P fun h => by
      rw [hiD] at h; rw [← h] at hk2; norm_num at hk2
    have hDj : iD ≠ j := ne_of_apply_ne P fun h => by
      rw [hiD] at h; rw [← h] at hj0; norm_num at hj0
    have hCk : iC ≠ k := ne_of_apply_ne P fun h => by
      rw [hiC] at h; rw [← h] at hk1; norm_num at hk1
    have hCj : iC ≠ j := ne_of_apply_ne P fun h => by
      rw [hiC] at h; rw [← h] at hj0; norm_num at hj0
    have hkj : k ≠ j := ne_of_apply_ne P fun h => by rw [h] at hk1; linarith
    obtain ⟨σ, h0, h1, h2, h3⟩ := exists_perm₄ hDC hDk hDj hCk hCj hkj
    refine ⟨P ∘ σ, Relation.ReflTransGen.single (NormStep.relabel P σ), Or.inl ?_⟩
    refine ⟨(P k).2, (P j).1, P (σ 4), P (σ 5), P (σ 6), P (σ 7), P (σ 8), hj1, hj2, hlam, hk2,
      hP.1 _, hP.1 _, hP.1 _, hP.1 _, hP.1 _, ?_⟩
    funext i
    fin_cases i <;> simp [typeIIConfig, h0, h1, h2, h3, hiD, hiC] <;> ext <;> simp [hk1, hj0]
  · -- the only bottom contacts are corners; `(1,0)` is occupied: reflect `x ↦ 1 - x`
    push Not at hB
    obtain ⟨-, ⟨j, hj⟩, -, -⟩ := side_contacts_of_noExpand hP hpos
    have hj1 : (P j).1 = 1 := by
      rcases (hP.1 j).1.eq_or_lt with h | h
      · exact absurd ⟨j, Prod.ext h.symm hj⟩ h00
      · exact le_antisymm (hP.1 j).2.1 (hB j hj h)
    set g : SquareSymmetry := ⟨false, true, false⟩
    have hg : ∀ p : Point, g.apply p = (1 - p.1, p.2) := fun p => by
      simp [g, SquareSymmetry.apply]
    have hjD : j ≠ iC := ne_of_apply_ne P (by rw [hiC]; intro h; rw [h] at hj; norm_num at hj)
    have hjC : j ≠ iD := ne_of_apply_ne P (by rw [hiD]; intro h; rw [h] at hj; norm_num at hj)
    obtain ⟨σ, h0, h1, h2⟩ := exists_perm₃ hjD hjC hDC.symm
    refine ⟨(g.apply ∘ P) ∘ σ, (Relation.ReflTransGen.single (NormStep.symmetry P g)).tail
      (NormStep.relabel _ σ), Or.inr ?_⟩
    refine ⟨g.apply (P (σ 3)), g.apply (P (σ 4)), g.apply (P (σ 5)), g.apply (P (σ 6)),
      g.apply (P (σ 7)), g.apply (P (σ 8)), g.apply_mem (hP.1 _), g.apply_mem (hP.1 _),
      g.apply_mem (hP.1 _), g.apply_mem (hP.1 _), g.apply_mem (hP.1 _), g.apply_mem (hP.1 _), ?_⟩
    funext i
    fin_cases i <;> simp [typeIIIConfig, h0, h1, h2, hiD, hiC, hg, hj, hj1]

/-- **The adjacent-corner shear.** Let `P` be a configuration of positive least area with no
feasible expansion whose adjacent corners `D = (0,1)` and `C = (1,1)` are occupied. If no left
contact `(0, λ)` with `λ < 1` exists, put `s = min_{y_p < 1} x_p/(1 - y_p)` (so `0 < s ≤ b ≤ 1`
for a bottom contact `(b, 0)`). The shear `ψ(x, y) = (x - s(1 - y), y)` (`shearX s 1`) keeps every
point in the square, fixes `C` and `D`, keeps a bottom contact and creates a left contact below
`D`. The result, after a square symmetry and a relabelling if needed, is of Type II or of
Type III (`adjacent_of_left_of_noExpand`). -/
theorem exists_typeII_or_typeIII_of_noExpand {P : Fin 9 → Point} (hP : NoExpand P)
    (hpos : 0 < minTriangleArea P) (hD : Occupied P (0, 1)) (hC : Occupied P (1, 1)) :
    ∃ Q : Fin 9 → Point, Normalizes P Q ∧ (IsTypeII Q ∨ IsTypeIII Q) := by
  by_cases hL : ∃ k, (P k).1 = 0 ∧ (P k).2 < 1
  · exact adjacent_of_left_of_noExpand hP hpos hD hC hL
  obtain ⟨s, hfeas, hD', hC', hL'⟩ :=
    Normalization.exists_adjacent_shear_of_noExpand hP hpos hD hC hL
  obtain ⟨Q, hPQ, hfam⟩ := adjacent_of_left_of_noExpand (hP.shearX hfeas)
    (by rwa [minTriangleArea_shearX]) hD' hC' hL'
  exact ⟨Q, hPQ.head (.xShear s 1 hP.1 hfeas), hfam⟩

end Heilbronn.Nine.BoundaryReduction
