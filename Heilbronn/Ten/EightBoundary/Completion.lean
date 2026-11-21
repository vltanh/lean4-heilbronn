module

public import Heilbronn.Common.NormalizationReversal
public import Heilbronn.Ten.Construction
public import Heilbronn.Ten.EightBoundary.SideCompletion
public import Heilbronn.Ten.EightBoundary.Tables.CornerObliqueGeometry
public import Heilbronn.Ten.EightBoundary.Tables.ThreeFiveGeometry

/-!
# The eight-contact assembly

A competitive configuration with eight boundary contacts is relabeled
into cyclic order. The interior line has one of the three long-arc
representatives. The corner-edge representative gives the sharp bound
and equality classification.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.EightBoundary

open Normalization

private theorem reverseCongruence {n : ℕ} {P Q : Fin n → Point} (h : Congruent P Q) :
    Congruent Q P := by
  obtain ⟨g, σ, hs⟩ := h
  refine ⟨symInv g, σ.symm, fun i => ?_⟩
  have he := congrArg (symInv g).apply (hs (σ.symm i))
  simpa only [σ.apply_symm_apply, symInv_apply_apply] using he.symm

private theorem isN_mem {P : Fin 10 → Point} (hN : IsN P) : ∀ i, P i ∈ unitSquare := by
  obtain ⟨a, h, b, c, d, f, W, X, Y, Z, hA, hW, hX, hY, hZ, _, rfl⟩ := hN
  obtain ⟨ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc⟩ := hA
  intro i
  fin_cases i <;> first
    | exact hW
    | exact hX
    | exact hY
    | exact hZ
    | (simp [nConfig, unitSquare]
       all_goals
         repeat' constructor <;> linarith only [ha, hah, hh, hb, hbc, hc, had, hdh, hbf, hfc])

/-- The sharp bound and equality classification for ten square points with
eight boundary contacts in the relative interiors of the sides. -/
theorem minTriangleArea_le_of_eight_boundary
    {P : Fin 10 → Point} (hP : ∀ i, P i ∈ unitSquare) (hnc : NoCorner P)
    (hbd : (boundaryContacts P).card = 8) :
    minTriangleArea P ≤ Astar ∧
      (minTriangleArea P = Astar → Congruent P optimalConfiguration) := by
  by_cases hm : 93 / 2000 ≤ minTriangleArea P
  · have hpos : 0 < minTriangleArea P := (by norm_num : (0 : ℝ) < 93 / 2000).trans_le hm
    obtain ⟨a, b, c, d, e, f, g, h, O, Q, σ, hA, hO, hQ, hσ⟩ :=
      exists_perm_eq_eightConfig_of_contacts P hP hpos hnc hbd
    have he : minTriangleArea (eightConfig a b c d e f g h O Q) = minTriangleArea P := by
      rw [← hσ, minTriangleArea_comp_perm]
    have hm' : 93 / 2000 ≤ minTriangleArea (eightConfig a b c d e f g h O Q) :=
      he.symm ▸ hm
    obtain ⟨k, a', b', c', d', e', f', g', h', O', Q', hk, hA', hO', hQ', hcong, he', hw⟩ :=
      exists_long_lineClass hA hO hQ hm'
    have heq := he'.trans he
    have hm'' : 93 / 2000 ≤ minTriangleArea (eightConfig a' b' c' d' e' f' g' h' O' Q') :=
      heq.symm ▸ hm
    rcases hk with rfl | rfl | rfl
    · exact (Tables.ThreeFive.threeFive_excluded hA' hO' hQ' hm'' hw).elim
    · exact (sideFour_excluded hA' hO' hQ' hm'' hw).elim
    · obtain ⟨hbound, hsharp⟩ := Tables.cornerFour_bound hA' hO' hQ' hw
      refine ⟨heq ▸ hbound, fun hopt => ?_⟩
      have hmodel := hsharp (heq.trans hopt)
      apply congruent_of_perm σ
      rw [hσ, ← hmodel]
      exact reverseCongruence hcong
  · have hs := (lt_of_not_ge hm).trans threshold_lt_Astar
    exact ⟨hs.le, fun h => (hs.ne h).elim⟩

/-- In the eight-contact domain, equality holds exactly for the construction
up to square symmetry and relabeling. -/
theorem minTriangleArea_eq_iff_of_eight_boundary
    {P : Fin 10 → Point} (hP : ∀ i, P i ∈ unitSquare) (hnc : NoCorner P)
    (hbd : (boundaryContacts P).card = 8) :
    minTriangleArea P = Astar ↔ Congruent P optimalConfiguration :=
  ⟨(minTriangleArea_le_of_eight_boundary hP hnc hbd).2,
    fun h => h.minTriangleArea_eq.trans minTriangleArea_optimalConfiguration⟩

/-- The same conclusion for the normalized eight-contact family. -/
theorem minTriangleArea_le_of_isN8
    {P : Fin 10 → Point} (hP : IsN8 P) :
    minTriangleArea P ≤ Astar ∧
      (minTriangleArea P = Astar → Congruent P optimalConfiguration) := by
  have hsquare := isN_mem hP.1
  obtain ⟨hN, hbd⟩ := hP
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnc, _⟩ := hN
  exact minTriangleArea_le_of_eight_boundary hsquare hnc hbd

/-- A competitive normalized eight-contact configuration is congruent to the
construction. -/
theorem isN8_congruent
    {P : Fin 10 → Point} (hP : IsN8 P) (hm : Astar ≤ minTriangleArea P) :
    Congruent P optimalConfiguration := by
  obtain ⟨hbound, heq⟩ := minTriangleArea_le_of_isN8 hP
  exact heq (hbound.antisymm hm)

end Heilbronn.Ten.EightBoundary
