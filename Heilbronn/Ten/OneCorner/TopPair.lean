module

public import Heilbronn.Ten.OneCorner.TopPair.Bounds
public import Heilbronn.Ten.OneCorner.TopPair.Table

/-! Two top-cap points exclude simultaneous occupation of the two side caps. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner

open Nine.SixBoundary (transpose)
local notation "s" => (93 / 1000 : ℝ)

/-- The analytic and polynomial proofs use the following area clearances.
This form also applies when the four corner-based bounds come from
stronger actual triangle inequalities. -/
theorem TopPair.false_of_clearances {h c d f : ℝ} {P R U V : Point}
    (hA : C1Anchors h c d f) (hP : TopPair.SideWitness c d P)
    (hR : TopPair.SideWitness h f (transpose R))
    (hU : U ∈ unitSquare) (hV : V ∈ unitSquare) (hu : InCell h c d f U .top)
    (hcap : 3*s ≤ (1-d)*(1-f))
    (halt : 4*s ≤ (1-d)*(1-f) ∨ 3*s ≤ sarea (1,d) U (f,1) ∨ 3*s ≤ sarea (1,d) V (f,1))
    (hcU : s ≤ sarea P (1,d) U ∧ s ≤ sarea U (f,1) R ∧ s ≤ sarea (1,d) U (f,1))
    (hcV : s ≤ sarea P (1,d) V ∧ s ≤ sarea V (f,1) R)
    (hends : s ≤ sarea (0,0) (c,0) P ∧ s ≤ sarea (0,0) R (0,h) ∧
      s ≤ sarea (c,0) P (1,d) ∧ s ≤ sarea (f,1) R (0,h) ∧
      s ≤ sarea (0,0) (c,0) (f,1) ∧ s ≤ sarea (0,0) (1,d) (0,h)) : False := by
  obtain ⟨hOCP,hORH,hCPD,hFRH,hOCF,hODH⟩ := hends
  have triangular {T : Point} (hT : T ∈ unitSquare) (ht : 3*s ≤ sarea (1,d) T (f,1))
      (hPDT : s ≤ sarea P (1,d) T) (hTFR : s ≤ sarea T (f,1) R) : False := by
    obtain ⟨hh,hc,hd,hf,hp,hq,hu,hv,hr,hk,htx,hty,htpx,htpy⟩ :=
      TopPair.triangular_box hA hP hR hT hcap ht
    exact TopPair.box_false hh hc hd hf hp hq hu hv hr hk hA.2.1 hA.2.2.2.2.1
      htx hty htpx htpy ht hOCP hORH hCPD hPDT hTFR hFRH hOCF hODH
  rcases halt with hn | hU' | hV'
  · exact TopPair.nontriangular_false hA hP hR hU hu hn hcU.1 hcU.2.1 hcU.2.2
  · exact triangular hU hU' hcU.1 hcU.2.1
  · exact triangular hV hV' hcV.1 hcV.2

/-- A top pair and points in both side caps cannot occur at the competitive threshold. -/
theorem not_two_top_both_sides {h c d f : ℝ} {X : Fin 5 → Point}
    (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    {i j p r : Fin 5} (hij : i ≠ j) (hi : InCell h c d f (X i) .top)
    (hj : InCell h c d f (X j) .top) (hp : InCell h c d f (X p) .right)
    (hr : InCell h c d f (X r) .left) : False := by
  have hV := TopPair.competing_triangles hA hX hmin hp hj hr
  have hTop := TopPair.top_pair_bounds hA hX hmin hij hi hj
  exact TopPair.false_of_clearances hA (TopPair.right_witness hA hX hmin p hp)
    (TopPair.left_witness hA hX hmin r hr) (hX i) (hX j) hi
    hTop.1 hTop.2
    (TopPair.competing_triangles hA hX hmin hp hi hr) ⟨hV.1,hV.2.1⟩
    (TopPair.end_triangles hA hX hmin hp hr)

/-- The corresponding whole count exclusion. -/
theorem not_top_pair_both_side_counts {h c d f : ℝ} {X : Fin 5 → Point}
    (hA : C1Anchors h c d f) (hX : ∀ i, X i ∈ unitSquare)
    (hmin : 93 / 2000 ≤ minTriangleArea (config h c d f X))
    (ht : 2 ≤ cellCount h c d f X .top)
    (hr : 0 < cellCount h c d f X .right) (hl : 0 < cellCount h c d f X .left) : False := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp ht
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hr
  obtain ⟨r,hR⟩ := Finset.card_pos.mp hl
  exact not_two_top_both_sides hA hX hmin hij (mem_cellLabels.mp hi) (mem_cellLabels.mp hj)
    (mem_cellLabels.mp hp) (mem_cellLabels.mp hR)

end Heilbronn.Ten.OneCorner
