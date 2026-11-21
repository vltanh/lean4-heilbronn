module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcFrame
public import Heilbronn.Ten.SevenBoundary.SingleExterior.FiveChain
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Geometry

/-! Sign deductions from the capacity of the long hull triangles. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior

open SameUpperCap (capHull)
open EightBoundary (chord_change)
open Cover SignTrace
open Nine.QuadrilateralHull (InQuad)
open OneCorner.Pentagon (hasSign hasSign_sound quadInside_sound)

private theorem exit_diagonal {A B C D O P : Point}
    (hO : InQuad O A B C D) (hP : InQuad P A B C D)
    (nzO : sarea A C O ≠ 0) (nzP : sarea A C P ≠ 0)
    (fABC : InTriangle O A B C → InTriangle P A B C → False)
    (fACD : InTriangle O A C D → InTriangle P A C D → False) :
    (0 < sarea A C O ∧ sarea A C P < 0) ∨ (sarea A C O < 0 ∧ 0 < sarea A C P) := by
  rcases lt_or_gt_of_ne nzO with ho | ho <;> rcases lt_or_gt_of_ne nzP with hp | hp
  · exact (fABC ⟨hO.1,hO.2.1,by rwa [sarea_swap₁₂,neg_pos]⟩
      ⟨hP.1,hP.2.1,by rwa [sarea_swap₁₂,neg_pos]⟩).elim
  · exact Or.inr ⟨ho,hp⟩
  · exact Or.inl ⟨ho,hp⟩
  · exact (fACD ⟨ho,hO.2.2.1,hO.2.2.2⟩ ⟨hp,hP.2.2.1,hP.2.2.2⟩).elim

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => (capHull a h b c d e f G)
local notation "W" => (TopThreeFive.realPoint (TopThreeFive.coordinates a h b c d e f G O P))

theorem separated_long_diagonal (S : Setting a h b c d e f G O P)
    {i j k l : Fin 8}
    (hd : i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ k ≠ l ∧ i ≠ l)
    (hABC : TriangleCeilings.allowed (i,j,k) (69/100) = true)
    (hACD : TriangleCeilings.allowed (i,k,l) (69/100) = true)
    (hO : InQuad O (V i) (V j) (V k) (V l))
    (hP : InQuad P (V i) (V j) (V k) (V l)) :
    (0 < sarea (V i) (V k) O ∧ sarea (V i) (V k) P < 0) ∨
      (sarea (V i) (V k) O < 0 ∧ 0 < sarea (V i) (V k) P) := by
  obtain ⟨nzO,nzP⟩ := TopThreeFive.point_edge_ne_zero S hd.2.2.1
  apply exit_diagonal hO hP nzO nzP
  · apply TopThreeFive.not_two_in_triangle_of_area_le S hd.1 hd.2.1 hd.2.2.1
    simpa using TriangleCeilings.area_le S hABC
  · apply TopThreeFive.not_two_in_triangle_of_area_le S hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2
    simpa using TriangleCeilings.area_le S hACD

theorem oriented_long_diagonal (S : Setting a h b c d e f G O P) {i j k l : Fin 8}
    (hd : i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ k ≠ l ∧ i ≠ l)
    (hABC : TriangleCeilings.allowed (i,j,k) (69/100) = true)
    (hACD : TriangleCeilings.allowed (i,k,l) (69/100) = true)
    (hO : InQuad O (V i) (V j) (V k) (V l))
    (hP : InQuad P (V i) (V j) (V k) (V l)) (sg : Bool)
    (hi : OrientHolds sg (sarea (V i) O P)) (hk : OrientHolds (!sg) (sarea (V k) O P)) :
    OrientHolds (!sg) (sarea (V i) (V k) O) ∧ OrientHolds sg (sarea (V i) (V k) P) := by
  have hchange : sarea (V i) (V k) P-sarea (V i) (V k) O = sarea (V i) O P-sarea (V k) O P := by
    unfold sarea
    ring
  have hs := separated_long_diagonal S hd hABC hACD hO hP
  cases sg <;> simp [OrientHolds] at hi hk ⊢
  · rcases hs with hh | hh
    · exact hh
    · exfalso
      linarith only [hchange,hi,hk,hh.1,hh.2]
  · rcases hs with hh | hh
    · exfalso
      linarith only [hchange,hi,hk,hh.1,hh.2]
    · exact hh

theorem capacity_last_edge (S : Setting a h b c d e f G O P)
    {i j k : Fin 8} (hd : i ≠ j ∧ j ≠ k ∧ i ≠ k)
    (hc : TriangleCeilings.allowed (i,j,k) (69/100) = true)
    (knownO : Bool)
    (hT : InTriangle (if knownO then O else P) (V i) (V j) (V k))
    (h₁ : 0 < sarea (V j) (V k) (if knownO then P else O))
    (h₂ : 0 < sarea (V k) (V i) (if knownO then P else O)) :
    sarea (V i) (V j) (if knownO then P else O) < 0 := by
  have hg : sarea (V i) (V j) (V k) ≤ 69/100 := by simpa using TriangleCeilings.area_le S hc
  have nz := TopThreeFive.point_edge_ne_zero S hd.1
  by_contra! hh
  have hc₂ := TopThreeFive.not_two_in_triangle_of_area_le S hd.1 hd.2.1 hd.2.2 hg
  cases knownO
  · exact hc₂ ⟨lt_of_le_of_ne hh nz.1.symm,h₁,h₂⟩ hT
  · exact hc₂ hT ⟨lt_of_le_of_ne hh nz.2.symm,h₁,h₂⟩

end
end Heilbronn.Ten.SevenBoundary.SingleExterior
