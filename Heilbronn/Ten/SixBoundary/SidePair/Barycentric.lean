module

public import Heilbronn.Common.Plane
public import Heilbronn.Ten.SixBoundary.SidePair.OuterArea

/-! The three actual fan clearances give uniform reservations at the outer vertices. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.SidePair

/-- Each vertex of an outer triangle of doubled area below 341/1000 receives
at least 3/11 of the inner point's barycentric weight. -/
theorem barycentric_reservations {E C R S : Point} (hS : InTriangle S E C R)
    (hCR : 93/1000 ≤ sarea C R S) (hRE : 93/1000 ≤ sarea R E S)
    (hEC : 93/1000 ≤ sarea E C S) (hU : sarea E C R ≤ 341/1000) :
    ∃ x y z : ℝ, 3/11 ≤ x ∧ 3/11 ≤ y ∧ 3/11 ≤ z ∧ x+y+z = 1 ∧
      S = (x*E.1+y*C.1+z*R.1,x*E.2+y*C.2+z*R.2) ∧
      ∀ A B : Point, sarea A B S = x*sarea A B E+y*sarea A B C+z*sarea A B R := by
  obtain ⟨x,y,z,hx,hy,hz,hs,he⟩ := exists_bary_of_mem_convexHull (mem_convexHull_of_inTriangle hS)
  have hline (A B : Point) : sarea A B S = x*sarea A B E+y*sarea A B C+z*sarea A B R := by
    rw [he]
    unfold sarea
    dsimp only
    linear_combination (A.2*B.1-A.1*B.2)*hs
  have h₁ : sarea C R S = x*sarea E C R := by
    rw [hline C R,sarea_self₁₃,sarea_self₂₃,sarea_cycle E C R]
    ring
  have h₂ : sarea R E S = y*sarea E C R := by
    rw [hline R E,sarea_self₂₃,sarea_self₁₃,sarea_cycle C R E,sarea_cycle E C R]
    ring
  have h₃ : sarea E C S = z*sarea E C R := by
    rw [hline E C,sarea_self₁₃,sarea_self₂₃]
    ring
  rw [h₁] at hCR
  rw [h₂] at hRE
  rw [h₃] at hEC
  have reserve {q : ℝ} (hq : 0 ≤ q) (hm : 93/1000 ≤ q*sarea E C R) : 3/11 ≤ q := by
    nlinarith only [hm,mul_nonneg hq (sub_nonneg.mpr hU)]
  exact ⟨x,y,z,reserve hx hCR,reserve hy hRE,reserve hz hEC,hs,he,hline⟩

end Heilbronn.Ten.SixBoundary.SidePair
