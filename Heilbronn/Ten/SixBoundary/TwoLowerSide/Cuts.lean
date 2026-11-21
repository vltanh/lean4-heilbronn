module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Signs

/-! The convex-line facts used in the upper and cross splits. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cover

/-- Four counterclockwise cyclic vertices cannot alternate on a line. -/
theorem no_alternation {A B C D U V : Point}
    (hABC : 0 < sarea A B C) (hABD : 0 < sarea A B D)
    (hACD : 0 < sarea A C D) (hBCD : 0 < sarea B C D)
    (sg : Bool) (ha : OrientHolds sg (sarea A U V)) (hb : OrientHolds (!sg) (sarea B U V))
    (hc : OrientHolds sg (sarea C U V)) (hd : OrientHolds (!sg) (sarea D U V)) : False := by
  have he : sarea B C D * sarea A U V - sarea A C D * sarea B U V +
      sarea A B D * sarea C U V - sarea A B C * sarea D U V = 0 := by
    unfold sarea
    ring
  cases sg <;> simp only [OrientHolds,Bool.false_eq_true,ite_false,ite_true,Bool.not_true,
    Bool.not_false] at ha hb hc hd
  · linarith only [he,mul_neg_of_pos_of_neg hBCD ha,mul_pos hACD hb,
      mul_neg_of_pos_of_neg hABD hc,mul_pos hABC hd]
  · linarith only [he,mul_pos hBCD ha,mul_neg_of_pos_of_neg hACD hb,
      mul_pos hABD hc,mul_neg_of_pos_of_neg hABC hd]

/-- A line through a point of an actual triangle cannot put all three vertices
strictly on the same side. -/
theorem not_uniform {A B C U V : Point} (hU : InTriangle U A B C)
    (sg : Bool) (ha : OrientHolds sg (sarea A U V)) (hb : OrientHolds sg (sarea B U V))
    (hc : OrientHolds sg (sarea C U V)) : False := by
  obtain ⟨x,y,z,hx,hy,hz,hs,he⟩ := exists_bary_of_mem_convexHull (mem_convexHull_of_inTriangle hU)
  have heq : sarea ((x*A.1+y*B.1+z*C.1,x*A.2+y*B.2+z*C.2) : Point) U V =
      x*sarea A U V+y*sarea B U V+z*sarea C U V := by
    unfold sarea
    linear_combination (U.2*V.1-U.1*V.2) * hs
  rw [← he, sarea_self₁₂] at heq
  have hn {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
      0 < x*α+y*β+z*γ := by
    by_cases hp : 0 < x
    · linarith only [mul_pos hp hα,mul_nonneg hy hβ.le,mul_nonneg hz hγ.le]
    by_cases hp' : 0 < y
    · linarith only [mul_nonneg hx hα.le,mul_pos hp' hβ,mul_nonneg hz hγ.le]
    have hp'' : 0 < z := by linarith only [hs,not_lt.mp hp,not_lt.mp hp']
    linarith only [mul_nonneg hx hα.le,mul_nonneg hy hβ.le,mul_pos hp'' hγ]
  cases sg
  · exact (by
      have hh := hn (neg_pos.mpr ha) (neg_pos.mpr hb) (neg_pos.mpr hc)
      linarith only [hh,heq])
  · exact (hn ha hb hc).ne' heq.symm

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point} {u : Side}

/-- The upper quadrilateral is split along HE to certify that the RS line
has both signs on its four vertices. -/
theorem Placement.not_upper_uniform (p : Placement a h b c e f X u) (sg : Bool)
    (hh : OrientHolds sg (sarea (0,h) (X 2) (X 3)))
    (hc : OrientHolds sg (sarea (c,0) (X 2) (X 3)))
    (he : OrientHolds sg (sarea (1,e) (X 2) (X 3)))
    (hf : OrientHolds sg (sarea (f,1) (X 2) (X 3))) : False := by
  have hne : sarea (0,h) (1,e) (X 2) ≠ 0 := p.area_ne 1 4 8 (by decide) (by decide) (by decide)
  rcases lt_or_gt_of_ne hne with hn | hp
  · have ht : InTriangle (X 2) (0,h) (c,0) (1,e) :=
      ⟨p.upperR.1,p.upperR.2.1,by rw [sarea_swap₁₂]; exact neg_pos.mpr hn⟩
    exact not_uniform ht sg hh hc he
  · exact not_uniform ⟨hp,p.upperR.2.2.1,p.upperR.2.2.2⟩ sg hh he hf

end

end Heilbronn.Ten.SixBoundary.TwoLowerSide
