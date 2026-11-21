module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs

/-! Bounds for the scalar-area refinements and the positive linear combinations. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop

variable {a h b c e f : ℝ} {X : Fin 4 → Point}

/-- Lower endpoints on the three cap vertices leave a remainder of two weights. -/
theorem Placement.barycentric_lower (p : Placement a h b c e f X) (A B : Point)
    (lC lE lR m : ℝ)
    (hC : lC ≤ sarea A B (c,0)) (hE : lE ≤ sarea A B (1,e))
    (hR : lR ≤ sarea A B (X 2)) (hmC : m ≤ lC) (hmE : m ≤ lE) (hmR : m ≤ lR) :
    3*(lC+lE+lR)+2*m ≤ 11*sarea A B (X 3) := by
  obtain ⟨x,y,z,hx,hy,hz,hSum,_,hline⟩ := p.barycentric
  have weight (w l d : ℝ) (hw : 3/11 ≤ w) (hl : l ≤ d) (hm : m ≤ l) :
      3*l+(11*w-3)*m ≤ 11*w*d := by
    have hw' : 0 ≤ 11*w-3 := by linarith only [hw]
    have hw₀ : 0 ≤ 11*w := by linarith only [hw]
    nlinarith only [mul_nonneg hw' (sub_nonneg.mpr hm),mul_nonneg hw₀ (sub_nonneg.mpr hl)]
  have h₁ := weight x lE _ hx hE hmE
  have h₂ := weight y lC _ hy hC hmC
  have h₃ := weight z lR _ hz hR hmR
  have h₄ := congrArg (fun t : ℝ => (11*m)*t) hSum
  have h₅ := congrArg (fun t : ℝ => 11*t) (hline A B)
  nlinarith only [h₁,h₂,h₃,h₄,h₅]

/-- Upper endpoints give the corresponding upper bound on the same chord. -/
theorem Placement.barycentric_upper (p : Placement a h b c e f X) (A B : Point)
    (uC uE uR m : ℝ)
    (hC : sarea A B (c,0) ≤ uC) (hE : sarea A B (1,e) ≤ uE)
    (hR : sarea A B (X 2) ≤ uR) (hmC : uC ≤ m) (hmE : uE ≤ m) (hmR : uR ≤ m) :
    11*sarea A B (X 3) ≤ 3*(uC+uE+uR)+2*m := by
  have h := p.barycentric_lower B A (-uC) (-uE) (-uR) (-m)
    (by rwa [sarea_swap₁₂,neg_le_neg_iff])
    (by rwa [sarea_swap₁₂,neg_le_neg_iff])
    (by rwa [sarea_swap₁₂,neg_le_neg_iff])
    (neg_le_neg hmC) (neg_le_neg hmE) (neg_le_neg hmR)
  rw [sarea_swap₁₂] at h
  linarith only [h]

end Heilbronn.Ten.SixBoundary.UpperSidePairTop
