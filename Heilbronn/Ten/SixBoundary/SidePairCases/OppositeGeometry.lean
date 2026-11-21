module

public import Heilbronn.Ten.SixBoundary.SidePairCases.Boxes

/-! The two convex pentagons in the opposite-side-cap placement. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.SidePairCases

open Nine.QuadrilateralHull (InQuad)

/-- The ten ordered triple tests for a five-vertex polygon. -/
theorem convex_of_pentagon_tests {A B C D E : Point}
    (habc : 0 < sarea A B C) (habd : 0 < sarea A B D) (habe : 0 < sarea A B E)
    (hacd : 0 < sarea A C D) (hace : 0 < sarea A C E) (hade : 0 < sarea A D E)
    (hbcd : 0 < sarea B C D) (hbce : 0 < sarea B C E) (hbde : 0 < sarea B D E)
    (hcde : 0 < sarea C D E) : IsConvexPolygon ![A,B,C,D,E] := by
  intro i j k hij hjk
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk,Fin.reduceLT,Fin.isValue] at hij ⊢ <;>
    fin_cases k <;> simp only [Fin.reduceFinMk,Fin.reduceLT,Fin.isValue] at hjk ⊢
  exacts [habc,habd,habe,hacd,hace,hade,hbcd,hbce,hbde,hcde]

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "Q" => X 1
local notation "R" => X 2
local notation "S" => X 3
local notation "V" => sixConfig a h b c e f X

/-- The point R inside ECQ is also inside the convex quadrilateral BCQE. -/
theorem Setting.in_quad_BCQE (p : Setting a h b c e f X .opposite) :
    InQuad R (b,0) (c,0) Q (1,e) := by
  refine ⟨(p.bottom_signs 2).2.1,p.nested.2.1,p.nested.2.2,?_⟩
  rw [sarea_swap₁₂]
  exact neg_pos.mpr (right_cap_coordinates_closed p.anchors (p.square 2) p.rightR).2.2

/-- The left cap preserves both consecutive convex chains in the
opposite-side argument. -/
theorem Setting.opposite_pentagons (p : Setting a h b c e f X .opposite) :
    IsConvexPolygon ![(c,0),(1,e),(f,1),S,(b,0)] ∧
      IsConvexPolygon ![S,(b,0),(c,0),Q,(1,e)] := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := p.anchors
  have he := ha.trans_le hae
  have hf := hb.trans_le hbf
  obtain ⟨hq,hq',_,_,_,_,_⟩ := right_signs p.anchors (p.square 1) p.rightQ
  obtain ⟨hs,hs',hCES,hEFS,_,hCFS,_⟩ := left_signs p.anchors (p.square 3) p.outer
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hBCE,hBCF,_,hBEF,_,_,hCEF,_,_,_⟩ :=
    Nine.SixBoundaryHull.anchor_triples p.anchors
  have hBCS := (p.bottom_signs 3).2.1
  have hBCQ := (p.bottom_signs 1).2.1
  have hBES : 0 < sarea (b,0) (1,e) S := by
    unfold sarea
    nlinarith only [mul_pos (sub_pos.mpr (hbc.trans hc)) (sub_pos.mpr (heh.trans_lt hs')),
      mul_nonneg he.le (sub_nonneg.mpr (p.square 3).2.1)]
  have hBFS : 0 < sarea (b,0) (f,1) S := by
    have hcap : sarea (f,1) (0,h) S < 0 := p.outer
    unfold sarea at hcap ⊢
    have hline : (1-h)*S.1 < (1-h)*(f*S.2) := by
      nlinarith only [hcap,mul_nonneg (mul_nonneg hf.le (ha.trans hah).le)
        (sub_nonneg.mpr (p.square 3).2.2.2)]
    nlinarith only [lt_of_mul_lt_mul_left hline (sub_nonneg.mpr hh.le),
      mul_nonneg hb.le (sub_nonneg.mpr (p.square 3).2.2.2)]
  have hQSx : 0 < Q.1-S.1 := sub_pos.mpr ((hs.trans_le hfc).trans hq)
  have hQSy : 0 < S.2-Q.2 := sub_pos.mpr ((hq'.trans_le heh).trans hs')
  have hBQS : 0 < sarea (b,0) Q S := by
    unfold sarea
    nlinarith only [mul_pos (sub_pos.mpr (hbc.trans hq)) hQSy,
      mul_nonneg hQSx.le (p.square 1).2.2.1]
  have hCQS : 0 < sarea (c,0) Q S := by
    unfold sarea
    nlinarith only [mul_pos (sub_pos.mpr hq) hQSy,
      mul_nonneg hQSx.le (p.square 1).2.2.1]
  have hQES : 0 < sarea Q (1,e) S := by
    unfold sarea
    nlinarith only [mul_nonneg (sub_nonneg.mpr (p.square 1).2.1) hQSy.le,
      mul_pos hQSx (sub_pos.mpr hq')]
  have hBQE : 0 < sarea (b,0) Q (1,e) := by
    rw [sarea_swap₂₃]
    exact neg_pos.mpr (right_cap_coordinates_closed p.anchors (p.square 1) p.rightQ).2.2
  have hCQE : 0 < sarea (c,0) Q (1,e) := by rw [sarea_swap₂₃]; exact neg_pos.mpr p.rightQ
  refine ⟨convex_of_pentagon_tests hCEF hCES ?_ hCFS ?_ ?_ hEFS ?_ ?_ ?_,
    convex_of_pentagon_tests ?_ ?_ ?_ ?_ ?_ ?_ hBCQ hBCE hBQE hCQE⟩
  all_goals first
    | rwa [sarea_cycle]
    | rwa [← sarea_cycle]
    | exact hBCE
    | exact hBCF
    | exact hBCS
    | exact hBEF
    | exact hBES
    | exact hBFS
    | exact hBQS
    | exact hCQS
    | exact hCES
    | exact hQES

end

end Heilbronn.Ten.SixBoundary.SidePairCases
