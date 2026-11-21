module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.TriangleSpread
public import Heilbronn.Ten.Hulls.QuadrilateralSpread
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel

/-! The actual quadrilateral spread factors and their supporting area ceilings. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps

open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "P" => X 0
local notation "Q" => X 1
local notation "R" => X 2
local notation "S" => X 3
local notation "τ" => (93/1000 : ℝ)

/-- Opposite diagonals in an actual quadrilateral retain the separated line spread. -/
theorem Placement.quad_spread (p : Placement a h b c e f X) {i j k l : Fin 8}
    (hn : Function.Injective (![vertexIndex i,vertexIndex j,vertexIndex k,vertexIndex l,6,7] : Fin 6 → Fin 10))
    (hquad : ConvexQuad (V i) (V j) (V k) (V l))
    (hP : InQuad P (V i) (V j) (V k) (V l)) (hQ : InQuad Q (V i) (V j) (V k) (V l))
    (hjl : sarea (V j) (V l) P*sarea (V j) (V l) Q < 0)
    (hik : sarea (V i) (V k) P*sarea (V i) (V k) Q < 0) :
    let W := 2*quadArea (V i) (V j) (V k) (V l)
    let gap := |sarea (V l) P Q-sarea (V j) P Q|
    (29/5)*τ+gap ≤ W ∧ (W ≤ 1 → 6*τ+gap ≤ W) := by
  dsimp only
  have hp : τ/2 ≤ minTriangleArea ![V i,V j,V k,V l,P,Q] := by
    have h := min_sub p.clearance ![V i,V j,V k,V l,P,Q]
      ![vertexIndex i,vertexIndex j,vertexIndex k,vertexIndex l,6,7] (by decide) hn
      (fun u => by fin_cases u <;> first | exact (vertexIndex_apply _).symm | rfl)
    norm_num at h ⊢
    exact h
  obtain ⟨hw,hs⟩ := QuadrilateralSpread.abs_diagonal_spread (s := τ)
    (by norm_num) hquad hP hQ hjl hik hp
  have hr : (7/5:ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  refine ⟨by linarith only [hw,hr],fun hb => hs ?_⟩
  have hpos : 0 < 2*quadArea (V i) (V j) (V k) (V l) := by
    have hACD : 0 < sarea (V i) (V k) (V l) := by
      rw [← sarea_cycle (V i) (V k) (V l)]
      exact hquad.2.2.1
    unfold quadArea
    linarith only [hquad.1,hACD]
  apply (le_div_iff₀ hpos).2
  linarith only [hb]

/-- The three quadrilaterals in which the normalized clearance reaches the
stronger diagonal spread bound have doubled area at most one. -/
theorem Placement.spread_area_ceilings (p : Placement a h b c e f X) :
    2*quadArea (0,a) (b,0) (1,e) (f,1) ≤ 1 ∧
    2*quadArea (0,h) (c,0) (1,e) (f,1) ≤ 1 ∧
    2*quadArea (c,0) R S (0,h) ≤ 1 := by
  obtain ⟨_,_,_,_,_,_,hea,heh,hfb,hcf⟩ := p.anchors
  obtain ⟨_,hHD,_,hCG⟩ := p.projected_bounds.overlap_rational
  have hd : 0 ≤ h-R.2 := by linarith only [hHD]
  have hc : 0 ≤ c-S.1 := by linarith only [hCG]
  have hp : R.1*S.2 ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right (p.square 2).2.1 (p.square 3).2.2.1
    rw [one_mul] at hmul
    exact hmul.trans (p.square 3).2.2.2
  refine ⟨?_,?_,?_⟩ <;> unfold quadArea sarea
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hea) (sub_nonneg.mpr hfb)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr heh) (sub_nonneg.mpr hcf)]
  · nlinarith only [hp,mul_nonneg hc hd]

end Heilbronn.Ten.SixBoundary.OppositeCaps
