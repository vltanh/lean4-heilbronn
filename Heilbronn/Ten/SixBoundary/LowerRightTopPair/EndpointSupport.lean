module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations

/-! The sharp rational endpoint multiplier used by the BRTT ledgers. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair

open Cover SignTrace
open Nine.QuadrilateralHull (ConvexQuad InQuad)
open Nine.TypeII (kEnd min_le_of_support)
open OneCorner.LowerCentralSidePair (Domain quad_holds orientedPoint)
open OneCorner.Pentagon (areaQuadOK atLabels labelsOK labelsOK_sound)

private theorem endpoint_support {A B C D P : Point} {s : ℝ} (hs : 0 < s)
    (hq : ConvexQuad A B C D) (hP : InQuad P A B C D)
    (hm : s/2 ≤ minTriangleArea ![A,B,D,C,P]) :
    (1457/250)*s*(sarea A B D-sarea A C D) ≤ sarea A B C*sarea A B D := by
  let U := sarea A B C
  let V := sarea A B D
  let Δ := V-sarea A C D
  have hu : 0 < U := hq.1
  have hv : 0 < V := by dsimp [V]; rw [sarea_cycle]; exact hq.2.2.2
  rcases le_or_gt Δ 0 with hΔ | hΔ
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hs.le) hΔ).trans (mul_nonneg hu.le hv.le)
  have eU : U-Δ = sarea B C D := by dsimp [U,Δ,V]; unfold sarea; ring
  have eV : V-Δ = sarea A C D := by dsimp [Δ]; ring
  have hU : Δ < U := sub_pos.mp (eU.symm ▸ hq.2.1)
  have hV : Δ < V := by
    apply sub_pos.mp
    rw [eV,← sarea_cycle]
    exact hq.2.2.1
  let R : Point := (A.1+(U/Δ)*(D.1-A.1),A.2+(U/Δ)*(D.2-A.2))
  have eR : R = (B.1+(V/Δ)*(C.1-B.1),B.2+(V/Δ)*(C.2-B.2)) := by
    ext <;> dsimp [R] <;> field_simp <;> dsimp [U,V,Δ] <;> unfold sarea <;> ring
  have dA : sarea R A P = (U/Δ)*sarea D A P := by dsimp [R,sarea]; ring
  have bC : sarea B R P = (V/Δ)*sarea B C P := by rw [eR]; dsimp [sarea]; ring
  have hR : sarea A B R = U*V/Δ := by dsimp [R,V,sarea]; ring
  have hRp : 0 < sarea A B R := by rw [hR]; positivity
  have hleft : D ∈ openSegment ℝ A R := by
    have hf : Δ/U < 1 := (div_lt_iff₀ hu).2 (by simpa using hU)
    refine ⟨1-Δ/U,Δ/U,sub_pos.mpr hf,div_pos hΔ hu,by ring,?_⟩
    ext <;> simp [R] <;> field_simp <;> ring
  have hright : C ∈ openSegment ℝ B R := by
    have hf : Δ/V < 1 := (div_lt_iff₀ hv).2 (by simpa using hV)
    refine ⟨1-Δ/V,Δ/V,sub_pos.mpr hf,div_pos hΔ hv,by ring,?_⟩
    rw [eR]
    ext <;> simp <;> field_simp <;> ring
  have hinside : P ∈ convexHull ℝ ({A,B,R} : Set Point) := mem_convexHull_of_sarea hRp
    (by rw [bC]; exact mul_nonneg (div_nonneg hv.le hΔ.le) hP.2.1.le)
    (by rw [dA]; exact mul_nonneg (div_nonneg hu.le hΔ.le) hP.2.2.2.le) hP.1.le
  have hmin := min_le_of_support ⟨hRp,hleft,hright,hinside⟩ ((by positivity : 0 < s/2).trans_le hm)
  have hinv : (3+2*Real.sqrt 2)*kEnd = 1 := by
    unfold kEnd
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hscale := mul_le_mul_of_nonneg_left (hm.trans hmin) (by positivity : 0 ≤ 3+2*Real.sqrt 2)
  rw [← mul_assoc,hinv,one_mul] at hscale
  have hroot : (707/500 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hcost : (1457/250)*s ≤ sarea A B R := by
    nlinarith only [hscale,mul_lt_mul_of_pos_right hroot hs]
  rw [hR] at hcost
  exact (le_div_iff₀ hΔ).mp hcost

theorem endpoint_support_checked {W : ℕ → Point} (D : Domain W) {tb : List SFact}
    (hs : AllHold (SFact.Holds W) tb) (a b c d p : ℕ)
    (hq : areaQuadOK tb (a,b,c,d) true [p] = true) (hl : labelsOK [a,b,d,c,p] = true) :
    (1457/250)*(93/1000)*(sarea (W a) (W b) (W d)-sarea (W a) (W c) (W d)) ≤
      sarea (W a) (W b) (W c)*sarea (W a) (W b) (W d) := by
  obtain ⟨hLt,hnd⟩ := labelsOK_sound hl
  have hm := D.selection [a,b,d,c,p] (by simp) hLt hnd
  have he : atLabels W [a,b,d,c,p] = ![W a,W b,W d,W c,W p] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at hm
  obtain ⟨_,hQ,hP⟩ := quad_holds hs hq
  have hQ' : ConvexQuad (W a) (W b) (W c) (W d) := by simpa [orientedPoint] using hQ
  have hP' : InQuad (W p) (W a) (W b) (W c) (W d) := by simpa [orientedPoint] using hP p (by simp)
  exact endpoint_support (by norm_num) hQ' hP' (by norm_num; exact hm)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair
