module

public import Heilbronn.Nine.TypeII.TypeII.EndpointTriangle
public import Heilbronn.Nine.Corners.CornerFamilies.Stars

/-! The two supporting rays of a convex five-point chain. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.PentagonSupport

open Nine.TypeII

/-- Between two actual endpoints, an actual fifth point on the outer
side of the two support contacts requires a doubled container area
greater than eleven times the doubled clearance. -/
theorem area_gt_of_outer {U V W H F X : Point} {s : ℝ} (hs : 0 < s)
    (hS : IsSupportTriangle U V W H F X) (hX : 0 < sarea H F X)
    (hm : s / 2 ≤ minTriangleArea ![U,V,H,F,X]) : 11*s < sarea U V W := by
  obtain ⟨a,b,c,d,e,g,h,f,hdet,hU,hV,_,hH,hF,hN⟩ := exists_affineMap_hsNormal hS
  let T := affineMap a b c d e g
  let A := sarea U V W
  have hA : 0 < A := hS.1
  have he : T ∘ ![U,V,H,F,X] = hsConfig h f (T X) := by
    funext i
    fin_cases i
    exacts [hU,hV,hH,hF,rfl]
  let τ := s/A
  have hτ : 0 < τ := div_pos hs hA
  have ht : τ/2 ≤ minTriangleArea (hsConfig h f (T X)) := by
    rw [← he]
    change τ/2 ≤ minTriangleArea (affineMap a b c d e g ∘ ![U,V,H,F,X])
    rw [minTriangleArea_affineMap, hdet, abs_of_pos (one_div_pos.mpr hA)]
    have e : τ/2 = (1/A)*(s/2) := by dsimp [τ]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hm (one_div_pos.mpr hA).le
  have hp : 0 < sarea (hsH h) (hsF f) (T X) := by
    rw [← hH, ← hF, sarea_affineMap, hdet]
    exact mul_pos (one_div_pos.mpr hA) hX
  obtain hI | hII | hIII | hIV | hV := (hsNormal_five_cells hN hτ ht).1
  · exact (not_lt_of_ge hp.le hI.2.2).elim
  · exact (not_lt_of_ge hp.le hII.2.2).elim
  · exact (not_lt_of_ge hp.le hIII.2.2).elim
  · exact (not_lt_of_ge hp.le hIV.2.2).elim
  have hu := (inCellV_bound hN hτ ht hV).2.1
  have hr : Real.sqrt 5 < 123/55 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ht' : τ < 1/11 := by linarith only [hu,hr]
  change s/A < 1/11 at ht'
  have hh := (div_lt_iff₀ hA).mp ht'
  change 11*s < A
  linarith only [hh]

/-- A cyclic convex pentagon obeys the support inequality with the area
of the endpoint-ray intersection cleared out. -/
theorem product_bound {A B C D E : Point} {s : ℝ} (hs : 0 < s)
    (h : IsConvexPolygon ![A,B,C,D,E])
    (hm : s/2 ≤ minTriangleArea ![A,B,C,D,E]) :
    11*s*(sarea A B E-sarea A B D) ≤ sarea A B E*sarea A D E := by
  let x := sarea A B E
  let y := sarea A D E
  let z := sarea A B D
  let Δ := x-z
  have hx : 0 < x := h 0 1 4 (by decide) (by decide)
  have hy : 0 < y := h 0 3 4 (by decide) (by decide)
  have hz : 0 < z := h 0 1 3 (by decide) (by decide)
  change 11*s*Δ ≤ x*y
  by_cases hd : 0 < Δ
  · let R : Point := (A.1+(y/Δ)*(B.1-A.1), A.2+(y/Δ)*(B.2-A.2))
    have hR : R = (E.1+(x/Δ)*(D.1-E.1), E.2+(x/Δ)*(D.2-E.2)) := by
      apply Prod.ext <;> dsimp only [R] <;> field_simp [hd.ne'] <;> dsimp [Δ,x,y,z,sarea] <;> ring
    have hrY : Δ < y := by
      have hBDE : 0 < sarea B D E := h 1 3 4 (by decide) (by decide)
      dsimp [Δ,x,y,z]
      have he : sarea A D E - (sarea A B E - sarea A B D) = sarea B D E := by
        unfold sarea
        ring
      linarith only [he,hBDE]
    have hrX : Δ < x := by dsimp [Δ]; linarith only [hz]
    have hRA (P : Point) : sarea A R P = (y/Δ)*sarea A B P := by
      dsimp [R,sarea]
      ring
    have hRE (P : Point) : sarea R E P = (x/Δ)*sarea D E P := by
      rw [hR]
      unfold sarea
      ring
    have harea : sarea E A R = x*y/Δ := by
      rw [← sarea_cycle E A R,hRA]
      dsimp [x]
      ring
    have ha : 0 < sarea E A R := by rw [harea]; positivity
    have hD : D ∈ openSegment ℝ E R := by
      refine ⟨1-Δ/x,Δ/x,sub_pos.mpr ((div_lt_one hx).mpr hrX),div_pos hd hx,by ring,?_⟩
      rw [hR]
      apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
        field_simp <;> ring
    have hB : B ∈ openSegment ℝ A R := by
      refine ⟨1-Δ/y,Δ/y,sub_pos.mpr ((div_lt_one hy).mpr hrY),div_pos hd hy,by ring,?_⟩
      apply Prod.ext <;> simp only [R,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
        field_simp <;> ring
    have hC : C ∈ convexHull ℝ ({E,A,R} : Set Point) := by
      apply mem_convexHull_of_sarea ha
      · rw [hRA]
        exact mul_nonneg (div_nonneg hy.le hd.le) (h 0 1 2 (by decide) (by decide)).le
      · rw [hRE, sarea_cycle C D E]
        exact mul_nonneg (div_nonneg hx.le hd.le) (h 2 3 4 (by decide) (by decide)).le
      · rw [← sarea_cycle E A C]
        exact (h 0 2 4 (by decide) (by decide)).le
    have hm' : s/2 ≤ minTriangleArea ![E,A,D,B,C] :=
      min_sub hm _ ![4,0,3,1,2] (by decide) (by decide) (fun i => by fin_cases i <;> rfl)
    have hn : 0 < sarea D B C := by rw [← sarea_cycle D B C]; exact h 1 2 3 (by decide) (by decide)
    have hc := area_gt_of_outer hs ⟨ha,hD,hB,hC⟩ hn hm'
    rw [harea] at hc
    exact ((lt_div_iff₀ hd).mp hc).le
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hd)).trans
      (mul_nonneg hx.le hy.le)

/-- The convenient affine-in-area form of the five-point support
inequality for actual vertices in the unit square. -/
theorem factor_nonneg {A B C D E : Point} {s : ℝ} (hs : 0 < s)
    (h : IsConvexPolygon ![A,B,C,D,E])
    (hA : A ∈ unitSquare) (hB : B ∈ unitSquare) (hE : E ∈ unitSquare)
    (hm : s/2 ≤ minTriangleArea ![A,B,C,D,E]) :
    0 ≤ sarea A D E - 11*s*(sarea A B E-sarea A B D) := by
  have hx : 0 < sarea A B E := h 0 1 4 (by decide) (by decide)
  have hy : 0 < sarea A D E := h 0 3 4 (by decide) (by decide)
  have h₁ := Nine.CornerFamilies.triangleArea_le_half_of_mem_unitSquare A B E hA hB hE
  rw [triangleArea_eq,abs_of_pos hx] at h₁
  have hx₁ : sarea A B E ≤ 1 := by linarith only [h₁]
  have ho := mul_le_mul_of_nonneg_right hx₁ hy.le
  linarith only [product_bound hs h hm,ho]

end Heilbronn.Ten.PentagonSupport
