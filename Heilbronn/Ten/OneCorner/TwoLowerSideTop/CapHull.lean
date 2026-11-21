module

public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.Scalar
public import Heilbronn.Ten.OneCorner.TopPair.Geometry

/-! A side point forces the two top-cap points into a triangular endpoint hull. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerSideTop

open Nine.TypeII (TriangularHull fourPointEndpointLemma)
open TopPair (different_cells top_position top_hull_nested)

local notation "s" => (93/1000 : ℝ)
local notation "ρ" => (347/500 : ℝ)

structure Nested (d f : ℝ) (I T : Point) : Prop where
  inside : InTriangle I (1,d) T (f,1)
  outer_low : 3*s ≤ sarea (1,d) T (f,1)
  outer_high : sarea (1,d) T (f,1) < 4*s
  inner_low : s ≤ sarea (1,d) I (f,1)
  inner_high : sarea (1,d) I (f,1) < 2*s

theorem Nested.transpose {d f : ℝ} {I T : Point} (S : Nested d f I T) :
    Nested f d (Nine.SixBoundary.transpose I) (Nine.SixBoundary.transpose T) := by
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄,h₅,h₆,h₇⟩ := S
  simp only [sarea] at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> simp only [sarea,Nine.SixBoundary.transpose] <;>
    first | linarith only [h₁] | linarith only [h₂] | linarith only [h₃] |
      linarith only [h₄] | linarith only [h₅] | linarith only [h₆] | linarith only [h₇]

section
variable {h c d f : ℝ} {X : Fin 5 → Point}
local notation "W" => config h c d f X
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

private theorem top_pair_min (hm : 93/2000 ≤ minTriangleArea W) {q r : Fin 5} (hqr : q ≠ r) :
    93/2000 ≤ minTriangleArea ![D,F,X q,X r] :=
  min_selected (m := 2) (n := 2) (by decide) hm ![2,3] ![q,r] (by decide)
    (by rw [← List.nodup_ofFn]; simp [List.ofFn_succ,hqr]) _ (by
      rw [Fin.forall_fin_add]
      constructor
      · intro i
        rw [Fin.append_left]
        fin_cases i <;> rfl
      · intro i
        rw [Fin.append_right,Function.comp_apply,config_freeIndex]
        fin_cases i <;> rfl)

theorem top_side_signed (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea W) {p q : Fin 5}
    (hp : InCell h c d f (X p) .right) (hq : InCell h c d f (X q) .top) :
    s ≤ -sarea D (X p) (X q) := by
  have hdp := (right_point_coordinates ha (hs p) hp).1
  have hdt := (top_position ha (hs q) hq).2
  have hsg : sarea D (X p) (X q) ≤ 0 := by
    simp only [sarea]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hs p).2.1) (sub_nonneg.mpr hdt.le),
      mul_nonneg (sub_nonneg.mpr hdp.le) (sub_nonneg.mpr (hs q).2.1)]
  have hne := different_cells ha hs hm (by decide : Cell.right ≠ Cell.top) hp hq
  have hS := doubled_clearance hm 2 (freeIndex p) (freeIndex q) (anchor_ne_free 2 (by decide) p)
    (freeIndex_ne hne) (anchor_ne_free 2 (by decide) q)
  rw [config_freeIndex,config_freeIndex] at hS
  change s ≤ |sarea D (X p) (X q)| at hS
  rwa [abs_of_nonpos hsg] at hS

theorem right_push (ha : C1Anchors h c d f) (hb : SideBox h c d f)
    (hs : ∀ i, X i ∈ unitSquare) (hm : 93/2000 ≤ minTriangleArea W) {p q : Fin 5}
    (hp : InCell h c d f (X p) .right) (hq : InCell h c d f (X q) .top) :
    (X q).1 ≤ endpointWidth c d := by
  let P := X p
  let Q := X q
  have hpx : 1-P.1 ≤ rightGap c d := by
    have hd := (right_cap_support ha hs hm p hp).1
    have h : s/(c*d) ≤ P.1-c := (div_le_iff₀ (mul_pos hb.c_pos hb.d_pos)).2 (by simpa [mul_comm] using hd)
    unfold rightGap
    linarith only [h]
  have hpy : d-P.2 ≤ rightHeight c d := by
    have hy := (coord_clearance ha hs hm p).2
    have h : s/c ≤ P.2 := (div_le_iff₀ hb.c_pos).2 (by simpa [mul_comm] using hy)
    unfold rightHeight
    linarith only [h]
  have e := top_side_signed ha hs hm hp hq
  have hΔ : 0 ≤ rightGap c d := (sub_nonneg.mpr (hs p).2.1).trans hpx
  have hb₁ := mul_le_mul hpx (show Q.2-d ≤ 1-d by linarith only [(hs q).2.2.2])
    (sub_nonneg.mpr (top_position ha (hs q) hq).2.le) hΔ
  have hb₂ := mul_le_mul_of_nonneg_right hpy (sub_nonneg.mpr (hs q).2.1)
  have hW : (s-rightGap c d*(1-d)) / rightHeight c d ≤ 1-Q.1 := by
    apply (div_le_iff₀ hb.height_pos).2
    change s ≤ -sarea D P Q at e
    simp only [sarea] at e
    nlinarith only [e,hb₁,hb₂]
  unfold endpointWidth
  linarith only [hW]

theorem triangular_cap (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hm : 93/2000 ≤ minTriangleArea W) (hprod : ρ < h*c) {p q r : Fin 5}
    (hqr : q ≠ r) (hp : InCell h c d f (X p) .right)
    (hq : InCell h c d f (X q) .top) (hr : InCell h c d f (X r) .top) :
    SideBox h c d f ∧ 3*s ≤ (1-d)*(1-f) ∧
      (Nested d f (X q) (X r) ∨ Nested d f (X r) (X q)) := by
  let U := X q
  let V := X r
  have hmin := top_pair_min hm hqr
  have hT := top_pair_area ha hs hm hqr hq hr
  have hb := side_box ha hprod (exterior_anchor_bounds ha hm).2.1 hT
    (right_cap_support ha hs hm p hp).2.1
  let w := endpointWidth c d
  let T : Point := (w,1)
  have fw : f < w := (top_position ha (hs q) hq).1.trans_le (right_push ha hb hs hm hp hq)
  have wd : 0 < 1-d := sub_pos.mpr (ha.2.1.trans_lt ha.2.2.1)
  have w₁ : w < 1 := hb.endpointWidth_lt_one
  have hΔ : sarea D T F = (1-d)*(w-f) := by simp only [sarea,T]; ring
  have hΔp : 0 < sarea D T F := by rw [hΔ]; exact mul_pos wd (sub_pos.mpr fw)
  have in_hull (i : Fin 5) (hi : InCell h c d f (X i) .top) :
      X i ∈ convexHull ℝ ({D,T,F} : Set Point) := by
    have hx := right_push ha hb hs hm hp hi
    have hy := (hs i).2.2.2
    apply mem_convexHull_of_sarea hΔp
    · simp only [sarea,T]
      nlinarith only [mul_nonneg (sub_nonneg.mpr fw.le) (sub_nonneg.mpr hy)]
    · have hh : sarea D F (X i) < 0 := hi
      rw [sarea_swap₁₂ D F]
      exact (neg_pos.mpr hh).le
    · simp only [sarea,T]
      nlinarith only [mul_nonneg wd.le (sub_nonneg.mpr hx),
        mul_nonneg (sub_nonneg.mpr w₁.le) (sub_nonneg.mpr hy)]
  have hset : ({D,T,F} : Set Point) = {D,F,T} := by ext x; simp [or_left_comm,or_comm]
  have hu := hset ▸ in_hull q hq
  have hv := hset ▸ in_hull r hr
  have hcost := fourPointEndpointLemma D F T U V hu hv
  have hArea : triangleArea D F T = (1-d)*(w-f)/2 := by
    rw [triangleArea_eq, sarea_swap₂₃ D T, abs_neg,abs_of_pos hΔp,hΔ]
  have hhigh : (1-d)*(w-f) < 4*s := hb.endpoint_area_lt
  have ht : TriangularHull ![D,F,U,V] := by
    by_contra hn
    have hh := hcost.2 hn
    linarith only [hmin,hh,hArea,hhigh]
  have hU := top_position ha (hs q) hq
  have hV := top_position ha (hs r) hr
  have hUp : 0 < sarea D U F := by rw [sarea_swap₂₃ D F,neg_pos]; exact hq
  have hVp : 0 < sarea D V F := by rw [sarea_swap₂₃ D F,neg_pos]; exact hr
  have upper (i : Fin 5) (hi : InCell h c d f (X i) .top) : sarea D (X i) F < 4*s := by
    have te : sarea D (X i) F ≤ sarea D T F := by
      simp only [sarea,T]
      nlinarith only [mul_nonneg wd.le (sub_nonneg.mpr (right_push ha hb hs hm hp hi)),
        mul_nonneg (sub_nonneg.mpr (ha.2.2.2.2.1.trans ha.2.2.2.2.2.le))
          (sub_nonneg.mpr (hs i).2.2.2)]
    rw [hΔ] at te
    exact te.trans_lt hhigh
  have pack {I J : Point} (hm : 93/2000 ≤ minTriangleArea ![D,F,I,J])
      (hi : InTriangle I D J F) (hh : sarea D J F < 4*s) : Nested d f I J := by
    have h₁ := signed_clearance hm 0 3 2 (by decide) (by decide) (by decide) hi.1
    have h₂ := signed_clearance hm 3 1 2 (by decide) (by decide) (by decide) hi.2.1
    have h₃ := signed_clearance hm 1 0 2 (by decide) (by decide) (by decide) hi.2.2
    change s ≤ sarea F D I at h₃
    rw [sarea_cycle I F D,sarea_cycle D I F] at h₃
    change s ≤ sarea D J I at h₁
    change s ≤ sarea J F I at h₂
    have he := sarea_add_sarea_add_sarea D J F I
    rw [sarea_cycle I F D,sarea_cycle D I F] at he
    exact ⟨hi,by linarith only [he,h₁,h₂,h₃],hh,h₃,by linarith only [he,h₁,h₂,hh]⟩
  refine ⟨hb,hT,?_⟩
  rcases top_hull_nested (ha.2.1.trans_lt ha.2.2.1)
      (ha.2.2.2.2.1.trans_lt ha.2.2.2.2.2) hU hV hUp hVp
      ((by norm_num : (0:ℝ) < 93/2000).trans_le hmin) ht with h | h
  · exact Or.inr (pack (top_pair_min hm hqr.symm) h (upper q hq))
  · exact Or.inl (pack hmin h (upper r hr))

end

end Heilbronn.Ten.OneCorner.TwoLowerSideTop
