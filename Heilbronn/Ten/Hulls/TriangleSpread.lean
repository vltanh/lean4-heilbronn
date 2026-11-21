module

public import Heilbronn.Nine.SixBoundary.SixBCommon

/-! A two-occupant triangle bound retaining the line determinants at two vertices. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.TriangleSpread

open Nine.SixRadial (sarea_bary)

/-- When the line through the occupants isolates `A`, the doubled area of the
triangle is at least the two other line determinants plus `109s/20`. -/
theorem isolated_vertex {A B C P Q : Point} {s : ℝ} (hs : 0 < s)
    (hP : InTriangle P A B C) (hQ : InTriangle Q A B C)
    (hmin : s/2 ≤ minTriangleArea ![A,B,C,P,Q])
    (hx : sarea A P Q < 0) (hy : 0 < sarea B P Q) (hz : 0 < sarea C P Q) :
    sarea B P Q + sarea C P Q + (109/20)*s ≤ sarea A B C := by
  let x := -sarea A P Q
  let y := sarea B P Q
  let z := sarea C P Q
  let T := sarea A B C
  let b := sarea C A P
  let c := sarea A B P
  have hs' : 0 < s/2 := by positivity
  have hB : s ≤ b := by
    have h := sarea_ge_of_le_min_of_pos hs' hmin 2 0 3 hP.2.2
    change 2*(s/2) ≤ sarea C A P at h
    dsimp [b]
    linarith only [h]
  have hC' : s ≤ sarea A B Q := by
    have h := sarea_ge_of_le_min_of_pos hs' hmin 0 1 4 hQ.1
    change 2*(s/2) ≤ sarea A B Q at h
    linarith only [h]
  have hy' : s ≤ y := by
    have h := sarea_ge_of_le_min_of_pos hs' hmin 1 3 4 hy
    change 2*(s/2) ≤ sarea B P Q at h
    dsimp [y]
    linarith only [h]
  have hz' : s ≤ z := by
    have h := sarea_ge_of_le_min_of_pos hs' hmin 2 3 4 hz
    change 2*(s/2) ≤ sarea C P Q at h
    dsimp [z]
    linarith only [h]
  have hx' : s ≤ x := by
    have hp : 0 < sarea A Q P := by rwa [sarea_swap₂₃,neg_pos]
    have h := sarea_ge_of_le_min_of_pos hs' hmin 0 4 3 hp
    change 2*(s/2) ≤ sarea A Q P at h
    rw [sarea_swap₂₃] at h
    dsimp [x]
    linarith only [h]
  have hC : s+x+y ≤ c := by
    have hId : c-sarea A B Q = x+y := by dsimp [c,x,y]; unfold sarea; ring
    linarith only [hC',hId]
  have hSum : x*T = (x+y)*b+(x+z)*c := by
    have hW := sarea_bary P Q A B C P
    rw [sarea_self₁₃,sarea_cycle A P Q,sarea_cycle B P Q,sarea_cycle C P Q] at hW
    have hM := sarea_add_sarea_add_sarea A B C P
    dsimp [x,y,z,T,b,c]
    linear_combination hW+sarea A P Q*hM
  have hx0 := hs.trans_le hx'
  have hy0 := hs.trans_le hy'
  have hz0 := hs.trans_le hz'
  have hD : s*(x+y)+(s+x+y)*(x+z) ≤ x*T := by
    rw [hSum]
    have h₁ := mul_le_mul_of_nonneg_right hB (add_pos hx0 hy0).le
    have h₂ := mul_le_mul_of_nonneg_right hC (add_pos hx0 hz0).le
    linarith only [h₁,h₂]
  have hYZ : s*s ≤ y*z := mul_le_mul hy' hz' hs.le hy0.le
  have hSY := mul_le_mul_of_nonneg_left hy' hs.le
  have hSZ := mul_le_mul_of_nonneg_left hz' hs.le
  have hSqr := sq_nonneg (x-(69/40)*s)
  have hsq := sq_nonneg s
  change y+z+(109/20)*s ≤ T
  apply (mul_le_mul_iff_right₀ hx0).mp
  nlinarith only [hD,hYZ,hSY,hSZ,hSqr,hsq]

end Heilbronn.Ten.TriangleSpread
