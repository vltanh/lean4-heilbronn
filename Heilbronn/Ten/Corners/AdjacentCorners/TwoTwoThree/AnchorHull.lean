module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.CoreBounds

/-!
# The convex hexagon of eight-point core anchors
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Nine.TypeII

/-- The anchors in counterclockwise manuscript order. -/
def anchors (b l : ℝ) (H K : Point) : Fin 6 → Point :=
  ![ptD, ptE l, ptB b, H, K, ptC]

/-- The six actual anchors have the stated strictly convex order. -/
theorem anchors_convex {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R) :
    IsConvexPolygon (anchors b l (P (r j)) (P (r k))) := by
  let D := ptD
  let E := ptE l
  let B := ptB b
  let C := ptC
  let H := P (r j)
  let K := P (r k)
  let Ω := sarea ptC (ptB b) R
  have hs := S.square F
  have hh := F.square (r j)
  have hk := F.square (r k)
  have e (W : Point) : sarea D E W = (1 - l) * W.1 := by unfold D E ptD ptE sarea; ring
  have rgt (i : Fin 3) : 0 < (P (r i)).1 := F.bottom_pos.trans (right_horizontal F i)
  have DEB : 0 < sarea D E B := by
    rw [e]
    exact mul_pos (sub_pos.mpr F.left_lt) F.bottom_pos
  have DEH : 0 < sarea D E H := by rw [e]; exact mul_pos (sub_pos.mpr F.left_lt) (rgt j)
  have DEK : 0 < sarea D E K := by rw [e]; exact mul_pos (sub_pos.mpr F.left_lt) (rgt k)
  have DEC : 0 < sarea D E C := by rw [e]; exact mul_pos (sub_pos.mpr F.left_lt) zero_lt_one
  have DB (i : Fin 3) : 0 < sarea D B (P (r i)) := by
    have e : sarea D B (P (r i)) = (P (r i)).1 - b + b * (P (r i)).2 := by
      unfold D B ptD ptB sarea
      ring
    rw [e]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr (right_horizontal F i))
      (mul_nonneg F.bottom_pos.le (F.square (r i)).2.2.1)
  have DBC : 0 < sarea D B C := by unfold D B C ptD ptB ptC sarea; norm_num
  have EB (i : Fin 3) : 0 < sarea E B (P (r i)) := by
    have e : sarea E B (P (r i)) = l * ((P (r i)).1 - b) + b * (P (r i)).2 := by
      unfold E B ptE ptB sarea
      ring
    rw [e]
    exact add_pos_of_pos_of_nonneg (mul_pos F.left_pos (sub_pos.mpr (right_horizontal F i)))
      (mul_nonneg F.bottom_pos.le (F.square (r i)).2.2.1)
  have EBC : 0 < sarea E B C := by
    have e : sarea E B C = l + b * (1 - l) := by unfold E B C ptE ptB ptC sarea; ring
    rw [e]
    exact add_pos_of_pos_of_nonneg F.left_pos (mul_nonneg F.bottom_pos.le (sub_nonneg.mpr F.left_lt.le))
  have DC (i : Fin 3) : 0 < sarea D (P (r i)) C := by
    have e : sarea D (P (r i)) C = 1 - (P (r i)).2 := by unfold D C ptD ptC sarea; ring
    have h := right_ray_pos F i
    rw [right_area] at h
    rw [e]
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ (P (r i)).2 by linarith only [hn])
      (show 0 ≤ 1 - b by linarith only [F.bottom_half])
    linarith only [h, (F.square (r i)).2.1, hh]
  have EC (i : Fin 3) : 0 < sarea E (P (r i)) C := by
    rw [sarea_swap₂₃ E C (P (r i))]
    exact neg_pos.mpr (right_below_CE F i)
  have BC (i : Fin 3) : 0 < sarea B (P (r i)) C := by
    rw [sarea_cycle C B (P (r i))]
    exact right_ray_pos F i
  obtain ⟨u, v, prm⟩ := contact_parameters F S
  have BHK : 0 < sarea B H K := by
    have e : sarea B H K = u * (1 - v) * Ω := by
      unfold Ω B ptB ptC sarea
      rw [prm.hx, prm.hy, prm.fx, prm.fy]
      ring
    rw [e]
    exact mul_pos (mul_pos prm.h_pos (sub_pos.mpr prm.beta_lt)) S.frame.1
  have HKC : 0 < sarea H K C := by
    rw [sarea_cycle C H K]
    have e : sarea C H K = v * (1 - u) * Ω := by
      unfold Ω C ptC ptB sarea
      rw [prm.hx, prm.hy, prm.fx, prm.fy]
      ring
    rw [e]
    exact mul_pos (mul_pos prm.beta_pos (sub_pos.mpr prm.h_lt)) S.frame.1
  have Rbig : b < R.1 := by
    have h := S.frame.1
    rw [right_area] at h
    linarith only [h, mul_nonneg (show 0 ≤ 1 - b by linarith only [F.bottom_half]) hs.2.2.1]
  have HKx : H.1 ≤ K.1 := by
    rw [prm.hx, prm.fx]
    have h := mul_le_mul_of_nonneg_right prm.h_lt.le (sub_nonneg.mpr Rbig.le)
    linarith only [h, mul_nonneg (sub_nonneg.mpr prm.beta_lt.le) (sub_nonneg.mpr hs.2.1)]
  have HKy : H.2 ≤ K.2 := by
    rw [prm.hy, prm.fy]
    have h1 := mul_le_mul_of_nonneg_right prm.h_lt.le hs.2.2.1
    have h2 := mul_le_mul_of_nonneg_right prm.beta_lt.le (sub_nonneg.mpr hs.2.2.2)
    linarith only [h1, h2]
  have DHK : 0 < sarea D H K := by
    rw [← sarea_cycle D H K]
    have e : sarea H K D = sarea H K C + (K.2 - H.2) := by unfold D C ptD ptC sarea; ring
    rw [e]
    exact add_pos_of_pos_of_nonneg HKC (sub_nonneg.mpr HKy)
  have EHK : 0 < sarea E H K := by
    rw [← sarea_cycle E H K]
    have e : sarea H K E = sarea B H K + (K.1 - H.1) * l + (K.2 - H.2) * b := by unfold B E ptE ptB sarea; ring
    rw [e]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg BHK
      (mul_nonneg (sub_nonneg.mpr HKx) F.left_pos.le))
      (mul_nonneg (sub_nonneg.mpr HKy) F.bottom_pos.le)
  have DBH := DB j; have DBK := DB k; have DHC := DC j; have DKC := DC k
  have EBH := EB j; have EBK := EB k; have EHC := EC j; have EKC := EC k
  have BHC := BC j; have BKC := BC k
  intro i j k hi hj
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | assumption | (norm_num [Fin.lt_def] at hi; done) | norm_num [Fin.lt_def] at hj

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
