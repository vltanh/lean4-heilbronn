module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.RegionFacts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! Occupancy bounds in the three regions cut out by BE and AF. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide

open Nine.QuadrilateralHull
open OneCorner.Pentagon (triangleCost quadCost σ)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => hull a h b c e f X
local notation "W" => pointAt a h b c e f X

theorem Setting.not_two_right_region (S : Setting a h b c e f X) {p q : Fin 3} (hne : p ≠ q)
    (hp : Region.right.Contains V (interiorPt X p)) (hq : Region.right.Contains V (interiorPt X q)) : False := by
  have hl (j : ℕ) (hj : j ∈ [1,2,3,p.val+6,q.val+6]) : j < 10 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> omega
  have hpq : p.val+6 ≠ q.val+6 := by
    intro he
    apply hne (Fin.ext (by omega))
  have hnd : [1,2,3,p.val+6,q.val+6].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_false_eq_true,
      or_false,and_true,not_or]
    omega
  have hp' : InTriangle (W (p.val+6)) (W 1) (W 2) (W 3) := by fin_cases p <;> exact hp
  have hq' : InTriangle (W (q.val+6)) (W 1) (W 2) (W 3) := by fin_cases q <;> exact hq
  have hc := S.domain.triangle_cost (ps := [p.val+6,q.val+6]) (a := 1) (b := 2) (c := 3)
    (by simp) hl hnd (by simp only [List.forall_mem_cons]; exact ⟨Or.inl hp',Or.inl hq',List.forall_mem_nil _⟩)
  rw [abs_of_pos (inTri_pos hp')] at hc
  have hu := S.right_cap_ceilings.1
  norm_num [triangleCost,pointAt,cloud] at hc
  linarith only [hc,hu]

theorem Setting.not_three_central_region (S : Setting a h b c e f X)
    (hp : Region.central.Contains V (X 0)) (hq : Region.central.Contains V (X 1))
    (hr : Region.central.Contains V (X 2)) : False := by
  have hq' : ConvexQuad (W 0) (W 1) (W 3) (W 4) :=
    ⟨S.cyclic_pos (by decide : cyclic 0 1 4),S.cyclic_pos (by decide : cyclic 1 4 5),
      S.cyclic_pos (by decide : cyclic 4 5 0),S.cyclic_pos (by decide : cyclic 5 0 1)⟩
  have hc := S.domain.quad_cost (ps := [6,7,8]) (a := 0) (b := 1) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) hq' (by
      simp only [List.forall_mem_cons]
      exact ⟨hp,hq,hr,List.forall_mem_nil _⟩)
  obtain ⟨_,_,_,_,_,_,hae,_,hbf,_⟩ := S.anchors
  have hprod := mul_nonneg (sub_nonneg.mpr hae) (sub_nonneg.mpr hbf)
  norm_num [quadCost,quadArea,pointAt,cloud,sarea] at hc
  nlinarith only [hc,hprod]

theorem Setting.not_three_left_region (S : Setting a h b c e f X)
    (hp : Region.left.Contains V (X 0)) (hq : Region.left.Contains V (X 1))
    (hr : Region.left.Contains V (X 2)) : False := by
  have hp' : InTriangle (W 6) (W 0) (W 4) (W 5) := hp
  have hq' : InTriangle (W 7) (W 0) (W 4) (W 5) := hq
  have hr' : InTriangle (W 8) (W 0) (W 4) (W 5) := hr
  have hc := S.domain.triangle_cost (ps := [6,7,8]) (a := 0) (b := 4) (c := 5)
    (by decide) (by decide) (by decide) (by
      simp only [List.forall_mem_cons]
      exact ⟨Or.inl hp',Or.inl hq',Or.inl hr',List.forall_mem_nil _⟩)
  rw [abs_of_pos (inTri_pos hp')] at hc
  obtain ⟨ha,hah,hh,hb,_,_,_,_,hbf,_⟩ := S.anchors
  have hupper := mul_le_mul S.ear_bounds.f_upper
    (show h-a ≤ 1-1037/10000 by linarith only [hh,S.ear_bounds.a_floor]) (sub_pos.mpr hah).le (by norm_num)
  norm_num [triangleCost,pointAt,cloud,sarea] at hc
  nlinarith only [hc,hupper]

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide
