module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.TriangleBounds
public import Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps
public import Heilbronn.Ten.SignTrace

/-! The triangle upper bounds used by the five-chain factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.TriangleCeilings

open SameUpperCap (capHull)
open Cover SignTrace

def bounds : List ((Fin 8 × Fin 8 × Fin 8) × ℚ) := [
  ((0,1,2),121/250),
  ((0,1,3),93/125),
  ((0,1,4),69/100),
  ((0,1,5),69/100),
  ((0,1,6),93/125),
  ((0,1,7),121/250),
  ((0,2,3),93/125),
  ((0,2,7),822649/1000000),
  ((0,4,5),69/100),
  ((0,5,6),822649/1000000),
  ((0,5,7),822649/1000000),
  ((0,6,7),121/250),
  ((1,2,3),121/250),
  ((1,2,4),837/1000),
  ((1,2,7),822649/1000000),
  ((1,3,4),837/1000),
  ((1,4,5),69/100),
  ((1,6,7),93/125),
  ((2,3,4),121/250),
  ((2,3,5),93/125),
  ((2,3,6),69/100),
  ((2,3,7),69/100),
  ((2,4,5),93/125),
  ((2,6,7),69/100),
  ((3,4,5),157/250),
  ((3,4,6),837/1000),
  ((3,5,6),837/1000),
  ((3,6,7),69/100),
  ((4,5,6),157/250),
  ((4,5,7),93/125),
  ((4,6,7),93/125),
  ((5,6,7),121/250)]

def cyclic (t u : Fin 8 × Fin 8 × Fin 8) : Bool :=
  t == u || t == (u.2.1,u.2.2,u.1) || t == (u.2.2,u.1,u.2.1)

def allowed (t : Fin 8 × Fin 8 × Fin 8) (b : ℚ) : Bool :=
  bounds.any (fun (u,c) => cyclic t u && decide (c ≤ b))

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => (capHull a h b c d e f G)

theorem bounds_hold (S : Setting a h b c d e f G O P) (x : (Fin 8 × Fin 8 × Fin 8) × ℚ)
    (hx : x ∈ bounds) : sarea (V x.1.1) (V x.1.2.1) (V x.1.2.2) ≤ (x.2 : ℝ) := by
  simp only [bounds,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num
  · exact (LongCaps.paired_costs S).abc
  · have hp := triangle_le_quad (convex_quad_of_cyclic S ![0,1,2,3] (by decide +kernel))
    have hc := hp.2.1
    change sarea (V 0) (V 1) (V 3) ≤ 2*Nine.QuadrilateralHull.quadArea (V 0) (V 1) (V 2) (V 3) at hc
    have hq := Metric.bottom_area_lt S
    have hr : sarea (V 0) (V 1) (V 3) = sarea (V 0) (V 1) (V 3) := by
      unfold sarea
      ring
    rw [hr] at hc
    norm_num at hq ⊢
    linarith only [hc,hq]
  · exact (LongCaps.areas S).2.2.2.1.le
  · exact (LongCaps.areas S).2.2.2.2.2.2.2.le
  · have hp := triangle_le_quad (convex_quad_of_cyclic S ![6,7,0,1] (by decide +kernel))
    have hc := hp.2.2.1
    change sarea (V 6) (V 0) (V 1) ≤ 2*Nine.QuadrilateralHull.quadArea (V 6) (V 7) (V 0) (V 1) at hc
    have hq := Metric.left_area_lt S
    have hr : sarea (V 6) (V 0) (V 1) = sarea (V 0) (V 1) (V 6) := by
      unfold sarea
      ring
    rw [hr] at hc
    norm_num at hq ⊢
    linarith only [hc,hq]
  · exact (LongCaps.paired_costs S).abh
  · have hp := triangle_le_quad (convex_quad_of_cyclic S ![0,1,2,3] (by decide +kernel))
    have hc := hp.2.2.1
    change sarea (V 0) (V 2) (V 3) ≤ 2*Nine.QuadrilateralHull.quadArea (V 0) (V 1) (V 2) (V 3) at hc
    have hq := Metric.bottom_area_lt S
    have hr : sarea (V 0) (V 2) (V 3) = sarea (V 0) (V 2) (V 3) := by
      unfold sarea
      ring
    rw [hr] at hc
    norm_num at hq ⊢
    linarith only [hc,hq]
  · have hp := triangle_le_quad (convex_quad_of_cyclic S ![7,0,1,2] (by decide +kernel))
    have hc := hp.2.1
    change sarea (V 7) (V 0) (V 2) ≤ 2*Nine.QuadrilateralHull.quadArea (V 7) (V 0) (V 1) (V 2) at hc
    have hq := lower_left_quad_le S
    have hr : sarea (V 7) (V 0) (V 2) = sarea (V 0) (V 2) (V 7) := by
      unfold sarea
      ring
    rw [hr] at hc
    norm_num at hq ⊢
    linarith only [hc,hq]
  · exact (LongCaps.areas S).1.le
  · have hp := triangle_le_quad (convex_quad_of_cyclic S ![5,6,7,0] (by decide +kernel))
    have hc := hp.2.1
    change sarea (V 5) (V 6) (V 0) ≤ 2*Nine.QuadrilateralHull.quadArea (V 5) (V 6) (V 7) (V 0) at hc
    have hq := upper_left_quad_le S
    have hr : sarea (V 5) (V 6) (V 0) = sarea (V 0) (V 5) (V 6) := by
      unfold sarea
      ring
    rw [hr] at hc
    norm_num at hq ⊢
    linarith only [hc,hq]
  · have hp := triangle_le_quad (convex_quad_of_cyclic S ![5,6,7,0] (by decide +kernel))
    have hc := hp.2.2.1
    change sarea (V 5) (V 7) (V 0) ≤ 2*Nine.QuadrilateralHull.quadArea (V 5) (V 6) (V 7) (V 0) at hc
    have hq := upper_left_quad_le S
    have hr : sarea (V 5) (V 7) (V 0) = sarea (V 0) (V 5) (V 7) := by
      unfold sarea
      ring
    rw [hr] at hc
    norm_num at hq ⊢
    linarith only [hc,hq]
  · exact (LongCaps.paired_costs S).agh
  · exact (LongCaps.paired_costs S).bcd
  · have hp := triangle_le_quad (convex_quad_of_cyclic S ![1,2,3,4] (by decide +kernel))
    have hc := hp.2.1
    change sarea (V 1) (V 2) (V 4) ≤ 2*Nine.QuadrilateralHull.quadArea (V 1) (V 2) (V 3) (V 4) at hc
    have hq := lower_right_quad_lt S
    have hr : sarea (V 1) (V 2) (V 4) = sarea (V 1) (V 2) (V 4) := by
      unfold sarea
      ring
    rw [hr] at hc
    norm_num at hq ⊢
    linarith only [hc,hq]
  · have hp := triangle_le_quad (convex_quad_of_cyclic S ![7,0,1,2] (by decide +kernel))
    have hc := hp.2.2.1
    change sarea (V 7) (V 1) (V 2) ≤ 2*Nine.QuadrilateralHull.quadArea (V 7) (V 0) (V 1) (V 2) at hc
    have hq := lower_left_quad_le S
    have hr : sarea (V 7) (V 1) (V 2) = sarea (V 1) (V 2) (V 7) := by
      unfold sarea
      ring
    rw [hr] at hc
    norm_num at hq ⊢
    linarith only [hc,hq]
  · have hp := triangle_le_quad (convex_quad_of_cyclic S ![1,2,3,4] (by decide +kernel))
    have hc := hp.2.2.1
    change sarea (V 1) (V 3) (V 4) ≤ 2*Nine.QuadrilateralHull.quadArea (V 1) (V 2) (V 3) (V 4) at hc
    have hq := lower_right_quad_lt S
    have hr : sarea (V 1) (V 3) (V 4) = sarea (V 1) (V 3) (V 4) := by
      unfold sarea
      ring
    rw [hr] at hc
    norm_num at hq ⊢
    linarith only [hc,hq]
  · exact (LongCaps.areas S).2.2.2.2.1.le
  · have hp := triangle_le_quad (convex_quad_of_cyclic S ![6,7,0,1] (by decide +kernel))
    have hc := hp.2.1
    change sarea (V 6) (V 7) (V 1) ≤ 2*Nine.QuadrilateralHull.quadArea (V 6) (V 7) (V 0) (V 1) at hc
    have hq := Metric.left_area_lt S
    have hr : sarea (V 6) (V 7) (V 1) = sarea (V 1) (V 6) (V 7) := by
      unfold sarea
      ring
    rw [hr] at hc
    norm_num at hq ⊢
    linarith only [hc,hq]
  · exact (LongCaps.paired_costs S).cde
  · have hp := triangle_le_quad (convex_quad_of_cyclic S ![2,3,4,5] (by decide +kernel))
    have hc := hp.2.1
    change sarea (V 2) (V 3) (V 5) ≤ 2*Nine.QuadrilateralHull.quadArea (V 2) (V 3) (V 4) (V 5) at hc
    have hq := Metric.right_area_lt S
    have hr : sarea (V 2) (V 3) (V 5) = sarea (V 2) (V 3) (V 5) := by
      unfold sarea
      ring
    rw [hr] at hc
    norm_num at hq ⊢
    linarith only [hc,hq]
  · exact (LongCaps.areas S).2.2.2.2.2.2.1.le
  · exact (LongCaps.areas S).2.1.le
  · have hp := triangle_le_quad (convex_quad_of_cyclic S ![2,3,4,5] (by decide +kernel))
    have hc := hp.2.2.1
    change sarea (V 2) (V 4) (V 5) ≤ 2*Nine.QuadrilateralHull.quadArea (V 2) (V 3) (V 4) (V 5) at hc
    have hq := Metric.right_area_lt S
    have hr : sarea (V 2) (V 4) (V 5) = sarea (V 2) (V 4) (V 5) := by
      unfold sarea
      ring
    rw [hr] at hc
    norm_num at hq ⊢
    linarith only [hc,hq]
  · exact (LongCaps.areas S).2.2.2.2.2.1.le
  · have he := (S.ear_metrics).2.2.2 3
    change sarea (V 3) (V 4) (V 5) ≤ 1-4*(93/1000) at he
    norm_num at he
    exact he
  · have hp := triangle_le_quad (convex_quad_of_cyclic S ![3,4,5,6] (by decide +kernel))
    have hc := hp.2.1
    change sarea (V 3) (V 4) (V 6) ≤ 2*Nine.QuadrilateralHull.quadArea (V 3) (V 4) (V 5) (V 6) at hc
    have hq := upper_right_quad_lt S
    have hr : sarea (V 3) (V 4) (V 6) = sarea (V 3) (V 4) (V 6) := by
      unfold sarea
      ring
    rw [hr] at hc
    norm_num at hq ⊢
    linarith only [hc,hq]
  · have hp := triangle_le_quad (convex_quad_of_cyclic S ![3,4,5,6] (by decide +kernel))
    have hc := hp.2.2.1
    change sarea (V 3) (V 5) (V 6) ≤ 2*Nine.QuadrilateralHull.quadArea (V 3) (V 4) (V 5) (V 6) at hc
    have hq := upper_right_quad_lt S
    have hr : sarea (V 3) (V 5) (V 6) = sarea (V 3) (V 5) (V 6) := by
      unfold sarea
      ring
    rw [hr] at hc
    norm_num at hq ⊢
    linarith only [hc,hq]
  · exact (LongCaps.areas S).2.2.1.le
  · have he := (S.ear_metrics).2.2.2 4
    change sarea (V 4) (V 5) (V 6) ≤ 1-4*(93/1000) at he
    norm_num at he
    exact he
  · have hp := triangle_le_quad (convex_quad_of_cyclic S ![4,5,6,7] (by decide +kernel))
    have hc := hp.2.1
    change sarea (V 4) (V 5) (V 7) ≤ 2*Nine.QuadrilateralHull.quadArea (V 4) (V 5) (V 6) (V 7) at hc
    have hq := S.top_cap_area
    have hr : sarea (V 4) (V 5) (V 7) = sarea (V 4) (V 5) (V 7) := by
      unfold sarea
      ring
    rw [hr] at hc
    norm_num at hq ⊢
    linarith only [hc,hq]
  · have hp := triangle_le_quad (convex_quad_of_cyclic S ![4,5,6,7] (by decide +kernel))
    have hc := hp.2.2.1
    change sarea (V 4) (V 6) (V 7) ≤ 2*Nine.QuadrilateralHull.quadArea (V 4) (V 5) (V 6) (V 7) at hc
    have hq := S.top_cap_area
    have hr : sarea (V 4) (V 6) (V 7) = sarea (V 4) (V 6) (V 7) := by
      unfold sarea
      ring
    rw [hr] at hc
    norm_num at hq ⊢
    linarith only [hc,hq]
  · exact (LongCaps.paired_costs S).fgh

theorem area_le (S : Setting a h b c d e f G O P) {i j k : Fin 8} {q : ℚ}
    (h : allowed (i,j,k) q = true) : sarea (V i) (V j) (V k) ≤ (q : ℝ) := by
  obtain ⟨⟨⟨i₀,j₀,k₀⟩,u⟩,hx,he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq,cyclic,Bool.or_eq_true,beq_iff_eq] at he
  have hu : (u : ℝ) ≤ (q : ℝ) := by exact_mod_cast he.2
  let form (t : Fin 8 × Fin 8 × Fin 8) := sarea (V t.1) (V t.2.1) (V t.2.2)
  have hs : sarea (V i₀) (V j₀) (V k₀) ≤ (q : ℝ) := (bounds_hold S _ hx).trans hu
  change form (i,j,k) ≤ (q : ℝ)
  rcases he.1 with (ht | ht) | ht
  · rw [ht]
    exact hs
  · rw [ht]
    dsimp [form]
    rwa [sarea_cycle]
  · rw [ht]
    dsimp [form]
    rwa [sarea_cycle (V j₀) (V k₀) (V i₀),sarea_cycle (V i₀) (V j₀) (V k₀)]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.TriangleCeilings
