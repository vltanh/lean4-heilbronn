module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.Metric.Geometry
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopArc
public import Heilbronn.Ten.Hulls.QuadrilateralSupport

/-! The occupied quadrilaterals supply the five contradictory metric factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.Metric

open SameUpperCap (capHull)
open Nine.QuadrilateralHull (ConvexQuad InClosedQuad InQuad quadArea)

local notation "s" => (93/1000 : ℝ)

private theorem strict_of_clearance {A B C D O P : Point}
    (hm : 93/2000 ≤ minTriangleArea ![A,B,C,D,O,P])
    (hO : InClosedQuad O A B C D) (hP : InClosedQuad P A B C D) :
    InQuad O A B C D ∧ InQuad P A B C D := by
  have hv := (by norm_num : (0 : ℝ) < 93/2000).trans_le hm
  have lift {x : ℝ} (hn : x ≠ 0) (hx : 0 ≤ x) : 0 < x := lt_of_le_of_ne hx hn.symm
  exact ⟨⟨lift (sarea_ne_zero_of_min_pos hv 0 1 4) hO.1,
      lift (sarea_ne_zero_of_min_pos hv 1 2 4) hO.2.1,
      lift (sarea_ne_zero_of_min_pos hv 2 3 4) hO.2.2.1,
      lift (sarea_ne_zero_of_min_pos hv 3 0 4) hO.2.2.2⟩,
    ⟨lift (sarea_ne_zero_of_min_pos hv 0 1 5) hP.1,
      lift (sarea_ne_zero_of_min_pos hv 1 2 5) hP.2.1,
      lift (sarea_ne_zero_of_min_pos hv 2 3 5) hP.2.2.1,
      lift (sarea_ne_zero_of_min_pos hv 3 0 5) hP.2.2.2⟩⟩

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "u" => (physical a h b c d e f G)
local notation "V" => (capHull a h b c d e f G)
local notation "Q" => (sevenConfig a h b c d e f G O P)

structure OccupiedQuad (A B C D O P : Point) : Prop where
  convex : ConvexQuad A B C D
  O_closed : InClosedQuad O A B C D
  P_closed : InClosedQuad P A B C D
  clearance : 93/2000 ≤ minTriangleArea ![A,B,C,D,O,P]

theorem OccupiedQuad.area_lower {A B C D O P : Point} (H : OccupiedQuad A B C D O P) :
    8*s ≤ 2*quadArea A B C D := by
  have hm := (Nine.QuadrilateralHull.minTriangleArea_six_le_quadArea_div_eight H.convex H.O_closed H.P_closed).1
  linarith only [hm,H.clearance]

theorem OccupiedQuad.support_lower {A B C D O P : Point} (H : OccupiedQuad A B C D O P) :
    9*s*(sarea A B D-sarea A C D) ≤ sarea A B C*sarea A B D := by
  obtain ⟨hO,hP⟩ := strict_of_clearance H.clearance H.O_closed H.P_closed
  apply QuadrilateralSupport.two_support (by norm_num : 0 < s) H.convex hO hP
  have hm := min_sub H.clearance ![A,B,D,C,O,P] ![0,1,3,2,4,5] (by decide) (by decide)
    (fun i => by fin_cases i <;> rfl)
  norm_num
  exact hm

private theorem occupied (S : Setting a h b c d e f G O P) (start : Fin 8)
    (hO : O ∈ twoCap V start) (hP : P ∈ twoCap V start)
    (t : Fin 4 → Fin 8) (ht : Function.Injective t)
    (hor : ∀ i j k : Fin 4, i < j → j < k →
      (t i < t j ∧ t j < t k) ∨ (t j < t k ∧ t k < t i) ∨ (t k < t i ∧ t i < t j))
    (hc : ({t 0,t 1,t 2,t 3} : Set (Fin 8)) = {start-1,start,start+1,start+2}) :
    OccupiedQuad (V (t 0)) (V (t 1)) (V (t 2)) (V (t 3)) O P := by
  have hs (i j k : Fin 4) (hi : i < j) (hj : j < k) := cyclic_pos S (hor i j k hi hj)
  have hq : ConvexQuad (V (t 0)) (V (t 1)) (V (t 2)) (V (t 3)) := by
    refine ⟨hs 0 1 2 (by decide) (by decide),hs 1 2 3 (by decide) (by decide),?_,?_⟩
    · rw [sarea_cycle]
      exact hs 0 2 3 (by decide) (by decide)
    · rw [sarea_cycle (V (t 1)) (V (t 3)) (V (t 0)),sarea_cycle (V (t 0)) (V (t 1)) (V (t 3))]
      exact hs 0 1 3 (by decide) (by decide)
  have he : ({V (t 0),V (t 1),V (t 2),V (t 3)} : Set Point) =
      {V (start-1),V start,V (start+1),V (start+2)} := by
    simpa only [Set.image_insert_eq,Set.image_singleton] using congrArg (Set.image V) hc
  unfold twoCap at hO hP
  rw [← he] at hO hP
  refine ⟨hq,closed_quad_of_mem hq hO,closed_quad_of_mem hq hP,?_⟩
  let sel : Fin 6 → Fin 10 := ![hullIndex (t 0),hullIndex (t 1),hullIndex (t 2),hullIndex (t 3),8,9]
  have distinct (i : Fin 4) : hullIndex (t i) ≠ 8 ∧ hullIndex (t i) ≠ 9 := by
    have hx := hullIndex_lt (t i)
    constructor <;> intro he <;> rw [he] at hx <;> norm_num at hx
  have hd (i j : Fin 4) (hij : i ≠ j) : hullIndex (t i) ≠ hullIndex (t j) :=
    (hullIndex_injective.comp ht).ne hij
  apply min_sub (threshold_lt_Astar.le.trans S.clearance) _ sel (by decide)
  · rw [← List.nodup_ofFn]
    simp [sel,List.ofFn_succ,hd 0 1 (by decide),hd 0 2 (by decide),hd 0 3 (by decide),
      hd 1 2 (by decide),hd 1 3 (by decide),hd 2 3 (by decide),
      (distinct 0).1,(distinct 0).2,(distinct 1).1,(distinct 1).2,
      (distinct 2).1,(distinct 2).2,(distinct 3).1,(distinct 3).2]
  · intro i
    fin_cases i
    exacts [hullIndex_spec (t 0),hullIndex_spec (t 1),hullIndex_spec (t 2),hullIndex_spec (t 3),rfl,rfl]

theorem bottom_quad (S : Setting a h b c d e f G O P)
    (hO : O ∈ twoCap V 1) (hP : P ∈ twoCap V 1) :
    OccupiedQuad (V 0) (V 1) (V 2) (V 3) O P :=
  occupied S 1 hO hP ![0,1,2,3] (by decide) (by decide +kernel) (by ext i; fin_cases i <;> decide)

theorem right_quad (S : Setting a h b c d e f G O P)
    (hO : O ∈ twoCap V 3) (hP : P ∈ twoCap V 3) :
    OccupiedQuad (V 2) (V 3) (V 4) (V 5) O P :=
  occupied S 3 hO hP ![2,3,4,5] (by decide) (by decide +kernel) (by ext i; fin_cases i <;> decide)

theorem left_quad (S : Setting a h b c d e f G O P)
    (hO : O ∈ twoCap V 7) (hP : P ∈ twoCap V 7) :
    OccupiedQuad (V 6) (V 7) (V 0) (V 1) O P :=
  occupied S 7 hO hP ![6,7,0,1] (by decide) (by decide +kernel) (by ext i; fin_cases i <;> decide)

theorem bottom_right_support (S : Setting a h b c d e f G O P)
    (hO : O ∈ twoCap V 2) (hP : P ∈ twoCap V 2) :
    9*s ≤ e*(1-b) := by
  have H := occupied S 2 hO hP ![4,1,2,3] (by decide) (by decide +kernel)
    (by ext i; fin_cases i <;> decide)
  have hb := H.support_lower
  simp [capHull,sarea] at hb
  obtain ⟨⟨_,_,_,_,hbc,_,_,hde,_,_,_⟩,_,_⟩ := S.anchors
  have hM : 0 < (c-b)*(e-d) := mul_pos (sub_pos.mpr hbc) (sub_pos.mpr hde)
  apply le_of_mul_le_mul_right _ hM
  nlinarith only [hb]

theorem top_right_support (S : Setting a h b c d e f G O P)
    (hO : O ∈ twoCap V 4) (hP : P ∈ twoCap V 4) :
    9*s*(f-G.1) ≤ (1-G.1)*((1-d)*(f-G.1)+(1-G.2)*(1-f)) := by
  have H := occupied S 4 hO hP ![6,3,4,5] (by decide) (by decide +kernel)
    (by ext i; fin_cases i <;> decide)
  have hb := H.support_lower
  simp [capHull,sarea] at hb
  obtain ⟨⟨_,_,_,_,_,_,_,hd,_,_,_⟩,_,_⟩ := S.anchors
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hd)
  nlinarith only [hb]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.Metric
