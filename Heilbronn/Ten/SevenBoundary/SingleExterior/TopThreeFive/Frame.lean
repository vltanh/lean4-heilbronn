module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Placement
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Tables

/-! Connect the coordinate labeling and the common signs to the actual configuration. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive

open Cover SignTrace Cert.Expr
open SameUpperCap (capHull)
open EightBoundary (lineWord lineWord_true lineWord_false)

def coordinates (a h b c d e f : ℝ) (G O P : Point) (i : ℕ) : ℝ :=
  match i with
  | 9 => O.1
  | 10 => O.2
  | 11 => P.1
  | 12 => P.2
  | _ => Metric.physical a h b c d e f G i

def realPoint (z : ℕ → ℝ) : ℕ → Point
  | 0 => (0,z 0)
  | 1 => (z 1,0)
  | 2 => (z 2,0)
  | 3 => (1,z 3)
  | 4 => (1,z 4)
  | 5 => (z 5,1)
  | 6 => (z 6,z 8)
  | 7 => (0,z 7)
  | 8 => (z 9,z 10)
  | 9 => (z 11,z 12)
  | _ => (0,0)

theorem eval_point (extra : Bool) (z : ℕ → ℝ) (i : ℕ) :
    ((point extra i).1.eval (unitCoordinates extra z),(point extra i).2.eval (unitCoordinates extra z)) =
      realPoint z i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [point,realPoint]

@[simp] theorem eval_triangle (extra : Bool) (z : ℕ → ℝ) (t : Bracket) :
    (triangle extra t).eval (unitCoordinates extra z) = t.eval (realPoint z) := by
  unfold Bracket.eval
  rw [← eval_point extra z t.1,← eval_point extra z t.2.1,← eval_point extra z t.2.2]
  simp [triangle,esarea,sarea]

@[simp] theorem eval_quad (extra : Bool) (z : ℕ → ℝ) (q : Quad) :
    (quad extra q).eval (unitCoordinates extra z) =
      2*Nine.QuadrilateralHull.quadArea (realPoint z q.1) (realPoint z q.2.1)
        (realPoint z q.2.2.1) (realPoint z q.2.2.2) := by
  rcases q with ⟨a,b,c,d⟩
  simp [quad,Bracket.eval,Nine.QuadrilateralHull.quadArea]
  ring

def labelOrder : Fin 10 → Fin 10 := ![0,2,3,4,5,6,7,1,8,9]

theorem labelOrder_injective : Function.Injective labelOrder := by decide +kernel

def hullSigns : List SFact :=
  (List.finRange 8).flatMap fun i => (List.finRange 8).flatMap fun j =>
    (List.finRange 8).filterMap fun k => if i < j ∧ j < k then some (orient i.val j.val k.val true) else none

def lineSigns : List SFact :=
  (List.finRange 8).map fun i => orient i.val 8 9 (decide (5 ≤ i.val))

def baseSigns : List SFact := hullSigns ++ lineSigns ++ extraSigns

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "z" => (coordinates a h b c d e f G O P)
local notation "W" => (realPoint z)
local notation "V" => (capHull a h b c d e f G)
local notation "Q" => (sevenConfig a h b c d e f G O P)

theorem realPoint_eq (i : Fin 10) : W i.val = Q (labelOrder i) := by
  fin_cases i <;> simp [realPoint,coordinates,Metric.physical,labelOrder,sevenConfig]

theorem realPoint_hull (i : Fin 8) : W i.val = V i := by
  fin_cases i <;> simp [realPoint,coordinates,Metric.physical,capHull]

theorem nonzero (S : Setting a h b c d e f G O P) {i j k : ℕ}
    (hi : i < 10) (hj : j < 10) (hk : k < 10) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : sarea (W i) (W j) (W k) ≠ 0 := by
  rw [← show (⟨i,hi⟩ : Fin 10).val = i from rfl, realPoint_eq,
      ← show (⟨j,hj⟩ : Fin 10).val = j from rfl, realPoint_eq,
      ← show (⟨k,hk⟩ : Fin 10).val = k from rfl, realPoint_eq]
  exact sarea_ne_zero_of_min_pos (Astar_pos.trans_le S.clearance) _ _ _
    (labelOrder_injective.ne (fun e => hij (congrArg Fin.val e)))
    (labelOrder_injective.ne (fun e => hjk (congrArg Fin.val e)))
    (labelOrder_injective.ne (fun e => hik (congrArg Fin.val e)))

theorem actual_area (S : Setting a h b c d e f G O P) {i j k : ℕ} {sg : Bool}
    (hi : i < 10) (hj : j < 10) (hk : k < 10) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (hp : OrientHolds sg (sarea (W i) (W j) (W k))) :
    93/1000 ≤ sgArea sg (sarea (W i) (W j) (W k)) := by
  rw [sgArea_eq_abs hp]
  rw [← show (⟨i,hi⟩ : Fin 10).val = i from rfl,realPoint_eq,
      ← show (⟨j,hj⟩ : Fin 10).val = j from rfl,realPoint_eq,
      ← show (⟨k,hk⟩ : Fin 10).val = k from rfl,realPoint_eq]
  have h := two_le_abs (area_of_le_min (threshold_lt_Astar.le.trans S.clearance)
    (labelOrder ⟨i,hi⟩) (labelOrder ⟨j,hj⟩) (labelOrder ⟨k,hk⟩)
    (labelOrder_injective.ne (fun e => hij (congrArg Fin.val e)))
    (labelOrder_injective.ne (fun e => hjk (congrArg Fin.val e)))
    (labelOrder_injective.ne (fun e => hik (congrArg Fin.val e))))
  linarith only [h]

theorem select_clearance {n : ℕ} (S : Setting a h b c d e f G O P)
    (t : Fin n → ℕ) (hn : 3 ≤ n) (hb : ∀ i,t i < 10) (ht : Function.Injective t) :
    93/2000 ≤ minTriangleArea (W ∘ t) := by
  let σ (i : Fin n) : Fin 10 := ⟨t i,hb i⟩
  have hσ : Function.Injective σ := fun _ _ he => ht (congrArg Fin.val he)
  apply min_sub (threshold_lt_Astar.le.trans S.clearance) _ (labelOrder ∘ σ) hn
    (labelOrder_injective.comp hσ)
  exact fun i => realPoint_eq (σ i)

theorem base_hull (S : Setting a h b c d e f G O P) :
    AllHold (SFact.Holds W) hullSigns := by
  intro x hx
  simp only [hullSigns,List.mem_flatMap,List.mem_filterMap] at hx
  obtain ⟨i,_,j,_,k,_,he⟩ := hx
  split_ifs at he with hs
  · obtain rfl := Option.some.inj he
    refine Bracket.fact_intro (i.val,j.val,k.val) true ?_
    change 0 < sarea (W i.val) (W j.val) (W k.val)
    simpa only [realPoint_hull] using S.hull_convex i j k hs.1 hs.2

private theorem base_line (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 5 2 i) : AllHold (SFact.Holds W) lineSigns := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  refine Bracket.fact_intro (i.val,8,9) (decide (5 ≤ i.val)) ?_
  change OrientHolds (decide (5 ≤ i.val)) (sarea (W i.val) O P)
  rw [realPoint_hull,← sarea_cycle (V i) O P]
  have e : arcWord 5 2 i = decide (5 ≤ i.val) :=
    (by decide : ∀ i : Fin 8, arcWord 5 2 i = decide (5 ≤ i.val)) i
  by_cases h : 5 ≤ i.val
  · simp only [h,decide_true,OrientHolds]
    exact lineWord_true.mp ((hw i).trans (by simpa only [h,decide_true] using e))
  · simp only [h,decide_false,OrientHolds]
    exact (lineWord_false (S.nonzero_line i)).mp ((hw i).trans (by simpa only [h,decide_false] using e))

private theorem base_extra (S : Setting a h b c d e f G O P) (F : Placement a h b c d e f G O P) :
    AllHold (SFact.Holds W) extraSigns := by
  have qO := S.in_octagon 8 (by decide) S.O_in
  have qP := S.in_octagon 9 (by decide) S.P_in
  intro x hx
  simp only [extraSigns,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bracket.fact_intro (0,1,8) true (qO 0)
  · exact Bracket.fact_intro (0,1,9) true (qP 0)
  · exact Bracket.fact_intro (1,2,8) true (qO 1)
  · exact Bracket.fact_intro (1,2,9) true (qP 1)
  · exact Bracket.fact_intro (2,3,8) true (qO 2)
  · exact Bracket.fact_intro (2,3,9) true (qP 2)
  · exact Bracket.fact_intro (3,4,8) true (qO 3)
  · exact Bracket.fact_intro (3,4,9) true (qP 3)
  · exact Bracket.fact_intro (4,5,8) true (qO 4)
  · exact Bracket.fact_intro (4,5,9) true (qP 4)
  · exact Bracket.fact_intro (5,6,8) true (qO 5)
  · exact Bracket.fact_intro (5,6,9) true (qP 5)
  · exact Bracket.fact_intro (6,7,8) true (qO 6)
  · exact Bracket.fact_intro (6,7,9) true (qP 6)
  · exact Bracket.fact_intro (7,0,8) true (qO 7)
  · exact Bracket.fact_intro (7,0,9) true (qP 7)
  · exact Bracket.fact_intro (0,4,8) true F.o_aeh.1
  · exact Bracket.fact_intro (0,4,9) true F.p_aef.1
  · exact Bracket.fact_intro (5,7,8) true F.o_ahf.2.1
  · exact Bracket.fact_intro (5,7,9) true (F.arcP 5 7 (by decide) (Or.inr (by decide)))
  · exact Bracket.fact_intro (0,5,8) true F.o_ahf.1
  · exact Bracket.fact_intro (0,5,9) false (by
      change sarea (0,a) (f,1) P < 0
      rw [sarea_swap₁₂]
      exact neg_neg_of_pos F.p_aef.2.2)
  · exact Bracket.fact_intro (3,6,8) true F.dgo
  · exact Bracket.fact_intro (2,7,9) false F.chp
  · exact Bracket.fact_intro (0,6,9) false F.agp
  · exact Bracket.fact_intro (1,6,9) false F.bgp
  · exact Bracket.fact_intro (1,7,9) false F.bhp
  · exact Bracket.fact_intro (4,7,8) true F.o_aeh.2.1

theorem base_sound (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 5 2 i) (F : Placement a h b c d e f G O P) :
    AllHold (SFact.Holds W) baseSigns :=
  (base_hull S).append ((base_line S hw).append (base_extra S F))

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive
