module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Tables
public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Occupancy

/-! Each update divides an attained triangle cost by a known coordinate bound. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open TwoLowerSideTop (coordinates physicalPoint Box Endpoints)
open Pentagon (triangleCost areaTriangleOK)
open Cover SignTrace

abbrev WingSlot := Bracket × Bool × ℕ × ℕ

def wingSlots : List WingSlot := [
  ((0,1,3),false,0,14), ((0,2,4),true,1,14),
  ((0,1,5),false,0,4), ((0,2,5),true,1,5),
  ((0,1,6),false,0,6), ((0,2,6),true,1,7),
  ((0,1,7),false,0,8), ((0,2,7),true,1,9),
  ((0,1,8),false,0,10), ((0,2,8),true,1,11),
  ((0,1,9),false,0,12), ((0,2,9),true,1,13)]

def augmented (z : ℕ → ℝ) (i : ℕ) : ℝ := if i = 14 then 1 else z i

def updateOK (m : Model) (tb : List SFact) (u : BoxUpdate) : Bool :=
  wingSlots.any fun (t,sg,a,b) =>
    (u.hull == t) && areaTriangleOK tb t sg u.inside &&
    decide (u.index < 14) &&
    ((u.index == a && decide (0 < (baseBounds m b).2) &&
       decide (u.bound ≤ triangleCost u.inside.length/(baseBounds m b).2)) ||
      (u.index == b && decide (0 < (baseBounds m a).2) &&
       decide (u.bound ≤ triangleCost u.inside.length/(baseBounds m a).2)))

def updatesLow (updates : List BoxUpdate) (base : Endpoints) (i : ℕ) : ℚ :=
  updates.foldr (fun u b => if i = u.index then max u.bound b else b) (base i).1

def enlargeOK (m : Model) (updates : List BoxUpdate) (out : Endpoints) : Bool :=
  (List.range 14).all (fun i =>
    decide ((out i).1 ≤ updatesLow updates (baseBounds m) i ∧ (baseBounds m i).2 ≤ (out i).2))

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Model}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z

set_option maxHeartbeats 1600000 in
theorem Core.base_box (S : Core h c d f Y Z P Q R m) : Box (baseBounds m) z := by
  have hb := S.anchor_box
  have ⟨h₁,h₂,c₁,c₂,d₁,d₂,f₁,f₂⟩ := hb
  have ⟨hu,hu',hv,hv',hz,hz',hw,hw'⟩ := S.lower_box
  have ⟨rx,rx',ry,ry',_,_⟩ := S.right_box
  have ⟨lx,lx',ly,ly',_,_⟩ := S.left_box
  have ⟨ux,ux',uy,uy',_⟩ := S.central_box
  cases m <;> intro i <;>
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    norm_num [baseBounds,baseList,coordinates,Model.leftIndex,Model.rightIndex,Model.centralIndex,
      Nine.SixBoundary.transpose] at rx rx' ry ry' lx lx' ly ly' ux ux' uy uy' ⊢ <;>
    try exact ⟨by linarith only [h₁,c₁,d₁,f₁,hu,hv,hz,hw,rx,ry,lx,ly,ux,uy],
      by linarith only [h₂,c₂,d₂,f₂,hu',hv',hz',hw',rx',ry',lx',ly',ux',uy']⟩

private theorem wingSlot_sound {t : Bracket} {sg : Bool} {a b : ℕ}
    (ht : (t,sg,a,b) ∈ wingSlots) : sgArea sg (t.eval V) = augmented z a * augmented z b := by
  simp only [wingSlots,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with h | h | h | h | h | h | h | h | h | h | h | h <;>
    cases h <;> simp [sgArea,Bracket.eval,sarea,physicalPoint,coordinates,augmented]

private theorem Core.update_lower (S : Core h c d f Y Z P Q R m) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {u : BoxUpdate} (hc : updateOK m tb u = true) :
    (u.bound : ℝ) ≤ z u.index := by
  obtain ⟨⟨t,sg,a,b⟩,hslot,hcheck⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨_,htri⟩,hindex⟩,hu⟩ := hcheck
  have prod := S.triangle_checked ht htri
  rw [wingSlot_sound hslot] at prod
  have box := S.base_box
  have coords (i : ℕ) : 0 ≤ augmented z i ∧ augmented z i ≤ ((baseBounds m i).2 : ℝ) := by
    by_cases hi : i = 14
    · subst i
      norm_num [baseBounds,baseList,augmented]
      cases m <;> norm_num [baseBounds,baseList]
    · rw [augmented,if_neg hi]
      refine ⟨?_,(box i).2⟩
      have hbase : (0 : ℚ) ≤ (baseBounds m i).1 := by
        by_cases h : i < 14
        · interval_cases i <;> cases m <;> decide +kernel
        · have n : (baseList m)[i]? = none := List.getElem?_eq_none (by
            have he : (baseList m).length = 14 := by cases m <;> rfl
            rw [he]
            omega)
          simp [baseBounds,n]
      have hbase' : (0 : ℝ) ≤ ((baseBounds m i).1 : ℝ) := by exact_mod_cast hbase
      exact hbase'.trans (box i).1
  have unfold_target {i j : ℕ} (hi : u.index = i) (hj : 0 < (baseBounds m j).2)
      (hu : u.bound ≤ triangleCost u.inside.length/(baseBounds m j).2)
      (hp : (triangleCost u.inside.length : ℝ) ≤ augmented z i * augmented z j) :
      (u.bound : ℝ) ≤ z u.index := by
    have hj' : (0 : ℝ) < ((baseBounds m j).2 : ℝ) := by exact_mod_cast hj
    have ht' : (u.bound : ℝ) ≤ (triangleCost u.inside.length : ℝ)/((baseBounds m j).2 : ℝ) := by
      exact_mod_cast hu
    have hprod := hp.trans (mul_le_mul_of_nonneg_left (coords j).2 (coords i).1)
    have hgoal := ht'.trans ((div_le_iff₀ hj').2 hprod)
    rw [← hi] at hgoal
    simpa [augmented, show u.index ≠ 14 by omega] using hgoal
  rcases hu with ⟨⟨hi,hj⟩,hc⟩ | ⟨⟨hi,hj⟩,hc⟩
  · exact unfold_target hi hj hc prod
  · exact unfold_target hi hj hc (by simpa only [mul_comm] using prod)

theorem Core.enlarged_box (S : Core h c d f Y Z P Q R m) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {us : List BoxUpdate} {out : Endpoints}
    (hc : us.all (updateOK m tb) = true) (he : enlargeOK m us out = true)
    (hout : ∀ i, 14 ≤ i → out i = (0,1)) : Box out z := by
  have base := S.base_box
  have hl (i : ℕ) : (updatesLow us (baseBounds m) i : ℝ) ≤ z i := by
    clear he hout
    induction us with
    | nil => exact (base i).1
    | cons u us ih =>
      simp only [List.all_cons,Bool.and_eq_true] at hc
      unfold updatesLow
      simp only [List.foldr_cons]
      split
      · rename_i hi
        have h := S.update_lower ht hc.1
        rw [← hi] at h
        have hlow := ih hc.2
        rw [Rat.cast_max]
        exact max_le h hlow
      · exact ih hc.2
  intro i
  by_cases hi : i < 14
  · have hh := List.all_eq_true.mp he i (List.mem_range.mpr hi)
    simp only [decide_eq_true_eq] at hh
    have hlo : ((out i).1 : ℝ) ≤ (updatesLow us (baseBounds m) i : ℝ) := by exact_mod_cast hh.1
    have hup : ((baseBounds m i).2 : ℝ) ≤ ((out i).2 : ℝ) := by exact_mod_cast hh.2
    exact ⟨hlo.trans (hl i),(base i).2.trans hup⟩
  · have ho := hout i (Nat.le_of_not_gt hi)
    have hz : z i = 0 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
      rw [Nat.add_comm]
      rfl
    rw [ho,hz]
    norm_num

end

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
