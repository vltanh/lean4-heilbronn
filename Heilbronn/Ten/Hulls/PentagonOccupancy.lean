module

public import Heilbronn.Ten.Hulls.QuadrilateralOccupancy
public import Heilbronn.Ten.Hulls.QuadrilateralThree.Geometry
public import Heilbronn.Nine.EightBoundary.RadialCatalogue

/-! The area floor for a convex pentagon with two interior points. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.PentagonOccupancy

open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)
open Nine.RadialCatalogue (InPolygon add_eq_ofNat ofNat_val_eq)

def doubleArea (V : Fin 5 → Point) : ℝ :=
  sarea (V 0) (V 1) (V 2)+sarea (V 0) (V 2) (V 3)+sarea (V 0) (V 3) (V 4)

private theorem cyclic_pos {V : Fin 5 → Point} (h : IsConvexPolygon V) (i : Fin 5) (a b : ℕ)
    (ha : 0 < a) (hab : a < b) (hb : b < 5) :
    0 < sarea (V i) (V (i+Fin.ofNat 5 a)) (V (i+Fin.ofNat 5 b)) := by
  rw [add_eq_ofNat,add_eq_ofNat,Fin.val_ofNat,Fin.val_ofNat,Nat.mod_eq_of_lt (hab.trans hb),Nat.mod_eq_of_lt hb]
  simpa only [ofNat_val_eq] using Nine.RadialCatalogue.IsConvexPolygon.cyc_pos h i.val a b ha hab hb

private def ear (V : Fin 5 → Point) (P : Point) (i : Fin 5) : Prop :=
  InTriangle P (V i) (V (i+1)) (V (i+2))

private theorem ears_separated {V : Fin 5 → Point} (h : IsConvexPolygon V) {P : Point} {i : Fin 5}
    (hP : ear V P i) (hQ : ear V P (i+2)) : False := by
  have ht : InTriangle P (V (i+2)) (V (i+3)) (V (i+4)) := by
    simpa only [ear,show ∀ t : Fin 5, t+2+1 = t+3 from by decide,
      show ∀ t : Fin 5, t+2+2 = t+4 from by decide] using hQ
  have hd := QuadrilateralThree.chord_nonneg (L := V i) (M := V (i+2)) ht
    (by rw [sarea_self₂₃])
    (cyclic_pos h i 2 3 (by decide) (by decide) (by decide)).le
    (cyclic_pos h i 2 4 (by decide) (by decide) (by decide)).le
  have hneg := hP.2.2
  rw [sarea_swap₁₂] at hneg
  exact (not_lt_of_ge hd) (neg_pos.mp hneg)

def noNonadjacent (w : Fin 5 → Bool) : Prop := ∀ i, w i = true → w (i+2) = false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem empty_ear_word :
    ∀ (a b c d e u v w x y : Bool),
      let A : Fin 5 → Bool := ![a,b,c,d,e]
      let B : Fin 5 → Bool := ![u,v,w,x,y]
      noNonadjacent A → noNonadjacent B → ∃ i, A i = false ∧ B i = false := by
  unfold noNonadjacent
  decide +kernel

private theorem exists_empty_ear {V : Fin 5 → Point} (h : IsConvexPolygon V) (P Q : Point) :
    ∃ i, ¬ear V P i ∧ ¬ear V Q i := by
  classical
  let A (i : Fin 5) := decide (ear V P i)
  let B (i : Fin 5) := decide (ear V Q i)
  have hA : noNonadjacent A := fun i hi => decide_eq_false
    (fun hn => ears_separated h (of_decide_eq_true hi) hn)
  have hB : noNonadjacent B := fun i hi => decide_eq_false
    (fun hn => ears_separated h (of_decide_eq_true hi) hn)
  have h₁ : ![A 0,A 1,A 2,A 3,A 4] = A := by funext i; fin_cases i <;> rfl
  have h₂ : ![B 0,B 1,B 2,B 3,B 4] = B := by funext i; fin_cases i <;> rfl
  have h := empty_ear_word (A 0) (A 1) (A 2) (A 3) (A 4) (B 0) (B 1) (B 2) (B 3) (B 4)
  rw [h₁,h₂] at h
  obtain ⟨i,hp,hq⟩ := h hA hB
  exact ⟨i,of_decide_eq_false hp,of_decide_eq_false hq⟩

private theorem edge_at {V : Fin 5 → Point} {P : Point} (hP : InPolygon V P) (i : Fin 5) :
    0 < sarea (V i) (V (i+1)) P := by
  simpa only [finRotate_apply] using hP i

private theorem occupiedQuad {V : Fin 5 → Point} {P : Point} (hP : InPolygon V P) {i : Fin 5}
    (hE : ¬ear V P i) (hne : sarea (V i) (V (i+2)) P ≠ 0) :
    InQuad P (V (i+2)) (V (i+3)) (V (i+4)) (V i) := by
  have h₁ := edge_at hP (i+2)
  have h₂ := edge_at hP (i+3)
  have h₃ := edge_at hP (i+4)
  have hAB := edge_at hP i
  have hBC := edge_at hP (i+1)
  rw [show ∀ j : Fin 5, j+2+1 = j+3 from by decide] at h₁
  rw [show ∀ j : Fin 5, j+3+1 = j+4 from by decide] at h₂
  rw [show ∀ j : Fin 5, j+4+1 = j from by decide] at h₃
  rw [show ∀ j : Fin 5, j+1+1 = j+2 from by decide] at hBC
  refine ⟨h₁,h₂,h₃,?_⟩
  rcases hne.lt_or_gt with hn | hp
  · exact (hE ⟨hAB,hBC,by rwa [sarea_swap₁₂,neg_pos]⟩).elim
  · exact hp

/-- Two points inside a convex pentagon force doubled area at least nine times the
least doubled triangle area. -/
theorem two_occupants {V : Fin 5 → Point} {P Q : Point} {s : ℝ} (hs : 0 < s)
    (hV : IsConvexPolygon V) (hP : InPolygon V P) (hQ : InPolygon V Q)
    (hm : s/2 ≤ minTriangleArea (Fin.append V ![P,Q])) :
    9*s ≤ doubleArea V := by
  obtain ⟨i,hp,hq⟩ := exists_empty_ear hV P Q
  let W := Fin.append V ![P,Q]
  have hmW : s/2 ≤ minTriangleArea W := hm
  let l (j : Fin 5) : Fin 7 := j.castLE (by decide)
  have hw (j : Fin 5) : W (l j) = V j := by fin_cases j <;> rfl
  have hmin : 0 < minTriangleArea W := (show 0 < s/2 by positivity).trans_le hm
  have h₁ : sarea (V i) (V (i+2)) P ≠ 0 := by
    have h := sarea_ne_zero_of_min_pos hmin (l i) (l (i+2)) 5
      (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    simpa only [hw,show W 5 = P from rfl] using h
  have h₂ : sarea (V i) (V (i+2)) Q ≠ 0 := by
    have h := sarea_ne_zero_of_min_pos hmin (l i) (l (i+2)) 6
      (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    simpa only [hw,show W 6 = Q from rfl] using h
  have hQuad : ConvexQuad (V (i+2)) (V (i+3)) (V (i+4)) (V i) := by
    refine ⟨?_,?_,?_,cyclic_pos hV i 2 3 (by decide) (by decide) (by decide)⟩
    · have h := cyclic_pos hV (i+2) 1 2 (by decide) (by decide) (by decide)
      change 0 < sarea (V (i+2)) (V (i+2+1)) (V (i+2+2)) at h
      rwa [show ∀ j : Fin 5, j+2+1 = j+3 from by decide,
        show ∀ j : Fin 5, j+2+2 = j+4 from by decide] at h
    · have h := cyclic_pos hV (i+3) 1 2 (by decide) (by decide) (by decide)
      change 0 < sarea (V (i+3)) (V (i+3+1)) (V (i+3+2)) at h
      rwa [show ∀ j : Fin 5, j+3+1 = j+4 from by decide,show ∀ j : Fin 5, j+3+2 = j from by decide] at h
    · have h := cyclic_pos hV (i+4) 1 3 (by decide) (by decide) (by decide)
      change 0 < sarea (V (i+4)) (V (i+4+1)) (V (i+4+3)) at h
      rwa [show ∀ j : Fin 5, j+4+1 = j from by decide,show ∀ j : Fin 5, j+4+3 = j+2 from by decide] at h
  have hQuadMin : s/2 ≤ minTriangleArea ![V (i+2),V (i+3),V (i+4),V i,P,Q] :=
    min_sub hmW _ ![l (i+2),l (i+3),l (i+4),l i,5,6] (by decide)
      (by fin_cases i <;> decide) (fun t => by
        fin_cases t
        exacts [(hw (i+2)).symm,(hw (i+3)).symm,(hw (i+4)).symm,(hw i).symm,rfl,rfl])
  have hq := QuadrilateralOccupancy.twoInteriorPoints hQuad
    (show Nine.QuadrilateralHull.InClosedQuad P (V (i+2)) (V (i+3)) (V (i+4)) (V i) from by
      obtain ⟨a,b,c,d⟩ := occupiedQuad hP hp h₁
      exact ⟨a.le,b.le,c.le,d.le⟩)
    (show Nine.QuadrilateralHull.InClosedQuad Q (V (i+2)) (V (i+3)) (V (i+4)) (V i) from by
      obtain ⟨a,b,c,d⟩ := occupiedQuad hQ hq h₂
      exact ⟨a.le,b.le,c.le,d.le⟩) hQuadMin
  have hEar : s ≤ sarea (V i) (V (i+1)) (V (i+2)) := by
    have h := sarea_ge_of_le_min_of_pos (show 0 < s/2 by positivity) hmW (l i) (l (i+1)) (l (i+2))
      (by simp only [hw]; exact cyclic_pos hV i 1 2 (by decide) (by decide) (by decide))
      (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    rw [hw,hw,hw] at h
    linarith only [h]
  have hPartition : doubleArea V = 2*quadArea (V (i+2)) (V (i+3)) (V (i+4)) (V i)+
      sarea (V i) (V (i+1)) (V (i+2)) := by
    fin_cases i <;> norm_num [doubleArea,quadArea,sarea] <;> ring
  linarith only [hEar,hq,hPartition]

end Heilbronn.Ten.PentagonOccupancy
