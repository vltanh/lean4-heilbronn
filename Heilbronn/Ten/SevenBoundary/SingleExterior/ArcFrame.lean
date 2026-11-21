module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.TriangleBounds
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive.Frame

/-! Common geometry for a line separating two hull arcs. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior

open SameUpperCap (capHull)
open EightBoundary (lineWord lineWord_true lineWord_false cap_contains_of_crossing_edges
  positive_of_hull chord_change)
open Nine.RadialCatalogue (InPolygon)
open Cover SignTrace
open Nine.QuadrilateralHull (InQuad)

def crossingLabels (start : Fin 8) (len : Fin 4) : Fin 4 → Fin 8 :=
  ![start-1,start,start+Fin.ofNat 8 len.val,start+Fin.ofNat 8 len.val+1]

def cyclicTriple (i j k : Fin 8) : Prop :=
  (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)

instance (i j k : Fin 8) : Decidable (cyclicTriple i j k) := by unfold cyclicTriple; infer_instance

def chordOutside (q : Fin 4 → Fin 8) (i j : Fin 8) : Prop :=
  i ≠ j ∧ ∀ k, q k = i ∨ q k = j ∨ cyclicTriple i j (q k)

instance (q : Fin 4 → Fin 8) (i j : Fin 8) : Decidable (chordOutside q i j) := by
  unfold chordOutside
  infer_instance

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => (capHull a h b c d e f G)
local notation "W" => (TopThreeFive.realPoint (TopThreeFive.coordinates a h b c d e f G O P))

theorem arc_line_positive {start : Fin 8} {len : Fin 4}
    (hw : ∀ i, lineWord V O P i = arcWord start len i) {i : Fin 8}
    (hi : arcWord start len i = true) : 0 < sarea O P (V i) :=
  lineWord_true.mp ((hw i).trans hi)

theorem arc_line_negative (S : Setting a h b c d e f G O P) {start : Fin 8} {len : Fin 4}
    (hw : ∀ i, lineWord V O P i = arcWord start len i) {i : Fin 8}
    (hi : arcWord start len i = false) : sarea O P (V i) < 0 :=
  (lineWord_false (S.nonzero_line i)).mp ((hw i).trans hi)

theorem arc_line_hold (S : Setting a h b c d e f G O P) {start : Fin 8} {len : Fin 4}
    (hw : ∀ i, lineWord V O P i = arcWord start len i) (i : Fin 8) :
    SFact.Holds W (orient i.val 8 9 (arcWord start len i)) := by
  apply Bracket.fact_intro (i.val,8,9)
  change OrientHolds _ (sarea (W i.val) O P)
  rw [TopThreeFive.realPoint_hull,← sarea_cycle (V i) O P]
  cases hi : arcWord start len i
  · exact arc_line_negative S hw hi
  · exact arc_line_positive hw hi

theorem contains_crossing_quad (S : Setting a h b c d e f G O P) {start : Fin 8} {len : Fin 4}
    (hw : ∀ i, lineWord V O P i = arcWord start len i) :
    let q := crossingLabels start len
    let T : Set Point := {V (q 0),V (q 1),V (q 2),V (q 3)}
    O ∈ convexHull ℝ T ∧ P ∈ convexHull ℝ T := by
  let q := crossingLabels start len
  let T : Set Point := {V (q 0),V (q 1),V (q 2),V (q 3)}
  change O ∈ convexHull ℝ T ∧ P ∈ convexHull ℝ T
  have hEdges : ∀ s : Fin 8, ∀ l : Fin 4,
      arcWord s l (crossingLabels s l 0) = false ∧ arcWord s l (crossingLabels s l 1) = true ∧
      arcWord s l (crossingLabels s l 2) = true ∧ arcWord s l (crossingLabels s l 3) = false := by decide +kernel
  have he := hEdges start len
  have hO := S.in_octagon 8 (by decide) S.O_in
  have hP := S.in_octagon 9 (by decide) S.P_in
  exact cap_contains_of_crossing_edges (O := O) (Q := P)
    (A := V (q 2)) (B := V (q 3)) (C := V (q 0)) (D := V (q 1))
    (by simp [T]) (by simp [T]) (by simp [T]) (by simp [T])
    (by simpa [q,crossingLabels,finRotate_apply,sevenConfig] using hO (q 2))
    (by simpa [q,crossingLabels,finRotate_apply,sevenConfig] using hP (q 0))
    (arc_line_positive hw he.2.2.1) (arc_line_negative S hw he.2.2.2)
    (arc_line_negative S hw he.1) (arc_line_positive hw he.2.1)

theorem strict_chord_of_crossing_quad (S : Setting a h b c d e f G O P) {start : Fin 8} {len : Fin 4}
    (hw : ∀ i, lineWord V O P i = arcWord start len i)
    {i j : Fin 8} (hi : chordOutside (crossingLabels start len) i j) :
    0 < sarea (V i) (V j) O ∧ 0 < sarea (V i) (V j) P := by
  let q := crossingLabels start len
  let T : Set Point := {V (q 0),V (q 1),V (q 2),V (q 3)}
  obtain ⟨hO,hP⟩ := contains_crossing_quad S hw
  have hnode (k : Fin 4) : 0 ≤ sarea (V i) (V j) (V (q k)) := by
    change 0 ≤ sarea (V i) (V j) (V (crossingLabels start len k))
    rcases hi.2 k with he | he | he
    · rw [he,sarea_self₁₃]
    · rw [he,sarea_self₂₃]
    · exact (Metric.cyclic_pos S he).le
  have hn : ∀ Y ∈ T, 0 ≤ sarea (V i) (V j) Y := by
    intro Y hy
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    exacts [hnode 0,hnode 1,hnode 2,hnode 3]
  have hz := TopThreeFive.point_edge_ne_zero S hi.1
  exact ⟨positive_of_hull hO hn hz.1,positive_of_hull hP hn hz.2⟩

theorem short_cap_forward (S : Setting a h b c d e f G O P) {start : Fin 8} {len : Fin 4}
    (hw : ∀ i, lineWord V O P i = arcWord start len i) {i : Fin 8}
    (hi : arcWord start len i = false) (hj : arcWord start len (i+3) = true) :
    0 < sarea (V i) (V (i+3)) O := by
  by_contra! ho
  have hp : sarea (V i) (V (i+3)) P ≤ 0 := by
    linarith only [ho,chord_change (V i) (V (i+3)) O P,arc_line_negative S hw hi,arc_line_positive hw hj]
  have cap {T : Point} (ht : InPolygon V T) (he : sarea (V i) (V (i+3)) T ≤ 0) :
      T ∈ twoCap V (i+1) := by
    apply TopThreeFive.in_two_cap_of_chord S _ ht
    rw [add_sub_cancel_right,show i+1+2 = i+3 by abel,sarea_swap₁₂]
    exact neg_nonneg.mpr he
  exact Metric.no_two_in_cap S (i+1) (cap (S.in_octagon 8 (by decide) S.O_in) ho)
    (cap (S.in_octagon 9 (by decide) S.P_in) hp)

theorem short_cap_backward (S : Setting a h b c d e f G O P) {start : Fin 8} {len : Fin 4}
    (hw : ∀ i, lineWord V O P i = arcWord start len i) {i : Fin 8}
    (hi : arcWord start len i = true) (hj : arcWord start len (i+3) = false) :
    0 < sarea (V i) (V (i+3)) P := by
  by_contra! hp
  have ho : sarea (V i) (V (i+3)) O ≤ 0 := by
    linarith only [hp,chord_change (V i) (V (i+3)) O P,arc_line_positive hw hi,arc_line_negative S hw hj]
  have cap {T : Point} (ht : InPolygon V T) (he : sarea (V i) (V (i+3)) T ≤ 0) :
      T ∈ twoCap V (i+1) := by
    apply TopThreeFive.in_two_cap_of_chord S _ ht
    rw [add_sub_cancel_right,show i+1+2 = i+3 by abel,sarea_swap₁₂]
    exact neg_nonneg.mpr he
  exact Metric.no_two_in_cap S (i+1) (cap (S.in_octagon 8 (by decide) S.O_in) ho)
    (cap (S.in_octagon 9 (by decide) S.P_in) hp)

end
end Heilbronn.Ten.SevenBoundary.SingleExterior
