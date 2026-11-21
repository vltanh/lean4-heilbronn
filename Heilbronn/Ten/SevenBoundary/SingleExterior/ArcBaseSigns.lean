module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.ArcFrame

/-! The signs given by the crossed edges and the capacity-one short caps. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior

open Cover SignTrace
open SameUpperCap (capHull)
open EightBoundary (lineWord)

def crossingChordSigns (start : Fin 8) (len : Fin 4) : List SFact :=
  (List.finRange 8).flatMap fun i => (List.finRange 8).flatMap fun j =>
    if chordOutside (crossingLabels start len) i j then
      [orient i.val j.val 8 true,orient i.val j.val 9 true]
    else []

def oppositePoint (start : Fin 8) (len : Fin 4) (i : Fin 8) : ℕ :=
  if arcWord start len i then 9 else 8

def shortCapSigns (start : Fin 8) (len : Fin 4) : List SFact :=
  (List.finRange 8).filterMap fun i =>
    if arcWord start len i = arcWord start len (i+3) then none
    else some (orient i.val (i+3 : Fin 8).val (oppositePoint start len i) true)

def arcBaseSigns (start : Fin 8) (len : Fin 4) : List SFact :=
  TopThreeFive.hullSigns ++
  (List.finRange 8).map (fun i => orient i.val 8 9 (arcWord start len i)) ++
  [orient 5 7 8 true,orient 5 7 9 true] ++
  crossingChordSigns start len ++ shortCapSigns start len

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => (capHull a h b c d e f G)
local notation "W" => (TopThreeFive.realPoint (TopThreeFive.coordinates a h b c d e f G O P))

private theorem crossingChordSigns_hold (S : Setting a h b c d e f G O P) {start : Fin 8} {len : Fin 4}
    (hw : ∀ i, lineWord V O P i = arcWord start len i) : AllHold (SFact.Holds W) (crossingChordSigns start len) := by
  intro f hf
  simp only [crossingChordSigns,List.mem_flatMap] at hf
  obtain ⟨i,_,j,_,hf⟩ := hf
  split_ifs at hf with h
  swap
  · simp at hf
  obtain ⟨ho,hp⟩ := strict_chord_of_crossing_quad S hw h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · apply Bracket.fact_intro (i.val,j.val,8) true
    change 0 < sarea (W i.val) (W j.val) O
    simpa only [TopThreeFive.realPoint_hull] using ho
  · apply Bracket.fact_intro (i.val,j.val,9) true
    change 0 < sarea (W i.val) (W j.val) P
    simpa only [TopThreeFive.realPoint_hull] using hp

private theorem shortCapSigns_hold (S : Setting a h b c d e f G O P) {start : Fin 8} {len : Fin 4}
    (hw : ∀ i, lineWord V O P i = arcWord start len i) : AllHold (SFact.Holds W) (shortCapSigns start len) := by
  intro f hf
  simp only [shortCapSigns,List.mem_filterMap] at hf
  obtain ⟨i,_,hi⟩ := hf
  split_ifs at hi with h
  obtain rfl := Option.some.inj hi
  rcases hi₀ : arcWord start len i with _ | _
  · have hi₁ : arcWord start len (i+3) = true := by cases hl : arcWord start len (i+3) <;> simp_all
    have hp := short_cap_forward S hw hi₀ hi₁
    simp only [oppositePoint,hi₀,Bool.false_eq_true,ite_false]
    apply Bracket.fact_intro (i.val,(i+3 : Fin 8).val,8) true
    change 0 < sarea (W i.val) (W (i+3 : Fin 8).val) O
    simpa only [TopThreeFive.realPoint_hull] using hp
  · have hi₁ : arcWord start len (i+3) = false := by cases hl : arcWord start len (i+3) <;> simp_all
    have hp := short_cap_backward S hw hi₀ hi₁
    simp only [oppositePoint,hi₀,ite_true]
    apply Bracket.fact_intro (i.val,(i+3 : Fin 8).val,9) true
    change 0 < sarea (W i.val) (W (i+3 : Fin 8).val) P
    simpa only [TopThreeFive.realPoint_hull] using hp

theorem arc_base_sound (S : Setting a h b c d e f G O P) {start : Fin 8} {len : Fin 4}
    (hw : ∀ i, lineWord V O P i = arcWord start len i) : AllHold (SFact.Holds W) (arcBaseSigns start len) := by
  have hL : AllHold (SFact.Holds W)
      ((List.finRange 8).map fun i => orient i.val 8 9 (arcWord start len i)) := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact arc_line_hold S hw i
  have hF : AllHold (SFact.Holds W) [orient 5 7 8 true,orient 5 7 9 true] := by
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · exact Bracket.fact_intro (5,7,8) true S.O_in.2.2.2.2.2.1
    · exact Bracket.fact_intro (5,7,9) true S.P_in.2.2.2.2.2.1
  exact (((TopThreeFive.base_hull S).append hL).append hF).append
    (crossingChordSigns_hold S hw) |>.append (shortCapSigns_hold S hw)

end
end Heilbronn.Ten.SevenBoundary.SingleExterior
