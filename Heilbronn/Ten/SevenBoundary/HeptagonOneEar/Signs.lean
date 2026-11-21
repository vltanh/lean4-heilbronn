module

public import Heilbronn.Ten.SevenBoundary.HeptagonOneEar.Geometry
public import Heilbronn.Ten.SevenBoundary.HeptagonOneEar.Tables

/-! Starting signs and the checked Plücker traces in the two one-ear rows. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.HeptagonOneEar

open Nine.SevenBoundary (InHeptagon)
open Cover SignTrace

def anchorSigns : List SFact := (lexTriples 7).map (fun t => Bracket.fact t true)

def heptagonEdges : List (ℕ × ℕ) := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0)]

def edgeSigns : List SFact :=
  [7,8,9].flatMap fun j => heptagonEdges.map fun (i,k) => orient i k j true

def chords : List SFact := [orient 2 6 7 true, orient 6 2 8 true, orient 2 4 8 true, orient 4 2 9 true]

def initialSigns (sg : Bool) : List SFact := [orient 3 5 9 sg] ++ (anchorSigns ++ (edgeSigns ++ chords))

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => vertices a h b c d e f G O P

private theorem anchorSigns_hold (S : Setting a h b c d e f G O P) : AllHold (SFact.Holds V) anchorSigns := by
  intro f hf
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hij,hjk,hk⟩ := mem_lexTriples ht
  let i : Fin 7 := ⟨t.1,(hij.trans hjk).trans hk⟩
  let j : Fin 7 := ⟨t.2.1,hjk.trans hk⟩
  let k : Fin 7 := ⟨t.2.2,hk⟩
  exact Bracket.fact_intro t true (anchors_convex S.anchors i j k hij hjk)

private theorem edgeSigns_hold (S : Setting a h b c d e f G O P) : AllHold (SFact.Holds V) edgeSigns := by
  have hp (j : ℕ) (hj : j ∈ [7,8,9]) : InHeptagon a h b c d e f (V j) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl
    · simpa [vertices,indexOrder,sevenConfig] using S.G_in
    · simpa [vertices,indexOrder,sevenConfig] using S.O_in
    · simpa [vertices,indexOrder,sevenConfig] using S.P_in
  intro fact hfact
  obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp hfact
  obtain ⟨⟨i,k⟩,he,rfl⟩ := List.mem_map.mp hm
  have h := hp j hj
  simp only [heptagonEdges,List.mem_cons,List.not_mem_nil,or_false] at he
  apply (Bracket.fact_intro (i,k,j) true)
  rcases he with he | he | he | he | he | he | he <;>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  all_goals
    simp [Bracket.eval,OrientHolds,vertices,indexOrder,sevenConfig]
  exacts [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2]

private theorem chords_hold (S : Setting a h b c d e f G O P) :
    AllHold (SFact.Holds V) chords := by
  intro fact hf
  simp only [chords,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · apply Bracket.fact_intro (2,6,7) true
    simpa [Bracket.eval,OrientHolds,vertices,indexOrder,sevenConfig] using S.lower.2.2.2
  · apply Bracket.fact_intro (6,2,8) true
    simpa [Bracket.eval,OrientHolds,vertices,indexOrder,sevenConfig] using S.upper.1
  · apply Bracket.fact_intro (2,4,8) true
    simpa [Bracket.eval,OrientHolds,vertices,indexOrder,sevenConfig] using S.upper.2.1
  · apply Bracket.fact_intro (4,2,9) true
    simpa [Bracket.eval,OrientHolds,vertices,indexOrder,sevenConfig] using S.ear.2.2

theorem initialSigns_hold (S : Setting a h b c d e f G O P) {sg : Bool}
    (hor : OrientHolds sg (sarea (V 3) (V 5) (V 9))) :
    AllHold (SFact.Holds V) (initialSigns sg) := by
  intro fact hf
  simp only [initialSigns,List.mem_singleton,List.mem_append] at hf
  rcases hf with rfl | h | h | h
  · exact Bracket.fact_intro (3,5,9) sg hor
  · exact anchorSigns_hold S fact h
  · exact edgeSigns_hold S fact h
  · exact chords_hold S fact h

end

def trace (sg : Bool) := if sg then traceR1 else traceR2

def provedSigns (sg : Bool) : List SFact :=
  (applyTrace (initialSigns sg) (trace sg)).getD []

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem trace_checked (sg : Bool) : applyTrace (initialSigns sg) (trace sg) = some (provedSigns sg) := by
  cases sg <;> decide +kernel

/-- The two rows obtain their signed factors from the printed starting signs and deductions. -/
theorem provedSigns_hold {a h b c d e f : ℝ} {G O P : Point} (S : Setting a h b c d e f G O P)
    {sg : Bool}
    (hor : OrientHolds sg (sarea (vertices a h b c d e f G O P 3) (vertices a h b c d e f G O P 5)
      (vertices a h b c d e f G O P 9))) :
    AllHold (SFact.Holds (vertices a h b c d e f G O P)) (provedSigns sg) :=
  applyTrace_sound (initialSigns_hold S hor) (trace_checked sg)

end Heilbronn.Ten.SevenBoundary.HeptagonOneEar
