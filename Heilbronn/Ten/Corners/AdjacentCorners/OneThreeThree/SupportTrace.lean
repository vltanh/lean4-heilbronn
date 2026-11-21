module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportCapacity

/-! Checked geometric deductions and terminal exclusions for the support cells. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace

inductive SupportStep
  | basic (s : Step)
  | via (p : Polygon) (edge : ℕ × ℕ) (x : ℕ) (sign : Bool)
  | line (L : LineHull) (u v : ℕ) (i : Fin L.size) (sign : Bool)
  | chord (u v : ℕ) (crossing : Quad) (edge : ℕ × ℕ) (useSecond : Bool)

def SupportStep.expected : SupportStep → SFact
  | .basic s => s.expected
  | .via _ e x sg => Bracket.fact (e.1,e.2,x) sg
  | .line L u v i sg => Bracket.fact (L.vertex i,u,v) sg
  | .chord u v _ e s => Bracket.fact (e.1,e.2,if s then v else u) true

def SupportStep.check (tb : List SFact) : SupportStep → Bool
  | .basic s => s.check tb
  | .via p e x sg => viaCheck tb p e x sg
  | .line L u v i sg => lineInfer L tb u v i sg
  | .chord u v c e s => chordCheck tb u v c e s

theorem SupportStep.sound (F : Frame) {tb : List SFact} {s : SupportStep}
    (ht : AllHold (SFact.Holds F.cloud) tb) (hc : s.check tb = true) :
    SFact.Holds F.cloud s.expected := by
  cases s
  · exact Step.sound F ht hc
  · exact viaCheck_sound F ht hc
  · exact lineInfer_sound F ht hc
  · exact chordCheck_sound F ht hc

def supportTrace (tb : List SFact) : List SupportStep → Option (List SFact)
  | [] => some tb
  | s::ss => if s.check tb then supportTrace (s.expected::tb) ss else none

theorem supportTrace_sound (F : Frame) {start done : List SFact} {ss : List SupportStep}
    (ht : AllHold (SFact.Holds F.cloud) start) (hc : supportTrace start ss = some done) :
    AllHold (SFact.Holds F.cloud) done := by
  induction ss generalizing start with
  | nil =>
    have eq : start = done := by simpa [supportTrace] using hc
    rwa [← eq]
  | cons s ss ih =>
    simp only [supportTrace] at hc
    split_ifs at hc with hs
    apply ih ?_ hc
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact s.sound F ht hs
    · exact ht f hf

inductive SupportBad
  | four (outer : Bracket) (inside : Fin 4 → ℕ) (positive : Bool)
  | nomesh (outer inner : Bracket)
  | capacity (code : Capacity)

def SupportBad.check (cell : Cell) (tb : List SFact) : SupportBad → Bool
  | .four t xs sg => fourCheck tb t xs sg
  | .nomesh t xs => noMesh tb t xs
  | .capacity c => c.check cell tb

theorem SupportBad.sound {F : Frame} {S : RightSupport F} {N : Normal S} {cell : Cell}
    (H : CellPlacement N cell) {tb : List SFact} {bad : SupportBad}
    (ht : AllHold (SFact.Holds F.cloud) tb) (hc : bad.check cell tb = true) : False := by
  cases bad
  · exact fourCheck_sound F ht hc
  · exact noMesh_sound F ht hc
  · exact capacity_sound H ht hc

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
