module

public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.SignReplay
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Factors

/-! A terminal either gives a checked geometric exclusion or a fixed positive-product sum. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairSidePairTop

open Cover SignTrace Cert IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint unitCoordinates unit_mem)
open CentralPairThreeCaps (strictBox strictBox_sound normalizedEndpoints normalizedEndpoints_box)

inductive Terminal
  | geometric (g : Geometry)
  | polynomial (box : Box) (factors : List Factor) (terms : List (ℤ × List ℕ))

def Terminal.check (tb : List SFact) (current : Box) : Terminal → Bool
  | .geometric g => g.check tb
  | .polynomial box fs ts =>
    let es := fs.map (Factor.expression (normalizedEndpoints box))
    outwardCheck current box && strictBox box && fs.all (Factor.ready tb) &&
      Cert.check es (TableCertificate.scaledWeights es ts)

structure Leaf where
  trace : List Step
  intervals : List IntervalStep
  terminal : Terminal

def Leaf.check (tb : List SFact) (leaf : Leaf) : Bool :=
  match replaySigns tb leaf.trace with
  | none => false
  | some final => match replayIntervals final baseBox leaf.intervals with
    | none => false
    | some b => leaf.terminal.check final b

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z

theorem Terminal.sound (S : Core h c d f Y Z P Q R) {tb : List SFact} {current : Box}
    (ht : AllHold (SFact.Holds V) tb) (hb : current.Holds z) {terminal : Terminal}
    (hc : terminal.check tb current = true) : False := by
  cases terminal with
  | geometric g => exact S.geometry_false ht hc
  | polynomial box factors terms =>
    simp only [check,Bool.and_eq_true,List.all_eq_true] at hc
    have b := normalizedEndpoints_box (outward_sound hb hc.1.1.1)
    have width := strictBox_sound hc.1.1.2
    refine TableCertificate.row_false _ terms hc.2 _ (unit_mem b width) ?_
    intro f hf
    obtain ⟨factor,hin,rfl⟩ := List.mem_map.mp hf
    exact S.factor_sound b width ht factor (hc.1.2 factor hin)

theorem Leaf.sound (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {leaf : Leaf} (hc : leaf.check tb = true) : False := by
  cases ht' : replaySigns tb leaf.trace with
  | none => simp [check,ht'] at hc
  | some tf =>
    cases hb : replayIntervals tf baseBox leaf.intervals with
    | none => simp [check,ht',hb] at hc
    | some b =>
      have htf := S.replay_signs ht ht'
      exact leaf.terminal.sound S htf (S.replay_intervals htf S.base_box hb) (by simpa [check,ht',hb] using hc)

end

end Heilbronn.Ten.OneCorner.CentralPairSidePairTop
