module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportTrace
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportFactors

/-! The checked fixed-product and geometric leaves for nontriangular supports. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace Cert

inductive SupportTerminal
  | bad (witness : SupportBad)
  | polynomial (factors : List SupportFactor) (terms : List (ℤ × List ℕ))

def SupportTerminal.check (cell : Cell) (ec : ECCut) (tb : List SFact) : SupportTerminal → Bool
  | .bad w => w.check cell tb
  | .polynomial fs ts =>
    let es := fs.map (SupportFactor.expression cell ec)
    fs.all (SupportFactor.ready tb) && Cert.check es (TableCertificate.scaledWeights es ts)

theorem SupportTerminal.sound {F : Frame} {S : RightSupport F} {N : Normal S} {cell : Cell}
    (H : CellPlacement N cell) (ec : ECCut) (he : ec.holds F)
    {tb : List SFact} (ht : AllHold (SFact.Holds F.cloud) tb) {terminal : SupportTerminal}
    (hc : terminal.check cell ec tb = true) : False := by
  cases terminal with
  | bad w => exact w.sound H ht hc
  | polynomial factors terms =>
    simp only [check,Bool.and_eq_true,List.all_eq_true] at hc
    have hz := OneTwoFour.CertificateBox.scale_mem (SupportBox.bounds cell ec) (supportRaw F)
      (SupportBox.width cell ec) (SupportBox.sound H ec he)
    refine TableCertificate.row_false _ terms hc.2 (SupportBox.z cell ec F) hz ?_
    intro e hie
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hie
    exact supportFactor_sound H ec he ht f (hc.1 f hf)

structure SupportLeaf where
  steps : List SupportStep
  terminal : SupportTerminal

def SupportLeaf.check (cell : Cell) (ec : ECCut) (tb : List SFact) (leaf : SupportLeaf) : Bool :=
  match supportTrace tb leaf.steps with
  | none => false
  | some final => leaf.terminal.check cell ec final

theorem SupportLeaf.sound {F : Frame} {S : RightSupport F} {N : Normal S} {cell : Cell}
    (H : CellPlacement N cell) (ec : ECCut) (he : ec.holds F)
    {tb : List SFact} (ht : AllHold (SFact.Holds F.cloud) tb) {leaf : SupportLeaf}
    (hc : leaf.check cell ec tb = true) : False := by
  cases eq : supportTrace tb leaf.steps with
  | none => simp [check,eq] at hc
  | some final => exact leaf.terminal.sound H ec he (supportTrace_sound F ht eq) (by simpa [check,eq] using hc)

inductive SupportTree
  | leaf (value : SupportLeaf)
  | split (t : Bracket) (negative positive : SupportTree)

def SupportTree.check (cell : Cell) (ec : ECCut) : List SFact → SupportTree → Bool
  | tb, .leaf value => value.check cell ec tb
  | tb, .split t m p =>
    validLabels [t.1,t.2.1,t.2.2] && check cell ec (t.fact false::tb) m && check cell ec (t.fact true::tb) p

theorem SupportTree.sound {F : Frame} {S : RightSupport F} {N : Normal S} {cell : Cell}
    (H : CellPlacement N cell) (ec : ECCut) (he : ec.holds F)
    {tb : List SFact} (ht : AllHold (SFact.Holds F.cloud) tb) {tree : SupportTree}
    (hc : tree.check cell ec tb = true) : False := by
  induction tree generalizing tb with
  | leaf value => exact value.sound H ec he ht (by simpa [check] using hc)
  | split t m p hm hp =>
    simp only [check,Bool.and_eq_true] at hc
    have nz := bracket_nonzero F hc.1.1
    have addSign (sg : Bool) (h : OrientHolds sg (t.eval F.cloud)) :
        AllHold (SFact.Holds F.cloud) (t.fact sg :: tb) := by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact t.fact_intro sg h
      · exact ht f hf
    rcases nz.lt_or_gt with hn | hp'
    · exact hm (addSign false hn) hc.1.2
    · exact hp (addSign true hp') hc.2

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
