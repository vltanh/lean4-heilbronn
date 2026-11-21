module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.TriangleFactors

/-!
# Soundness of the triangular-right case trees
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace Cert

inductive TriangleTerminal
  | polynomial (box : TriangleBox) (factors : List TriangleFactor) (terms : List (ℤ × List ℕ))
  | four (outer : Bracket) (inside : Fin 4 → ℕ) (positive : Bool)
  | nomesh (outer inner : Bracket)

def TriangleTerminal.check (ec : ECCut) (tb : List SFact) : TriangleTerminal → Bool
  | .polynomial box fs ts =>
    let es := fs.map (TriangleFactor.expression box)
    box.eligible ec && fs.all (TriangleFactor.ready box tb) &&
      Cert.check es (TableCertificate.scaledWeights es ts)
  | .four outer inside sg => fourCheck tb outer inside sg
  | .nomesh outer inner => noMesh tb outer inner

theorem TriangleTerminal.sound {F : Frame} (T : TriangleRight F) (ec : ECCut) (he : ec.holds F)
    {tb : List SFact} (ht : AllHold (SFact.Holds F.cloud) tb) {terminal : TriangleTerminal}
    (hc : terminal.check ec tb = true) : False := by
  cases terminal with
  | polynomial box factors terms =>
    simp only [check, Bool.and_eq_true, List.all_eq_true] at hc
    have bounds := triangleBox_sound T ec he box hc.1.1
    have hz := OneTwoFour.CertificateBox.scale_mem box.bounds (triangleRaw F) box.width bounds
    refine TableCertificate.row_false _ terms hc.2 (box.z F) hz ?_
    intro e hie
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hie
    exact triangleFactor_sound T ec he box hc.1.1 ht f (hc.1.2 f hf)
  | four outer inside sg => exact fourCheck_sound F ht hc
  | nomesh outer inner => exact noMesh_sound F ht hc

structure TriangleLeaf where
  steps : List Step
  terminal : TriangleTerminal

def TriangleLeaf.check (ec : ECCut) (tb : List SFact) (leaf : TriangleLeaf) : Bool :=
  match checkTrace tb leaf.steps with
  | none => false
  | some final => leaf.terminal.check ec final

theorem TriangleLeaf.sound {F : Frame} (T : TriangleRight F) (ec : ECCut) (he : ec.holds F)
    {tb : List SFact} (ht : AllHold (SFact.Holds F.cloud) tb) {leaf : TriangleLeaf}
    (hc : leaf.check ec tb = true) : False := by
  cases eq : checkTrace tb leaf.steps with
  | none => simp [check, eq] at hc
  | some final =>
    have hf := trace_sound F ht eq
    exact leaf.terminal.sound T ec he hf (by simpa [check,eq] using hc)

/-- Every refinement has both strict signs of the named actual determinant. -/
inductive TriangleTree
  | leaf (value : TriangleLeaf)
  | split (t : Bracket) (negative positive : TriangleTree)

def TriangleTree.check (ec : ECCut) : List SFact → TriangleTree → Bool
  | tb, .leaf value => value.check ec tb
  | tb, .split t m p =>
    validLabels [t.1,t.2.1,t.2.2] &&
      check ec (t.fact false :: tb) m && check ec (t.fact true :: tb) p

theorem TriangleTree.sound {F : Frame} (T : TriangleRight F) (ec : ECCut) (he : ec.holds F)
    {tb : List SFact} (ht : AllHold (SFact.Holds F.cloud) tb) {tree : TriangleTree}
    (hc : tree.check ec tb = true) : False := by
  induction tree generalizing tb with
  | leaf value => exact value.sound T ec he ht (by simpa [check] using hc)
  | split t m p hm hp =>
    simp only [check, Bool.and_eq_true] at hc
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
