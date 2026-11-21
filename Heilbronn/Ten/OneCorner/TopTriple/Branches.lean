module

public import Heilbronn.Ten.OneCorner.TopTriple.UnitTerminal
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Intervals

/-! Exhaustive determinant and coordinate splits with inherited interval refinements. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open CentralPairThreeCaps (CoordinateBound emptyBox emptyBox_sound)
open CentralPairSidePairTop (outwardCheck outward_sound)
open TwoLowerSideTop (coordinates physicalPoint)
open Pentagon (labelsOK labelsOK_sound)

structure CoordinateLeaf where
  stage : Stage
  terminal : ℕ

def CoordinateLeaf.check (scope : Scope) (b : Box) (tb : List SFact) (l : CoordinateLeaf) : Bool :=
  l.stage.check scope b tb &&
    l.stage.coordinate.factors[l.terminal]?.any (fun p => emptyBox p.polynomial l.stage.coordinate.final)

theorem CoordinateLeaf.check_of_parts {scope : Scope} {b : Box} {tb : List SFact} {l : CoordinateLeaf}
    (hs : l.stage.check scope b tb = true)
    (hc : l.stage.coordinate.factors[l.terminal]?.any (fun p => emptyBox p.polynomial l.stage.coordinate.final) = true) :
    l.check scope b tb = true := by
  simp [check,hs,hc]

theorem CoordinateLeaf.sound {scope : Scope} {h c d f : ℝ} {Y Z P Q R : Point}
    (S : Setting scope h c d f Y Z P Q R) {b : Box} {tb : List SFact}
    (hb : b.Holds (tableCoordinates scope.hasLower (coordinates h c d f Y Z P Q R)))
    (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) tb)
    {l : CoordinateLeaf} (hc : l.check scope b tb = true) : False := by
  simp only [check,Bool.and_eq_true] at hc
  have final := Stage.sound S hb ht hc.1
  rcases hFactor : l.stage.coordinate.factors[l.terminal]? with _ | f
  · simp [hFactor] at hc
  rcases hSign : replaySigns scope b tb l.stage.signs with _ | tf
  · simp [Stage.check,hSign] at hc
  have hs := hc.1
  simp only [Stage.check,hSign,Bool.and_eq_true] at hs
  have htf := replaySigns_sound S.toFrame.domain hb ht hSign
  have area := S.area_records hb htf hs.1
  simp only [CoordinateStage.check,Bool.and_eq_true,List.all_eq_true] at hs
  have factor := CoordinateFactor.sound S htf area hb (hs.2.1 f (List.mem_of_getElem? hFactor))
  exact emptyBox_sound (by simpa [hFactor] using hc.2) final factor

inductive WeightedTerminal
  | lift (p : LiftedTerminal)
  | unit (p : UnitTerminal)

structure WeightedLeaf where
  signs : List SignStep
  area : AreaStage
  terminal : WeightedTerminal

def WeightedLeaf.check (scope : Scope) (b : Box) (tb : List SFact) (l : WeightedLeaf) : Bool :=
  (replaySigns scope b tb l.signs).any fun tf =>
    l.area.check scope b tf && match l.terminal with
    | .lift t => t.check scope b tf l.area.records
    | .unit t => scope == .bittt && t.check b tf l.area.records

theorem WeightedLeaf.check_of_parts {scope : Scope} {b : Box} {tb tf : List SFact} {l : WeightedLeaf}
    (hs : replaySigns scope b tb l.signs = some tf) (ha : l.area.check scope b tf = true)
    (hc : (match l.terminal with
      | .lift t => t.check scope b tf l.area.records
      | .unit t => scope == .bittt && t.check b tf l.area.records) = true) : l.check scope b tb = true := by
  simp [check,hs,ha,hc]

theorem WeightedLeaf.sound {scope : Scope} {h c d f : ℝ} {Y Z P Q R : Point}
    (S : Setting scope h c d f Y Z P Q R) {b : Box} {tb : List SFact}
    (hb : b.Holds (tableCoordinates scope.hasLower (coordinates h c d f Y Z P Q R)))
    (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) tb)
    {l : WeightedLeaf} (hc : l.check scope b tb = true) : False := by
  rcases he : replaySigns scope b tb l.signs with _ | tf
  · simp [check,he] at hc
  simp only [check,he,Option.any_some,Bool.and_eq_true] at hc
  have htf := replaySigns_sound S.toFrame.domain hb ht he
  have area := S.area_records hb htf hc.1
  rcases hterm : l.terminal with t | t
  · exact t.sound S hb htf area (by simpa only [hterm] using hc.2)
  · have hh : scope = .bittt ∧ t.check b tf l.area.records = true := by
      simpa only [hterm,Bool.and_eq_true,beq_iff_eq] using hc.2
    obtain ⟨rfl,check⟩ := hh
    exact t.sound S hb htf area check

inductive Branch
  | sign (t : Bracket) (negative positive : Branch)
  | coordinate (i : ℕ) (atValue : ℚ) (below above : Branch)
  | refine (stage : Stage) (next : Branch)
  | enlarge (box : Box) (next : Branch)
  | geometry (leaf : GeometricLeaf)
  | area (leaf : AreaLeaf)
  | coordinateEnd (leaf : CoordinateLeaf)
  | weighted (leaf : WeightedLeaf)

def Branch.check (scope : Scope) (box : Box) (tb : List SFact) : Branch → Bool
  | .sign t m p =>
    labelsOK [t.1,t.2.1,t.2.2] && m.check scope box (t.fact false::tb) && p.check scope box (t.fact true::tb)
  | .coordinate i v lo hi =>
    lo.check scope ((⟨i,false,v⟩ : CoordinateBound).result box) tb &&
      hi.check scope ((⟨i,true,v⟩ : CoordinateBound).result box) tb
  | .refine st next => st.check scope box tb && next.check scope st.coordinate.final tb
  | .enlarge wider next => outwardCheck box wider && next.check scope wider tb
  | .geometry l => l.check scope box tb
  | .area l => l.check scope box tb
  | .coordinateEnd l => l.check scope box tb
  | .weighted l => l.check scope box tb

theorem Branch.check_at_box {scope : Scope} {b : Branch} {tb : List SFact}
    {old updated : Box} (h : b.check scope old tb = true) (he : old = updated) :
    b.check scope updated tb = true :=
  he ▸ h

theorem Branch.sound {scope : Scope} {h c d f : ℝ} {Y Z P Q R : Point}
    (S : Setting scope h c d f Y Z P Q R) {box : Box} {tb : List SFact}
    (hb : box.Holds (tableCoordinates scope.hasLower (coordinates h c d f Y Z P Q R)))
    (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) tb)
    {branch : Branch} (hc : branch.check scope box tb = true) : False := by
  let x := tableCoordinates scope.hasLower (coordinates h c d f Y Z P Q R)
  let V := physicalPoint (coordinates h c d f Y Z P Q R)
  induction branch generalizing box tb with
  | sign t m p ihm ihp =>
    rcases t with ⟨a,b,c⟩
    simp only [check,Bool.and_eq_true] at hc
    obtain ⟨hl,hn⟩ := labelsOK_sound hc.1.1
    simp [List.nodup_cons] at hn
    have nz := S.toFrame.domain.nonzero (hl a (by simp)) (hl b (by simp)) (hl c (by simp)) hn.1.1 hn.2 hn.1.2
    have hs {sg : Bool} (hq : OrientHolds sg (sarea (V a) (V b) (V c))) :
        AllHold (SFact.Holds V) (Bracket.fact (a,b,c) sg::tb) := by
      intro t hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact Bracket.fact_intro _ sg hq
      · exact ht t hm
    rcases lt_or_gt_of_ne nz with h | h
    · exact ihm hb (hs (sg := false) h) hc.1.2
    · exact ihp hb (hs (sg := true) h) hc.2
  | coordinate i v lo hi ihl ihh =>
    simp only [check,Bool.and_eq_true] at hc
    rcases le_total (x i) (v : ℝ) with low | high
    · exact ihl (CoordinateBound.result_sound hb (u := ⟨i,false,v⟩) low) ht hc.1
    · exact ihh (CoordinateBound.result_sound hb (u := ⟨i,true,v⟩) high) ht hc.2
  | refine st next ih =>
    simp only [check,Bool.and_eq_true] at hc
    exact ih (Stage.sound S hb ht hc.1) ht hc.2
  | enlarge wider next ih =>
    simp only [check,Bool.and_eq_true] at hc
    exact ih (outward_sound hb hc.1) ht hc.2
  | geometry l => exact GeometricLeaf.sound S hb ht hc
  | area l => exact AreaLeaf.sound S hb ht hc
  | coordinateEnd l => exact CoordinateLeaf.sound S hb ht hc
  | weighted l => exact WeightedLeaf.sound S hb ht hc

end Heilbronn.Ten.OneCorner.TopTriple
