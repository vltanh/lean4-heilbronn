module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmmpmm

/-! The scalar contradiction of the BC/FS route BoundsRppmmmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmpmmp

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index polarity
  BaryTest scalarBox scalarBox_sound)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.QuadrilateralHull (quadArea)
open OneCorner.CentralPairThreeCaps (Combination)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open UpperSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((288756353987/6275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-476688473453/7843750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-4052599554837/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((15777944081/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-4459594155207/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1656783837053/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-159241949/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-7882349307/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((3882503503183/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb9
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
  exact ht15

def seeds : List Endpoint := [⟨469, false, (8150874617/12600200000)⟩, ⟨139, false, (3324209237057/5020000000000)⟩, ⟨137, false, (150143096277579/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51962585317/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨78, false, (33131449/50200000)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (163577926042621/251000000000000)⟩, ⟨37, false, (41988377437/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6582850661/7875125000)⟩, ⟨25, false, (21561102565533/31375000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539877/1000000)⟩, ⟨245, true, (11038414683/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (87658891639161/251000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,6,9) false (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (3324209237057/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((3324209237057/5020000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (150143096277579/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((150143096277579/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51962585317/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51962585317/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (163577926042621/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((163577926042621/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (41988377437/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((41988377437/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (6582850661/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((6582850661/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (21561102565533/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((21561102565533/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (539877/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-539877/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (11038414683/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-11038414683/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (87658891639161/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-87658891639161/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 7 9 2 5 1 6
def clause : Clause := [[(-1,[125, 679]), (1,[156, 279]), (-1,[126, 579]), (-1,[256, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.2
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 35, 26], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [72, 61, 70, 67, 20], ⟨13, true, (21301/200000)⟩⟩, ⟨.polynomial 2, [73, 59, 72, 66, 19], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [69, 57, 67, 62, 14], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [75, 45, 2, 57, 22], ⟨123, true, (2819/25000)⟩⟩, ⟨.polynomial 5, [76, 42, 71, 54, 13], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 6, [48, 41, 47, 44, 9], ⟨347, true, (2259/20000)⟩⟩, ⟨.polynomial 7, [48, 41, 0, 43, 9], ⟨346, true, (125457/1000000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (125457/1000000)⟩, ⟨347, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (2819/25000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (21301/200000)⟩, ⟨347, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 52, 66, 60, 27], ⟨357, true, (32919/250000)⟩⟩, ⟨.polynomial 9, [78, 50, 71, 4, 16], ⟨13, true, (109529/1000000)⟩⟩, ⟨.polynomial 10, [0, 33, 66, 49, 11], ⟨15, true, (112849/1000000)⟩⟩, ⟨.polynomial 11, [6, 37, 58, 46, 15], ⟨127, true, (91907/500000)⟩⟩, ⟨.polynomial 12, [51, 38, 47, 43, 16], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 13, [78, 39, 74, 48, 12], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 14, [8, 42, 71, 54, 27], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 15, [2, 86, 50, 85, 6, 84, 18], ⟨27, true, (22953/200000)⟩⟩]
def state1 : List Endpoint := [⟨27, true, (22953/200000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (91907/500000)⟩, ⟨15, true, (112849/1000000)⟩, ⟨13, true, (109529/1000000)⟩, ⟨357, true, (32919/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [64, 81, 45, 87, 60, 83, 33], ⟨247, true, (20539/200000)⟩⟩, ⟨.polynomial 17, [39, 11, 51, 74, 8, 71, 27], ⟨356, true, (130043/1000000)⟩⟩, ⟨.polynomial 18, [54, 1, 52, 65, 53, 64, 27], ⟨167, true, (129859/1000000)⟩⟩, ⟨.polynomial 19, [82, 62, 47, 87, 76, 65, 32], ⟨256, true, (131659/1000000)⟩⟩, ⟨.polynomial 20, [87, 64, 62, 4, 83, 70, 37], ⟨247, true, (35509/250000)⟩⟩, ⟨.polynomial 21, [80, 53, 75, 12, 78, 55, 37], ⟨568, true, (154147/1000000)⟩⟩, ⟨.polynomial 22, [74, 48, 66, 63, 72, 53, 29], ⟨357, true, (142553/1000000)⟩⟩, ⟨.polynomial 23, [94, 53, 89, 69, 93, 15, 31], ⟨46, true, (28737/200000)⟩⟩]
def state2 : List Endpoint := [⟨46, true, (28737/200000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨568, true, (154147/1000000)⟩, ⟨247, true, (35509/250000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨167, true, (129859/1000000)⟩, ⟨356, true, (130043/1000000)⟩, ⟨247, true, (20539/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [66, 5, 55, 58, 65, 46, 27], ⟨467, true, (105039/1000000)⟩⟩, ⟨.polynomial 25, [9, 83, 69], ⟨25, true, (60153/200000)⟩⟩, ⟨.polynomial 26, [22, 81, 60], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 27, [88, 13, 53], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 28, [4, 82, 53], ⟨48, true, (65937/200000)⟩⟩, ⟨.polynomial 29, [80, 75, 21], ⟨234, true, (311457/1000000)⟩⟩, ⟨.polynomial 30, [81, 10, 12], ⟨235, true, (177351/500000)⟩⟩, ⟨.polynomial 31, [11, 74, 9], ⟨258, true, (189403/500000)⟩⟩]
def state3 : List Endpoint := [⟨258, true, (189403/500000)⟩, ⟨235, true, (177351/500000)⟩, ⟨234, true, (311457/1000000)⟩, ⟨48, true, (65937/200000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨25, true, (60153/200000)⟩, ⟨467, true, (105039/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [35, 14, 68], ⟨156, false, (163363/250000)⟩⟩, ⟨.polynomial 33, [69, 67, 14], ⟨137, true, (315859/1000000)⟩⟩, ⟨.polynomial 34, [60, 9, 15], ⟨146, true, (163949/500000)⟩⟩, ⟨.polynomial 35, [22, 57, 16], ⟨156, true, (335809/1000000)⟩⟩, ⟨.polynomial 36, [6], ⟨123, true, (311457/1000000)⟩⟩, ⟨.polynomial 37, [26], ⟨13, true, (112849/1000000)⟩⟩, ⟨.polynomial 38, [77], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [58, 83, 97, 23, 110, 56], ⟨37, false, (156669/250000)⟩⟩]
def state4 : List Endpoint := [⟨37, false, (156669/250000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (112849/1000000)⟩, ⟨123, true, (311457/1000000)⟩, ⟨156, true, (335809/1000000)⟩, ⟨146, true, (163949/500000)⟩, ⟨137, true, (315859/1000000)⟩, ⟨156, false, (163363/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨37, false, (156669/250000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (112849/1000000)⟩, ⟨123, true, (311457/1000000)⟩, ⟨156, true, (335809/1000000)⟩, ⟨146, true, (163949/500000)⟩, ⟨137, true, (315859/1000000)⟩, ⟨156, false, (163363/250000)⟩, ⟨258, true, (189403/500000)⟩, ⟨235, true, (177351/500000)⟩, ⟨234, true, (311457/1000000)⟩, ⟨48, true, (65937/200000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨25, true, (60153/200000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨247, true, (35509/250000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨167, true, (129859/1000000)⟩, ⟨356, true, (130043/1000000)⟩, ⟨27, true, (22953/200000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (91907/500000)⟩, ⟨346, true, (125457/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨469, false, (8150874617/12600200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51962585317/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (163577926042621/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (21561102565533/31375000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539877/1000000)⟩, ⟨245, true, (11038414683/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 22, 24, 25, 27, 28, 32, 34, 36, 37, 40, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 57, 59, 60, 61, 63, 64, 66, 67, 68, 69, 71, 73, 74, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 94, 95, 96, 97, 98, 99, 101, 103, 106, 108, 109, 111] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [42, 60, 70, 20, 27, 36], ⟨78, false, (62529/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [43, 61, 71, 21, 12, 62, 50], ⟨478, true, (75101/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [44, 62, 72, 22, 71, 10], ⟨578, true, (145183/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [3, 56, 70, 29, 76, 61, 53], ⟨456, true, (125129/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [4, 57, 71, 30, 15, 60, 2], ⟨468, true, (34387/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [5, 58, 72, 31, 74, 26, 2], ⟨568, true, (194027/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [46, 56, 76, 78, 81, 68, 23], ⟨267, true, (24629/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [43, 1, 73, 78, 84, 16, 72], ⟨236, true, (120767/1000000)⟩⟩]
def state5 : List Endpoint := [⟨236, true, (120767/1000000)⟩, ⟨267, true, (24629/250000)⟩, ⟨568, true, (194027/1000000)⟩, ⟨468, true, (34387/250000)⟩, ⟨456, true, (125129/1000000)⟩, ⟨578, true, (145183/1000000)⟩, ⟨478, true, (75101/500000)⟩, ⟨78, false, (62529/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [43, 32, 70, 0, 84, 10, 20], ⟨16, true, (32909/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [44, 33, 71, 1, 29, 22, 81], ⟨67, true, (124789/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [42, 5, 69, 72, 24, 83, 79], ⟨56, true, (171007/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [43, 6, 70, 73, 71, 61, 8], ⟨567, true, (100353/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [43, 34, 35, 72, 22, 70, 69], ⟨347, true, (213571/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [44, 35, 36, 73, 75, 9, 18], ⟨467, true, (63323/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [44, 61, 20, 1, 17, 77], ⟨127, true, (569/2500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [45, 62, 21, 2, 45], ⟨137, false, (142481/250000)⟩⟩]
def state6 : List Endpoint := [⟨137, false, (142481/250000)⟩, ⟨127, true, (569/2500)⟩, ⟨467, true, (63323/500000)⟩, ⟨347, true, (213571/1000000)⟩, ⟨567, true, (100353/1000000)⟩, ⟨56, true, (171007/500000)⟩, ⟨67, true, (124789/1000000)⟩, ⟨16, true, (32909/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [46, 63, 22, 3, 71, 67], ⟨157, true, (118143/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [46, 21, 71, 36, 47, 68], ⟨146, false, (640347/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [47, 1, 24, 33, 95, 32, 94], ⟨27, true, (167871/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [3, 37, 72, 73, 76, 6], ⟨346, true, (148097/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [4, 38, 73, 74, 75, 35], ⟨356, true, (34127/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 39, 7, 68, 69, 66, 65], ⟨579, true, (120013/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [50, 65, 68, 8, 34, 13, 90], ⟨17, true, (15839/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [30, 41, 11, 6, 81, 80, 3], ⟨347, true, (53891/250000)⟩⟩]
def state7 : List Endpoint := [⟨347, true, (53891/250000)⟩, ⟨17, true, (15839/125000)⟩, ⟨579, true, (120013/1000000)⟩, ⟨356, true, (34127/250000)⟩, ⟨346, true, (148097/1000000)⟩, ⟨27, true, (167871/1000000)⟩, ⟨146, false, (640347/1000000)⟩, ⟨157, true, (118143/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨347, true, (53891/250000)⟩, ⟨17, true, (15839/125000)⟩, ⟨579, true, (120013/1000000)⟩, ⟨356, true, (34127/250000)⟩, ⟨27, true, (167871/1000000)⟩, ⟨157, true, (118143/1000000)⟩, ⟨127, true, (569/2500)⟩, ⟨467, true, (63323/500000)⟩, ⟨567, true, (100353/1000000)⟩, ⟨56, true, (171007/500000)⟩, ⟨67, true, (124789/1000000)⟩, ⟨236, true, (120767/1000000)⟩, ⟨267, true, (24629/250000)⟩, ⟨568, true, (194027/1000000)⟩, ⟨468, true, (34387/250000)⟩, ⟨456, true, (125129/1000000)⟩, ⟨78, false, (62529/100000)⟩, ⟨345, false, (153/500)⟩, ⟨123, true, (311457/1000000)⟩, ⟨137, true, (315859/1000000)⟩, ⟨247, true, (35509/250000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51962585317/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (21561102565533/31375000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539877/1000000)⟩, ⟨245, true, (11038414683/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 7, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 23, 25, 27, 30, 40, 41, 45, 49, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 100, 101] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [4, 59, 51], ⟨25, true, (353871/1000000)⟩⟩, ⟨.polynomial 40, [61, 2, 40], ⟨14, true, (39089/125000)⟩⟩, ⟨.polynomial 41, [13, 23, 5], ⟨235, true, (194467/500000)⟩⟩, ⟨.polynomial 42, [14, 15, 48], ⟨237, true, (312283/1000000)⟩⟩, ⟨.polynomial 0, [29, 4, 43], ⟨137, false, (567931/1000000)⟩⟩, ⟨.polynomial 43, [13, 7, 42], ⟨569, true, (156683/500000)⟩⟩, ⟨.polynomial 3, [68, 62, 29, 15, 37], ⟨36, true, (27891/250000)⟩⟩, ⟨.polynomial 5, [71, 29, 69, 62, 36], ⟨38, true, (97783/1000000)⟩⟩]
def state8 : List Endpoint := [⟨38, true, (97783/1000000)⟩, ⟨36, true, (27891/250000)⟩, ⟨569, true, (156683/500000)⟩, ⟨137, false, (567931/1000000)⟩, ⟨237, true, (312283/1000000)⟩, ⟨235, true, (194467/500000)⟩, ⟨14, true, (39089/125000)⟩, ⟨25, true, (353871/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 7, [57, 53, 8, 54, 3], ⟨346, true, (148943/1000000)⟩⟩, ⟨.polynomial 8, [71, 60, 68, 6, 45], ⟨357, true, (73277/500000)⟩⟩, ⟨.polynomial 9, [73, 59, 8, 28, 38], ⟨13, true, (46189/250000)⟩⟩, ⟨.polynomial 44, [0, 50, 9, 30, 36], ⟨17, true, (66147/500000)⟩⟩, ⟨.polynomial 14, [4, 53, 70, 60, 45], ⟨358, true, (97791/1000000)⟩⟩, ⟨.polynomial 17, [21, 5, 58, 71, 3, 69, 29], ⟨356, true, (140709/1000000)⟩⟩, ⟨.polynomial 18, [60, 34, 59, 67, 33, 66, 44], ⟨167, true, (140597/1000000)⟩⟩, ⟨.polynomial 45, [14, 34, 66, 4, 74, 33, 39], ⟨27, true, (180173/1000000)⟩⟩]
def state9 : List Endpoint := [⟨27, true, (180173/1000000)⟩, ⟨167, true, (140597/1000000)⟩, ⟨356, true, (140709/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨17, true, (66147/500000)⟩, ⟨13, true, (46189/250000)⟩, ⟨357, true, (73277/500000)⟩, ⟨346, true, (148943/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 46, [70, 62, 31, 34, 68, 63, 41], ⟨256, true, (136691/1000000)⟩⟩, ⟨.polynomial 47, [71, 36, 59, 35, 68, 66, 41], ⟨247, true, (169823/1000000)⟩⟩, ⟨.polynomial 22, [15, 57, 69, 67, 14, 61, 46], ⟨357, true, (158907/1000000)⟩⟩, ⟨.polynomial 23, [83, 34, 81, 71, 18, 10, 48], ⟨46, true, (34233/200000)⟩⟩, ⟨.polynomial 48, [84, 33, 17, 76, 19, 64, 55], ⟨268, true, (49701/500000)⟩⟩, ⟨.polynomial 25, [5, 80, 72], ⟨25, true, (366173/1000000)⟩⟩, ⟨.polynomial 49, [57, 81, 3], ⟨37, false, (156147/250000)⟩⟩, ⟨.polynomial 26, [16, 33, 68], ⟨37, true, (329353/1000000)⟩⟩]
def state10 : List Endpoint := [⟨37, true, (329353/1000000)⟩, ⟨37, false, (156147/250000)⟩, ⟨25, true, (366173/1000000)⟩, ⟨268, true, (49701/500000)⟩, ⟨46, true, (34233/200000)⟩, ⟨357, true, (158907/1000000)⟩, ⟨247, true, (169823/1000000)⟩, ⟨256, true, (136691/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 27, [84, 12, 63], ⟨14, true, (159147/500000)⟩⟩, ⟨.polynomial 28, [5, 81, 39], ⟨48, true, (401713/1000000)⟩⟩, ⟨.polynomial 29, [37, 78, 17], ⟨234, true, (36271/100000)⟩⟩, ⟨.polynomial 50, [79, 6, 41], ⟨248, true, (6599/20000)⟩⟩, ⟨.polynomial 31, [11, 7, 41], ⟨258, true, (10753/25000)⟩⟩, ⟨.polynomial 33, [75, 74, 14], ⟨137, true, (326597/1000000)⟩⟩, ⟨.polynomial 34, [69, 37, 15], ⟨146, true, (360243/1000000)⟩⟩, ⟨.polynomial 35, [36, 39, 16], ⟨156, true, (359093/1000000)⟩⟩]
def state11 : List Endpoint := [⟨156, true, (359093/1000000)⟩, ⟨146, true, (360243/1000000)⟩, ⟨137, true, (326597/1000000)⟩, ⟨258, true, (10753/25000)⟩, ⟨248, true, (6599/20000)⟩, ⟨234, true, (36271/100000)⟩, ⟨48, true, (401713/1000000)⟩, ⟨14, true, (159147/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 36, [5], ⟨123, true, (36271/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [69, 84, 92, 17, 7, 5, 74], ⟨478, true, (41711/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [70, 85, 93, 18, 92, 5], ⟨578, true, (152127/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [70, 16, 94, 11, 27, 66], ⟨78, false, (153553/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [13, 81, 46, 29, 97, 86, 78], ⟨456, true, (126789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [14, 82, 47, 30, 11, 85, 3], ⟨468, true, (38039/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [15, 83, 48, 31, 96, 25, 3], ⟨568, true, (19627/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [72, 1, 95, 19, 103, 12, 94], ⟨236, true, (126311/1000000)⟩⟩]
def state12 : List Endpoint := [⟨236, true, (126311/1000000)⟩, ⟨568, true, (19627/100000)⟩, ⟨468, true, (38039/250000)⟩, ⟨456, true, (126789/1000000)⟩, ⟨78, false, (153553/250000)⟩, ⟨578, true, (152127/1000000)⟩, ⟨478, true, (41711/250000)⟩, ⟨123, true, (36271/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨236, true, (126311/1000000)⟩, ⟨568, true, (19627/100000)⟩, ⟨468, true, (38039/250000)⟩, ⟨456, true, (126789/1000000)⟩, ⟨78, false, (153553/250000)⟩, ⟨123, true, (36271/100000)⟩, ⟨156, true, (359093/1000000)⟩, ⟨146, true, (360243/1000000)⟩, ⟨137, true, (326597/1000000)⟩, ⟨234, true, (36271/100000)⟩, ⟨14, true, (159147/500000)⟩, ⟨37, true, (329353/1000000)⟩, ⟨25, true, (366173/1000000)⟩, ⟨268, true, (49701/500000)⟩, ⟨357, true, (158907/1000000)⟩, ⟨247, true, (169823/1000000)⟩, ⟨256, true, (136691/1000000)⟩, ⟨27, true, (180173/1000000)⟩, ⟨167, true, (140597/1000000)⟩, ⟨356, true, (140709/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨13, true, (46189/250000)⟩, ⟨346, true, (148943/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨569, true, (156683/500000)⟩, ⟨157, true, (118143/1000000)⟩, ⟨127, true, (569/2500)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51962585317/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (21561102565533/31375000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539877/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 7, 8, 9, 10, 13, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 34, 45, 46, 57, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [34, 22, 56, 0, 17, 11, 63], ⟨67, true, (145977/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [35, 23, 57, 1, 56, 15, 47], ⟨567, true, (102287/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [33, 4, 15, 58, 14, 66, 63], ⟨56, true, (14303/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [33, 28, 29, 58, 12, 57, 56], ⟨347, true, (13881/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [34, 29, 30, 59, 60, 7, 11], ⟨467, true, (132457/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [34, 48, 13, 1, 26, 15], ⟨17, true, (27641/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [35, 49, 14, 2, 11, 63], ⟨127, true, (59913/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [36, 50, 15, 3, 36], ⟨137, false, (561399/1000000)⟩⟩]
def state13 : List Endpoint := [⟨137, false, (561399/1000000)⟩, ⟨127, true, (59913/250000)⟩, ⟨17, true, (27641/200000)⟩, ⟨467, true, (132457/1000000)⟩, ⟨347, true, (13881/62500)⟩, ⟨56, true, (14303/40000)⟩, ⟨567, true, (102287/1000000)⟩, ⟨67, true, (145977/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [37, 51, 16, 4, 59, 55], ⟨157, true, (119657/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [37, 15, 59, 28, 76, 21, 75], ⟨26, true, (1906/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [38, 16, 60, 29, 39, 57], ⟨146, false, (629681/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [39, 2, 19, 25, 78, 23, 77], ⟨27, true, (194789/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 30, 61, 62, 65, 8], ⟨346, true, (75879/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 31, 62, 63, 64, 27], ⟨356, true, (14129/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 32, 9, 57, 58, 56, 38], ⟨579, true, (62773/500000)⟩⟩, ⟨.polynomial 39, [3, 77, 70], ⟨25, true, (380789/1000000)⟩⟩]
def state14 : List Endpoint := [⟨25, true, (380789/1000000)⟩, ⟨579, true, (62773/500000)⟩, ⟨356, true, (14129/100000)⟩, ⟨346, true, (75879/500000)⟩, ⟨27, true, (194789/1000000)⟩, ⟨146, false, (629681/1000000)⟩, ⟨26, true, (1906/15625)⟩, ⟨157, true, (119657/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 40, [79, 10, 59], ⟨14, true, (64841/200000)⟩⟩, ⟨.polynomial 51, [17, 73, 4], ⟨234, true, (371069/1000000)⟩⟩, ⟨.polynomial 41, [18, 34, 4], ⟨235, true, (101073/250000)⟩⟩, ⟨.polynomial 52, [62, 14, 37], ⟨146, true, (183027/500000)⟩⟩, ⟨.polynomial 43, [18, 5, 61], ⟨569, true, (320833/1000000)⟩⟩, ⟨.polynomial 3, [86, 80, 44, 18, 56], ⟨36, true, (14191/125000)⟩⟩, ⟨.polynomial 5, [89, 42, 87, 80, 55], ⟨38, true, (1528/15625)⟩⟩, ⟨.polynomial 53, [7, 77, 87, 4, 62], ⟨245, true, (45587/250000)⟩⟩]
def state15 : List Endpoint := [⟨245, true, (45587/250000)⟩, ⟨38, true, (1528/15625)⟩, ⟨36, true, (14191/125000)⟩, ⟨569, true, (320833/1000000)⟩, ⟨146, true, (183027/500000)⟩, ⟨235, true, (101073/250000)⟩, ⟨234, true, (371069/1000000)⟩, ⟨14, true, (64841/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 9, [90, 77, 7, 29, 56], ⟨13, true, (103899/500000)⟩⟩, ⟨.polynomial 44, [0, 68, 8, 33, 54], ⟨17, true, (35713/250000)⟩⟩, ⟨.polynomial 54, [31, 6, 83, 76, 55], ⟨126, true, (208763/1000000)⟩⟩, ⟨.polynomial 14, [4, 72, 88, 79, 64], ⟨358, true, (1528/15625)⟩⟩, ⟨.polynomial 17, [26, 5, 77, 89, 42, 87, 32], ⟨356, true, (145427/1000000)⟩⟩, ⟨.polynomial 18, [79, 44, 78, 86, 37, 85, 63], ⟨167, true, (5841/40000)⟩⟩, ⟨.polynomial 45, [14, 38, 85, 5, 92, 35, 58], ⟨27, true, (101211/500000)⟩⟩, ⟨.polynomial 46, [7, 81, 34, 36, 87, 82, 60], ⟨256, true, (36363/250000)⟩⟩]
def state16 : List Endpoint := [⟨256, true, (36363/250000)⟩, ⟨27, true, (101211/500000)⟩, ⟨167, true, (5841/40000)⟩, ⟨356, true, (145427/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨126, true, (208763/1000000)⟩, ⟨17, true, (35713/250000)⟩, ⟨13, true, (103899/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨256, true, (36363/250000)⟩, ⟨27, true, (101211/500000)⟩, ⟨167, true, (5841/40000)⟩, ⟨356, true, (145427/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨126, true, (208763/1000000)⟩, ⟨17, true, (35713/250000)⟩, ⟨13, true, (103899/500000)⟩, ⟨245, true, (45587/250000)⟩, ⟨38, true, (1528/15625)⟩, ⟨36, true, (14191/125000)⟩, ⟨569, true, (320833/1000000)⟩, ⟨235, true, (101073/250000)⟩, ⟨234, true, (371069/1000000)⟩, ⟨25, true, (380789/1000000)⟩, ⟨346, true, (75879/500000)⟩, ⟨26, true, (1906/15625)⟩, ⟨157, true, (119657/1000000)⟩, ⟨127, true, (59913/250000)⟩, ⟨467, true, (132457/1000000)⟩, ⟨567, true, (102287/1000000)⟩, ⟨67, true, (145977/1000000)⟩, ⟨236, true, (126311/1000000)⟩, ⟨568, true, (19627/100000)⟩, ⟨468, true, (38039/250000)⟩, ⟨456, true, (126789/1000000)⟩, ⟨123, true, (36271/100000)⟩, ⟨137, true, (326597/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51962585317/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (21561102565533/31375000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539877/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 19, 22, 23, 25, 27, 30, 31, 32, 33, 34, 35, 37, 40, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 47, [8, 27, 46, 26, 55, 53, 29], ⟨247, true, (180067/1000000)⟩⟩, ⟨.polynomial 55, [57, 28, 20, 27, 0, 51, 31], ⟨267, true, (27143/250000)⟩⟩, ⟨.polynomial 23, [69, 27, 67, 58, 16, 17, 36], ⟨46, true, (89059/500000)⟩⟩, ⟨.polynomial 56, [16, 20, 56, 58, 29, 49, 36], ⟨357, true, (162779/1000000)⟩⟩, ⟨.polynomial 57, [8, 25, 65, 53, 13, 24, 43], ⟨678, true, (20267/200000)⟩⟩, ⟨.polynomial 48, [72, 28, 17, 64, 19, 53, 44], ⟨268, true, (833/8000)⟩⟩, ⟨.polynomial 25, [7, 68, 61], ⟨25, true, (194211/500000)⟩⟩, ⟨.polynomial 49, [46, 69, 3], ⟨37, false, (155179/250000)⟩⟩]
def state17 : List Endpoint := [⟨37, false, (155179/250000)⟩, ⟨25, true, (194211/500000)⟩, ⟨268, true, (833/8000)⟩, ⟨678, true, (20267/200000)⟩, ⟨357, true, (162779/1000000)⟩, ⟨46, true, (89059/500000)⟩, ⟨267, true, (27143/250000)⟩, ⟨247, true, (180067/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 26, [18, 29, 57], ⟨37, true, (70501/200000)⟩⟩, ⟨.polynomial 27, [72, 15, 52], ⟨14, true, (82213/250000)⟩⟩, ⟨.polynomial 28, [7, 69, 34], ⟨48, true, (211637/500000)⟩⟩, ⟨.polynomial 58, [33, 9, 60], ⟨237, true, (327883/1000000)⟩⟩, ⟨.polynomial 50, [68, 6, 36], ⟨248, true, (349281/1000000)⟩⟩, ⟨.polynomial 31, [13, 7, 36], ⟨258, true, (445847/1000000)⟩⟩, ⟨.polynomial 33, [64, 63, 16], ⟨137, true, (13281/40000)⟩⟩, ⟨.polynomial 34, [58, 34, 17], ⟨146, true, (185741/500000)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (185741/500000)⟩, ⟨137, true, (13281/40000)⟩, ⟨258, true, (445847/1000000)⟩, ⟨248, true, (349281/1000000)⟩, ⟨237, true, (327883/1000000)⟩, ⟨48, true, (211637/500000)⟩, ⟨14, true, (82213/250000)⟩, ⟨37, true, (70501/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 35, [33, 36, 18], ⟨156, true, (367969/1000000)⟩⟩, ⟨.polynomial 36, [30], ⟨123, true, (371069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [58, 73, 80, 19, 7, 5, 63], ⟨478, true, (86189/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [59, 74, 81, 20, 80, 5], ⟨578, true, (9641/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [59, 16, 82, 11, 29, 56], ⟨78, false, (610339/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [13, 70, 42, 31, 85, 75, 67], ⟨456, true, (64021/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [14, 71, 43, 32, 11, 74, 3], ⟨468, true, (78501/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [15, 72, 44, 33, 84, 27, 3], ⟨568, true, (197447/1000000)⟩⟩]
def state19 : List Endpoint := [⟨568, true, (197447/1000000)⟩, ⟨468, true, (78501/500000)⟩, ⟨456, true, (64021/500000)⟩, ⟨78, false, (610339/1000000)⟩, ⟨578, true, (9641/62500)⟩, ⟨478, true, (86189/500000)⟩, ⟨123, true, (371069/1000000)⟩, ⟨156, true, (367969/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [62, 67, 30, 87, 40, 80, 29], ⟨267, true, (110877/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 20, 84, 46, 92, 13, 83], ⟨236, true, (12879/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [61, 41, 82, 0, 27, 17, 89], ⟨67, true, (154727/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [62, 42, 83, 1, 82, 23, 73], ⟨567, true, (6427/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [60, 5, 22, 84, 21, 92, 89], ⟨56, true, (90877/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [60, 46, 47, 84, 42, 83, 82], ⟨347, true, (223747/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [61, 47, 48, 85, 86, 8, 14], ⟨467, true, (67291/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [61, 74, 16, 1, 38, 21], ⟨17, true, (7331/50000)⟩⟩]
def state20 : List Endpoint := [⟨17, true, (7331/50000)⟩, ⟨467, true, (67291/500000)⟩, ⟨347, true, (223747/1000000)⟩, ⟨56, true, (90877/250000)⟩, ⟨567, true, (6427/62500)⟩, ⟨67, true, (154727/1000000)⟩, ⟨236, true, (12879/100000)⟩, ⟨267, true, (110877/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨17, true, (7331/50000)⟩, ⟨467, true, (67291/500000)⟩, ⟨347, true, (223747/1000000)⟩, ⟨56, true, (90877/250000)⟩, ⟨567, true, (6427/62500)⟩, ⟨67, true, (154727/1000000)⟩, ⟨236, true, (12879/100000)⟩, ⟨267, true, (110877/1000000)⟩, ⟨568, true, (197447/1000000)⟩, ⟨468, true, (78501/500000)⟩, ⟨456, true, (64021/500000)⟩, ⟨78, false, (610339/1000000)⟩, ⟨123, true, (371069/1000000)⟩, ⟨156, true, (367969/1000000)⟩, ⟨137, true, (13281/40000)⟩, ⟨25, true, (194211/500000)⟩, ⟨357, true, (162779/1000000)⟩, ⟨247, true, (180067/1000000)⟩, ⟨256, true, (36363/250000)⟩, ⟨167, true, (5841/40000)⟩, ⟨356, true, (145427/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨569, true, (320833/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51962585317/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (21561102565533/31375000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539877/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 25, 28, 31, 32, 34, 35, 36, 41, 43, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [26, 39, 14, 2, 12, 53], ⟨127, true, (243883/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [27, 40, 15, 3, 27], ⟨137, false, (139937/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [28, 41, 16, 4, 49, 45], ⟨157, true, (120421/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [28, 16, 49, 23, 66, 18, 65], ⟨26, true, (24869/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [29, 17, 50, 24, 30, 47], ⟨146, false, (624963/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [30, 2, 19, 21, 68, 20, 67], ⟨27, true, (51227/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 25, 51, 52, 55, 8], ⟨346, true, (953/6250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 26, 8, 46, 47, 45, 30], ⟨579, true, (126903/1000000)⟩⟩]
def state21 : List Endpoint := [⟨579, true, (126903/1000000)⟩, ⟨346, true, (953/6250)⟩, ⟨27, true, (51227/250000)⟩, ⟨146, false, (624963/1000000)⟩, ⟨26, true, (24869/200000)⟩, ⟨157, true, (120421/1000000)⟩, ⟨137, false, (139937/250000)⟩, ⟨127, true, (243883/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 39, [2, 66, 59], ⟨25, true, (97727/250000)⟩⟩, ⟨.polynomial 40, [68, 9, 48], ⟨14, true, (16631/50000)⟩⟩, ⟨.polynomial 51, [16, 62, 3], ⟨234, true, (37427/100000)⟩⟩, ⟨.polynomial 41, [17, 29, 31], ⟨235, true, (419669/1000000)⟩⟩, ⟨.polynomial 42, [18, 19, 57], ⟨237, true, (332667/1000000)⟩⟩, ⟨.polynomial 52, [52, 14, 32], ⟨146, true, (373607/1000000)⟩⟩, ⟨.polynomial 43, [18, 6, 51], ⟨569, true, (64547/200000)⟩⟩, ⟨.polynomial 3, [76, 70, 37, 18, 47], ⟨36, true, (114193/1000000)⟩⟩]
def state22 : List Endpoint := [⟨36, true, (114193/1000000)⟩, ⟨569, true, (64547/200000)⟩, ⟨146, true, (373607/1000000)⟩, ⟨237, true, (332667/1000000)⟩, ⟨235, true, (419669/1000000)⟩, ⟨234, true, (37427/100000)⟩, ⟨14, true, (16631/50000)⟩, ⟨25, true, (97727/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 53, [7, 66, 76, 4, 51], ⟨245, true, (47167/250000)⟩⟩, ⟨.polynomial 9, [79, 66, 7, 29, 46], ⟨13, true, (214453/1000000)⟩⟩, ⟨.polynomial 44, [0, 57, 8, 32, 44], ⟨17, true, (74377/500000)⟩⟩, ⟨.polynomial 54, [31, 5, 72, 65, 45], ⟨126, true, (53863/250000)⟩⟩, ⟨.polynomial 17, [24, 42, 65, 77, 36, 75, 31], ⟨356, true, (147027/1000000)⟩⟩, ⟨.polynomial 18, [67, 38, 66, 74, 35, 73, 52], ⟨167, true, (74117/500000)⟩⟩, ⟨.polynomial 45, [13, 36, 73, 4, 80, 34, 47], ⟨27, true, (105103/500000)⟩⟩, ⟨.polynomial 46, [6, 69, 33, 35, 75, 70, 49], ⟨256, true, (73931/500000)⟩⟩]
def state23 : List Endpoint := [⟨256, true, (73931/500000)⟩, ⟨27, true, (105103/500000)⟩, ⟨167, true, (74117/500000)⟩, ⟨356, true, (147027/1000000)⟩, ⟨126, true, (53863/250000)⟩, ⟨17, true, (74377/500000)⟩, ⟨13, true, (214453/1000000)⟩, ⟨245, true, (47167/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 47, [7, 38, 66, 36, 75, 73, 49], ⟨247, true, (92239/500000)⟩⟩, ⟨.polynomial 55, [77, 39, 26, 37, 0, 71, 51], ⟨267, true, (111779/1000000)⟩⟩, ⟨.polynomial 22, [14, 65, 77, 75, 13, 69, 55], ⟨357, true, (165041/1000000)⟩⟩, ⟨.polynomial 23, [90, 37, 88, 79, 18, 20, 57], ⟨46, true, (180687/1000000)⟩⟩, ⟨.polynomial 57, [49, 33, 85, 73, 50, 32, 63], ⟨678, true, (25593/250000)⟩⟩, ⟨.polynomial 48, [92, 37, 17, 84, 20, 73, 64], ⟨268, true, (21391/200000)⟩⟩, ⟨.polynomial 25, [7, 88, 81], ⟨25, true, (198103/500000)⟩⟩, ⟨.polynomial 49, [66, 89, 4], ⟨37, false, (309227/500000)⟩⟩]
def state24 : List Endpoint := [⟨37, false, (309227/500000)⟩, ⟨25, true, (198103/500000)⟩, ⟨268, true, (21391/200000)⟩, ⟨678, true, (25593/250000)⟩, ⟨46, true, (180687/1000000)⟩, ⟨357, true, (165041/1000000)⟩, ⟨267, true, (111779/1000000)⟩, ⟨247, true, (92239/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 26, [16, 37, 77], ⟨37, true, (1131/3125)⟩⟩, ⟨.polynomial 27, [92, 14, 72], ⟨14, true, (167377/500000)⟩⟩, ⟨.polynomial 28, [6, 89, 43], ⟨48, true, (430689/1000000)⟩⟩, ⟨.polynomial 58, [41, 9, 80], ⟨237, true, (333569/1000000)⟩⟩, ⟨.polynomial 50, [88, 6, 45], ⟨248, true, (356957/1000000)⟩⟩, ⟨.polynomial 31, [13, 7, 45], ⟨258, true, (56533/125000)⟩⟩, ⟨.polynomial 33, [84, 83, 16], ⟨137, true, (167117/500000)⟩⟩, ⟨.polynomial 34, [78, 40, 17], ⟨146, true, (46977/125000)⟩⟩]
def state25 : List Endpoint := [⟨146, true, (46977/125000)⟩, ⟨137, true, (167117/500000)⟩, ⟨258, true, (56533/125000)⟩, ⟨248, true, (356957/1000000)⟩, ⟨237, true, (333569/1000000)⟩, ⟨48, true, (430689/1000000)⟩, ⟨14, true, (167377/500000)⟩, ⟨37, true, (1131/3125)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨146, true, (46977/125000)⟩, ⟨137, true, (167117/500000)⟩, ⟨258, true, (56533/125000)⟩, ⟨248, true, (356957/1000000)⟩, ⟨237, true, (333569/1000000)⟩, ⟨48, true, (430689/1000000)⟩, ⟨14, true, (167377/500000)⟩, ⟨37, true, (1131/3125)⟩, ⟨37, false, (309227/500000)⟩, ⟨25, true, (198103/500000)⟩, ⟨268, true, (21391/200000)⟩, ⟨678, true, (25593/250000)⟩, ⟨357, true, (165041/1000000)⟩, ⟨247, true, (92239/500000)⟩, ⟨256, true, (73931/500000)⟩, ⟨27, true, (105103/500000)⟩, ⟨167, true, (74117/500000)⟩, ⟨356, true, (147027/1000000)⟩, ⟨126, true, (53863/250000)⟩, ⟨17, true, (74377/500000)⟩, ⟨13, true, (214453/1000000)⟩, ⟨36, true, (114193/1000000)⟩, ⟨569, true, (64547/200000)⟩, ⟨234, true, (37427/100000)⟩, ⟨346, true, (953/6250)⟩, ⟨26, true, (24869/200000)⟩, ⟨157, true, (120421/1000000)⟩, ⟨127, true, (243883/1000000)⟩, ⟨567, true, (6427/62500)⟩, ⟨67, true, (154727/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51962585317/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (21561102565533/31375000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539877/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 29, 33, 36, 37, 39, 44, 45, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 35, [26, 28, 16], ⟨156, true, (371487/1000000)⟩⟩, ⟨.polynomial 36, [24], ⟨123, true, (37427/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [46, 61, 68, 17, 7, 5, 51], ⟨478, true, (174421/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [47, 62, 69, 18, 68, 5], ⟨578, true, (38781/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [47, 16, 70, 11, 35, 44], ⟨78, false, (608077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [13, 58, 34, 26, 73, 63, 55], ⟨456, true, (128601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [14, 59, 35, 27, 11, 62, 3], ⟨468, true, (158813/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [15, 60, 36, 28, 72, 37, 3], ⟨568, true, (12377/62500)⟩⟩]
def state26 : List Endpoint := [⟨568, true, (12377/62500)⟩, ⟨468, true, (158813/1000000)⟩, ⟨456, true, (128601/1000000)⟩, ⟨78, false, (608077/1000000)⟩, ⟨578, true, (38781/250000)⟩, ⟨478, true, (174421/1000000)⟩, ⟨123, true, (37427/100000)⟩, ⟨156, true, (371487/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [50, 55, 27, 75, 33, 68, 26], ⟨267, true, (22399/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 20, 72, 38, 80, 13, 71], ⟨236, true, (2028/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [49, 34, 70, 0, 25, 17, 77], ⟨67, true, (39493/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [50, 35, 71, 1, 70, 23, 61], ⟨567, true, (103151/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [48, 5, 22, 72, 21, 80, 77], ⟨56, true, (365681/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [48, 39, 40, 72, 36, 71, 70], ⟨347, true, (56111/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [49, 40, 41, 73, 74, 8, 14], ⟨467, true, (16927/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [49, 62, 16, 1, 35, 21], ⟨17, true, (75203/500000)⟩⟩]
def state27 : List Endpoint := [⟨17, true, (75203/500000)⟩, ⟨467, true, (16927/125000)⟩, ⟨347, true, (56111/250000)⟩, ⟨56, true, (365681/1000000)⟩, ⟨567, true, (103151/1000000)⟩, ⟨67, true, (39493/250000)⟩, ⟨236, true, (2028/15625)⟩, ⟨267, true, (22399/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [50, 63, 17, 2, 14, 77], ⟨127, true, (245583/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [51, 64, 18, 3, 51], ⟨137, false, (559051/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [52, 65, 19, 4, 73, 69], ⟨157, true, (120733/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [52, 18, 73, 36, 53, 70], ⟨146, false, (623363/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [2, 36, 73, 74, 77, 6], ⟨346, true, (76393/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 37, 6, 68, 69, 67, 43], ⟨579, true, (63637/500000)⟩⟩, ⟨.polynomial 40, [89, 6, 69], ⟨14, true, (168203/500000)⟩⟩, ⟨.polynomial 51, [13, 83, 2], ⟨234, true, (187789/500000)⟩⟩]
def state28 : List Endpoint := [⟨234, true, (187789/500000)⟩, ⟨14, true, (168203/500000)⟩, ⟨579, true, (63637/500000)⟩, ⟨346, true, (76393/500000)⟩, ⟨146, false, (623363/1000000)⟩, ⟨157, true, (120733/1000000)⟩, ⟨137, false, (559051/1000000)⟩, ⟨127, true, (245583/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨234, true, (187789/500000)⟩, ⟨14, true, (168203/500000)⟩, ⟨579, true, (63637/500000)⟩, ⟨346, true, (76393/500000)⟩, ⟨157, true, (120733/1000000)⟩, ⟨127, true, (245583/1000000)⟩, ⟨467, true, (16927/125000)⟩, ⟨56, true, (365681/1000000)⟩, ⟨567, true, (103151/1000000)⟩, ⟨67, true, (39493/250000)⟩, ⟨236, true, (2028/15625)⟩, ⟨267, true, (22399/200000)⟩, ⟨568, true, (12377/62500)⟩, ⟨468, true, (158813/1000000)⟩, ⟨456, true, (128601/1000000)⟩, ⟨78, false, (608077/1000000)⟩, ⟨123, true, (37427/100000)⟩, ⟨137, true, (167117/500000)⟩, ⟨25, true, (198103/500000)⟩, ⟨357, true, (165041/1000000)⟩, ⟨247, true, (92239/500000)⟩, ⟨256, true, (73931/500000)⟩, ⟨356, true, (147027/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51962585317/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (21561102565533/31375000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539877/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 5, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 25, 33, 36, 37, 38, 41, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 41, [10, 21, 22], ⟨235, true, (424681/1000000)⟩⟩, ⟨.polynomial 42, [11, 12, 46], ⟨237, true, (334787/1000000)⟩⟩, ⟨.polynomial 43, [10, 4, 39], ⟨569, true, (12937/40000)⟩⟩, ⟨.polynomial 3, [64, 58, 27, 10, 36], ⟨36, true, (28609/250000)⟩⟩, ⟨.polynomial 53, [22, 54, 64, 3, 39], ⟨245, true, (19101/100000)⟩⟩, ⟨.polynomial 9, [67, 54, 6, 21, 35], ⟨13, true, (54321/250000)⟩⟩, ⟨.polynomial 44, [0, 45, 7, 23, 33], ⟨17, true, (18917/125000)⟩⟩, ⟨.polynomial 17, [15, 31, 52, 64, 26, 62, 22], ⟨356, true, (147971/1000000)⟩⟩]
def state29 : List Endpoint := [⟨356, true, (147971/1000000)⟩, ⟨17, true, (18917/125000)⟩, ⟨13, true, (54321/250000)⟩, ⟨245, true, (19101/100000)⟩, ⟨36, true, (28609/250000)⟩, ⟨569, true, (12937/40000)⟩, ⟨237, true, (334787/1000000)⟩, ⟨235, true, (424681/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 18, [54, 28, 53, 61, 25, 60, 40], ⟨167, true, (149167/1000000)⟩⟩, ⟨.polynomial 45, [27, 26, 60, 3, 67, 25, 35], ⟨27, true, (53463/250000)⟩⟩, ⟨.polynomial 46, [5, 56, 24, 26, 62, 57, 37], ⟨256, true, (148817/1000000)⟩⟩, ⟨.polynomial 47, [6, 28, 53, 27, 62, 60, 37], ⟨247, true, (93093/500000)⟩⟩, ⟨.polynomial 55, [64, 29, 18, 28, 0, 58, 39], ⟨267, true, (56521/500000)⟩⟩, ⟨.polynomial 22, [12, 52, 64, 62, 11, 56, 43], ⟨357, true, (165871/1000000)⟩⟩, ⟨.polynomial 23, [77, 28, 75, 66, 32, 17, 45], ⟨46, true, (18199/100000)⟩⟩, ⟨.polynomial 57, [38, 24, 72, 60, 39, 23, 50], ⟨678, true, (10277/100000)⟩⟩]
def state30 : List Endpoint := [⟨678, true, (10277/100000)⟩, ⟨46, true, (18199/100000)⟩, ⟨357, true, (165871/1000000)⟩, ⟨267, true, (56521/500000)⟩, ⟨247, true, (93093/500000)⟩, ⟨256, true, (148817/1000000)⟩, ⟨27, true, (53463/250000)⟩, ⟨167, true, (149167/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 48, [79, 28, 15, 71, 34, 60, 51], ⟨268, true, (108111/1000000)⟩⟩, ⟨.polynomial 25, [7, 75, 68], ⟨25, true, (99963/250000)⟩⟩, ⟨.polynomial 49, [53, 76, 4], ⟨37, false, (77203/125000)⟩⟩, ⟨.polynomial 26, [15, 28, 64], ⟨37, true, (11419/31250)⟩⟩, ⟨.polynomial 27, [79, 13, 59], ⟨14, true, (42167/125000)⟩⟩, ⟨.polynomial 28, [6, 76, 34], ⟨48, true, (433803/1000000)⟩⟩, ⟨.polynomial 58, [32, 9, 67], ⟨237, true, (167917/500000)⟩⟩, ⟨.polynomial 50, [75, 6, 36], ⟨248, true, (89981/250000)⟩⟩]
def state31 : List Endpoint := [⟨248, true, (89981/250000)⟩, ⟨237, true, (167917/500000)⟩, ⟨48, true, (433803/1000000)⟩, ⟨14, true, (42167/125000)⟩, ⟨37, true, (11419/31250)⟩, ⟨37, false, (77203/125000)⟩, ⟨25, true, (99963/250000)⟩, ⟨268, true, (108111/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 31, [13, 7, 36], ⟨258, true, (5687/12500)⟩⟩, ⟨.polynomial 33, [71, 70, 16], ⟨137, true, (335167/1000000)⟩⟩, ⟨.polynomial 34, [65, 32, 17], ⟨146, true, (377583/1000000)⟩⟩, ⟨.polynomial 35, [31, 35, 18], ⟨156, true, (373051/1000000)⟩⟩, ⟨.polynomial 36, [28], ⟨123, true, (187789/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [65, 80, 87, 19, 7, 5, 70], ⟨478, true, (43811/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [66, 81, 88, 20, 87, 5], ⟨578, true, (155489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [66, 17, 89, 11, 55, 64], ⟨78, false, (607247/1000000)⟩⟩]
def state32 : List Endpoint := [⟨78, false, (607247/1000000)⟩, ⟨578, true, (155489/1000000)⟩, ⟨478, true, (43811/250000)⟩, ⟨123, true, (187789/500000)⟩, ⟨156, true, (373051/1000000)⟩, ⟨146, true, (377583/1000000)⟩, ⟨137, true, (335167/1000000)⟩, ⟨258, true, (5687/12500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [13, 77, 41, 28, 92, 82, 74], ⟨456, true, (128809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [14, 78, 42, 29, 11, 81, 3], ⟨468, true, (31911/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [15, 79, 43, 30, 91, 57, 3], ⟨568, true, (198257/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 19, 90, 44, 98, 12, 89], ⟨236, true, (13019/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [68, 39, 88, 0, 26, 16, 95], ⟨67, true, (79681/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [69, 40, 89, 1, 88, 23, 79], ⟨567, true, (25817/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [68, 77, 43, 26, 9, 65], ⟨137, false, (278729/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [68, 5, 22, 91, 21, 99, 96], ⟨56, true, (183347/500000)⟩⟩]
def state33 : List Endpoint := [⟨56, true, (183347/500000)⟩, ⟨137, false, (278729/500000)⟩, ⟨567, true, (25817/250000)⟩, ⟨67, true, (79681/500000)⟩, ⟨236, true, (13019/100000)⟩, ⟨568, true, (198257/1000000)⟩, ⟨468, true, (31911/200000)⟩, ⟨456, true, (128809/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨56, true, (183347/500000)⟩, ⟨137, false, (278729/500000)⟩, ⟨567, true, (25817/250000)⟩, ⟨67, true, (79681/500000)⟩, ⟨236, true, (13019/100000)⟩, ⟨568, true, (198257/1000000)⟩, ⟨468, true, (31911/200000)⟩, ⟨456, true, (128809/1000000)⟩, ⟨78, false, (607247/1000000)⟩, ⟨123, true, (187789/500000)⟩, ⟨156, true, (373051/1000000)⟩, ⟨146, true, (377583/1000000)⟩, ⟨137, true, (335167/1000000)⟩, ⟨14, true, (42167/125000)⟩, ⟨25, true, (99963/250000)⟩, ⟨357, true, (165871/1000000)⟩, ⟨267, true, (56521/500000)⟩, ⟨247, true, (93093/500000)⟩, ⟨256, true, (148817/1000000)⟩, ⟨167, true, (149167/1000000)⟩, ⟨356, true, (147971/1000000)⟩, ⟨13, true, (54321/250000)⟩, ⟨569, true, (12937/40000)⟩, ⟨234, true, (187789/500000)⟩, ⟨157, true, (120733/1000000)⟩, ⟨127, true, (245583/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51962585317/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (21561102565533/31375000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539877/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 19, 22, 26, 27, 28, 29, 31, 32, 34, 37, 40, 44, 45, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [31, 24, 25, 54, 23, 53, 52], ⟨347, true, (22473/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [32, 25, 26, 55, 56, 8, 12], ⟨467, true, (543/4000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [32, 44, 14, 1, 23, 15], ⟨17, true, (3041/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [33, 45, 15, 2, 12, 59], ⟨127, true, (30787/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [34, 46, 16, 3, 54, 50], ⟨157, true, (3777/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [34, 15, 54, 25, 35, 51], ⟨146, false, (622419/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [7, 25, 54, 55, 58, 5], ⟨346, true, (15327/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 26, 5, 49, 50, 48, 29], ⟨579, true, (127429/1000000)⟩⟩]
def state34 : List Endpoint := [⟨579, true, (127429/1000000)⟩, ⟨346, true, (15327/100000)⟩, ⟨146, false, (622419/1000000)⟩, ⟨157, true, (3777/31250)⟩, ⟨127, true, (30787/125000)⟩, ⟨17, true, (3041/20000)⟩, ⟨467, true, (543/4000)⟩, ⟨347, true, (22473/100000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 40, [70, 5, 50], ⟨14, true, (6761/20000)⟩⟩, ⟨.polynomial 59, [45, 9, 67], ⟨568, false, (416801/1000000)⟩⟩, ⟨.polynomial 51, [14, 65, 3], ⟨234, true, (18823/50000)⟩⟩, ⟨.polynomial 41, [15, 29, 31], ⟨235, true, (213489/500000)⟩⟩, ⟨.polynomial 42, [16, 28, 60], ⟨237, true, (42029/125000)⟩⟩, ⟨.polynomial 43, [15, 5, 53], ⟨569, true, (323697/1000000)⟩⟩, ⟨.polynomial 53, [28, 67, 77, 2, 52], ⟨245, true, (38451/200000)⟩⟩, ⟨.polynomial 9, [80, 67, 6, 24, 48], ⟨13, true, (218491/1000000)⟩⟩]
def state35 : List Endpoint := [⟨13, true, (218491/1000000)⟩, ⟨245, true, (38451/200000)⟩, ⟨569, true, (323697/1000000)⟩, ⟨237, true, (42029/125000)⟩, ⟨235, true, (213489/500000)⟩, ⟨234, true, (18823/50000)⟩, ⟨568, false, (416801/1000000)⟩, ⟨14, true, (6761/20000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 44, [0, 58, 7, 28, 46], ⟨17, true, (152451/1000000)⟩⟩, ⟨.polynomial 60, [17, 64, 75, 37, 7], ⟨36, true, (28709/250000)⟩⟩, ⟨.polynomial 17, [20, 45, 66, 78, 33, 76, 26], ⟨356, true, (148319/1000000)⟩⟩, ⟨.polynomial 18, [68, 36, 67, 75, 31, 74, 54], ⟨167, true, (149539/1000000)⟩⟩, ⟨.polynomial 45, [34, 32, 74, 4, 81, 29, 49], ⟨27, true, (107967/500000)⟩⟩, ⟨.polynomial 46, [6, 70, 28, 30, 76, 71, 51], ⟨256, true, (14923/100000)⟩⟩, ⟨.polynomial 47, [7, 34, 67, 31, 76, 74, 51], ⟨247, true, (46751/250000)⟩⟩, ⟨.polynomial 55, [78, 35, 21, 32, 0, 72, 53], ⟨267, true, (113573/1000000)⟩⟩]
def state36 : List Endpoint := [⟨267, true, (113573/1000000)⟩, ⟨247, true, (46751/250000)⟩, ⟨256, true, (14923/100000)⟩, ⟨27, true, (107967/500000)⟩, ⟨167, true, (149539/1000000)⟩, ⟨356, true, (148319/1000000)⟩, ⟨36, true, (28709/250000)⟩, ⟨17, true, (152451/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 22, [12, 66, 78, 76, 11, 70, 57], ⟨357, true, (166319/1000000)⟩⟩, ⟨.polynomial 23, [91, 32, 89, 80, 39, 18, 59], ⟨46, true, (45753/250000)⟩⟩, ⟨.polynomial 57, [52, 29, 86, 74, 53, 28, 64], ⟨678, true, (51469/500000)⟩⟩, ⟨.polynomial 48, [93, 32, 15, 85, 41, 74, 65], ⟨268, true, (54383/500000)⟩⟩, ⟨.polynomial 25, [7, 89, 82], ⟨25, true, (200967/500000)⟩⟩, ⟨.polynomial 49, [67, 90, 4], ⟨37, false, (77147/125000)⟩⟩, ⟨.polynomial 26, [12, 33, 78], ⟨37, true, (183599/500000)⟩⟩, ⟨.polynomial 27, [93, 14, 73], ⟨14, true, (338451/1000000)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (338451/1000000)⟩, ⟨37, true, (183599/500000)⟩, ⟨37, false, (77147/125000)⟩, ⟨25, true, (200967/500000)⟩, ⟨268, true, (54383/500000)⟩, ⟨678, true, (51469/500000)⟩, ⟨46, true, (45753/250000)⟩, ⟨357, true, (166319/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 28, [6, 90, 38], ⟨48, true, (435567/1000000)⟩⟩, ⟨.polynomial 58, [37, 9, 81], ⟨237, true, (336763/1000000)⟩⟩, ⟨.polynomial 50, [89, 6, 40], ⟨248, true, (361321/1000000)⟩⟩, ⟨.polynomial 31, [13, 7, 40], ⟨258, true, (456253/1000000)⟩⟩, ⟨.polynomial 33, [85, 84, 16], ⟨137, true, (335539/1000000)⟩⟩, ⟨.polynomial 34, [79, 35, 17], ⟨146, true, (378289/1000000)⟩⟩, ⟨.polynomial 35, [33, 40, 18], ⟨156, true, (373671/1000000)⟩⟩, ⟨.polynomial 36, [28], ⟨123, true, (18823/50000)⟩⟩]
def state38 : List Endpoint := [⟨123, true, (18823/50000)⟩, ⟨156, true, (373671/1000000)⟩, ⟨146, true, (378289/1000000)⟩, ⟨137, true, (335539/1000000)⟩, ⟨258, true, (456253/1000000)⟩, ⟨248, true, (361321/1000000)⟩, ⟨237, true, (336763/1000000)⟩, ⟨48, true, (435567/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨123, true, (18823/50000)⟩, ⟨156, true, (373671/1000000)⟩, ⟨146, true, (378289/1000000)⟩, ⟨137, true, (335539/1000000)⟩, ⟨258, true, (456253/1000000)⟩, ⟨248, true, (361321/1000000)⟩, ⟨237, true, (336763/1000000)⟩, ⟨48, true, (435567/1000000)⟩, ⟨14, true, (338451/1000000)⟩, ⟨37, true, (183599/500000)⟩, ⟨37, false, (77147/125000)⟩, ⟨25, true, (200967/500000)⟩, ⟨268, true, (54383/500000)⟩, ⟨678, true, (51469/500000)⟩, ⟨357, true, (166319/1000000)⟩, ⟨267, true, (113573/1000000)⟩, ⟨247, true, (46751/250000)⟩, ⟨256, true, (14923/100000)⟩, ⟨27, true, (107967/500000)⟩, ⟨167, true, (149539/1000000)⟩, ⟨356, true, (148319/1000000)⟩, ⟨36, true, (28709/250000)⟩, ⟨13, true, (218491/1000000)⟩, ⟨569, true, (323697/1000000)⟩, ⟨234, true, (18823/50000)⟩, ⟨346, true, (15327/100000)⟩, ⟨157, true, (3777/31250)⟩, ⟨127, true, (30787/125000)⟩, ⟨67, true, (79681/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51962585317/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (21561102565533/31375000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539877/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 29, 33, 35, 36, 43, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [42, 57, 64, 18, 7, 5, 47], ⟨478, true, (175671/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [43, 58, 65, 19, 64, 5], ⟨578, true, (9729/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [43, 16, 66, 11, 32, 41], ⟨78, false, (606799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [13, 54, 31, 24, 69, 59, 51], ⟨456, true, (16113/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [14, 55, 32, 25, 11, 58, 3], ⟨468, true, (80001/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [15, 56, 33, 26, 68, 34, 3], ⟨568, true, (124/625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 19, 67, 34, 75, 12, 66], ⟨236, true, (130359/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [45, 32, 65, 0, 25, 16, 72], ⟨67, true, (80093/500000)⟩⟩]
def state39 : List Endpoint := [⟨67, true, (80093/500000)⟩, ⟨236, true, (130359/1000000)⟩, ⟨568, true, (124/625)⟩, ⟨468, true, (80001/500000)⟩, ⟨456, true, (16113/125000)⟩, ⟨78, false, (606799/1000000)⟩, ⟨578, true, (9729/62500)⟩, ⟨478, true, (175671/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [46, 33, 66, 1, 65, 22, 56], ⟨567, true, (103331/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [45, 54, 36, 25, 9, 42], ⟨137, false, (278273/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [45, 5, 22, 68, 21, 76, 73], ⟨56, true, (367281/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [45, 37, 38, 68, 35, 67, 66], ⟨347, true, (2249/10000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [46, 38, 39, 69, 70, 8, 14], ⟨467, true, (135889/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [46, 58, 16, 1, 35, 21], ⟨17, true, (38187/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [47, 59, 17, 2, 14, 73], ⟨127, true, (246619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [48, 60, 18, 3, 68, 64], ⟨157, true, (120917/1000000)⟩⟩]
def state40 : List Endpoint := [⟨157, true, (120917/1000000)⟩, ⟨127, true, (246619/1000000)⟩, ⟨17, true, (38187/250000)⟩, ⟨467, true, (135889/1000000)⟩, ⟨347, true, (2249/10000)⟩, ⟨56, true, (367281/1000000)⟩, ⟨137, false, (278273/500000)⟩, ⟨567, true, (103331/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [48, 17, 68, 36, 49, 65], ⟨146, false, (622071/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [7, 36, 68, 69, 72, 5], ⟨346, true, (3071/20000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 37, 5, 63, 64, 62, 41], ⟨579, true, (127489/1000000)⟩⟩, ⟨.polynomial 40, [84, 5, 64], ⟨14, true, (84687/250000)⟩⟩, ⟨.polynomial 59, [59, 9, 81], ⟨568, false, (208107/500000)⟩⟩, ⟨.polynomial 51, [14, 79, 3], ⟨234, true, (376909/1000000)⟩⟩, ⟨.polynomial 41, [15, 39, 42], ⟨235, true, (106977/250000)⟩⟩, ⟨.polynomial 42, [16, 38, 74], ⟨237, true, (84233/250000)⟩⟩]
def state41 : List Endpoint := [⟨237, true, (84233/250000)⟩, ⟨235, true, (106977/250000)⟩, ⟨234, true, (376909/1000000)⟩, ⟨568, false, (208107/500000)⟩, ⟨14, true, (84687/250000)⟩, ⟨579, true, (127489/1000000)⟩, ⟨346, true, (3071/20000)⟩, ⟨146, false, (622071/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 43, [15, 5, 67], ⟨569, true, (16191/50000)⟩⟩, ⟨.polynomial 53, [36, 81, 91, 2, 66], ⟨245, true, (38569/200000)⟩⟩, ⟨.polynomial 9, [94, 81, 6, 26, 62], ⟨13, true, (219131/1000000)⟩⟩, ⟨.polynomial 44, [0, 72, 7, 30, 60], ⟨17, true, (15293/100000)⟩⟩, ⟨.polynomial 60, [17, 78, 89, 48, 7], ⟨36, true, (115207/1000000)⟩⟩, ⟨.polynomial 17, [20, 59, 80, 92, 43, 90, 26], ⟨356, true, (37127/250000)⟩⟩, ⟨.polynomial 18, [82, 46, 81, 89, 33, 88, 68], ⟨167, true, (149707/1000000)⟩⟩, ⟨.polynomial 45, [42, 34, 88, 4, 95, 31, 63], ⟨27, true, (217063/1000000)⟩⟩]
def state42 : List Endpoint := [⟨27, true, (217063/1000000)⟩, ⟨167, true, (149707/1000000)⟩, ⟨356, true, (37127/250000)⟩, ⟨36, true, (115207/1000000)⟩, ⟨17, true, (15293/100000)⟩, ⟨13, true, (219131/1000000)⟩, ⟨245, true, (38569/200000)⟩, ⟨569, true, (16191/50000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨27, true, (217063/1000000)⟩, ⟨167, true, (149707/1000000)⟩, ⟨356, true, (37127/250000)⟩, ⟨36, true, (115207/1000000)⟩, ⟨17, true, (15293/100000)⟩, ⟨13, true, (219131/1000000)⟩, ⟨245, true, (38569/200000)⟩, ⟨569, true, (16191/50000)⟩, ⟨237, true, (84233/250000)⟩, ⟨235, true, (106977/250000)⟩, ⟨234, true, (376909/1000000)⟩, ⟨346, true, (3071/20000)⟩, ⟨157, true, (120917/1000000)⟩, ⟨127, true, (246619/1000000)⟩, ⟨467, true, (135889/1000000)⟩, ⟨567, true, (103331/1000000)⟩, ⟨67, true, (80093/500000)⟩, ⟨236, true, (130359/1000000)⟩, ⟨568, true, (124/625)⟩, ⟨468, true, (80001/500000)⟩, ⟨456, true, (16113/125000)⟩, ⟨123, true, (18823/50000)⟩, ⟨137, true, (335539/1000000)⟩, ⟨25, true, (200967/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51962585317/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (21561102565533/31375000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539877/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 17, 19, 23, 24, 25, 26, 27, 28, 32, 35, 43, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 46, [6, 47, 20, 21, 53, 48, 28], ⟨256, true, (149463/1000000)⟩⟩, ⟨.polynomial 47, [7, 23, 44, 22, 53, 51, 28], ⟨247, true, (37481/200000)⟩⟩, ⟨.polynomial 55, [55, 24, 16, 23, 0, 49, 30], ⟨267, true, (113851/1000000)⟩⟩, ⟨.polynomial 22, [12, 43, 55, 53, 11, 47, 34], ⟨357, true, (41629/250000)⟩⟩, ⟨.polynomial 23, [68, 24, 66, 57, 27, 15, 36], ⟨46, true, (183597/1000000)⟩⟩, ⟨.polynomial 57, [29, 21, 63, 51, 30, 20, 41], ⟨678, true, (103037/1000000)⟩⟩, ⟨.polynomial 48, [70, 24, 15, 62, 29, 51, 42], ⟨268, true, (109101/1000000)⟩⟩, ⟨.polynomial 25, [7, 66, 59], ⟨25, true, (403063/1000000)⟩⟩]
def state43 : List Endpoint := [⟨25, true, (403063/1000000)⟩, ⟨268, true, (109101/1000000)⟩, ⟨678, true, (103037/1000000)⟩, ⟨46, true, (183597/1000000)⟩, ⟨357, true, (41629/250000)⟩, ⟨267, true, (113851/1000000)⟩, ⟨247, true, (37481/200000)⟩, ⟨256, true, (149463/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 49, [44, 67, 4], ⟨37, false, (616979/1000000)⟩⟩, ⟨.polynomial 26, [12, 25, 55], ⟨37, true, (368393/1000000)⟩⟩, ⟨.polynomial 27, [70, 14, 50], ⟨14, true, (33893/100000)⟩⟩, ⟨.polynomial 28, [6, 67, 30], ⟨48, true, (436599/1000000)⟩⟩, ⟨.polynomial 58, [29, 9, 58], ⟨237, true, (33721/100000)⟩⟩, ⟨.polynomial 50, [66, 6, 32], ⟨248, true, (362103/1000000)⟩⟩, ⟨.polynomial 31, [13, 7, 32], ⟨258, true, (114241/250000)⟩⟩, ⟨.polynomial 33, [62, 61, 16], ⟨137, true, (335707/1000000)⟩⟩]
def state44 : List Endpoint := [⟨137, true, (335707/1000000)⟩, ⟨258, true, (114241/250000)⟩, ⟨248, true, (362103/1000000)⟩, ⟨237, true, (33721/100000)⟩, ⟨48, true, (436599/1000000)⟩, ⟨14, true, (33893/100000)⟩, ⟨37, true, (368393/1000000)⟩, ⟨37, false, (616979/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 34, [56, 30, 17], ⟨146, true, (94649/250000)⟩⟩, ⟨.polynomial 35, [29, 32, 18], ⟨156, true, (74791/200000)⟩⟩, ⟨.polynomial 36, [28], ⟨123, true, (376909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [56, 71, 78, 19, 7, 5, 61], ⟨478, true, (175917/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [57, 72, 79, 20, 78, 5], ⟨578, true, (1947/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [57, 17, 80, 11, 46, 55], ⟨78, false, (303301/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [13, 68, 38, 25, 83, 73, 65], ⟨456, true, (32239/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [14, 69, 39, 26, 11, 72, 3], ⟨468, true, (6411/40000)⟩⟩]
def state45 : List Endpoint := [⟨468, true, (6411/40000)⟩, ⟨456, true, (32239/250000)⟩, ⟨78, false, (303301/500000)⟩, ⟨578, true, (1947/12500)⟩, ⟨478, true, (175917/1000000)⟩, ⟨123, true, (376909/1000000)⟩, ⟨156, true, (74791/200000)⟩, ⟨146, true, (94649/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [15, 70, 40, 27, 82, 48, 3], ⟨568, true, (39697/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 19, 81, 41, 89, 12, 80], ⟨236, true, (3261/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [59, 37, 79, 0, 26, 16, 86], ⟨67, true, (160669/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 38, 80, 1, 79, 23, 70], ⟨567, true, (103359/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [59, 68, 41, 26, 9, 56], ⟨137, false, (278049/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [59, 5, 22, 82, 21, 90, 87], ⟨56, true, (183803/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [59, 42, 43, 82, 40, 81, 80], ⟨347, true, (112491/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [60, 43, 44, 83, 84, 8, 14], ⟨467, true, (135953/1000000)⟩⟩]
def state46 : List Endpoint := [⟨467, true, (135953/1000000)⟩, ⟨347, true, (112491/500000)⟩, ⟨56, true, (183803/500000)⟩, ⟨137, false, (278049/500000)⟩, ⟨567, true, (103359/1000000)⟩, ⟨67, true, (160669/1000000)⟩, ⟨236, true, (3261/25000)⟩, ⟨568, true, (39697/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨467, true, (135953/1000000)⟩, ⟨347, true, (112491/500000)⟩, ⟨56, true, (183803/500000)⟩, ⟨137, false, (278049/500000)⟩, ⟨567, true, (103359/1000000)⟩, ⟨67, true, (160669/1000000)⟩, ⟨236, true, (3261/25000)⟩, ⟨568, true, (39697/200000)⟩, ⟨468, true, (6411/40000)⟩, ⟨456, true, (32239/250000)⟩, ⟨78, false, (303301/500000)⟩, ⟨123, true, (376909/1000000)⟩, ⟨156, true, (74791/200000)⟩, ⟨137, true, (335707/1000000)⟩, ⟨14, true, (33893/100000)⟩, ⟨25, true, (403063/1000000)⟩, ⟨357, true, (41629/250000)⟩, ⟨267, true, (113851/1000000)⟩, ⟨247, true, (37481/200000)⟩, ⟨256, true, (149463/1000000)⟩, ⟨167, true, (149707/1000000)⟩, ⟨356, true, (37127/250000)⟩, ⟨13, true, (219131/1000000)⟩, ⟨569, true, (16191/50000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51962585317/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (21561102565533/31375000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539877/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 21, 24, 28, 29, 30, 31, 33, 34, 37, 39, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [28, 40, 13, 1, 22, 14], ⟨17, true, (19133/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [29, 41, 14, 2, 12, 55], ⟨127, true, (24677/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [30, 42, 15, 3, 50, 46], ⟨157, true, (6047/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [30, 15, 50, 24, 31, 47], ⟨146, false, (310941/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [7, 24, 50, 51, 54, 5], ⟨346, true, (153687/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 25, 5, 45, 46, 44, 28], ⟨579, true, (63759/500000)⟩⟩, ⟨.polynomial 40, [66, 5, 46], ⟨14, true, (42383/125000)⟩⟩, ⟨.polynomial 59, [41, 9, 63], ⟨568, false, (415889/1000000)⟩⟩]
def state47 : List Endpoint := [⟨568, false, (415889/1000000)⟩, ⟨14, true, (42383/125000)⟩, ⟨579, true, (63759/500000)⟩, ⟨346, true, (153687/1000000)⟩, ⟨146, false, (310941/500000)⟩, ⟨157, true, (6047/50000)⟩, ⟨127, true, (24677/100000)⟩, ⟨17, true, (19133/125000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 51, [14, 61, 3], ⟨234, true, (377127/1000000)⟩⟩, ⟨.polynomial 41, [15, 28, 30], ⟨235, true, (428411/1000000)⟩⟩, ⟨.polynomial 42, [16, 27, 56], ⟨237, true, (337291/1000000)⟩⟩, ⟨.polynomial 43, [15, 5, 49], ⟨569, true, (323877/1000000)⟩⟩, ⟨.polynomial 53, [27, 63, 73, 2, 48], ⟨245, true, (48291/250000)⟩⟩, ⟨.polynomial 9, [76, 63, 6, 24, 44], ⟨13, true, (2743/12500)⟩⟩, ⟨.polynomial 44, [0, 54, 7, 27, 42], ⟨17, true, (38287/250000)⟩⟩, ⟨.polynomial 60, [17, 60, 71, 36, 7], ⟨36, true, (28853/250000)⟩⟩]
def state48 : List Endpoint := [⟨36, true, (28853/250000)⟩, ⟨17, true, (38287/250000)⟩, ⟨13, true, (2743/12500)⟩, ⟨245, true, (48291/250000)⟩, ⟨569, true, (323877/1000000)⟩, ⟨237, true, (337291/1000000)⟩, ⟨235, true, (428411/1000000)⟩, ⟨234, true, (377127/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 17, [20, 41, 62, 74, 32, 72, 26], ⟨356, true, (148591/1000000)⟩⟩, ⟨.polynomial 18, [64, 35, 63, 71, 30, 70, 50], ⟨167, true, (149787/1000000)⟩⟩, ⟨.polynomial 45, [33, 31, 70, 4, 77, 29, 45], ⟨27, true, (54413/250000)⟩⟩, ⟨.polynomial 46, [6, 66, 28, 30, 72, 67, 47], ⟨256, true, (29917/200000)⟩⟩, ⟨.polynomial 47, [7, 33, 63, 31, 72, 70, 47], ⟨247, true, (46903/250000)⟩⟩, ⟨.polynomial 55, [74, 34, 21, 32, 0, 68, 49], ⟨267, true, (28497/250000)⟩⟩, ⟨.polynomial 22, [12, 62, 74, 72, 11, 66, 53], ⟨357, true, (8331/50000)⟩⟩, ⟨.polynomial 23, [87, 32, 85, 76, 38, 18, 55], ⟨46, true, (183907/1000000)⟩⟩]
def state49 : List Endpoint := [⟨46, true, (183907/1000000)⟩, ⟨357, true, (8331/50000)⟩, ⟨267, true, (28497/250000)⟩, ⟨247, true, (46903/250000)⟩, ⟨256, true, (29917/200000)⟩, ⟨27, true, (54413/250000)⟩, ⟨167, true, (149787/1000000)⟩, ⟨356, true, (148591/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 57, [48, 29, 82, 70, 49, 28, 60], ⟨678, true, (51547/500000)⟩⟩, ⟨.polynomial 48, [89, 32, 15, 81, 40, 70, 61], ⟨268, true, (109283/1000000)⟩⟩, ⟨.polynomial 25, [7, 85, 78], ⟨25, true, (100913/250000)⟩⟩, ⟨.polynomial 49, [63, 86, 4], ⟨37, false, (987/1600)⟩⟩, ⟨.polynomial 26, [12, 33, 74], ⟨37, true, (369081/1000000)⟩⟩, ⟨.polynomial 27, [89, 14, 69], ⟨14, true, (84787/250000)⟩⟩, ⟨.polynomial 28, [6, 86, 38], ⟨48, true, (218591/500000)⟩⟩, ⟨.polynomial 58, [37, 9, 77], ⟨237, true, (84357/250000)⟩⟩]
def state50 : List Endpoint := [⟨237, true, (84357/250000)⟩, ⟨48, true, (218591/500000)⟩, ⟨14, true, (84787/250000)⟩, ⟨37, true, (369081/1000000)⟩, ⟨37, false, (987/1600)⟩, ⟨25, true, (100913/250000)⟩, ⟨268, true, (109283/1000000)⟩, ⟨678, true, (51547/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 50, [85, 6, 40], ⟨248, true, (181279/500000)⟩⟩, ⟨.polynomial 31, [13, 7, 40], ⟨258, true, (457353/1000000)⟩⟩, ⟨.polynomial 33, [81, 80, 16], ⟨137, true, (335787/1000000)⟩⟩, ⟨.polynomial 34, [75, 35, 17], ⟨146, true, (18937/50000)⟩⟩, ⟨.polynomial 35, [33, 40, 18], ⟨156, true, (187043/500000)⟩⟩, ⟨.polynomial 36, [28], ⟨123, true, (377127/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [75, 90, 97, 19, 7, 5, 80], ⟨478, true, (176057/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [76, 91, 98, 20, 97, 5], ⟨578, true, (155813/1000000)⟩⟩]
def state51 : List Endpoint := [⟨578, true, (155813/1000000)⟩, ⟨478, true, (176057/1000000)⟩, ⟨123, true, (377127/1000000)⟩, ⟨156, true, (187043/500000)⟩, ⟨146, true, (18937/50000)⟩, ⟨137, true, (335787/1000000)⟩, ⟨258, true, (457353/1000000)⟩, ⟨248, true, (181279/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨578, true, (155813/1000000)⟩, ⟨478, true, (176057/1000000)⟩, ⟨123, true, (377127/1000000)⟩, ⟨156, true, (187043/500000)⟩, ⟨146, true, (18937/50000)⟩, ⟨137, true, (335787/1000000)⟩, ⟨237, true, (84357/250000)⟩, ⟨48, true, (218591/500000)⟩, ⟨14, true, (84787/250000)⟩, ⟨37, true, (369081/1000000)⟩, ⟨37, false, (987/1600)⟩, ⟨25, true, (100913/250000)⟩, ⟨268, true, (109283/1000000)⟩, ⟨678, true, (51547/500000)⟩, ⟨357, true, (8331/50000)⟩, ⟨267, true, (28497/250000)⟩, ⟨247, true, (46903/250000)⟩, ⟨256, true, (29917/200000)⟩, ⟨27, true, (54413/250000)⟩, ⟨167, true, (149787/1000000)⟩, ⟨356, true, (148591/1000000)⟩, ⟨36, true, (28853/250000)⟩, ⟨13, true, (2743/12500)⟩, ⟨569, true, (323877/1000000)⟩, ⟨234, true, (377127/1000000)⟩, ⟨346, true, (153687/1000000)⟩, ⟨157, true, (6047/50000)⟩, ⟨127, true, (24677/100000)⟩, ⟨67, true, (160669/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51962585317/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (21561102565533/31375000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539877/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 31, 35, 37, 38, 45, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [41, 14, 64, 9, 30, 39], ⟨78, false, (303249/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [11, 52, 29, 22, 67, 57, 49], ⟨456, true, (64493/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [12, 53, 30, 23, 9, 56, 3], ⟨468, true, (40107/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [13, 54, 31, 24, 66, 32, 3], ⟨568, true, (198531/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 17, 65, 32, 73, 10, 64], ⟨236, true, (1631/12500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [43, 30, 63, 0, 23, 14, 70], ⟨67, true, (160929/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [44, 31, 64, 1, 63, 20, 54], ⟨567, true, (103373/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [43, 52, 34, 23, 9, 40], ⟨137, false, (138967/250000)⟩⟩]
def state52 : List Endpoint := [⟨137, false, (138967/250000)⟩, ⟨567, true, (103373/1000000)⟩, ⟨67, true, (160929/1000000)⟩, ⟨236, true, (1631/12500)⟩, ⟨568, true, (198531/1000000)⟩, ⟨468, true, (40107/250000)⟩, ⟨456, true, (64493/500000)⟩, ⟨78, false, (303249/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [43, 5, 20, 66, 19, 74, 71], ⟨56, true, (183889/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [43, 35, 36, 66, 33, 65, 64], ⟨347, true, (225021/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [44, 36, 37, 67, 68, 8, 14], ⟨467, true, (27197/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [44, 56, 16, 1, 33, 19], ⟨17, true, (38303/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [45, 57, 17, 2, 14, 71], ⟨127, true, (246843/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [46, 58, 18, 3, 66, 62], ⟨157, true, (120951/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [46, 17, 66, 34, 47, 63], ⟨146, false, (621799/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [7, 34, 66, 67, 70, 5], ⟨346, true, (153757/1000000)⟩⟩]
def state53 : List Endpoint := [⟨346, true, (153757/1000000)⟩, ⟨146, false, (621799/1000000)⟩, ⟨157, true, (120951/1000000)⟩, ⟨127, true, (246843/1000000)⟩, ⟨17, true, (38303/250000)⟩, ⟨467, true, (27197/200000)⟩, ⟨347, true, (225021/1000000)⟩, ⟨56, true, (183889/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 35, 5, 61, 62, 60, 39], ⟨579, true, (127531/1000000)⟩⟩, ⟨.polynomial 40, [82, 5, 62], ⟨14, true, (84803/250000)⟩⟩, ⟨.polynomial 59, [57, 9, 79], ⟨568, false, (415717/1000000)⟩⟩, ⟨.polynomial 51, [14, 77, 3], ⟨234, true, (377237/1000000)⟩⟩, ⟨.polynomial 41, [15, 37, 40], ⟨235, true, (26791/62500)⟩⟩, ⟨.polynomial 42, [16, 36, 72], ⟨237, true, (84367/250000)⟩⟩, ⟨.polynomial 43, [15, 5, 65], ⟨569, true, (5061/15625)⟩⟩, ⟨.polynomial 53, [34, 79, 89, 2, 64], ⟨245, true, (7733/40000)⟩⟩]
def state54 : List Endpoint := [⟨245, true, (7733/40000)⟩, ⟨569, true, (5061/15625)⟩, ⟨237, true, (84367/250000)⟩, ⟨235, true, (26791/62500)⟩, ⟨234, true, (377237/1000000)⟩, ⟨568, false, (415717/1000000)⟩, ⟨14, true, (84803/250000)⟩, ⟨579, true, (127531/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 9, [92, 79, 6, 26, 60], ⟨13, true, (54897/250000)⟩⟩, ⟨.polynomial 44, [0, 70, 7, 30, 58], ⟨17, true, (38313/250000)⟩⟩, ⟨.polynomial 10, [1, 70, 88, 79, 66], ⟨139, true, (64367/500000)⟩⟩, ⟨.polynomial 60, [18, 77, 88, 47, 8], ⟨36, true, (28879/250000)⟩⟩, ⟨.polynomial 17, [21, 58, 79, 91, 42, 89, 27], ⟨356, true, (74317/500000)⟩⟩, ⟨.polynomial 18, [81, 45, 80, 88, 34, 87, 67], ⟨167, true, (149827/1000000)⟩⟩, ⟨.polynomial 45, [41, 35, 87, 5, 94, 32, 62], ⟨27, true, (108977/500000)⟩⟩, ⟨.polynomial 46, [7, 83, 29, 33, 89, 84, 64], ⟨256, true, (149647/1000000)⟩⟩]
def state55 : List Endpoint := [⟨256, true, (149647/1000000)⟩, ⟨27, true, (108977/500000)⟩, ⟨167, true, (149827/1000000)⟩, ⟨356, true, (74317/500000)⟩, ⟨36, true, (28879/250000)⟩, ⟨139, true, (64367/500000)⟩, ⟨17, true, (38313/250000)⟩, ⟨13, true, (54897/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨256, true, (149647/1000000)⟩, ⟨27, true, (108977/500000)⟩, ⟨167, true, (149827/1000000)⟩, ⟨356, true, (74317/500000)⟩, ⟨36, true, (28879/250000)⟩, ⟨139, true, (64367/500000)⟩, ⟨17, true, (38313/250000)⟩, ⟨13, true, (54897/250000)⟩, ⟨245, true, (7733/40000)⟩, ⟨569, true, (5061/15625)⟩, ⟨237, true, (84367/250000)⟩, ⟨235, true, (26791/62500)⟩, ⟨234, true, (377237/1000000)⟩, ⟨346, true, (153757/1000000)⟩, ⟨157, true, (120951/1000000)⟩, ⟨127, true, (246843/1000000)⟩, ⟨467, true, (27197/200000)⟩, ⟨567, true, (103373/1000000)⟩, ⟨67, true, (160929/1000000)⟩, ⟨236, true, (1631/12500)⟩, ⟨568, true, (198531/1000000)⟩, ⟨468, true, (40107/250000)⟩, ⟨456, true, (64493/500000)⟩, ⟨123, true, (377127/1000000)⟩, ⟨137, true, (335787/1000000)⟩, ⟨25, true, (100913/250000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51962585317/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (21561102565533/31375000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539877/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 18, 19, 21, 25, 26, 27, 28, 29, 30, 34, 37, 43, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 47, [8, 24, 44, 23, 53, 51, 29], ⟨247, true, (93857/500000)⟩⟩, ⟨.polynomial 55, [55, 25, 17, 24, 0, 49, 31], ⟨267, true, (22811/200000)⟩⟩, ⟨.polynomial 22, [13, 43, 55, 53, 12, 47, 35], ⟨357, true, (166671/1000000)⟩⟩, ⟨.polynomial 23, [68, 25, 66, 57, 28, 16, 37], ⟨46, true, (184069/1000000)⟩⟩, ⟨.polynomial 57, [30, 22, 63, 51, 31, 21, 41], ⟨678, true, (33/320)⟩⟩, ⟨.polynomial 48, [70, 25, 16, 62, 30, 51, 42], ⟨268, true, (1709/15625)⟩⟩, ⟨.polynomial 25, [7, 66, 59], ⟨25, true, (201977/500000)⟩⟩, ⟨.polynomial 49, [44, 67, 4], ⟨37, false, (77103/125000)⟩⟩]
def state56 : List Endpoint := [⟨37, false, (77103/125000)⟩, ⟨25, true, (201977/500000)⟩, ⟨268, true, (1709/15625)⟩, ⟨678, true, (33/320)⟩, ⟨46, true, (184069/1000000)⟩, ⟨357, true, (166671/1000000)⟩, ⟨267, true, (22811/200000)⟩, ⟨247, true, (93857/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 26, [12, 26, 55], ⟨37, true, (73889/200000)⟩⟩, ⟨.polynomial 27, [70, 15, 50], ⟨14, true, (84813/250000)⟩⟩, ⟨.polynomial 28, [6, 67, 31], ⟨48, true, (437497/1000000)⟩⟩, ⟨.polynomial 58, [30, 9, 58], ⟨237, true, (67507/200000)⟩⟩, ⟨.polynomial 50, [66, 6, 33], ⟨248, true, (90701/250000)⟩⟩, ⟨.polynomial 32, [42, 16, 61], ⟨156, false, (634861/1000000)⟩⟩, ⟨.polynomial 33, [62, 61, 16], ⟨137, true, (335827/1000000)⟩⟩, ⟨.polynomial 34, [56, 31, 17], ⟨146, true, (94703/250000)⟩⟩]
def state57 : List Endpoint := [⟨146, true, (94703/250000)⟩, ⟨137, true, (335827/1000000)⟩, ⟨156, false, (634861/1000000)⟩, ⟨248, true, (90701/250000)⟩, ⟨237, true, (67507/200000)⟩, ⟨48, true, (437497/1000000)⟩, ⟨14, true, (84813/250000)⟩, ⟨37, true, (73889/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 35, [30, 33, 18], ⟨156, true, (374151/1000000)⟩⟩, ⟨.polynomial 36, [29], ⟨123, true, (377237/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [56, 71, 78, 19, 7, 5, 61], ⟨478, true, (176133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [56, 16, 79, 10, 46, 55], ⟨78, false, (606447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 17, 80, 11, 78, 25, 60], ⟨179, true, (96791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [13, 68, 39, 25, 83, 73, 65], ⟨456, true, (64501/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [14, 69, 40, 26, 11, 72, 3], ⟨468, true, (160509/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 18, 80, 41, 88, 11, 79], ⟨236, true, (130499/1000000)⟩⟩]
def state58 : List Endpoint := [⟨236, true, (130499/1000000)⟩, ⟨468, true, (160509/1000000)⟩, ⟨456, true, (64501/500000)⟩, ⟨179, true, (96791/1000000)⟩, ⟨78, false, (606447/1000000)⟩, ⟨478, true, (176133/1000000)⟩, ⟨123, true, (377237/1000000)⟩, ⟨156, true, (374151/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [59, 37, 78, 0, 25, 15, 85], ⟨67, true, (20133/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 38, 79, 1, 78, 22, 69], ⟨567, true, (103381/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [59, 67, 41, 25, 8, 56], ⟨137, false, (277877/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [59, 4, 21, 81, 20, 89, 86], ⟨56, true, (183933/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [59, 42, 43, 81, 40, 80, 79], ⟨347, true, (2813/12500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [60, 43, 44, 82, 83, 7, 13], ⟨467, true, (136001/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [60, 71, 15, 1, 37, 20], ⟨17, true, (153283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [61, 72, 16, 2, 13, 86], ⟨127, true, (246879/1000000)⟩⟩]
def state59 : List Endpoint := [⟨127, true, (246879/1000000)⟩, ⟨17, true, (153283/1000000)⟩, ⟨467, true, (136001/1000000)⟩, ⟨347, true, (2813/12500)⟩, ⟨56, true, (183933/500000)⟩, ⟨137, false, (277877/500000)⟩, ⟨567, true, (103381/1000000)⟩, ⟨67, true, (20133/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨127, true, (246879/1000000)⟩, ⟨17, true, (153283/1000000)⟩, ⟨467, true, (136001/1000000)⟩, ⟨347, true, (2813/12500)⟩, ⟨56, true, (183933/500000)⟩, ⟨137, false, (277877/500000)⟩, ⟨567, true, (103381/1000000)⟩, ⟨67, true, (20133/125000)⟩, ⟨236, true, (130499/1000000)⟩, ⟨468, true, (160509/1000000)⟩, ⟨456, true, (64501/500000)⟩, ⟨179, true, (96791/1000000)⟩, ⟨123, true, (377237/1000000)⟩, ⟨156, true, (374151/1000000)⟩, ⟨137, true, (335827/1000000)⟩, ⟨156, false, (634861/1000000)⟩, ⟨25, true, (201977/500000)⟩, ⟨267, true, (22811/200000)⟩, ⟨247, true, (93857/500000)⟩, ⟨256, true, (149647/1000000)⟩, ⟨167, true, (149827/1000000)⟩, ⟨356, true, (74317/500000)⟩, ⟨569, true, (5061/15625)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51962585317/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539877/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 25, 30, 31, 32, 34, 35, 41, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [27, 36, 14, 3, 43, 39], ⟨157, true, (120957/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [27, 14, 43, 22, 28, 40], ⟨146, false, (155439/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [7, 22, 43, 44, 47, 5], ⟨346, true, (2403/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 23, 5, 39, 40, 38, 25], ⟨579, true, (127537/1000000)⟩⟩, ⟨.polynomial 40, [58, 5, 40], ⟨14, true, (339283/1000000)⟩⟩, ⟨.polynomial 59, [37, 9, 56], ⟨568, false, (415629/1000000)⟩⟩, ⟨.polynomial 51, [14, 54, 3], ⟨234, true, (377291/1000000)⟩⟩, ⟨.polynomial 41, [15, 26, 28], ⟨235, true, (21439/50000)⟩⟩]
def state60 : List Endpoint := [⟨235, true, (21439/50000)⟩, ⟨234, true, (377291/1000000)⟩, ⟨568, false, (415629/1000000)⟩, ⟨14, true, (339283/1000000)⟩, ⟨579, true, (127537/1000000)⟩, ⟨346, true, (2403/15625)⟩, ⟨146, false, (155439/250000)⟩, ⟨157, true, (120957/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 42, [16, 25, 49], ⟨237, true, (168777/500000)⟩⟩, ⟨.polynomial 61, [56, 9, 8], ⟨125, true, (115209/250000)⟩⟩, ⟨.polynomial 52, [46, 12, 30], ⟨146, true, (94707/250000)⟩⟩, ⟨.polynomial 43, [17, 7, 45], ⟨569, true, (161959/500000)⟩⟩, ⟨.polynomial 53, [28, 58, 67, 4, 45], ⟨245, true, (193407/1000000)⟩⟩, ⟨.polynomial 9, [70, 58, 8, 25, 42], ⟨13, true, (219661/1000000)⟩⟩, ⟨.polynomial 44, [0, 50, 9, 28, 41], ⟨17, true, (76651/500000)⟩⟩, ⟨.polynomial 54, [27, 4, 64, 57, 42], ⟨126, true, (27541/125000)⟩⟩]
def state61 : List Endpoint := [⟨126, true, (27541/125000)⟩, ⟨17, true, (76651/500000)⟩, ⟨13, true, (219661/1000000)⟩, ⟨245, true, (193407/1000000)⟩, ⟨569, true, (161959/500000)⟩, ⟨146, true, (94707/250000)⟩, ⟨125, true, (115209/250000)⟩, ⟨237, true, (168777/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 60, [20, 56, 67, 37, 10], ⟨36, true, (11557/100000)⟩⟩, ⟨.polynomial 18, [59, 35, 58, 66, 31, 65, 48], ⟨167, true, (149847/1000000)⟩⟩, ⟨.polynomial 46, [5, 60, 28, 30, 66, 61, 45], ⟨256, true, (149679/1000000)⟩⟩, ⟨.polynomial 47, [6, 33, 57, 31, 66, 64, 45], ⟨247, true, (93883/500000)⟩⟩, ⟨.polynomial 55, [68, 34, 22, 32, 0, 62, 47], ⟨267, true, (114089/1000000)⟩⟩, ⟨.polynomial 22, [13, 57, 68, 66, 12, 60, 50], ⟨357, true, (20837/125000)⟩⟩, ⟨.polynomial 23, [80, 32, 78, 70, 38, 19, 52], ⟨46, true, (184151/1000000)⟩⟩, ⟨.polynomial 57, [46, 30, 75, 64, 47, 29, 56], ⟨678, true, (103141/1000000)⟩⟩]
def state62 : List Endpoint := [⟨678, true, (103141/1000000)⟩, ⟨46, true, (184151/1000000)⟩, ⟨357, true, (20837/125000)⟩, ⟨267, true, (114089/1000000)⟩, ⟨247, true, (93883/500000)⟩, ⟨256, true, (149679/1000000)⟩, ⟨167, true, (149847/1000000)⟩, ⟨36, true, (11557/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨678, true, (103141/1000000)⟩, ⟨46, true, (184151/1000000)⟩, ⟨357, true, (20837/125000)⟩, ⟨267, true, (114089/1000000)⟩, ⟨256, true, (149679/1000000)⟩, ⟨167, true, (149847/1000000)⟩, ⟨36, true, (11557/100000)⟩, ⟨126, true, (27541/125000)⟩, ⟨17, true, (76651/500000)⟩, ⟨569, true, (161959/500000)⟩, ⟨125, true, (115209/250000)⟩, ⟨234, true, (377291/1000000)⟩, ⟨579, true, (127537/1000000)⟩, ⟨346, true, (2403/15625)⟩, ⟨157, true, (120957/1000000)⟩, ⟨127, true, (246879/1000000)⟩, ⟨67, true, (20133/125000)⟩, ⟨236, true, (130499/1000000)⟩, ⟨468, true, (160509/1000000)⟩, ⟨179, true, (96791/1000000)⟩, ⟨156, false, (634861/1000000)⟩, ⟨38, true, (1528/15625)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51962585317/63001000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (539877/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 5, 6, 7, 8, 9, 12, 14, 17, 20, 21, 23, 24, 31, 32, 33, 35, 39, 48, 49, 51, 52, 55, 56, 57, 58, 59, 60, 62, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 82] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 62, [10, 28, 7, 12, 4, 19, 20], ⟨279, true, (33647/250000)⟩⟩, ⟨.polynomial 26, [7, 17, 33], ⟨37, true, (184817/500000)⟩⟩, ⟨.polynomial 27, [45, 10, 32], ⟨14, true, (169651/500000)⟩⟩, ⟨.polynomial 28, [4, 44, 21], ⟨48, true, (21883/50000)⟩⟩, ⟨.polynomial 63, [20, 45, 4], ⟨78, true, (71441/200000)⟩⟩, ⟨.polynomial 58, [22, 8, 37], ⟨237, true, (84397/250000)⟩⟩, ⟨.polynomial 33, [39, 38, 11], ⟨137, true, (335847/1000000)⟩⟩, ⟨.polynomial 36, [18], ⟨123, true, (377291/1000000)⟩⟩]
def state63 : List Endpoint := [⟨123, true, (377291/1000000)⟩, ⟨137, true, (335847/1000000)⟩, ⟨237, true, (84397/250000)⟩, ⟨78, true, (71441/200000)⟩, ⟨48, true, (21883/50000)⟩, ⟨14, true, (169651/500000)⟩, ⟨37, true, (184817/500000)⟩, ⟨279, true, (33647/250000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [35, 10, 50, 6, 29, 34], ⟨78, false, (303211/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 9, 50, 25, 53, 3, 49], ⟨236, true, (130509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [35, 23, 48, 0, 47, 12, 41], ⟨567, true, (12923/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [35, 25, 26, 48, 22, 47, 46], ⟨347, true, (4501/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [35, 42, 5, 0, 4, 51], ⟨127, true, (246897/1000000)⟩⟩]
def state64 : List Endpoint := [⟨127, true, (246897/1000000)⟩, ⟨347, true, (4501/20000)⟩, ⟨567, true, (12923/125000)⟩, ⟨236, true, (130509/1000000)⟩, ⟨78, false, (303211/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-21883/50000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-169651/500000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-377291/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor5 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-161959/500000),[])]
def factor6 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-84397/250000),[])]
def factor7 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-12923/125000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-33647/250000),[])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-71441/200000),[])]
def factor11 : Polynomial := [(1,[5]),(-1,[3])]
def factor12 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation13
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation13
def factor13 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-246897/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (21883/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((21883/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (169651/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((169651/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (377291/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((377291/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (161959/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((161959/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (84397/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((84397/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (12923/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((12923/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (33647/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((33647/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (71441/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((71441/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation13.terms (by simpa [CoordinateRelation13.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation13.terms) hs (by decide +kernel) hr
    unfold factor13
    norm_num [CoordinateRelation13.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (246897/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((246897/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(537193/1000000)), ((31/251),(22281/50000)), ((112233/200000),(220/251)), ((112233/200000),(220/251)), ((112233/200000),(220/251)), ((112233/200000),(220/251)), ((89223/200000),(706319/1000000)), ((43301/200000),(476709/1000000)), ((13171/50000),(21569/31250)), ((48071/100000),(156699/200000)), ((145821/200000),1), ((31/251),(87767/200000)), ((31/251),(115767/250000)), ((145821/200000),1)]

def box0 : Box := [((31/251),(537193/1000000)), ((31/251),(11151/25000)), ((13849/25000),(220/251)), ((112233/200000),(220/251)), ((68911/125000),(220/251)), ((539877/1000000),(220/251)), ((89223/200000),(89059/125000)), ((43301/200000),(241431/500000)), ((61463/250000),(712477/1000000)), ((115879/250000),(156699/200000)), ((144583/200000),1), ((31/251),(87767/200000)), ((31/251),(115767/250000)), ((710817/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(112233/200000)⟩, ⟨0,11,false,(87767/200000)⟩, ⟨1,0,false,(537193/1000000)⟩, ⟨2,1,false,(11151/25000)⟩, ⟨2,2,true,(13849/25000)⟩, ⟨3,10,true,(144583/200000)⟩, ⟨4,4,true,(68911/125000)⟩, ⟨5,12,false,(115767/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmpmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(537193/1000000)), ((31/251),(22281/50000)), ((27719/50000),(220/251)), ((112233/200000),(220/251)), ((112233/200000),(220/251)), ((112233/200000),(220/251)), ((89223/200000),(89059/125000)), ((43301/200000),(241431/500000)), ((258093/1000000),(21569/31250)), ((48071/100000),(156699/200000)), ((144583/200000),1), ((31/251),(87767/200000)), ((31/251),(115767/250000)), ((710817/1000000),1)]
def cutGroup1 : List Cut := [⟨6,1,false,(22281/50000)⟩, ⟨6,2,true,(27719/50000)⟩, ⟨7,8,false,(349609/500000)⟩, ⟨8,8,true,(258093/1000000)⟩, ⟨9,8,false,(21569/31250)⟩, ⟨10,9,true,(48071/100000)⟩, ⟨11,5,true,(112233/200000)⟩, ⟨12,4,true,(112233/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨13,2,true,(112233/200000)⟩, ⟨3,10,true,(145821/200000)⟩, ⟨14,13,true,(145821/200000)⟩, ⟨15,6,false,(706319/1000000)⟩, ⟨16,7,false,(476709/1000000)⟩, ⟨17,8,true,(13171/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  exact coordinate_bounds p hbox hs hstate64


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) false, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((2079849269211/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1154604619753/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-584108107297/6275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((764338391/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((118711989/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-3870269391/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-68418557701/1255000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2894029937/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-23666979033/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((493781293723/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((192631377253/2510000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  exact ht15

def seeds : List Endpoint := [⟨469, false, (8150874617/12600200000)⟩, ⟨139, false, (8088397305461/12550000000000)⟩, ⟨137, false, (913312897827/1568750000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2593368461/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨78, false, (33131449/50200000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (6334186781461/10040000000000)⟩, ⟨37, false, (10453775587/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (8497385494517/12550000000000)⟩, ⟨24, false, (8639323644517/12550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112233/200000)⟩, ⟨245, true, (556681539/3150050000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (3705813218539/10040000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,6,9) false (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (8088397305461/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((8088397305461/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (913312897827/1568750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((913312897827/1568750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2593368461/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2593368461/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (6334186781461/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((6334186781461/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (10453775587/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((10453775587/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (8497385494517/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((8497385494517/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (8639323644517/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((8639323644517/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (112233/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-112233/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556681539/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556681539/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (3705813218539/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3705813218539/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 34, 25], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [70, 57, 69, 63, 17], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [66, 55, 64, 60, 13], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [72, 49, 70, 55, 21], ⟨123, true, (3547/31250)⟩⟩, ⟨.polynomial 4, [73, 40, 68, 52, 12], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 5, [46, 39, 45, 42, 8], ⟨347, true, (2259/20000)⟩⟩, ⟨.polynomial 6, [46, 39, 0, 41, 8], ⟨346, true, (128903/1000000)⟩⟩, ⟨.polynomial 7, [71, 50, 64, 58, 24], ⟨357, true, (26729/200000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (26729/200000)⟩, ⟨346, true, (128903/1000000)⟩, ⟨347, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (3547/31250)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨347, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 48, 68, 4, 15], ⟨13, true, (54883/500000)⟩⟩, ⟨.polynomial 9, [0, 31, 64, 47, 10], ⟨15, true, (57991/500000)⟩⟩, ⟨.polynomial 10, [6, 35, 56, 44, 14], ⟨127, true, (190669/1000000)⟩⟩, ⟨.polynomial 11, [49, 36, 45, 41, 15], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [75, 37, 71, 46, 11], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 13, [8, 40, 69, 52, 25], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 14, [2, 83, 48, 82, 6, 81, 17], ⟨27, true, (57487/500000)⟩⟩, ⟨.polynomial 15, [62, 78, 43, 84, 58, 80, 31], ⟨247, true, (26321/250000)⟩⟩]
def state1 : List Endpoint := [⟨247, true, (26321/250000)⟩, ⟨27, true, (57487/500000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (190669/1000000)⟩, ⟨15, true, (57991/500000)⟩, ⟨13, true, (54883/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [37, 11, 49, 72, 8, 69, 26], ⟨356, true, (130321/1000000)⟩⟩, ⟨.polynomial 17, [52, 1, 50, 63, 51, 62, 26], ⟨167, true, (16653/125000)⟩⟩, ⟨.polynomial 18, [79, 60, 45, 84, 74, 63, 30], ⟨256, true, (131659/1000000)⟩⟩, ⟨.polynomial 19, [84, 62, 60, 4, 80, 68, 35], ⟨247, true, (72087/500000)⟩⟩, ⟨.polynomial 20, [78, 51, 73, 12, 76, 53, 35], ⟨568, true, (77531/500000)⟩⟩, ⟨.polynomial 21, [90, 50, 85, 66, 89, 14, 29], ⟨46, true, (72481/500000)⟩⟩, ⟨.polynomial 22, [8, 76, 78, 55, 17, 43, 38], ⟨678, true, (47159/500000)⟩⟩, ⟨.polynomial 23, [64, 5, 53, 56, 63, 44, 26], ⟨467, true, (105513/1000000)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (105513/1000000)⟩, ⟨678, true, (47159/500000)⟩, ⟨46, true, (72481/500000)⟩, ⟨568, true, (77531/500000)⟩, ⟨247, true, (72087/500000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨167, true, (16653/125000)⟩, ⟨356, true, (130321/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [9, 81, 67], ⟨25, true, (150487/500000)⟩⟩, ⟨.polynomial 25, [22, 79, 58], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 26, [85, 13, 51], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 27, [5, 80, 51], ⟨48, true, (165481/500000)⟩⟩, ⟨.polynomial 28, [78, 73, 21], ⟨234, true, (314903/1000000)⟩⟩, ⟨.polynomial 29, [79, 10, 12], ⟨235, true, (17749/50000)⟩⟩, ⟨.polynomial 30, [11, 72, 9], ⟨258, true, (379721/1000000)⟩⟩, ⟨.polynomial 31, [34, 14, 66], ⟨156, false, (326587/500000)⟩⟩]
def state3 : List Endpoint := [⟨156, false, (326587/500000)⟩, ⟨258, true, (379721/1000000)⟩, ⟨235, true, (17749/50000)⟩, ⟨234, true, (314903/1000000)⟩, ⟨48, true, (165481/500000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨25, true, (150487/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [67, 65, 14], ⟨137, true, (39903/125000)⟩⟩, ⟨.polynomial 33, [58, 9, 15], ⟨146, true, (331737/1000000)⟩⟩, ⟨.polynomial 34, [22, 55, 16], ⟨156, true, (169587/500000)⟩⟩, ⟨.polynomial 35, [6], ⟨123, true, (314903/1000000)⟩⟩, ⟨.polynomial 36, [26], ⟨13, true, (57991/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [54, 80, 94, 22, 106, 53], ⟨37, false, (622941/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [55, 81, 95, 23, 36, 49], ⟨78, false, (310767/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [56, 82, 96, 24, 103, 9], ⟨357, true, (144081/1000000)⟩⟩]
def state4 : List Endpoint := [⟨357, true, (144081/1000000)⟩, ⟨78, false, (310767/500000)⟩, ⟨37, false, (622941/1000000)⟩, ⟨13, true, (57991/500000)⟩, ⟨123, true, (314903/1000000)⟩, ⟨156, true, (169587/500000)⟩, ⟨146, true, (331737/1000000)⟩, ⟨137, true, (39903/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨357, true, (144081/1000000)⟩, ⟨78, false, (310767/500000)⟩, ⟨37, false, (622941/1000000)⟩, ⟨13, true, (57991/500000)⟩, ⟨123, true, (314903/1000000)⟩, ⟨156, true, (169587/500000)⟩, ⟨146, true, (331737/1000000)⟩, ⟨137, true, (39903/125000)⟩, ⟨156, false, (326587/500000)⟩, ⟨258, true, (379721/1000000)⟩, ⟨234, true, (314903/1000000)⟩, ⟨48, true, (165481/500000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨25, true, (150487/500000)⟩, ⟨678, true, (47159/500000)⟩, ⟨247, true, (72087/500000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨167, true, (16653/125000)⟩, ⟨356, true, (130321/1000000)⟩, ⟨27, true, (57487/500000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (190669/1000000)⟩, ⟨346, true, (128903/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨469, false, (8150874617/12600200000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2593368461/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (6334186781461/10040000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (8497385494517/12550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112233/200000)⟩, ⟨245, true, (556681539/3150050000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 20, 21, 22, 23, 25, 26, 28, 29, 33, 35, 37, 40, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 56, 57, 59, 60, 62, 63, 65, 66, 67, 68, 70, 72, 73, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 93, 94, 95, 96, 97, 99, 101, 104, 106, 107, 109] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [40, 58, 69, 20, 11, 59, 47], ⟨478, true, (2363/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [41, 59, 70, 21, 69, 10], ⟨578, true, (147479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [4, 53, 68, 28, 73, 58, 50], ⟨456, true, (62661/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [5, 54, 69, 29, 14, 57, 2], ⟨468, true, (2159/15625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [6, 55, 70, 30, 72, 25, 2], ⟨568, true, (38997/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [43, 53, 74, 75, 78, 65, 22], ⟨267, true, (49349/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 21, 71, 72, 81, 70, 69], ⟨236, true, (120831/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [41, 31, 67, 0, 81, 10, 19], ⟨16, true, (132097/1000000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (132097/1000000)⟩, ⟨236, true, (120831/1000000)⟩, ⟨267, true, (49349/500000)⟩, ⟨568, true, (38997/200000)⟩, ⟨468, true, (2159/15625)⟩, ⟨456, true, (62661/500000)⟩, ⟨578, true, (147479/1000000)⟩, ⟨478, true, (2363/15625)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [42, 32, 68, 1, 28, 21, 78], ⟨67, true, (7809/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [40, 5, 66, 69, 23, 80, 77], ⟨56, true, (171039/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [41, 6, 67, 70, 68, 58, 8], ⟨567, true, (25169/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [41, 33, 34, 69, 21, 67, 66], ⟨347, true, (214209/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [42, 34, 35, 70, 72, 9, 18], ⟨467, true, (63727/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [42, 58, 20, 1, 17, 74], ⟨127, true, (7431/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [43, 59, 21, 2, 43], ⟨137, false, (284643/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [44, 60, 22, 3, 68, 64], ⟨157, true, (59309/500000)⟩⟩]
def state6 : List Endpoint := [⟨157, true, (59309/500000)⟩, ⟨137, false, (284643/500000)⟩, ⟨127, true, (7431/31250)⟩, ⟨467, true, (63727/500000)⟩, ⟨347, true, (214209/1000000)⟩, ⟨567, true, (25169/250000)⟩, ⟨56, true, (171039/500000)⟩, ⟨67, true, (7809/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [44, 21, 68, 35, 45, 65], ⟨146, false, (640069/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [45, 1, 24, 17, 92, 31, 91], ⟨27, true, (33749/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [3, 36, 69, 70, 73, 6], ⟨346, true, (148367/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [4, 37, 70, 71, 72, 19], ⟨356, true, (136911/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 38, 7, 65, 66, 63, 62], ⟨579, true, (4801/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [48, 62, 65, 8, 33, 13, 88], ⟨17, true, (126779/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [30, 40, 11, 6, 78, 77, 3], ⟨347, true, (215953/1000000)⟩⟩, ⟨.polynomial 37, [5, 92, 81], ⟨25, true, (70949/200000)⟩⟩]
def state7 : List Endpoint := [⟨25, true, (70949/200000)⟩, ⟨347, true, (215953/1000000)⟩, ⟨17, true, (126779/1000000)⟩, ⟨579, true, (4801/40000)⟩, ⟨356, true, (136911/1000000)⟩, ⟨346, true, (148367/1000000)⟩, ⟨27, true, (33749/200000)⟩, ⟨146, false, (640069/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨25, true, (70949/200000)⟩, ⟨347, true, (215953/1000000)⟩, ⟨17, true, (126779/1000000)⟩, ⟨579, true, (4801/40000)⟩, ⟨356, true, (136911/1000000)⟩, ⟨157, true, (59309/500000)⟩, ⟨127, true, (7431/31250)⟩, ⟨467, true, (63727/500000)⟩, ⟨567, true, (25169/250000)⟩, ⟨56, true, (171039/500000)⟩, ⟨67, true, (7809/62500)⟩, ⟨236, true, (120831/1000000)⟩, ⟨267, true, (49349/500000)⟩, ⟨568, true, (38997/200000)⟩, ⟨468, true, (2159/15625)⟩, ⟨456, true, (62661/500000)⟩, ⟨78, false, (310767/500000)⟩, ⟨37, false, (622941/1000000)⟩, ⟨123, true, (314903/1000000)⟩, ⟨137, true, (39903/125000)⟩, ⟨247, true, (72087/500000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2593368461/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (8497385494517/12550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112233/200000)⟩, ⟨245, true, (556681539/3150050000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 8, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 25, 26, 28, 31, 40, 41, 45, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 89, 92, 93, 94, 95, 96, 98, 99] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [58, 2, 38], ⟨14, true, (312779/1000000)⟩⟩, ⟨.polynomial 39, [12, 22, 5], ⟨235, true, (389401/1000000)⟩⟩, ⟨.polynomial 40, [13, 14, 46], ⟨237, true, (312529/1000000)⟩⟩, ⟨.polynomial 0, [28, 4, 41], ⟨137, false, (283771/500000)⟩⟩, ⟨.polynomial 41, [12, 7, 40], ⟨569, true, (313701/1000000)⟩⟩, ⟨.polynomial 2, [65, 60, 28, 14, 36], ⟨36, true, (111571/1000000)⟩⟩, ⟨.polynomial 4, [68, 28, 66, 60, 35], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 6, [55, 51, 8, 52, 3], ⟨346, true, (149109/1000000)⟩⟩]
def state8 : List Endpoint := [⟨346, true, (149109/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨36, true, (111571/1000000)⟩, ⟨569, true, (313701/1000000)⟩, ⟨137, false, (283771/500000)⟩, ⟨237, true, (312529/1000000)⟩, ⟨235, true, (389401/1000000)⟩, ⟨14, true, (312779/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 7, [68, 58, 65, 6, 43], ⟨357, true, (148809/1000000)⟩⟩, ⟨.polynomial 8, [70, 57, 8, 27, 37], ⟨13, true, (18601/100000)⟩⟩, ⟨.polynomial 42, [0, 48, 9, 29, 35], ⟨17, true, (33413/250000)⟩⟩, ⟨.polynomial 13, [4, 51, 67, 58, 43], ⟨358, true, (97791/1000000)⟩⟩, ⟨.polynomial 16, [20, 5, 56, 68, 3, 67, 28], ⟨356, true, (35487/250000)⟩⟩, ⟨.polynomial 17, [58, 33, 57, 65, 32, 64, 43], ⟨167, true, (36093/250000)⟩⟩, ⟨.polynomial 43, [14, 33, 64, 4, 71, 32, 38], ⟨27, true, (182349/1000000)⟩⟩, ⟨.polynomial 44, [68, 60, 30, 33, 66, 61, 40], ⟨256, true, (34353/250000)⟩⟩]
def state9 : List Endpoint := [⟨256, true, (34353/250000)⟩, ⟨27, true, (182349/1000000)⟩, ⟨167, true, (36093/250000)⟩, ⟨356, true, (35487/250000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨17, true, (33413/250000)⟩, ⟨13, true, (18601/100000)⟩, ⟨357, true, (148809/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 45, [69, 35, 57, 34, 66, 64, 40], ⟨247, true, (42853/250000)⟩⟩, ⟨.polynomial 46, [15, 55, 67, 65, 14, 59, 45], ⟨357, true, (158991/1000000)⟩⟩, ⟨.polynomial 21, [80, 33, 78, 69, 18, 10, 47], ⟨46, true, (2143/12500)⟩⟩, ⟨.polynomial 47, [81, 32, 17, 74, 19, 62, 53], ⟨268, true, (49823/500000)⟩⟩, ⟨.polynomial 24, [5, 77, 70], ⟨25, true, (368349/1000000)⟩⟩, ⟨.polynomial 25, [15, 31, 65], ⟨37, true, (65903/200000)⟩⟩, ⟨.polynomial 26, [80, 11, 60], ⟨14, true, (79913/250000)⟩⟩, ⟨.polynomial 27, [4, 78, 37], ⟨48, true, (50327/125000)⟩⟩]
def state10 : List Endpoint := [⟨48, true, (50327/125000)⟩, ⟨14, true, (79913/250000)⟩, ⟨37, true, (65903/200000)⟩, ⟨25, true, (368349/1000000)⟩, ⟨268, true, (49823/500000)⟩, ⟨46, true, (2143/12500)⟩, ⟨357, true, (158991/1000000)⟩, ⟨247, true, (42853/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 28, [35, 75, 16], ⟨234, true, (18147/50000)⟩⟩, ⟨.polynomial 48, [76, 5, 39], ⟨248, true, (165411/500000)⟩⟩, ⟨.polynomial 30, [10, 6, 39], ⟨258, true, (432043/1000000)⟩⟩, ⟨.polynomial 32, [72, 71, 13], ⟨137, true, (82593/250000)⟩⟩, ⟨.polynomial 33, [66, 35, 14], ⟨146, true, (182413/500000)⟩⟩, ⟨.polynomial 34, [34, 37, 15], ⟨156, true, (181833/500000)⟩⟩, ⟨.polynomial 35, [5], ⟨123, true, (18147/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [66, 81, 88, 16, 21, 0, 55], ⟨137, false, (280157/500000)⟩⟩]
def state11 : List Endpoint := [⟨137, false, (280157/500000)⟩, ⟨123, true, (18147/50000)⟩, ⟨156, true, (181833/500000)⟩, ⟨146, true, (182413/500000)⟩, ⟨137, true, (82593/250000)⟩, ⟨258, true, (432043/1000000)⟩, ⟨248, true, (165411/500000)⟩, ⟨234, true, (18147/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [67, 82, 89, 17, 8, 6, 72], ⟨478, true, (2628/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [68, 83, 90, 18, 89, 6], ⟨578, true, (77333/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [68, 16, 91, 12, 27, 65], ⟨78, false, (38383/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [52, 79, 45, 29, 94, 84, 76], ⟨456, true, (63443/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [53, 80, 46, 30, 12, 83, 3], ⟨468, true, (15269/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [54, 81, 47, 31, 93, 25, 3], ⟨568, true, (98493/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [70, 1, 93, 19, 100, 13, 92], ⟨236, true, (126339/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [69, 31, 90, 0, 24, 17, 97], ⟨67, true, (146513/1000000)⟩⟩]
def state12 : List Endpoint := [⟨67, true, (146513/1000000)⟩, ⟨236, true, (126339/1000000)⟩, ⟨568, true, (98493/500000)⟩, ⟨468, true, (15269/100000)⟩, ⟨456, true, (63443/500000)⟩, ⟨78, false, (38383/62500)⟩, ⟨578, true, (77333/500000)⟩, ⟨478, true, (2628/15625)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨67, true, (146513/1000000)⟩, ⟨236, true, (126339/1000000)⟩, ⟨568, true, (98493/500000)⟩, ⟨468, true, (15269/100000)⟩, ⟨456, true, (63443/500000)⟩, ⟨78, false, (38383/62500)⟩, ⟨137, false, (280157/500000)⟩, ⟨123, true, (18147/50000)⟩, ⟨156, true, (181833/500000)⟩, ⟨146, true, (182413/500000)⟩, ⟨137, true, (82593/250000)⟩, ⟨234, true, (18147/50000)⟩, ⟨14, true, (79913/250000)⟩, ⟨25, true, (368349/1000000)⟩, ⟨268, true, (49823/500000)⟩, ⟨357, true, (158991/1000000)⟩, ⟨247, true, (42853/250000)⟩, ⟨256, true, (34353/250000)⟩, ⟨167, true, (36093/250000)⟩, ⟨356, true, (35487/250000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨13, true, (18601/100000)⟩, ⟨346, true, (149109/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨569, true, (313701/1000000)⟩, ⟨157, true, (59309/500000)⟩, ⟨127, true, (7431/31250)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2593368461/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (8497385494517/12550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112233/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 15, 17, 19, 20, 22, 23, 24, 26, 27, 28, 30, 32, 33, 35, 45, 46, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [33, 22, 54, 1, 53, 15, 44], ⟨567, true, (51149/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [31, 4, 15, 55, 14, 62, 59], ⟨56, true, (358149/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [31, 27, 28, 55, 13, 54, 53], ⟨347, true, (13903/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [32, 28, 29, 56, 57, 7, 12], ⟨467, true, (133493/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [32, 45, 14, 1, 25, 16], ⟨17, true, (140221/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [33, 46, 15, 2, 12, 60], ⟨127, true, (125013/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [34, 47, 16, 3, 55, 51], ⟨157, true, (30047/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [34, 15, 55, 26, 71, 20, 70], ⟨26, true, (24443/200000)⟩⟩]
def state13 : List Endpoint := [⟨26, true, (24443/200000)⟩, ⟨157, true, (30047/250000)⟩, ⟨127, true, (125013/500000)⟩, ⟨17, true, (140221/1000000)⟩, ⟨467, true, (133493/1000000)⟩, ⟨347, true, (13903/62500)⟩, ⟨56, true, (358149/1000000)⟩, ⟨567, true, (51149/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [35, 16, 56, 27, 36, 53], ⟨146, false, (314221/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [36, 2, 19, 24, 73, 22, 72], ⟨27, true, (39357/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [16, 28, 57, 58, 61, 7], ⟨346, true, (15211/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 29, 7, 52, 53, 51, 35], ⟨579, true, (6283/50000)⟩⟩, ⟨.polynomial 37, [2, 71, 65], ⟨25, true, (76557/200000)⟩⟩, ⟨.polynomial 38, [73, 8, 54], ⟨14, true, (326221/1000000)⟩⟩, ⟨.polynomial 49, [15, 68, 3], ⟨234, true, (371449/1000000)⟩⟩, ⟨.polynomial 39, [16, 32, 34], ⟨235, true, (405699/1000000)⟩⟩]
def state14 : List Endpoint := [⟨235, true, (405699/1000000)⟩, ⟨234, true, (371449/1000000)⟩, ⟨14, true, (326221/1000000)⟩, ⟨25, true, (76557/200000)⟩, ⟨579, true, (6283/50000)⟩, ⟨346, true, (15211/100000)⟩, ⟨27, true, (39357/200000)⟩, ⟨146, false, (314221/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 50, [57, 12, 34], ⟨146, true, (74173/200000)⟩⟩, ⟨.polynomial 41, [16, 5, 56], ⟨569, true, (160479/500000)⟩⟩, ⟨.polynomial 2, [80, 75, 41, 16, 52], ⟨36, true, (14199/125000)⟩⟩, ⟨.polynomial 4, [83, 39, 81, 75, 51], ⟨38, true, (1528/15625)⟩⟩, ⟨.polynomial 51, [7, 72, 81, 4, 57], ⟨245, true, (183077/1000000)⟩⟩, ⟨.polynomial 8, [84, 72, 7, 28, 52], ⟨13, true, (104359/500000)⟩⟩, ⟨.polynomial 42, [0, 63, 8, 32, 50], ⟨17, true, (72553/500000)⟩⟩, ⟨.polynomial 52, [30, 6, 78, 71, 51], ⟨126, true, (21311/100000)⟩⟩]
def state15 : List Endpoint := [⟨126, true, (21311/100000)⟩, ⟨17, true, (72553/500000)⟩, ⟨13, true, (104359/500000)⟩, ⟨245, true, (183077/1000000)⟩, ⟨38, true, (1528/15625)⟩, ⟨36, true, (14199/125000)⟩, ⟨569, true, (160479/500000)⟩, ⟨146, true, (74173/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 13, [4, 67, 82, 74, 59], ⟨358, true, (1528/15625)⟩⟩, ⟨.polynomial 16, [24, 5, 72, 83, 40, 82, 30], ⟨356, true, (145461/1000000)⟩⟩, ⟨.polynomial 17, [74, 42, 73, 81, 36, 80, 59], ⟨167, true, (149781/1000000)⟩⟩, ⟨.polynomial 43, [14, 37, 80, 5, 86, 34, 54], ⟨27, true, (25617/125000)⟩⟩, ⟨.polynomial 44, [7, 76, 32, 35, 82, 77, 56], ⟨256, true, (145603/1000000)⟩⟩, ⟨.polynomial 45, [8, 39, 73, 36, 82, 80, 56], ⟨247, true, (5661/31250)⟩⟩, ⟨.polynomial 53, [84, 40, 26, 37, 0, 78, 58], ⟨267, true, (6847/62500)⟩⟩, ⟨.polynomial 21, [95, 35, 93, 85, 18, 20, 63], ⟨46, true, (178711/1000000)⟩⟩]
def state16 : List Endpoint := [⟨46, true, (178711/1000000)⟩, ⟨267, true, (6847/62500)⟩, ⟨247, true, (5661/31250)⟩, ⟨256, true, (145603/1000000)⟩, ⟨27, true, (25617/125000)⟩, ⟨167, true, (149781/1000000)⟩, ⟨356, true, (145461/1000000)⟩, ⟨358, true, (1528/15625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨46, true, (178711/1000000)⟩, ⟨267, true, (6847/62500)⟩, ⟨247, true, (5661/31250)⟩, ⟨256, true, (145603/1000000)⟩, ⟨27, true, (25617/125000)⟩, ⟨167, true, (149781/1000000)⟩, ⟨356, true, (145461/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨126, true, (21311/100000)⟩, ⟨17, true, (72553/500000)⟩, ⟨13, true, (104359/500000)⟩, ⟨38, true, (1528/15625)⟩, ⟨36, true, (14199/125000)⟩, ⟨569, true, (160479/500000)⟩, ⟨235, true, (405699/1000000)⟩, ⟨234, true, (371449/1000000)⟩, ⟨25, true, (76557/200000)⟩, ⟨346, true, (15211/100000)⟩, ⟨26, true, (24443/200000)⟩, ⟨157, true, (30047/250000)⟩, ⟨127, true, (125013/500000)⟩, ⟨467, true, (133493/1000000)⟩, ⟨567, true, (51149/500000)⟩, ⟨67, true, (146513/1000000)⟩, ⟨236, true, (126339/1000000)⟩, ⟨568, true, (98493/500000)⟩, ⟨468, true, (15269/100000)⟩, ⟨123, true, (18147/50000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2593368461/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (8497385494517/12550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112233/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 19, 21, 24, 25, 26, 28, 31, 32, 33, 34, 35, 39, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 54, [15, 19, 51, 53, 27, 44, 32], ⟨357, true, (4077/25000)⟩⟩, ⟨.polynomial 22, [8, 24, 59, 48, 12, 23, 38], ⟨678, true, (25349/250000)⟩⟩, ⟨.polynomial 47, [66, 27, 16, 59, 18, 48, 39], ⟨268, true, (52281/500000)⟩⟩, ⟨.polynomial 24, [7, 62, 56], ⟨25, true, (48867/125000)⟩⟩, ⟨.polynomial 55, [41, 63, 3], ⟨37, false, (124083/200000)⟩⟩, ⟨.polynomial 25, [17, 28, 52], ⟨37, true, (70621/200000)⟩⟩, ⟨.polynomial 26, [66, 15, 47], ⟨14, true, (165553/500000)⟩⟩, ⟨.polynomial 27, [7, 64, 33], ⟨48, true, (424401/1000000)⟩⟩]
def state17 : List Endpoint := [⟨48, true, (424401/1000000)⟩, ⟨14, true, (165553/500000)⟩, ⟨37, true, (70621/200000)⟩, ⟨37, false, (124083/200000)⟩, ⟨25, true, (48867/125000)⟩, ⟨268, true, (52281/500000)⟩, ⟨678, true, (25349/250000)⟩, ⟨357, true, (4077/25000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 56, [32, 9, 55], ⟨237, true, (328891/1000000)⟩⟩, ⟨.polynomial 48, [63, 6, 35], ⟨248, true, (87563/250000)⟩⟩, ⟨.polynomial 30, [13, 7, 35], ⟨258, true, (447151/1000000)⟩⟩, ⟨.polynomial 32, [59, 58, 16], ⟨137, true, (335781/1000000)⟩⟩, ⟨.polynomial 33, [53, 33, 17], ⟨146, true, (188137/500000)⟩⟩, ⟨.polynomial 34, [32, 35, 18], ⟨156, true, (372267/1000000)⟩⟩, ⟨.polynomial 35, [29], ⟨123, true, (371449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [53, 68, 74, 19, 25, 0, 43], ⟨137, false, (278013/500000)⟩⟩]
def state18 : List Endpoint := [⟨137, false, (278013/500000)⟩, ⟨123, true, (371449/1000000)⟩, ⟨156, true, (372267/1000000)⟩, ⟨146, true, (188137/500000)⟩, ⟨137, true, (335781/1000000)⟩, ⟨258, true, (447151/1000000)⟩, ⟨248, true, (87563/250000)⟩, ⟨237, true, (328891/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [54, 69, 75, 20, 8, 6, 59], ⟨478, true, (173853/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [55, 70, 76, 21, 75, 6], ⟨578, true, (156741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [55, 17, 77, 12, 29, 53], ⟨78, false, (305019/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [14, 66, 42, 31, 80, 71, 63], ⟨456, true, (25617/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [15, 67, 43, 32, 12, 70, 3], ⟨468, true, (3937/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [16, 68, 44, 33, 79, 28, 3], ⟨568, true, (49489/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [58, 63, 31, 82, 40, 76, 30], ⟨267, true, (55721/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 21, 80, 46, 87, 14, 79], ⟨236, true, (128961/1000000)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (128961/1000000)⟩, ⟨267, true, (55721/500000)⟩, ⟨568, true, (49489/250000)⟩, ⟨468, true, (3937/25000)⟩, ⟨456, true, (25617/200000)⟩, ⟨78, false, (305019/500000)⟩, ⟨578, true, (156741/1000000)⟩, ⟨478, true, (173853/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 41, 78, 0, 28, 18, 84], ⟨67, true, (3109/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [59, 42, 79, 1, 78, 24, 69], ⟨567, true, (823/8000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [57, 5, 23, 80, 22, 87, 84], ⟨56, true, (364187/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [57, 46, 47, 80, 42, 79, 78], ⟨347, true, (224147/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [58, 47, 48, 81, 82, 8, 15], ⟨467, true, (67827/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [58, 70, 17, 1, 39, 22], ⟨17, true, (148991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [59, 71, 18, 2, 15, 85], ⟨127, true, (31799/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [60, 72, 19, 3, 80, 76], ⟨157, true, (120951/1000000)⟩⟩]
def state20 : List Endpoint := [⟨157, true, (120951/1000000)⟩, ⟨127, true, (31799/125000)⟩, ⟨17, true, (148991/1000000)⟩, ⟨467, true, (67827/500000)⟩, ⟨347, true, (224147/1000000)⟩, ⟨56, true, (364187/1000000)⟩, ⟨567, true, (823/8000)⟩, ⟨67, true, (3109/20000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨157, true, (120951/1000000)⟩, ⟨127, true, (31799/125000)⟩, ⟨17, true, (148991/1000000)⟩, ⟨467, true, (67827/500000)⟩, ⟨347, true, (224147/1000000)⟩, ⟨56, true, (364187/1000000)⟩, ⟨567, true, (823/8000)⟩, ⟨67, true, (3109/20000)⟩, ⟨236, true, (128961/1000000)⟩, ⟨267, true, (55721/500000)⟩, ⟨568, true, (49489/250000)⟩, ⟨468, true, (3937/25000)⟩, ⟨456, true, (25617/200000)⟩, ⟨78, false, (305019/500000)⟩, ⟨137, false, (278013/500000)⟩, ⟨123, true, (371449/1000000)⟩, ⟨156, true, (372267/1000000)⟩, ⟨137, true, (335781/1000000)⟩, ⟨25, true, (48867/125000)⟩, ⟨357, true, (4077/25000)⟩, ⟨247, true, (5661/31250)⟩, ⟨256, true, (145603/1000000)⟩, ⟨167, true, (149781/1000000)⟩, ⟨356, true, (145461/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨569, true, (160479/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2593368461/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (8497385494517/12550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112233/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 28, 31, 34, 35, 37, 38, 39, 43, 45, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [27, 16, 46, 23, 28, 43], ⟨146, false, (624929/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [28, 1, 18, 20, 63, 19, 62], ⟨27, true, (207137/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [16, 24, 47, 48, 51, 6], ⟨346, true, (153567/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 25, 6, 42, 43, 41, 29], ⟨579, true, (31731/250000)⟩⟩, ⟨.polynomial 37, [2, 61, 55], ⟨25, true, (393137/1000000)⟩⟩, ⟨.polynomial 38, [63, 7, 44], ⟨14, true, (334991/1000000)⟩⟩, ⟨.polynomial 49, [14, 58, 3], ⟨234, true, (46941/125000)⟩⟩, ⟨.polynomial 39, [15, 28, 30], ⟨235, true, (16801/40000)⟩⟩]
def state21 : List Endpoint := [⟨235, true, (16801/40000)⟩, ⟨234, true, (46941/125000)⟩, ⟨14, true, (334991/1000000)⟩, ⟨25, true, (393137/1000000)⟩, ⟨579, true, (31731/250000)⟩, ⟨346, true, (153567/1000000)⟩, ⟨27, true, (207137/1000000)⟩, ⟨146, false, (624929/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 40, [16, 17, 53], ⟨237, true, (333403/1000000)⟩⟩, ⟨.polynomial 41, [15, 5, 46], ⟨569, true, (322799/1000000)⟩⟩, ⟨.polynomial 2, [70, 65, 35, 15, 44], ⟨36, true, (114269/1000000)⟩⟩, ⟨.polynomial 51, [6, 61, 70, 3, 46], ⟨245, true, (23637/125000)⟩⟩, ⟨.polynomial 8, [73, 61, 6, 27, 43], ⟨13, true, (107801/500000)⟩⟩, ⟨.polynomial 42, [0, 52, 7, 30, 41], ⟨17, true, (151209/1000000)⟩⟩, ⟨.polynomial 16, [20, 39, 59, 70, 33, 69, 27], ⟨356, true, (9197/62500)⟩⟩, ⟨.polynomial 17, [61, 35, 60, 68, 32, 67, 48], ⟨167, true, (37979/250000)⟩⟩]
def state22 : List Endpoint := [⟨167, true, (37979/250000)⟩, ⟨356, true, (9197/62500)⟩, ⟨17, true, (151209/1000000)⟩, ⟨13, true, (107801/500000)⟩, ⟨245, true, (23637/125000)⟩, ⟨36, true, (114269/1000000)⟩, ⟨569, true, (322799/1000000)⟩, ⟨237, true, (333403/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 43, [11, 33, 67, 3, 73, 31, 43], ⟨27, true, (212897/1000000)⟩⟩, ⟨.polynomial 44, [5, 63, 29, 32, 69, 64, 45], ⟨256, true, (147981/1000000)⟩⟩, ⟨.polynomial 45, [6, 35, 60, 33, 69, 67, 45], ⟨247, true, (18549/100000)⟩⟩, ⟨.polynomial 53, [71, 36, 22, 34, 0, 65, 47], ⟨267, true, (112797/1000000)⟩⟩, ⟨.polynomial 46, [12, 59, 71, 69, 11, 63, 51], ⟨357, true, (82591/500000)⟩⟩, ⟨.polynomial 21, [83, 33, 81, 73, 16, 18, 53], ⟨46, true, (181711/1000000)⟩⟩, ⟨.polynomial 22, [46, 29, 78, 67, 47, 28, 57], ⟨678, true, (51229/500000)⟩⟩, ⟨.polynomial 47, [85, 33, 15, 78, 18, 67, 58], ⟨268, true, (26821/250000)⟩⟩]
def state23 : List Endpoint := [⟨268, true, (26821/250000)⟩, ⟨678, true, (51229/500000)⟩, ⟨46, true, (181711/1000000)⟩, ⟨357, true, (82591/500000)⟩, ⟨267, true, (112797/1000000)⟩, ⟨247, true, (18549/100000)⟩, ⟨256, true, (147981/1000000)⟩, ⟨27, true, (212897/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 24, [7, 81, 75], ⟨25, true, (398897/1000000)⟩⟩, ⟨.polynomial 55, [60, 82, 4], ⟨37, false, (618313/1000000)⟩⟩, ⟨.polynomial 25, [15, 33, 71], ⟨37, true, (362719/1000000)⟩⟩, ⟨.polynomial 26, [85, 13, 66], ⟨14, true, (337209/1000000)⟩⟩, ⟨.polynomial 27, [6, 83, 39], ⟨48, true, (432191/1000000)⟩⟩, ⟨.polynomial 56, [37, 9, 74], ⟨237, true, (167379/500000)⟩⟩, ⟨.polynomial 48, [82, 6, 41], ⟨248, true, (89441/250000)⟩⟩, ⟨.polynomial 30, [13, 7, 41], ⟨258, true, (453221/1000000)⟩⟩]
def state24 : List Endpoint := [⟨258, true, (453221/1000000)⟩, ⟨248, true, (89441/250000)⟩, ⟨237, true, (167379/500000)⟩, ⟨48, true, (432191/1000000)⟩, ⟨14, true, (337209/1000000)⟩, ⟨37, true, (362719/1000000)⟩, ⟨37, false, (618313/1000000)⟩, ⟨25, true, (398897/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 32, [78, 77, 16], ⟨137, true, (84479/250000)⟩⟩, ⟨.polynomial 33, [72, 36, 17], ⟨146, true, (38057/100000)⟩⟩, ⟨.polynomial 34, [34, 40, 18], ⟨156, true, (187871/500000)⟩⟩, ⟨.polynomial 35, [28], ⟨123, true, (46941/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [72, 87, 93, 19, 23, 0, 63], ⟨137, false, (554521/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [73, 88, 94, 20, 8, 6, 78], ⟨478, true, (35191/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [74, 89, 95, 21, 94, 6], ⟨578, true, (6303/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [74, 18, 96, 12, 64, 73], ⟨78, false, (9499/15625)⟩⟩]
def state25 : List Endpoint := [⟨78, false, (9499/15625)⟩, ⟨578, true, (6303/40000)⟩, ⟨478, true, (35191/200000)⟩, ⟨137, false, (554521/1000000)⟩, ⟨123, true, (46941/125000)⟩, ⟨156, true, (187871/500000)⟩, ⟨146, true, (38057/100000)⟩, ⟨137, true, (84479/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨78, false, (9499/15625)⟩, ⟨578, true, (6303/40000)⟩, ⟨478, true, (35191/200000)⟩, ⟨137, false, (554521/1000000)⟩, ⟨123, true, (46941/125000)⟩, ⟨156, true, (187871/500000)⟩, ⟨146, true, (38057/100000)⟩, ⟨137, true, (84479/250000)⟩, ⟨237, true, (167379/500000)⟩, ⟨48, true, (432191/1000000)⟩, ⟨14, true, (337209/1000000)⟩, ⟨37, true, (362719/1000000)⟩, ⟨37, false, (618313/1000000)⟩, ⟨25, true, (398897/1000000)⟩, ⟨268, true, (26821/250000)⟩, ⟨678, true, (51229/500000)⟩, ⟨357, true, (82591/500000)⟩, ⟨267, true, (112797/1000000)⟩, ⟨247, true, (18549/100000)⟩, ⟨256, true, (147981/1000000)⟩, ⟨27, true, (212897/1000000)⟩, ⟨167, true, (37979/250000)⟩, ⟨356, true, (9197/62500)⟩, ⟨13, true, (107801/500000)⟩, ⟨36, true, (114269/1000000)⟩, ⟨569, true, (322799/1000000)⟩, ⟨234, true, (46941/125000)⟩, ⟨346, true, (153567/1000000)⟩, ⟨157, true, (120951/1000000)⟩, ⟨127, true, (31799/125000)⟩, ⟨67, true, (3109/20000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2593368461/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (8497385494517/12550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112233/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 33, 37, 40, 41, 47, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [12, 51, 30, 24, 65, 56, 48], ⟨456, true, (25729/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [13, 52, 31, 25, 10, 55, 3], ⟨468, true, (39837/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [14, 53, 32, 26, 64, 33, 3], ⟨568, true, (39703/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 18, 64, 33, 71, 11, 63], ⟨236, true, (129983/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [43, 31, 62, 0, 24, 15, 68], ⟨67, true, (19863/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [44, 32, 63, 1, 62, 21, 53], ⟨567, true, (103171/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [42, 4, 20, 64, 19, 71, 68], ⟨56, true, (183213/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [42, 35, 36, 64, 33, 63, 62], ⟨347, true, (14061/62500)⟩⟩]
def state26 : List Endpoint := [⟨347, true, (14061/62500)⟩, ⟨56, true, (183213/500000)⟩, ⟨567, true, (103171/1000000)⟩, ⟨67, true, (19863/125000)⟩, ⟨236, true, (129983/1000000)⟩, ⟨568, true, (39703/200000)⟩, ⟨468, true, (39837/250000)⟩, ⟨456, true, (25729/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [43, 36, 37, 65, 66, 7, 14], ⟨467, true, (136499/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [43, 54, 16, 1, 32, 19], ⟨17, true, (152881/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [44, 55, 17, 2, 14, 69], ⟨127, true, (256191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [45, 56, 18, 3, 64, 60], ⟨157, true, (121251/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [45, 17, 64, 34, 46, 61], ⟨146, false, (311619/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [16, 34, 64, 65, 68, 5], ⟨346, true, (154123/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 35, 5, 59, 60, 58, 39], ⟨579, true, (12729/100000)⟩⟩, ⟨.polynomial 38, [79, 5, 60], ⟨14, true, (338881/1000000)⟩⟩]
def state27 : List Endpoint := [⟨14, true, (338881/1000000)⟩, ⟨579, true, (12729/100000)⟩, ⟨346, true, (154123/1000000)⟩, ⟨146, false, (311619/500000)⟩, ⟨157, true, (121251/1000000)⟩, ⟨127, true, (256191/1000000)⟩, ⟨17, true, (152881/1000000)⟩, ⟨467, true, (136499/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 57, [56, 9, 77], ⟨568, false, (417069/1000000)⟩⟩, ⟨.polynomial 49, [13, 75, 3], ⟨234, true, (188553/500000)⟩⟩, ⟨.polynomial 39, [14, 37, 40], ⟨235, true, (106279/250000)⟩⟩, ⟨.polynomial 40, [15, 36, 70], ⟨237, true, (16789/50000)⟩⟩, ⟨.polynomial 41, [14, 5, 63], ⟨569, true, (323461/1000000)⟩⟩, ⟨.polynomial 51, [34, 77, 86, 2, 62], ⟨245, true, (23941/125000)⟩⟩, ⟨.polynomial 8, [89, 77, 6, 26, 59], ⟨13, true, (218827/1000000)⟩⟩, ⟨.polynomial 42, [0, 68, 7, 30, 57], ⟨17, true, (153867/1000000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (153867/1000000)⟩, ⟨13, true, (218827/1000000)⟩, ⟨245, true, (23941/125000)⟩, ⟨569, true, (323461/1000000)⟩, ⟨237, true, (16789/50000)⟩, ⟨235, true, (106279/250000)⟩, ⟨234, true, (188553/500000)⟩, ⟨568, false, (417069/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 58, [17, 74, 85, 46, 7], ⟨36, true, (2863/25000)⟩⟩, ⟨.polynomial 16, [19, 57, 76, 87, 41, 86, 25], ⟨356, true, (14803/100000)⟩⟩, ⟨.polynomial 17, [78, 44, 77, 85, 33, 84, 65], ⟨167, true, (38207/250000)⟩⟩, ⟨.polynomial 43, [40, 34, 84, 4, 90, 31, 60], ⟨27, true, (216851/1000000)⟩⟩, ⟨.polynomial 44, [6, 80, 27, 32, 86, 81, 62], ⟨256, true, (5963/40000)⟩⟩, ⟨.polynomial 45, [7, 36, 77, 33, 86, 84, 62], ⟨247, true, (187321/1000000)⟩⟩, ⟨.polynomial 53, [88, 37, 21, 34, 0, 82, 64], ⟨267, true, (28553/250000)⟩⟩, ⟨.polynomial 46, [12, 76, 88, 86, 11, 80, 68], ⟨357, true, (166057/1000000)⟩⟩]
def state29 : List Endpoint := [⟨357, true, (166057/1000000)⟩, ⟨267, true, (28553/250000)⟩, ⟨247, true, (187321/1000000)⟩, ⟨256, true, (5963/40000)⟩, ⟨27, true, (216851/1000000)⟩, ⟨167, true, (38207/250000)⟩, ⟨356, true, (14803/100000)⟩, ⟨36, true, (2863/25000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨357, true, (166057/1000000)⟩, ⟨267, true, (28553/250000)⟩, ⟨247, true, (187321/1000000)⟩, ⟨256, true, (5963/40000)⟩, ⟨27, true, (216851/1000000)⟩, ⟨167, true, (38207/250000)⟩, ⟨356, true, (14803/100000)⟩, ⟨36, true, (2863/25000)⟩, ⟨17, true, (153867/1000000)⟩, ⟨13, true, (218827/1000000)⟩, ⟨569, true, (323461/1000000)⟩, ⟨235, true, (106279/250000)⟩, ⟨234, true, (188553/500000)⟩, ⟨346, true, (154123/1000000)⟩, ⟨157, true, (121251/1000000)⟩, ⟨127, true, (256191/1000000)⟩, ⟨467, true, (136499/1000000)⟩, ⟨567, true, (103171/1000000)⟩, ⟨67, true, (19863/125000)⟩, ⟨236, true, (129983/1000000)⟩, ⟨568, true, (39703/200000)⟩, ⟨468, true, (39837/250000)⟩, ⟨456, true, (25729/200000)⟩, ⟨25, true, (398897/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2593368461/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (8497385494517/12550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112233/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 18, 20, 21, 23, 26, 27, 28, 29, 30, 31, 45, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 21, [61, 22, 59, 51, 23, 13, 31], ⟨46, true, (733/4000)⟩⟩, ⟨.polynomial 22, [25, 19, 56, 45, 26, 18, 35], ⟨678, true, (25719/250000)⟩⟩, ⟨.polynomial 47, [63, 22, 13, 56, 25, 45, 36], ⟨268, true, (54247/500000)⟩⟩, ⟨.polynomial 24, [7, 59, 53], ⟨25, true, (402851/1000000)⟩⟩, ⟨.polynomial 55, [38, 60, 4], ⟨37, false, (308719/500000)⟩⟩, ⟨.polynomial 25, [12, 23, 49], ⟨37, true, (45803/125000)⟩⟩, ⟨.polynomial 26, [63, 14, 44], ⟨14, true, (339867/1000000)⟩⟩, ⟨.polynomial 27, [6, 61, 28], ⟨48, true, (217799/500000)⟩⟩]
def state30 : List Endpoint := [⟨48, true, (217799/500000)⟩, ⟨14, true, (339867/1000000)⟩, ⟨37, true, (45803/125000)⟩, ⟨37, false, (308719/500000)⟩, ⟨25, true, (402851/1000000)⟩, ⟨268, true, (54247/500000)⟩, ⟨678, true, (25719/250000)⟩, ⟨46, true, (733/4000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 56, [27, 9, 52], ⟨237, true, (67439/200000)⟩⟩, ⟨.polynomial 48, [60, 6, 30], ⟨248, true, (180421/500000)⟩⟩, ⟨.polynomial 30, [13, 7, 30], ⟨258, true, (114021/250000)⟩⟩, ⟨.polynomial 32, [56, 55, 16], ⟨137, true, (84707/250000)⟩⟩, ⟨.polynomial 33, [50, 28, 17], ⟨146, true, (382327/1000000)⟩⟩, ⟨.polynomial 34, [27, 30, 18], ⟨156, true, (1509/4000)⟩⟩, ⟨.polynomial 35, [26], ⟨123, true, (188553/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [50, 65, 71, 19, 24, 0, 41], ⟨137, false, (553861/1000000)⟩⟩]
def state31 : List Endpoint := [⟨137, false, (553861/1000000)⟩, ⟨123, true, (188553/500000)⟩, ⟨156, true, (1509/4000)⟩, ⟨146, true, (382327/1000000)⟩, ⟨137, true, (84707/250000)⟩, ⟨258, true, (114021/250000)⟩, ⟨248, true, (180421/500000)⟩, ⟨237, true, (67439/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [51, 66, 72, 20, 8, 6, 56], ⟨478, true, (88423/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [52, 67, 73, 21, 72, 6], ⟨578, true, (9873/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [52, 18, 74, 12, 43, 51], ⟨78, false, (607061/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [14, 63, 37, 26, 77, 68, 60], ⟨456, true, (64433/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [15, 64, 38, 27, 12, 67, 3], ⟨468, true, (80077/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [16, 65, 39, 28, 76, 45, 3], ⟨568, true, (39751/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 20, 76, 40, 83, 13, 75], ⟨236, true, (130409/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [55, 36, 74, 0, 27, 17, 80], ⟨67, true, (3209/20000)⟩⟩]
def state32 : List Endpoint := [⟨67, true, (3209/20000)⟩, ⟨236, true, (130409/1000000)⟩, ⟨568, true, (39751/200000)⟩, ⟨468, true, (80077/500000)⟩, ⟨456, true, (64433/500000)⟩, ⟨78, false, (607061/1000000)⟩, ⟨578, true, (9873/62500)⟩, ⟨478, true, (88423/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [56, 37, 75, 1, 74, 24, 65], ⟨567, true, (51647/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [54, 4, 22, 76, 21, 83, 80], ⟨56, true, (91883/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [54, 40, 41, 76, 38, 75, 74], ⟨347, true, (2253/10000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [55, 41, 42, 77, 78, 7, 14], ⟨467, true, (34211/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [55, 66, 16, 1, 37, 21], ⟨17, true, (154601/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [56, 67, 17, 2, 14, 81], ⟨127, true, (256943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [57, 68, 18, 3, 76, 72], ⟨157, true, (6069/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [57, 17, 76, 37, 58, 73], ⟨146, false, (15559/25000)⟩⟩]
def state33 : List Endpoint := [⟨146, false, (15559/25000)⟩, ⟨157, true, (6069/50000)⟩, ⟨127, true, (256943/1000000)⟩, ⟨17, true, (154601/1000000)⟩, ⟨467, true, (34211/250000)⟩, ⟨347, true, (2253/10000)⟩, ⟨56, true, (91883/250000)⟩, ⟨567, true, (51647/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [16, 37, 76, 77, 80, 5], ⟨346, true, (154361/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 38, 5, 71, 72, 70, 43], ⟨579, true, (63719/500000)⟩⟩, ⟨.polynomial 38, [91, 5, 72], ⟨14, true, (340601/1000000)⟩⟩, ⟨.polynomial 57, [68, 9, 89], ⟨568, false, (415963/1000000)⟩⟩, ⟨.polynomial 49, [13, 87, 3], ⟨234, true, (37777/100000)⟩⟩, ⟨.polynomial 39, [14, 40, 43], ⟨235, true, (213757/500000)⟩⟩, ⟨.polynomial 40, [15, 39, 82], ⟨237, true, (337621/1000000)⟩⟩, ⟨.polynomial 41, [14, 5, 75], ⟨569, true, (80933/250000)⟩⟩]
def state34 : List Endpoint := [⟨569, true, (80933/250000)⟩, ⟨237, true, (337621/1000000)⟩, ⟨235, true, (213757/500000)⟩, ⟨234, true, (37777/100000)⟩, ⟨568, false, (415963/1000000)⟩, ⟨14, true, (340601/1000000)⟩, ⟨579, true, (63719/500000)⟩, ⟨346, true, (154361/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨569, true, (80933/250000)⟩, ⟨237, true, (337621/1000000)⟩, ⟨235, true, (213757/500000)⟩, ⟨234, true, (37777/100000)⟩, ⟨568, false, (415963/1000000)⟩, ⟨14, true, (340601/1000000)⟩, ⟨346, true, (154361/1000000)⟩, ⟨157, true, (6069/50000)⟩, ⟨127, true, (256943/1000000)⟩, ⟨467, true, (34211/250000)⟩, ⟨56, true, (91883/250000)⟩, ⟨567, true, (51647/500000)⟩, ⟨67, true, (3209/20000)⟩, ⟨236, true, (130409/1000000)⟩, ⟨568, true, (39751/200000)⟩, ⟨468, true, (80077/500000)⟩, ⟨456, true, (64433/500000)⟩, ⟨78, false, (607061/1000000)⟩, ⟨123, true, (188553/500000)⟩, ⟨137, true, (84707/250000)⟩, ⟨25, true, (402851/1000000)⟩, ⟨357, true, (166057/1000000)⟩, ⟨247, true, (187321/1000000)⟩, ⟨356, true, (14803/100000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2593368461/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (8497385494517/12550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112233/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 25, 28, 36, 40, 42, 46, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 51, [20, 49, 58, 2, 34], ⟨245, true, (12053/62500)⟩⟩, ⟨.polynomial 8, [61, 49, 6, 19, 31], ⟨13, true, (220177/1000000)⟩⟩, ⟨.polynomial 42, [0, 40, 7, 21, 29], ⟨17, true, (38757/250000)⟩⟩, ⟨.polynomial 58, [13, 46, 57, 26, 7], ⟨36, true, (28817/250000)⟩⟩, ⟨.polynomial 16, [15, 29, 48, 59, 25, 58, 21], ⟨356, true, (148397/1000000)⟩⟩, ⟨.polynomial 17, [50, 27, 49, 57, 24, 56, 37], ⟨167, true, (76607/500000)⟩⟩, ⟨.polynomial 43, [26, 25, 56, 4, 62, 24, 32], ⟨27, true, (43821/200000)⟩⟩, ⟨.polynomial 44, [6, 52, 23, 25, 58, 53, 34], ⟨256, true, (74771/500000)⟩⟩]
def state35 : List Endpoint := [⟨256, true, (74771/500000)⟩, ⟨27, true, (43821/200000)⟩, ⟨167, true, (76607/500000)⟩, ⟨356, true, (148397/1000000)⟩, ⟨36, true, (28817/250000)⟩, ⟨17, true, (38757/250000)⟩, ⟨13, true, (220177/1000000)⟩, ⟨245, true, (12053/62500)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 45, [7, 27, 49, 26, 58, 56, 34], ⟨247, true, (94099/500000)⟩⟩, ⟨.polynomial 53, [60, 28, 18, 27, 0, 54, 36], ⟨267, true, (28699/250000)⟩⟩, ⟨.polynomial 46, [12, 48, 60, 58, 11, 52, 40], ⟨357, true, (166571/1000000)⟩⟩, ⟨.polynomial 21, [72, 27, 70, 62, 31, 17, 42], ⟨46, true, (92107/500000)⟩⟩, ⟨.polynomial 22, [36, 24, 67, 56, 37, 23, 46], ⟨678, true, (51531/500000)⟩⟩, ⟨.polynomial 47, [74, 27, 15, 67, 33, 56, 47], ⟨268, true, (54597/500000)⟩⟩, ⟨.polynomial 24, [7, 70, 64], ⟨25, true, (81021/200000)⟩⟩, ⟨.polynomial 55, [49, 71, 4], ⟨37, false, (154231/250000)⟩⟩]
def state36 : List Endpoint := [⟨37, false, (154231/250000)⟩, ⟨25, true, (81021/200000)⟩, ⟨268, true, (54597/500000)⟩, ⟨678, true, (51531/500000)⟩, ⟨46, true, (92107/500000)⟩, ⟨357, true, (166571/1000000)⟩, ⟨267, true, (28699/250000)⟩, ⟨247, true, (94099/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 25, [12, 28, 60], ⟨37, true, (184359/500000)⟩⟩, ⟨.polynomial 26, [74, 14, 55], ⟨14, true, (85257/250000)⟩⟩, ⟨.polynomial 27, [6, 72, 33], ⟨48, true, (54671/125000)⟩⟩, ⟨.polynomial 56, [32, 9, 63], ⟨237, true, (67641/200000)⟩⟩, ⟨.polynomial 48, [71, 6, 35], ⟨248, true, (90587/250000)⟩⟩, ⟨.polynomial 30, [13, 7, 35], ⟨258, true, (457491/1000000)⟩⟩, ⟨.polynomial 32, [67, 66, 16], ⟨137, true, (169607/500000)⟩⟩, ⟨.polynomial 33, [61, 32, 17], ⟨146, true, (191529/500000)⟩⟩]
def state37 : List Endpoint := [⟨146, true, (191529/500000)⟩, ⟨137, true, (169607/500000)⟩, ⟨258, true, (457491/1000000)⟩, ⟨248, true, (90587/250000)⟩, ⟨237, true, (67641/200000)⟩, ⟨48, true, (54671/125000)⟩, ⟨14, true, (85257/250000)⟩, ⟨37, true, (184359/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 34, [31, 35, 18], ⟨156, true, (11809/31250)⟩⟩, ⟨.polynomial 35, [28], ⟨123, true, (37777/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [61, 76, 82, 19, 24, 0, 52], ⟨137, false, (34599/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [62, 77, 83, 20, 8, 6, 67], ⟨478, true, (11081/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [63, 78, 84, 21, 83, 6], ⟨578, true, (158161/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [63, 18, 85, 12, 54, 62], ⟨78, false, (606547/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [14, 74, 42, 26, 88, 79, 71], ⟨456, true, (128973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [15, 75, 43, 27, 12, 78, 3], ⟨468, true, (80331/500000)⟩⟩]
def state38 : List Endpoint := [⟨468, true, (80331/500000)⟩, ⟨456, true, (128973/1000000)⟩, ⟨78, false, (606547/1000000)⟩, ⟨578, true, (158161/1000000)⟩, ⟨478, true, (11081/62500)⟩, ⟨137, false, (34599/62500)⟩, ⟨123, true, (37777/100000)⟩, ⟨156, true, (11809/31250)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [16, 76, 44, 28, 87, 56, 3], ⟨568, true, (49737/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 20, 87, 45, 94, 13, 86], ⟨236, true, (32649/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [66, 40, 85, 0, 27, 17, 91], ⟨67, true, (32269/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [67, 41, 86, 1, 85, 24, 76], ⟨567, true, (51683/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [65, 4, 22, 87, 21, 94, 91], ⟨56, true, (23011/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [65, 44, 45, 87, 40, 86, 85], ⟨347, true, (112719/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [66, 45, 46, 88, 89, 7, 14], ⟨467, true, (4281/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [66, 77, 16, 1, 37, 21], ⟨17, true, (155343/1000000)⟩⟩]
def state39 : List Endpoint := [⟨17, true, (155343/1000000)⟩, ⟨467, true, (4281/31250)⟩, ⟨347, true, (112719/500000)⟩, ⟨56, true, (23011/62500)⟩, ⟨567, true, (51683/500000)⟩, ⟨67, true, (32269/200000)⟩, ⟨236, true, (32649/250000)⟩, ⟨568, true, (49737/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨17, true, (155343/1000000)⟩, ⟨467, true, (4281/31250)⟩, ⟨347, true, (112719/500000)⟩, ⟨56, true, (23011/62500)⟩, ⟨567, true, (51683/500000)⟩, ⟨67, true, (32269/200000)⟩, ⟨236, true, (32649/250000)⟩, ⟨568, true, (49737/250000)⟩, ⟨468, true, (80331/500000)⟩, ⟨456, true, (128973/1000000)⟩, ⟨78, false, (606547/1000000)⟩, ⟨137, false, (34599/62500)⟩, ⟨123, true, (37777/100000)⟩, ⟨156, true, (11809/31250)⟩, ⟨137, true, (169607/500000)⟩, ⟨25, true, (81021/200000)⟩, ⟨357, true, (166571/1000000)⟩, ⟨267, true, (28699/250000)⟩, ⟨247, true, (94099/500000)⟩, ⟨256, true, (74771/500000)⟩, ⟨167, true, (76607/500000)⟩, ⟨356, true, (148397/1000000)⟩, ⟨569, true, (80933/250000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2593368461/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (8497385494517/12550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112233/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 25, 29, 30, 31, 32, 34, 35, 40, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [26, 37, 14, 2, 12, 51], ⟨127, true, (12863/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [27, 38, 15, 3, 46, 42], ⟨157, true, (60717/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [27, 15, 46, 23, 28, 43], ⟨146, false, (621993/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [14, 23, 46, 47, 50, 5], ⟨346, true, (77231/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 24, 5, 41, 42, 40, 26], ⟨579, true, (63749/500000)⟩⟩, ⟨.polynomial 38, [61, 5, 42], ⟨14, true, (341343/1000000)⟩⟩, ⟨.polynomial 57, [38, 9, 59], ⟨568, false, (415319/1000000)⟩⟩, ⟨.polynomial 49, [13, 57, 3], ⟨234, true, (189029/500000)⟩⟩]
def state40 : List Endpoint := [⟨234, true, (189029/500000)⟩, ⟨568, false, (415319/1000000)⟩, ⟨14, true, (341343/1000000)⟩, ⟨579, true, (63749/500000)⟩, ⟨346, true, (77231/500000)⟩, ⟨146, false, (621993/1000000)⟩, ⟨157, true, (60717/500000)⟩, ⟨127, true, (12863/50000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 39, [14, 27, 29], ⟨235, true, (85707/200000)⟩⟩, ⟨.polynomial 40, [15, 26, 52], ⟨237, true, (42299/125000)⟩⟩, ⟨.polynomial 41, [14, 5, 45], ⟨569, true, (40483/125000)⟩⟩, ⟨.polynomial 51, [26, 59, 68, 2, 44], ⟨245, true, (193491/1000000)⟩⟩, ⟨.polynomial 8, [71, 59, 6, 24, 41], ⟨13, true, (44151/200000)⟩⟩, ⟨.polynomial 42, [0, 50, 7, 27, 39], ⟨17, true, (155527/1000000)⟩⟩, ⟨.polynomial 58, [17, 56, 67, 35, 7], ⟨36, true, (115673/1000000)⟩⟩, ⟨.polynomial 16, [19, 39, 58, 69, 31, 68, 25], ⟨356, true, (74307/500000)⟩⟩]
def state41 : List Endpoint := [⟨356, true, (74307/500000)⟩, ⟨36, true, (115673/1000000)⟩, ⟨17, true, (155527/1000000)⟩, ⟨13, true, (44151/200000)⟩, ⟨245, true, (193491/1000000)⟩, ⟨569, true, (40483/125000)⟩, ⟨237, true, (42299/125000)⟩, ⟨235, true, (85707/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 17, [60, 34, 59, 67, 30, 66, 47], ⟨167, true, (9587/62500)⟩⟩, ⟨.polynomial 43, [32, 31, 66, 4, 72, 29, 42], ⟨27, true, (110143/500000)⟩⟩, ⟨.polynomial 44, [6, 62, 27, 30, 68, 63, 44], ⟨256, true, (74877/500000)⟩⟩, ⟨.polynomial 45, [7, 33, 59, 31, 68, 66, 44], ⟨247, true, (188603/1000000)⟩⟩, ⟨.polynomial 53, [70, 34, 21, 32, 0, 64, 46], ⟨267, true, (115047/1000000)⟩⟩, ⟨.polynomial 46, [12, 58, 70, 68, 11, 62, 50], ⟨357, true, (41697/250000)⟩⟩, ⟨.polynomial 21, [82, 31, 80, 72, 37, 18, 52], ⟨46, true, (184743/1000000)⟩⟩, ⟨.polynomial 22, [46, 28, 77, 66, 47, 27, 56], ⟨678, true, (10317/100000)⟩⟩]
def state42 : List Endpoint := [⟨678, true, (10317/100000)⟩, ⟨46, true, (184743/1000000)⟩, ⟨357, true, (41697/250000)⟩, ⟨267, true, (115047/1000000)⟩, ⟨247, true, (188603/1000000)⟩, ⟨256, true, (74877/500000)⟩, ⟨27, true, (110143/500000)⟩, ⟨167, true, (9587/62500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 47, [84, 31, 15, 77, 39, 66, 57], ⟨268, true, (54781/500000)⟩⟩, ⟨.polynomial 24, [7, 80, 74], ⟨25, true, (203143/500000)⟩⟩, ⟨.polynomial 55, [59, 81, 4], ⟨37, false, (616707/1000000)⟩⟩, ⟨.polynomial 25, [12, 32, 70], ⟨37, true, (185009/500000)⟩⟩, ⟨.polynomial 26, [84, 14, 65], ⟨14, true, (341527/1000000)⟩⟩, ⟨.polynomial 27, [6, 82, 37], ⟨48, true, (87681/200000)⟩⟩, ⟨.polynomial 56, [36, 9, 73], ⟨237, true, (338643/1000000)⟩⟩, ⟨.polynomial 48, [81, 6, 39], ⟨248, true, (45403/125000)⟩⟩]
def state43 : List Endpoint := [⟨248, true, (45403/125000)⟩, ⟨237, true, (338643/1000000)⟩, ⟨48, true, (87681/200000)⟩, ⟨14, true, (341527/1000000)⟩, ⟨37, true, (185009/500000)⟩, ⟨37, false, (616707/1000000)⟩, ⟨25, true, (203143/500000)⟩, ⟨268, true, (54781/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 30, [13, 7, 39], ⟨258, true, (57283/125000)⟩⟩, ⟨.polynomial 32, [77, 76, 16], ⟨137, true, (5303/15625)⟩⟩, ⟨.polynomial 33, [71, 35, 17], ⟨146, true, (47923/125000)⟩⟩, ⟨.polynomial 34, [33, 39, 18], ⟨156, true, (23637/62500)⟩⟩, ⟨.polynomial 35, [28], ⟨123, true, (189029/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [71, 86, 92, 19, 24, 0, 62], ⟨137, false, (110693/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [72, 87, 93, 20, 8, 6, 77], ⟨478, true, (177559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [73, 88, 94, 21, 93, 6], ⟨578, true, (39567/250000)⟩⟩]
def state44 : List Endpoint := [⟨578, true, (39567/250000)⟩, ⟨478, true, (177559/1000000)⟩, ⟨137, false, (110693/200000)⟩, ⟨123, true, (189029/500000)⟩, ⟨156, true, (23637/62500)⟩, ⟨146, true, (47923/125000)⟩, ⟨137, true, (5303/15625)⟩, ⟨258, true, (57283/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨578, true, (39567/250000)⟩, ⟨478, true, (177559/1000000)⟩, ⟨137, false, (110693/200000)⟩, ⟨123, true, (189029/500000)⟩, ⟨156, true, (23637/62500)⟩, ⟨146, true, (47923/125000)⟩, ⟨137, true, (5303/15625)⟩, ⟨237, true, (338643/1000000)⟩, ⟨48, true, (87681/200000)⟩, ⟨14, true, (341527/1000000)⟩, ⟨37, true, (185009/500000)⟩, ⟨37, false, (616707/1000000)⟩, ⟨25, true, (203143/500000)⟩, ⟨268, true, (54781/500000)⟩, ⟨678, true, (10317/100000)⟩, ⟨357, true, (41697/250000)⟩, ⟨267, true, (115047/1000000)⟩, ⟨247, true, (188603/1000000)⟩, ⟨256, true, (74877/500000)⟩, ⟨27, true, (110143/500000)⟩, ⟨167, true, (9587/62500)⟩, ⟨356, true, (74307/500000)⟩, ⟨36, true, (115673/1000000)⟩, ⟨13, true, (44151/200000)⟩, ⟨569, true, (40483/125000)⟩, ⟨234, true, (189029/500000)⟩, ⟨346, true, (77231/500000)⟩, ⟨157, true, (60717/500000)⟩, ⟨127, true, (12863/50000)⟩, ⟨67, true, (32269/200000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2593368461/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (8497385494517/12550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112233/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 32, 36, 38, 39, 45, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [40, 15, 62, 10, 31, 39], ⟨78, false, (60633/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [12, 51, 30, 23, 65, 56, 48], ⟨456, true, (12903/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [13, 52, 31, 24, 10, 55, 3], ⟨468, true, (160947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [14, 53, 32, 25, 64, 33, 3], ⟨568, true, (199043/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 18, 64, 33, 71, 11, 63], ⟨236, true, (130677/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [43, 31, 62, 0, 24, 15, 68], ⟨67, true, (5057/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [44, 32, 63, 1, 62, 21, 53], ⟨567, true, (103397/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [42, 4, 20, 64, 19, 71, 68], ⟨56, true, (184259/500000)⟩⟩]
def state45 : List Endpoint := [⟨56, true, (184259/500000)⟩, ⟨567, true, (103397/1000000)⟩, ⟨67, true, (5057/31250)⟩, ⟨236, true, (130677/1000000)⟩, ⟨568, true, (199043/1000000)⟩, ⟨468, true, (160947/1000000)⟩, ⟨456, true, (12903/100000)⟩, ⟨78, false, (60633/100000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [42, 35, 36, 64, 33, 63, 62], ⟨347, true, (225497/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [43, 36, 37, 65, 66, 7, 14], ⟨467, true, (137061/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [43, 54, 16, 1, 33, 19], ⟨17, true, (155667/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [44, 55, 17, 2, 14, 69], ⟨127, true, (51481/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [45, 56, 18, 3, 64, 60], ⟨157, true, (121459/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [45, 17, 64, 34, 46, 61], ⟨146, false, (38861/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [16, 34, 64, 65, 68, 5], ⟨346, true, (30901/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 35, 5, 59, 60, 58, 39], ⟨579, true, (12753/100000)⟩⟩]
def state46 : List Endpoint := [⟨579, true, (12753/100000)⟩, ⟨346, true, (30901/200000)⟩, ⟨146, false, (38861/62500)⟩, ⟨157, true, (121459/1000000)⟩, ⟨127, true, (51481/200000)⟩, ⟨17, true, (155667/1000000)⟩, ⟨467, true, (137061/1000000)⟩, ⟨347, true, (225497/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 38, [79, 5, 60], ⟨14, true, (341667/1000000)⟩⟩, ⟨.polynomial 57, [56, 9, 77], ⟨568, false, (414977/1000000)⟩⟩, ⟨.polynomial 49, [13, 75, 3], ⟨234, true, (189091/500000)⟩⟩, ⟨.polynomial 39, [14, 37, 40], ⟨235, true, (85809/200000)⟩⟩, ⟨.polynomial 40, [15, 36, 70], ⟨237, true, (84681/250000)⟩⟩, ⟨.polynomial 41, [14, 5, 63], ⟨569, true, (323927/1000000)⟩⟩, ⟨.polynomial 51, [34, 77, 86, 2, 62], ⟨245, true, (9691/50000)⟩⟩, ⟨.polynomial 8, [89, 77, 6, 26, 59], ⟨13, true, (221007/1000000)⟩⟩]
def state47 : List Endpoint := [⟨13, true, (221007/1000000)⟩, ⟨245, true, (9691/50000)⟩, ⟨569, true, (323927/1000000)⟩, ⟨237, true, (84681/250000)⟩, ⟨235, true, (85809/200000)⟩, ⟨234, true, (189091/500000)⟩, ⟨568, false, (414977/1000000)⟩, ⟨14, true, (341667/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 42, [0, 68, 7, 30, 57], ⟨17, true, (38937/250000)⟩⟩, ⟨.polynomial 58, [17, 74, 85, 46, 7], ⟨36, true, (115893/1000000)⟩⟩, ⟨.polynomial 16, [19, 57, 76, 87, 41, 86, 25], ⟨356, true, (29741/200000)⟩⟩, ⟨.polynomial 17, [78, 44, 77, 85, 33, 84, 65], ⟨167, true, (76737/500000)⟩⟩, ⟨.polynomial 43, [40, 34, 84, 4, 90, 31, 60], ⟨27, true, (220883/1000000)⟩⟩, ⟨.polynomial 44, [6, 80, 27, 32, 86, 81, 62], ⟨256, true, (4683/31250)⟩⟩, ⟨.polynomial 45, [7, 36, 77, 33, 86, 84, 62], ⟨247, true, (118/625)⟩⟩, ⟨.polynomial 53, [88, 37, 21, 34, 0, 82, 64], ⟨267, true, (57581/500000)⟩⟩]
def state48 : List Endpoint := [⟨267, true, (57581/500000)⟩, ⟨247, true, (118/625)⟩, ⟨256, true, (4683/31250)⟩, ⟨27, true, (220883/1000000)⟩, ⟨167, true, (76737/500000)⟩, ⟨356, true, (29741/200000)⟩, ⟨36, true, (115893/1000000)⟩, ⟨17, true, (38937/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨267, true, (57581/500000)⟩, ⟨247, true, (118/625)⟩, ⟨256, true, (4683/31250)⟩, ⟨27, true, (220883/1000000)⟩, ⟨167, true, (76737/500000)⟩, ⟨356, true, (29741/200000)⟩, ⟨36, true, (115893/1000000)⟩, ⟨17, true, (38937/250000)⟩, ⟨13, true, (221007/1000000)⟩, ⟨569, true, (323927/1000000)⟩, ⟨237, true, (84681/250000)⟩, ⟨235, true, (85809/200000)⟩, ⟨234, true, (189091/500000)⟩, ⟨346, true, (30901/200000)⟩, ⟨157, true, (121459/1000000)⟩, ⟨127, true, (51481/200000)⟩, ⟨467, true, (137061/1000000)⟩, ⟨567, true, (103397/1000000)⟩, ⟨67, true, (5057/31250)⟩, ⟨236, true, (130677/1000000)⟩, ⟨568, true, (199043/1000000)⟩, ⟨468, true, (160947/1000000)⟩, ⟨456, true, (12903/100000)⟩, ⟨25, true, (203143/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2593368461/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (8497385494517/12550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112233/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 17, 19, 20, 22, 25, 26, 27, 28, 29, 30, 44, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 46, [11, 38, 50, 48, 10, 42, 30], ⟨357, true, (166889/1000000)⟩⟩, ⟨.polynomial 21, [62, 23, 60, 52, 24, 14, 32], ⟨46, true, (23127/125000)⟩⟩, ⟨.polynomial 22, [26, 20, 57, 46, 27, 19, 36], ⟨678, true, (103227/1000000)⟩⟩, ⟨.polynomial 47, [64, 23, 14, 57, 26, 46, 37], ⟨268, true, (109751/1000000)⟩⟩, ⟨.polynomial 24, [7, 60, 54], ⟨25, true, (406883/1000000)⟩⟩, ⟨.polynomial 55, [39, 61, 4], ⟨37, false, (308303/500000)⟩⟩, ⟨.polynomial 25, [12, 24, 50], ⟨37, true, (370717/1000000)⟩⟩, ⟨.polynomial 26, [64, 14, 45], ⟨14, true, (85437/250000)⟩⟩]
def state49 : List Endpoint := [⟨14, true, (85437/250000)⟩, ⟨37, true, (370717/1000000)⟩, ⟨37, false, (308303/500000)⟩, ⟨25, true, (406883/1000000)⟩, ⟨268, true, (109751/1000000)⟩, ⟨678, true, (103227/1000000)⟩, ⟨46, true, (23127/125000)⟩, ⟨357, true, (166889/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 27, [6, 62, 29], ⟨48, true, (438963/1000000)⟩⟩, ⟨.polynomial 56, [28, 9, 53], ⟨237, true, (338839/1000000)⟩⟩, ⟨.polynomial 48, [61, 6, 31], ⟨248, true, (181849/500000)⟩⟩, ⟨.polynomial 30, [13, 7, 31], ⟨258, true, (9173/20000)⟩⟩, ⟨.polynomial 32, [57, 56, 16], ⟨137, true, (169737/500000)⟩⟩, ⟨.polynomial 33, [51, 29, 17], ⟨146, true, (76707/200000)⟩⟩, ⟨.polynomial 34, [28, 31, 18], ⟨156, true, (37833/100000)⟩⟩, ⟨.polynomial 35, [27], ⟨123, true, (189091/500000)⟩⟩]
def state50 : List Endpoint := [⟨123, true, (189091/500000)⟩, ⟨156, true, (37833/100000)⟩, ⟨146, true, (76707/200000)⟩, ⟨137, true, (169737/500000)⟩, ⟨258, true, (9173/20000)⟩, ⟨248, true, (181849/500000)⟩, ⟨237, true, (338839/1000000)⟩, ⟨48, true, (438963/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [51, 66, 72, 19, 24, 0, 42], ⟨137, false, (276707/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [52, 67, 73, 20, 8, 6, 57], ⟨478, true, (1777/10000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [53, 68, 74, 21, 73, 6], ⟨578, true, (158321/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [53, 18, 75, 12, 44, 52], ⟨78, false, (606229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [14, 64, 38, 26, 78, 69, 61], ⟨456, true, (129059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [15, 65, 39, 27, 12, 68, 3], ⟨468, true, (161099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [16, 66, 40, 28, 77, 46, 3], ⟨568, true, (49773/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [3, 20, 77, 41, 84, 13, 76], ⟨236, true, (130713/1000000)⟩⟩]
def state51 : List Endpoint := [⟨236, true, (130713/1000000)⟩, ⟨568, true, (49773/250000)⟩, ⟨468, true, (161099/1000000)⟩, ⟨456, true, (129059/1000000)⟩, ⟨78, false, (606229/1000000)⟩, ⟨578, true, (158321/1000000)⟩, ⟨478, true, (1777/10000)⟩, ⟨137, false, (276707/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 37, 75, 0, 27, 17, 81], ⟨67, true, (162071/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [57, 38, 76, 1, 75, 24, 66], ⟨567, true, (103411/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [55, 4, 22, 77, 21, 84, 81], ⟨56, true, (368693/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [55, 41, 42, 77, 39, 76, 75], ⟨347, true, (225523/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [56, 42, 43, 78, 79, 7, 14], ⟨467, true, (137093/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [56, 67, 16, 1, 37, 21], ⟨17, true, (155811/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [57, 68, 17, 2, 14, 82], ⟨127, true, (257471/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [58, 69, 18, 3, 77, 73], ⟨157, true, (121471/1000000)⟩⟩]
def state52 : List Endpoint := [⟨157, true, (121471/1000000)⟩, ⟨127, true, (257471/1000000)⟩, ⟨17, true, (155811/1000000)⟩, ⟨467, true, (137093/1000000)⟩, ⟨347, true, (225523/1000000)⟩, ⟨56, true, (368693/1000000)⟩, ⟨567, true, (103411/1000000)⟩, ⟨67, true, (162071/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨157, true, (121471/1000000)⟩, ⟨127, true, (257471/1000000)⟩, ⟨17, true, (155811/1000000)⟩, ⟨467, true, (137093/1000000)⟩, ⟨347, true, (225523/1000000)⟩, ⟨56, true, (368693/1000000)⟩, ⟨567, true, (103411/1000000)⟩, ⟨67, true, (162071/1000000)⟩, ⟨236, true, (130713/1000000)⟩, ⟨568, true, (49773/250000)⟩, ⟨468, true, (161099/1000000)⟩, ⟨456, true, (129059/1000000)⟩, ⟨78, false, (606229/1000000)⟩, ⟨137, false, (276707/500000)⟩, ⟨123, true, (189091/500000)⟩, ⟨156, true, (37833/100000)⟩, ⟨137, true, (169737/500000)⟩, ⟨25, true, (406883/1000000)⟩, ⟨357, true, (166889/1000000)⟩, ⟨267, true, (57581/500000)⟩, ⟨247, true, (118/625)⟩, ⟨256, true, (4683/31250)⟩, ⟨167, true, (76737/500000)⟩, ⟨356, true, (29741/200000)⟩, ⟨569, true, (323927/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2593368461/3150050000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (8497385494517/12550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112233/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 19, 27, 31, 32, 33, 34, 36, 37, 41, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [27, 15, 45, 23, 28, 42], ⟨146, false, (124337/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [14, 23, 45, 46, 49, 5], ⟨346, true, (154523/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 24, 5, 40, 41, 39, 26], ⟨579, true, (25509/200000)⟩⟩, ⟨.polynomial 38, [60, 5, 41], ⟨14, true, (341811/1000000)⟩⟩, ⟨.polynomial 57, [37, 9, 58], ⟨568, false, (207401/500000)⟩⟩, ⟨.polynomial 49, [13, 56, 3], ⟨234, true, (94559/250000)⟩⟩, ⟨.polynomial 39, [14, 27, 29], ⟨235, true, (214637/500000)⟩⟩, ⟨.polynomial 40, [15, 26, 51], ⟨237, true, (2711/8000)⟩⟩]
def state53 : List Endpoint := [⟨237, true, (2711/8000)⟩, ⟨235, true, (214637/500000)⟩, ⟨234, true, (94559/250000)⟩, ⟨568, false, (207401/500000)⟩, ⟨14, true, (341811/1000000)⟩, ⟨579, true, (25509/200000)⟩, ⟨346, true, (154523/1000000)⟩, ⟨146, false, (124337/200000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 41, [14, 5, 44], ⟨569, true, (80989/250000)⟩⟩, ⟨.polynomial 51, [26, 58, 67, 2, 43], ⟨245, true, (193977/1000000)⟩⟩, ⟨.polynomial 8, [70, 58, 6, 24, 40], ⟨13, true, (110559/500000)⟩⟩, ⟨.polynomial 42, [0, 49, 7, 27, 39], ⟨17, true, (19481/125000)⟩⟩, ⟨.polynomial 58, [17, 55, 66, 35, 7], ⟨36, true, (58001/500000)⟩⟩, ⟨.polynomial 16, [19, 39, 57, 68, 31, 67, 25], ⟨356, true, (37187/250000)⟩⟩, ⟨.polynomial 17, [59, 34, 58, 66, 30, 65, 46], ⟨167, true, (76757/500000)⟩⟩, ⟨.polynomial 43, [32, 31, 65, 4, 71, 29, 42], ⟨27, true, (221177/1000000)⟩⟩]
def state54 : List Endpoint := [⟨27, true, (221177/1000000)⟩, ⟨167, true, (76757/500000)⟩, ⟨356, true, (37187/250000)⟩, ⟨36, true, (58001/500000)⟩, ⟨17, true, (19481/125000)⟩, ⟨13, true, (110559/500000)⟩, ⟨245, true, (193977/1000000)⟩, ⟨569, true, (80989/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 44, [6, 61, 27, 30, 67, 62, 44], ⟨256, true, (149903/1000000)⟩⟩, ⟨.polynomial 45, [7, 33, 58, 31, 67, 65, 44], ⟨247, true, (47223/250000)⟩⟩, ⟨.polynomial 53, [69, 34, 21, 32, 0, 63, 46], ⟨267, true, (115213/1000000)⟩⟩, ⟨.polynomial 46, [12, 57, 69, 67, 11, 61, 49], ⟨357, true, (33387/200000)⟩⟩, ⟨.polynomial 21, [81, 31, 79, 71, 37, 18, 51], ⟨46, true, (2893/15625)⟩⟩, ⟨.polynomial 22, [46, 28, 76, 65, 47, 27, 55], ⟨678, true, (12907/125000)⟩⟩, ⟨.polynomial 47, [83, 31, 15, 76, 39, 65, 56], ⟨268, true, (27461/250000)⟩⟩, ⟨.polynomial 24, [7, 79, 73], ⟨25, true, (407177/1000000)⟩⟩]
def state55 : List Endpoint := [⟨25, true, (407177/1000000)⟩, ⟨268, true, (27461/250000)⟩, ⟨678, true, (12907/125000)⟩, ⟨46, true, (2893/15625)⟩, ⟨357, true, (33387/200000)⟩, ⟨267, true, (115213/1000000)⟩, ⟨247, true, (47223/250000)⟩, ⟨256, true, (149903/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 55, [58, 80, 4], ⟨37, false, (7707/12500)⟩⟩, ⟨.polynomial 25, [12, 32, 69], ⟨37, true, (371073/1000000)⟩⟩, ⟨.polynomial 26, [83, 14, 64], ⟨14, true, (42731/125000)⟩⟩, ⟨.polynomial 27, [6, 81, 37], ⟨48, true, (439251/1000000)⟩⟩, ⟨.polynomial 56, [36, 9, 72], ⟨237, true, (169463/500000)⟩⟩, ⟨.polynomial 48, [80, 6, 39], ⟨248, true, (363943/1000000)⟩⟩, ⟨.polynomial 32, [75, 74, 15], ⟨137, true, (169757/500000)⟩⟩, ⟨.polynomial 33, [69, 34, 16], ⟨146, true, (383607/1000000)⟩⟩]
def state56 : List Endpoint := [⟨146, true, (383607/1000000)⟩, ⟨137, true, (169757/500000)⟩, ⟨248, true, (363943/1000000)⟩, ⟨237, true, (169463/500000)⟩, ⟨48, true, (439251/1000000)⟩, ⟨14, true, (42731/125000)⟩, ⟨37, true, (371073/1000000)⟩, ⟨37, false, (7707/12500)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨146, true, (383607/1000000)⟩, ⟨137, true, (169757/500000)⟩, ⟨248, true, (363943/1000000)⟩, ⟨237, true, (169463/500000)⟩, ⟨48, true, (439251/1000000)⟩, ⟨14, true, (42731/125000)⟩, ⟨37, true, (371073/1000000)⟩, ⟨37, false, (7707/12500)⟩, ⟨25, true, (407177/1000000)⟩, ⟨678, true, (12907/125000)⟩, ⟨357, true, (33387/200000)⟩, ⟨247, true, (47223/250000)⟩, ⟨256, true, (149903/1000000)⟩, ⟨27, true, (221177/1000000)⟩, ⟨167, true, (76757/500000)⟩, ⟨356, true, (37187/250000)⟩, ⟨36, true, (58001/500000)⟩, ⟨13, true, (110559/500000)⟩, ⟨569, true, (80989/250000)⟩, ⟨234, true, (94559/250000)⟩, ⟨346, true, (154523/1000000)⟩, ⟨157, true, (121471/1000000)⟩, ⟨127, true, (257471/1000000)⟩, ⟨567, true, (103411/1000000)⟩, ⟨67, true, (162071/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2593368461/3150050000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (8497385494517/12550000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112233/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 16, 17, 18, 19, 21, 23, 26, 30, 32, 33, 38, 39, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 34, [21, 23, 14], ⟨156, true, (94599/250000)⟩⟩, ⟨.polynomial 35, [20], ⟨123, true, (94559/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [37, 51, 57, 15, 19, 0, 29], ⟨137, false, (553391/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [38, 52, 58, 16, 7, 5, 43], ⟨478, true, (88887/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [38, 14, 59, 10, 30, 37], ⟨78, false, (606183/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [12, 48, 29, 21, 62, 53, 46], ⟨456, true, (64537/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [13, 49, 30, 22, 10, 52, 2], ⟨468, true, (161177/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 16, 60, 31, 67, 10, 59], ⟨236, true, (130729/1000000)⟩⟩]
def state57 : List Endpoint := [⟨236, true, (130729/1000000)⟩, ⟨468, true, (161177/1000000)⟩, ⟨456, true, (64537/500000)⟩, ⟨78, false, (606183/1000000)⟩, ⟨478, true, (88887/500000)⟩, ⟨137, false, (553391/1000000)⟩, ⟨123, true, (94559/250000)⟩, ⟨156, true, (94599/250000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [40, 28, 58, 0, 21, 14, 64], ⟨67, true, (162193/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [41, 29, 59, 1, 58, 19, 50], ⟨567, true, (51709/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [39, 31, 32, 59, 29, 58, 57], ⟨347, true, (112767/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [40, 32, 33, 60, 61, 5, 11], ⟨467, true, (137109/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [40, 50, 13, 1, 29, 17], ⟨17, true, (77939/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [41, 51, 14, 2, 11, 64], ⟨127, true, (128751/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [42, 52, 15, 3, 59, 56], ⟨157, true, (121477/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [42, 14, 59, 30, 43, 57], ⟨146, false, (310821/500000)⟩⟩]
def state58 : List Endpoint := [⟨146, false, (310821/500000)⟩, ⟨157, true, (121477/1000000)⟩, ⟨127, true, (128751/500000)⟩, ⟨17, true, (77939/500000)⟩, ⟨467, true, (137109/1000000)⟩, ⟨347, true, (112767/500000)⟩, ⟨567, true, (51709/500000)⟩, ⟨67, true, (162193/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [13, 30, 59, 60, 63, 5], ⟨346, true, (38633/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 31, 5, 55, 56, 54, 35], ⟨579, true, (127551/1000000)⟩⟩, ⟨.polynomial 38, [74, 5, 56], ⟨14, true, (170939/500000)⟩⟩, ⟨.polynomial 49, [11, 69, 2], ⟨234, true, (378261/1000000)⟩⟩, ⟨.polynomial 39, [12, 32, 35], ⟨235, true, (21469/50000)⟩⟩, ⟨.polynomial 41, [11, 3, 57], ⟨569, true, (323969/1000000)⟩⟩, ⟨.polynomial 51, [30, 70, 79, 1, 56], ⟨245, true, (48513/250000)⟩⟩, ⟨.polynomial 8, [82, 70, 4, 21, 53], ⟨13, true, (13823/62500)⟩⟩]
def state59 : List Endpoint := [⟨13, true, (13823/62500)⟩, ⟨245, true, (48513/250000)⟩, ⟨569, true, (323969/1000000)⟩, ⟨235, true, (21469/50000)⟩, ⟨234, true, (378261/1000000)⟩, ⟨14, true, (170939/500000)⟩, ⟨579, true, (127551/1000000)⟩, ⟨346, true, (38633/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨13, true, (13823/62500)⟩, ⟨245, true, (48513/250000)⟩, ⟨569, true, (323969/1000000)⟩, ⟨234, true, (378261/1000000)⟩, ⟨14, true, (170939/500000)⟩, ⟨346, true, (38633/250000)⟩, ⟨157, true, (121477/1000000)⟩, ⟨127, true, (128751/500000)⟩, ⟨467, true, (137109/1000000)⟩, ⟨567, true, (51709/500000)⟩, ⟨67, true, (162193/1000000)⟩, ⟨236, true, (130729/1000000)⟩, ⟨468, true, (161177/1000000)⟩, ⟨456, true, (64537/500000)⟩, ⟨123, true, (94559/250000)⟩, ⟨137, true, (169757/500000)⟩, ⟨25, true, (407177/1000000)⟩, ⟨247, true, (47223/250000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2593368461/3150050000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (112233/200000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 4, 5, 7, 9, 10, 12, 14, 15, 16, 17, 18, 22, 25, 32, 35, 49, 50, 51, 52, 53, 55, 56, 58, 61, 62, 65, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 80, 82, 84] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 42, [0, 27, 4, 15, 21], ⟨17, true, (77947/500000)⟩⟩, ⟨.polynomial 17, [31, 18, 30, 37, 16, 36, 25], ⟨167, true, (38383/250000)⟩⟩, ⟨.polynomial 45, [3, 17, 30, 16, 36, 34, 22], ⟨247, true, (23617/125000)⟩⟩, ⟨.polynomial 53, [38, 18, 11, 17, 0, 33, 24], ⟨267, true, (115237/1000000)⟩⟩, ⟨.polynomial 21, [45, 17, 44, 39, 20, 9, 27], ⟨46, true, (185219/1000000)⟩⟩, ⟨.polynomial 22, [23, 15, 43, 34, 24, 14, 30], ⟨678, true, (103271/1000000)⟩⟩, ⟨.polynomial 26, [45, 5, 33], ⟨14, true, (170947/500000)⟩⟩, ⟨.polynomial 27, [2, 44, 19], ⟨48, true, (109849/250000)⟩⟩]
def state60 : List Endpoint := [⟨48, true, (109849/250000)⟩, ⟨14, true, (170947/500000)⟩, ⟨678, true, (103271/1000000)⟩, ⟨46, true, (185219/1000000)⟩, ⟨267, true, (115237/1000000)⟩, ⟨247, true, (23617/125000)⟩, ⟨167, true, (38383/250000)⟩, ⟨17, true, (77947/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 59, [18, 45, 2], ⟨78, true, (5601/15625)⟩⟩, ⟨.polynomial 56, [20, 5, 38], ⟨237, true, (169483/500000)⟩⟩, ⟨.polynomial 32, [40, 39, 8], ⟨137, true, (84883/250000)⟩⟩, ⟨.polynomial 35, [14], ⟨123, true, (378261/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [34, 18, 19, 46, 15, 45, 44], ⟨347, true, (11277/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [34, 40, 2, 0, 1, 49], ⟨127, true, (64379/250000)⟩⟩]
def state61 : List Endpoint := [⟨127, true, (64379/250000)⟩, ⟨347, true, (11277/50000)⟩, ⟨123, true, (378261/1000000)⟩, ⟨137, true, (84883/250000)⟩, ⟨237, true, (169483/500000)⟩, ⟨78, true, (5601/15625)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-109849/250000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-170947/500000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-378261/1000000),[])]
def factor3 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-323969/1000000),[])]
def factor4 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-169483/500000),[])]
def factor5 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-5601/15625),[])]
def factor7 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-64379/250000),[])]
def factor8 : Polynomial := [(1,[5]),(-1,[3])]
def factor9 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation10
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation10
def factor10 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (109849/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((109849/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (170947/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((170947/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (378261/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((378261/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (323969/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((323969/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (169483/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((169483/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (5601/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((5601/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (64379/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((64379/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation10.terms (by simpa [CoordinateRelation10.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation10.terms) hs (by decide +kernel) hr
    unfold factor10
    norm_num [CoordinateRelation10.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(534601/1000000)), ((31/251),(443861/1000000)), ((562901/1000000),(220/251)), ((562901/1000000),(220/251)), ((562901/1000000),(220/251)), ((562901/1000000),(220/251)), ((89223/200000),(706213/1000000)), ((43301/200000),(476603/1000000)), ((17721/62500),(689827/1000000)), ((481969/1000000),(156699/200000)), ((182649/250000),1), ((31/251),(437099/1000000)), ((31/251),(231501/500000)), ((182649/250000),1)]

def box0 : Box := [((31/251),(534601/1000000)), ((31/251),(443861/1000000)), ((112233/200000),(220/251)), ((562901/1000000),(220/251)), ((112233/200000),(220/251)), ((112233/200000),(220/251)), ((89223/200000),(706319/1000000)), ((43301/200000),(476709/1000000)), ((13171/50000),(689827/1000000)), ((481969/1000000),(156699/200000)), ((145821/200000),1), ((31/251),(437099/1000000)), ((31/251),(231501/500000)), ((145821/200000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(562901/1000000)⟩, ⟨0,11,false,(437099/1000000)⟩, ⟨1,0,false,(534601/1000000)⟩, ⟨2,1,false,(444933/1000000)⟩, ⟨3,12,false,(231501/500000)⟩, ⟨4,1,false,(443861/1000000)⟩, ⟨5,8,false,(689827/1000000)⟩, ⟨6,9,true,(481969/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(534601/1000000)), ((31/251),(443861/1000000)), ((562901/1000000),(220/251)), ((562901/1000000),(220/251)), ((562901/1000000),(220/251)), ((562901/1000000),(220/251)), ((89223/200000),(706213/1000000)), ((43301/200000),(476603/1000000)), ((1769/6250),(689827/1000000)), ((481969/1000000),(156699/200000)), ((182649/250000),1), ((31/251),(437099/1000000)), ((31/251),(231501/500000)), ((182649/250000),1)]
def cutGroup1 : List Cut := [⟨7,8,true,(1769/6250)⟩, ⟨8,5,true,(562901/1000000)⟩, ⟨9,4,true,(562901/1000000)⟩, ⟨10,2,true,(562901/1000000)⟩, ⟨11,10,true,(182649/250000)⟩, ⟨12,13,true,(182649/250000)⟩, ⟨13,6,false,(706213/1000000)⟩, ⟨14,7,false,(476603/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨7,8,true,(17721/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  exact coordinate_bounds p hbox hs hstate61


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmmpmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmpmmp
