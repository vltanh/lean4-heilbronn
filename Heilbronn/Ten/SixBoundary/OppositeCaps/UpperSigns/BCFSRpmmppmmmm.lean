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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmppmmm

/-! The scalar contradiction of the BC/FS route Rpmmppmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmppmmmm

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

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,9) true, Bracket.fact (6,2,8) true, Bracket.fact (6,0,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-14853371323/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-122027628289/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((5758364523/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-25608927909/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-255490801239/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-11827502511/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-70400215563/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-61053406167/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-584772695187/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((8560555653/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((22170633363/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((295714017/4000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb12
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((66190253073/100000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (9,3,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    apply Bracket.fact_intro (8,9,7) false
    change sarea (W 8) (W 9) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,9,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,9,7) true) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,9,7) true hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (1,8,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 1 8 9 true
          [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((332547292603/500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (8,9,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (332547292603/500000000000)⟩, ⟨169, false, (20220228361/50000000000)⟩, ⟨589, false, (5281807497/7812500000)⟩, ⟨569, false, (31855762617/62500000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨469, false, (282336139869/500000000000)⟩, ⟨148, false, (743845926099/1000000000000)⟩, ⟨456, false, (106072995537/250000000000)⟩, ⟨145, false, (70486204049/125000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨359, false, (187717/250000)⟩, ⟨135, false, (109311/125000)⟩, ⟨349, false, (203773483853/250000000000)⟩, ⟨289, false, (43819/50000)⟩, ⟨258, false, (8260570203/10000000000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187717/250000)⟩, ⟨237, false, (3289364991/5000000000)⟩, ⟨123, false, (164468812701/250000000000)⟩, ⟨235, false, (187717/250000)⟩, ⟨234, false, (81169018517/125000000000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨59, false, (20558578123/31250000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨14, false, (150461/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨37, false, (9221591809/12500000000)⟩, ⟨13, false, (16447042371/25000000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨29, false, (1693039311/3906250000)⟩, ⟨25, false, (17260050393/31250000000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (21105320583/125000000000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨345, true, (15689/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (219677181963/1000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (166890354547/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨124, true, (239079289431/500000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (181068077953/500000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (14853371323/125000000000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (332547292603/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((332547292603/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,9) true (20220228361/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((20220228361/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (5281807497/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((5281807497/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (31855762617/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((31855762617/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (103347058247/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((103347058247/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (341912054331/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((341912054331/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (282336139869/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((282336139869/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (743845926099/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((743845926099/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (106072995537/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((106072995537/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (70486204049/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((70486204049/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (66190253073/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((66190253073/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (187717/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((187717/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (109311/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((109311/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (203773483853/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((203773483853/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (43819/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((43819/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (8260570203/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((8260570203/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (43819/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((43819/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (43737489469/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((43737489469/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (187717/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((187717/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (3289364991/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((3289364991/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (164468812701/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((164468812701/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (187717/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((187717/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (81169018517/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((81169018517/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (21903793819/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((21903793819/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (150461/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((150461/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (20558578123/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((20558578123/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (219037735029/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((219037735029/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (16447042371/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((16447042371/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2097473389/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2097473389/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (150461/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((150461/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (10294815419/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((10294815419/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (9221591809/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((9221591809/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (16447042371/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((16447042371/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (109311/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((109311/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (1693039311/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((1693039311/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (17260050393/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((17260050393/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (3394111077/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((3394111077/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (21105320583/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-21105320583/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (54513795951/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-54513795951/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (15689/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-15689/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (219677181963/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-219677181963/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (166890354547/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-166890354547/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (239079289431/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-239079289431/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (181068077953/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-181068077953/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,6) true (14853371323/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-14853371323/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (2200522331/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-2200522331/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (7432087353/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-7432087353/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10871385441/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10871385441/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (402526611/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-402526611/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(-1,[24, 469]), (-1,[46, 249]), (1,[49, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,8⟩
def clause : Clause := [[(-1,[35, 158]), (-1,[15, 358]), (1,[58, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,5,6,8⟩
def clause : Clause := [[(-1,[135, 168]), (1,[136, 158]), (-1,[138, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,3,5,1,9⟩
def clause : Clause := [[(1,[356, 169]), (-1,[136, 569]), (-1,[369, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,2,3,5,1⟩
def clause : Clause := [[(-1,[238, 158]), (1,[258, 138]), (-1,[128, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,5,1,6,9⟩
def clause : Clause := [[(-1,[158, 689]), (1,[568, 189]), (-1,[589, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,0,2,4,6⟩
def clause : Clause := [[(-1,[29, 469]), (-1,[49, 269]), (1,[69, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (-1,[69, 479]), (1,[79, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (-1,[256, 34]), (1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (-1,[156, 24]), (1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (-1,[569, 24]), (1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(1,[347, 59]), (-1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 9 3 5 1 8
def clause : Clause := [[(1,[135, 89]), (-1,[158, 39]), (-1,[138, 59]), (-1,[358, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 0 4 6 9
def clause : Clause := [[(-1,[46, 259]), (-1,[469, 25]), (1,[69, 245]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 5 1 6 8
def clause : Clause := [[(-1,[156, 389]), (-1,[168, 359]), (1,[568, 139]), (-1,[158, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (1,[257, 49]), (-1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(1,[356, 189]), (-1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 0 2 4 9
def clause : Clause := [[(-1,[24, 679]), (1,[249, 67]), (-1,[49, 267]), (-1,[29, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(1,[135, 678]), (-1,[158, 367]), (-1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(-1,[35, 168]), (1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 8 9 0 5 1 7
def clause : Clause := [[(-1,[15, 789]), (-1,[157, 89]), (1,[17, 589]), (-1,[57, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 8 9 5 1 6 7
def clause : Clause := [[(-1,[156, 789]), (1,[167, 589]), (-1,[567, 189]), (-1,[157, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (1,[178]), (-1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (1,8,9) 6
def clause : Clause := [[(1,[189]), (-1,[168]), (-1,[689]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨5,1,6,7,8⟩
def clause : Clause := [[(1,[156, 578]), (-1,[157, 568]), (-1,[158, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 6 8 2 3 5 1
def clause : Clause := [[(-1,[235, 168]), (1,[135, 268]), (-1,[125, 368]), (-1,[123, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (1,7,8) 6
def clause : Clause := [[(1,[178]), (-1,[167]), (-1,[678]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨1,0,5,7,8⟩
def clause : Clause := [[(-1,[15, 178]), (1,[17, 158]), (-1,[18, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [[(-1,[37, 479]), (-1,[47, 379]), (1,[79, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,0,4,8,9⟩
def clause : Clause := [[(-1,[47, 789]), (-1,[78, 479]), (1,[79, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 3 2 5 1 8
def clause : Clause := [[(-1,[125, 38]), (-1,[158, 23]), (1,[128, 35]), (-1,[258, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 5 1 6 7 8
def clause : Clause := [[(1,[167, 58]), (-1,[678, 15]), (-1,[178, 56]), (-1,[168, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(-1,[34]), (-1,[46]), (1,[36]), (1,[346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(1,[346]), (-1,[369]), (-1,[349]), (1,[469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (1,6,8,9)
def clause : Clause := [[(-1,[168]), (1,[189]), (-1,[169]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.supportPent (0,7,5,6,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C114

namespace C115
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨4,0,3,8,9⟩
def clause : Clause := [[(-1,[34, 489]), (1,[48, 349]), (-1,[49, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨1,2,5,7,8⟩
def clause : Clause := [[(-1,[125, 178]), (1,[127, 158]), (-1,[128, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 5 1 6 8 9
def clause : Clause := [[(-1,[168, 59]), (-1,[689, 15]), (-1,[189, 56]), (1,[169, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 4 9 0 2 5 6
def clause : Clause := [[(-1,[25, 469]), (-1,[256, 49]), (1,[56, 249]), (-1,[26, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 8 9 0 4 6 7
def clause : Clause := [[(-1,[46, 789]), (1,[467, 89]), (-1,[67, 489]), (-1,[47, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (1,[17, 578]), (-1,[78, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(1,[136, 58]), (-1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.supportPent (4,8,3,6,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C132

namespace C133
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨6,3,4,8,9⟩
def clause : Clause := [[(1,[346, 689]), (-1,[368, 469]), (-1,[369, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(-1,[156, 689]), (1,[568, 169]), (-1,[569, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 3 6 0 5 8 9
def clause : Clause := [[(-1,[58, 369]), (-1,[589, 36]), (1,[89, 356]), (-1,[59, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 6 8 0 3 1 7
def clause : Clause := [[(-1,[13, 678]), (1,[137, 68]), (-1,[17, 368]), (-1,[37, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 8 9 0 4 5 6
def clause : Clause := [[(-1,[45, 689]), (1,[456, 89]), (-1,[56, 489]), (-1,[46, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(-1,[234]), (-1,[246]), (1,[236]), (1,[346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 1 8 2 5 6 9
def clause : Clause := [[(-1,[256, 189]), (-1,[569, 128]), (1,[269, 158]), (-1,[259, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 6 8 2 3 1 7
def clause : Clause := [[(-1,[123, 678]), (1,[137, 268]), (-1,[127, 368]), (-1,[237, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (1,[246, 89]), (-1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨3,0,1,6,8⟩
def clause : Clause := [[(-1,[13, 368]), (1,[36, 138]), (-1,[38, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨4,0,2,3,9⟩
def clause : Clause := [[(-1,[24, 349]), (1,[34, 249]), (-1,[49, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(-1,[36, 569]), (-1,[56, 369]), (1,[69, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨6,3,5,1,8⟩
def clause : Clause := [[(-1,[356, 168]), (1,[136, 568]), (-1,[368, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 3 6 0 7 8 9
def clause : Clause := [[(-1,[78, 369]), (-1,[789, 36]), (1,[89, 367]), (-1,[79, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(-1,[35, 168]), (-1,[358, 16]), (1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 8 9 0 1 6 7
def clause : Clause := [[(-1,[16, 789]), (1,[167, 89]), (-1,[67, 189]), (-1,[17, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(-1,[25]), (1,[56]), (1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(1,[136]), (1,[368]), (-1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C164

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C61.terms (by simpa [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C62.terms (by
      have h := p.upper_area.1
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have h := p.upper_area.2
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,5,6,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,6,9) false (by decide +kernel) (by decide +kernel),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [29, 94, 55], ⟨69, false, (46699/100000)⟩⟩, ⟨.polynomial 1, [75, 65, 55], ⟨349, true, (177421/500000)⟩⟩, ⟨.polynomial 2, [6, 54, 45], ⟨568, false, (454777/1000000)⟩⟩, ⟨.polynomial 3, [111, 95, 108, 103, 40], ⟨13, true, (17729/125000)⟩⟩, ⟨.polynomial 4, [111, 93, 109, 97, 34], ⟨29, true, (3303/31250)⟩⟩, ⟨.polynomial 5, [92, 87, 91, 88, 19], ⟨234, true, (103253/1000000)⟩⟩, ⟨.polynomial 6, [114, 78, 2, 94, 41], ⟨123, true, (7441/62500)⟩⟩, ⟨.polynomial 7, [0, 78, 94, 79, 29], ⟨138, true, (50351/500000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (50351/500000)⟩, ⟨123, true, (7441/62500)⟩, ⟨234, true, (103253/1000000)⟩, ⟨29, true, (3303/31250)⟩, ⟨13, true, (17729/125000)⟩, ⟨568, false, (454777/1000000)⟩, ⟨349, true, (177421/500000)⟩, ⟨69, false, (46699/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [115, 63, 102, 90, 37], ⟨246, true, (130471/1000000)⟩⟩, ⟨.polynomial 9, [3, 62, 91, 82, 22], ⟨248, true, (57263/500000)⟩⟩, ⟨.polynomial 10, [110, 61, 101, 82, 38], ⟨357, true, (8887/50000)⟩⟩, ⟨.polynomial 11, [111, 61, 103, 82, 23], ⟨58, true, (7449/15625)⟩⟩, ⟨.polynomial 12, [103, 62, 0, 63, 40], ⟨578, true, (82749/500000)⟩⟩, ⟨.polynomial 13, [85, 56, 5, 65, 17], ⟨136, true, (112047/1000000)⟩⟩, ⟨.polynomial 14, [5, 61, 94, 69, 22], ⟨269, true, (73473/500000)⟩⟩, ⟨.polynomial 15, [1, 62, 81, 67, 16], ⟨356, true, (70731/500000)⟩⟩]
def state1 : List Endpoint := [⟨356, true, (70731/500000)⟩, ⟨269, true, (73473/500000)⟩, ⟨136, true, (112047/1000000)⟩, ⟨578, true, (82749/500000)⟩, ⟨58, true, (7449/15625)⟩, ⟨357, true, (8887/50000)⟩, ⟨248, true, (57263/500000)⟩, ⟨246, true, (130471/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [103, 66, 94, 87, 31], ⟨138, true, (6429/62500)⟩⟩, ⟨.polynomial 17, [90, 67, 0, 77, 24], ⟨358, true, (24907/250000)⟩⟩, ⟨.polynomial 18, [15, 18, 63, 61, 68], ⟨689, false, (24903/62500)⟩⟩, ⟨.polynomial 19, [14, 75, 108, 101, 48], ⟨129, true, (28019/250000)⟩⟩, ⟨.polynomial 20, [15, 75, 113, 5, 36], ⟨69, true, (75007/500000)⟩⟩, ⟨.polynomial 21, [114, 61, 0, 75, 27], ⟨79, true, (69503/500000)⟩⟩, ⟨.polynomial 22, [110, 116, 6, 129, 102, 123, 53], ⟨236, true, (55341/500000)⟩⟩, ⟨.polynomial 23, [104, 117, 75, 130, 103, 118, 54], ⟨126, true, (9231/62500)⟩⟩]
def state2 : List Endpoint := [⟨126, true, (9231/62500)⟩, ⟨236, true, (55341/500000)⟩, ⟨79, true, (69503/500000)⟩, ⟨69, true, (75007/500000)⟩, ⟨129, true, (28019/250000)⟩, ⟨689, false, (24903/62500)⟩, ⟨358, true, (24907/250000)⟩, ⟨138, true, (6429/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [104, 117, 71, 131, 103, 118, 55], ⟨269, true, (196247/1000000)⟩⟩, ⟨.polynomial 25, [79, 125, 89, 121, 23, 116, 51], ⟨347, true, (169237/1000000)⟩⟩, ⟨.polynomial 26, [65, 122, 79, 117, 80, 14, 52], ⟨478, true, (73137/500000)⟩⟩, ⟨.polynomial 27, [77, 124, 10, 117, 9, 116, 39], ⟨89, true, (330807/1000000)⟩⟩, ⟨.polynomial 28, [122, 107, 83, 134, 121, 108, 46], ⟨69, true, (50369/250000)⟩⟩, ⟨.polynomial 28, [123, 108, 84, 135, 122, 109, 28], ⟨245, true, (297691/1000000)⟩⟩, ⟨.polynomial 29, [16, 109, 96, 111, 99, 110, 52], ⟨169, true, (11753/100000)⟩⟩, ⟨.polynomial 30, [1, 97, 111, 29, 22, 101, 50], ⟨456, true, (129299/1000000)⟩⟩]
def state3 : List Endpoint := [⟨456, true, (129299/1000000)⟩, ⟨169, true, (11753/100000)⟩, ⟨245, true, (297691/1000000)⟩, ⟨69, true, (50369/250000)⟩, ⟨89, true, (330807/1000000)⟩, ⟨478, true, (73137/500000)⟩, ⟨347, true, (169237/1000000)⟩, ⟨269, true, (196247/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨456, true, (129299/1000000)⟩, ⟨169, true, (11753/100000)⟩, ⟨69, true, (50369/250000)⟩, ⟨89, true, (330807/1000000)⟩, ⟨478, true, (73137/500000)⟩, ⟨347, true, (169237/1000000)⟩, ⟨269, true, (196247/1000000)⟩, ⟨126, true, (9231/62500)⟩, ⟨236, true, (55341/500000)⟩, ⟨79, true, (69503/500000)⟩, ⟨129, true, (28019/250000)⟩, ⟨689, false, (24903/62500)⟩, ⟨358, true, (24907/250000)⟩, ⟨138, true, (6429/62500)⟩, ⟨136, true, (112047/1000000)⟩, ⟨578, true, (82749/500000)⟩, ⟨357, true, (8887/50000)⟩, ⟨248, true, (57263/500000)⟩, ⟨246, true, (130471/1000000)⟩, ⟨29, true, (3303/31250)⟩, ⟨13, true, (17729/125000)⟩, ⟨349, true, (177421/500000)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨589, false, (5281807497/7812500000)⟩, ⟨569, false, (31855762617/62500000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨145, false, (70486204049/125000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨359, false, (187717/250000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187717/250000)⟩, ⟨237, false, (3289364991/5000000000)⟩, ⟨123, false, (164468812701/250000000000)⟩, ⟨235, false, (187717/250000)⟩, ⟨234, false, (81169018517/125000000000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨59, false, (20558578123/31250000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨37, false, (9221591809/12500000000)⟩, ⟨13, false, (16447042371/25000000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨29, false, (1693039311/3906250000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨345, true, (15689/125000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨124, true, (239079289431/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (14853371323/125000000000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 19, 21, 22, 23, 27, 28, 30, 32, 34, 35, 36, 37, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105, 107, 108, 109, 112, 114, 116, 117, 119, 121, 123, 124, 125, 126, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [18, 74, 84, 21, 87, 76, 34], ⟨467, true, (18933/200000)⟩⟩, ⟨.polynomial 32, [65, 74, 57, 80, 63, 77, 29], ⟨568, true, (175911/1000000)⟩⟩, ⟨.polynomial 33, [105, 67, 93, 88, 102, 71, 46], ⟨257, true, (53259/500000)⟩⟩, ⟨.polynomial 34, [107, 62, 96, 88, 22, 3, 34], ⟨56, true, (70249/500000)⟩⟩, ⟨.polynomial 35, [63, 17, 80, 66, 83, 60, 26], ⟨356, true, (44801/250000)⟩⟩, ⟨.polynomial 36, [109, 58, 98, 89, 24, 4, 36], ⟨67, true, (102149/1000000)⟩⟩, ⟨.polynomial 37, [68, 84, 19, 66, 18, 63, 36], ⟨678, true, (4767/50000)⟩⟩, ⟨.polynomial 38, [104, 63, 99, 84, 27, 5, 37], ⟨68, true, (118111/1000000)⟩⟩]
def state4 : List Endpoint := [⟨68, true, (118111/1000000)⟩, ⟨678, true, (4767/50000)⟩, ⟨67, true, (102149/1000000)⟩, ⟨356, true, (44801/250000)⟩, ⟨56, true, (70249/500000)⟩, ⟨257, true, (53259/500000)⟩, ⟨568, true, (175911/1000000)⟩, ⟨467, true, (18933/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [89, 14, 25, 84, 97, 74, 19], ⟨234, true, (17207/125000)⟩⟩, ⟨.polynomial 40, [71, 85, 22, 68, 21, 10, 39], ⟨689, true, (120013/1000000)⟩⟩, ⟨.polynomial 41, [90, 62, 23, 68, 22, 65, 35], ⟨379, true, (100841/1000000)⟩⟩, ⟨.polynomial 42, [103, 63, 74, 14, 102, 65, 34], ⟨17, true, (122263/1000000)⟩⟩, ⟨.polynomial 43, [76, 64, 72, 66, 75, 2, 35], ⟨167, true, (93267/1000000)⟩⟩, ⟨.polynomial 44, [109, 7, 91], ⟨37, true, (12559/40000)⟩⟩, ⟨.polynomial 45, [108, 10, 14], ⟨45, true, (362797/1000000)⟩⟩, ⟨.polynomial 46, [106, 3, 78], ⟨15, true, (308263/1000000)⟩⟩]
def state5 : List Endpoint := [⟨15, true, (308263/1000000)⟩, ⟨45, true, (362797/1000000)⟩, ⟨37, true, (12559/40000)⟩, ⟨167, true, (93267/1000000)⟩, ⟨17, true, (122263/1000000)⟩, ⟨379, true, (100841/1000000)⟩, ⟨689, true, (120013/1000000)⟩, ⟨234, true, (17207/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [107, 25, 74], ⟨59, true, (162503/500000)⟩⟩, ⟨.polynomial 48, [11, 9, 10], ⟨78, true, (789/2500)⟩⟩, ⟨.polynomial 49, [26, 103, 13], ⟨235, true, (191443/500000)⟩⟩, ⟨.polynomial 50, [27, 25, 95], ⟨239, true, (399929/1000000)⟩⟩, ⟨.polynomial 51, [25, 9, 85], ⟨349, true, (181539/500000)⟩⟩, ⟨.polynomial 52, [37, 10, 79], ⟨359, true, (371581/1000000)⟩⟩, ⟨.polynomial 53, [36, 100, 9], ⟨137, true, (149157/500000)⟩⟩, ⟨.polynomial 54, [37, 99, 24], ⟨139, true, (322577/1000000)⟩⟩]
def state6 : List Endpoint := [⟨139, true, (322577/1000000)⟩, ⟨137, true, (149157/500000)⟩, ⟨359, true, (371581/1000000)⟩, ⟨349, true, (181539/500000)⟩, ⟨239, true, (399929/1000000)⟩, ⟨235, true, (191443/500000)⟩, ⟨78, true, (789/2500)⟩, ⟨59, true, (162503/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [23, 89, 77], ⟨469, true, (56133/200000)⟩⟩, ⟨.polynomial 56, [29, 90, 77], ⟨489, true, (166137/500000)⟩⟩, ⟨.polynomial 57, [89, 86, 13], ⟨156, true, (279267/1000000)⟩⟩, ⟨.polynomial 58, [42, 85, 79], ⟨589, true, (175749/500000)⟩⟩, ⟨.polynomial 59, [15, 84, 21], ⟨178, true, (281607/1000000)⟩⟩, ⟨.polynomial 60, [9, 57], ⟨123, true, (70583/500000)⟩⟩, ⟨.polynomial 61, [14], ⟨13, true, (308263/1000000)⟩⟩, ⟨.polynomial 62, [103], ⟨134, false, (721/1000)⟩⟩]
def state7 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (308263/1000000)⟩, ⟨123, true, (70583/500000)⟩, ⟨178, true, (281607/1000000)⟩, ⟨589, true, (175749/500000)⟩, ⟨156, true, (279267/1000000)⟩, ⟨489, true, (166137/500000)⟩, ⟨469, true, (56133/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [112], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [80, 111, 27, 129, 18, 116, 104], ⟨456, true, (131513/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [80, 110, 36, 130, 16, 109, 86], ⟨678, true, (14767/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [80, 1, 31, 129, 140, 26, 16], ⟨236, true, (35291/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,9, true⟩, [81, 2, 32, 130, 80, 105], ⟨469, false, (542539/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,1, true⟩, [82, 3, 33, 131, 80, 64], ⟨156, false, (68759/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [82, 13, 40, 132, 142, 124], ⟨246, true, (13079/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [83, 14, 41, 133, 137, 18], ⟨346, true, (27939/200000)⟩⟩]
def state8 : List Endpoint := [⟨346, true, (27939/200000)⟩, ⟨246, true, (13079/100000)⟩, ⟨156, false, (68759/125000)⟩, ⟨469, false, (542539/1000000)⟩, ⟨236, true, (35291/250000)⟩, ⟨678, true, (14767/125000)⟩, ⟨456, true, (131513/1000000)⟩, ⟨345, false, (153/500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨346, true, (27939/200000)⟩, ⟨246, true, (13079/100000)⟩, ⟨156, false, (68759/125000)⟩, ⟨469, false, (542539/1000000)⟩, ⟨236, true, (35291/250000)⟩, ⟨678, true, (14767/125000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (308263/1000000)⟩, ⟨123, true, (70583/500000)⟩, ⟨178, true, (281607/1000000)⟩, ⟨589, true, (175749/500000)⟩, ⟨156, true, (279267/1000000)⟩, ⟨489, true, (166137/500000)⟩, ⟨469, true, (56133/200000)⟩, ⟨139, true, (322577/1000000)⟩, ⟨137, true, (149157/500000)⟩, ⟨359, true, (371581/1000000)⟩, ⟨239, true, (399929/1000000)⟩, ⟨59, true, (162503/500000)⟩, ⟨15, true, (308263/1000000)⟩, ⟨45, true, (362797/1000000)⟩, ⟨37, true, (12559/40000)⟩, ⟨167, true, (93267/1000000)⟩, ⟨17, true, (122263/1000000)⟩, ⟨379, true, (100841/1000000)⟩, ⟨689, true, (120013/1000000)⟩, ⟨234, true, (17207/125000)⟩, ⟨68, true, (118111/1000000)⟩, ⟨67, true, (102149/1000000)⟩, ⟨356, true, (44801/250000)⟩, ⟨56, true, (70249/500000)⟩, ⟨257, true, (53259/500000)⟩, ⟨467, true, (18933/200000)⟩, ⟨269, true, (196247/1000000)⟩, ⟨126, true, (9231/62500)⟩, ⟨79, true, (69503/500000)⟩, ⟨129, true, (28019/250000)⟩, ⟨358, true, (24907/250000)⟩, ⟨138, true, (6429/62500)⟩, ⟨136, true, (112047/1000000)⟩, ⟨578, true, (82749/500000)⟩, ⟨357, true, (8887/50000)⟩, ⟨29, true, (3303/31250)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨589, false, (5281807497/7812500000)⟩, ⟨569, false, (31855762617/62500000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨359, false, (187717/250000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187717/250000)⟩, ⟨237, false, (3289364991/5000000000)⟩, ⟨123, false, (164468812701/250000000000)⟩, ⟨235, false, (187717/250000)⟩, ⟨234, false, (81169018517/125000000000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨59, false, (20558578123/31250000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨13, false, (16447042371/25000000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨29, false, (1693039311/3906250000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (239079289431/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 39, 46, 47, 49, 50, 52, 53, 54, 55, 56, 59, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 112, 116, 118, 120, 121, 122, 123, 125, 126, 128, 129, 130, 131, 133, 134, 135, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 0,3, true⟩, [64, 81, 24, 100, 69, 68], ⟨37, false, (90031/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,8, true⟩, [65, 82, 25, 101, 64, 62], ⟨78, false, (734789/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [66, 83, 26, 102, 107, 96, 95], ⟨347, true, (193701/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [67, 84, 27, 103, 106, 41, 42], ⟨378, true, (47813/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [66, 80, 40, 104, 112, 99, 38], ⟨267, true, (21519/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [3, 10, 33, 34, 26, 92, 91], ⟨456, true, (17047/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [64, 36, 101, 10, 113, 28, 106], ⟨67, true, (120369/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [63, 97, 2, 11, 44, 22, 81], ⟨169, true, (133243/1000000)⟩⟩]
def state9 : List Endpoint := [⟨169, true, (133243/1000000)⟩, ⟨67, true, (120369/1000000)⟩, ⟨456, true, (17047/125000)⟩, ⟨267, true, (21519/200000)⟩, ⟨378, true, (47813/500000)⟩, ⟨347, true, (193701/1000000)⟩, ⟨78, false, (734789/1000000)⟩, ⟨37, false, (90031/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [62, 2, 103, 9, 51, 109, 27], ⟨69, true, (226559/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [62, 93, 44, 10, 107, 101, 48], ⟨368, true, (47237/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 94, 50, 10, 122, 121, 119], ⟨26, true, (103569/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [62, 92, 27, 53, 123, 121, 120], ⟨27, true, (120611/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,3, true⟩, [63, 93, 28, 54, 70, 69], ⟨237, false, (326057/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [63, 89, 38, 55, 21, 33, 112], ⟨17, true, (148571/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [64, 90, 39, 56, 106, 100, 27], ⟨478, true, (149639/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [64, 7, 104, 55, 53, 95, 26], ⟨568, true, (14111/62500)⟩⟩]
def state10 : List Endpoint := [⟨568, true, (14111/62500)⟩, ⟨478, true, (149639/1000000)⟩, ⟨17, true, (148571/1000000)⟩, ⟨237, false, (326057/500000)⟩, ⟨27, true, (120611/1000000)⟩, ⟨26, true, (103569/1000000)⟩, ⟨368, true, (47237/500000)⟩, ⟨69, true, (226559/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [65, 8, 105, 56, 12, 26, 88], ⟨678, true, (30007/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,9, true⟩, [20, 90, 99, 50, 118, 8], ⟨79, true, (78899/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [21, 91, 100, 51, 115, 53, 55], ⟨127, true, (90467/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [22, 92, 101, 52, 115, 53], ⟨279, true, (76301/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [22, 43, 98, 101, 58, 59, 10], ⟨378, true, (48383/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [68, 96, 5, 33, 125, 29, 124], ⟨36, true, (204689/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,1, true⟩, [69, 97, 6, 34, 113, 61], ⟨136, true, (112809/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [70, 98, 7, 35, 70], ⟨156, false, (508001/1000000)⟩⟩]
def state11 : List Endpoint := [⟨156, false, (508001/1000000)⟩, ⟨136, true, (112809/1000000)⟩, ⟨36, true, (204689/1000000)⟩, ⟨378, true, (48383/500000)⟩, ⟨279, true, (76301/500000)⟩, ⟨127, true, (90467/500000)⟩, ⟨79, true, (78899/500000)⟩, ⟨678, true, (30007/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨156, false, (508001/1000000)⟩, ⟨136, true, (112809/1000000)⟩, ⟨36, true, (204689/1000000)⟩, ⟨378, true, (48383/500000)⟩, ⟨279, true, (76301/500000)⟩, ⟨127, true, (90467/500000)⟩, ⟨79, true, (78899/500000)⟩, ⟨678, true, (30007/250000)⟩, ⟨568, true, (14111/62500)⟩, ⟨478, true, (149639/1000000)⟩, ⟨17, true, (148571/1000000)⟩, ⟨237, false, (326057/500000)⟩, ⟨27, true, (120611/1000000)⟩, ⟨26, true, (103569/1000000)⟩, ⟨368, true, (47237/500000)⟩, ⟨69, true, (226559/1000000)⟩, ⟨169, true, (133243/1000000)⟩, ⟨67, true, (120369/1000000)⟩, ⟨456, true, (17047/125000)⟩, ⟨267, true, (21519/200000)⟩, ⟨347, true, (193701/1000000)⟩, ⟨37, false, (90031/125000)⟩, ⟨246, true, (13079/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (308263/1000000)⟩, ⟨123, true, (70583/500000)⟩, ⟨589, true, (175749/500000)⟩, ⟨156, true, (279267/1000000)⟩, ⟨469, true, (56133/200000)⟩, ⟨359, true, (371581/1000000)⟩, ⟨239, true, (399929/1000000)⟩, ⟨167, true, (93267/1000000)⟩, ⟨379, true, (100841/1000000)⟩, ⟨689, true, (120013/1000000)⟩, ⟨234, true, (17207/125000)⟩, ⟨356, true, (44801/250000)⟩, ⟨56, true, (70249/500000)⟩, ⟨257, true, (53259/500000)⟩, ⟨467, true, (18933/200000)⟩, ⟨269, true, (196247/1000000)⟩, ⟨129, true, (28019/250000)⟩, ⟨358, true, (24907/250000)⟩, ⟨578, true, (82749/500000)⟩, ⟨357, true, (8887/50000)⟩, ⟨29, true, (3303/31250)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨589, false, (5281807497/7812500000)⟩, ⟨569, false, (31855762617/62500000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨234, false, (81169018517/125000000000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨59, false, (20558578123/31250000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨29, false, (1693039311/3906250000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (239079289431/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 30, 31, 32, 33, 35, 36, 38, 41, 42, 47, 49, 50, 51, 54, 55, 56, 57, 58, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 82, 83, 84, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 133, 134, 135, 136] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [49, 72, 8, 28, 27, 46], ⟨689, false, (326089/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [48, 70, 74, 44, 37, 15, 86], ⟨367, true, (5253/50000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 6, 2,3, false⟩, [48, 36, 18, 74, 28, 94, 33], ⟨236, true, (144609/1000000)⟩⟩, ⟨.polynomial 64, [5, 20, 1], ⟨37, true, (215059/500000)⟩⟩, ⟨.polynomial 65, [6, 19, 89], ⟨39, true, (65531/125000)⟩⟩, ⟨.polynomial 66, [101, 42, 23], ⟨45, true, (184937/500000)⟩⟩, ⟨.polynomial 0, [69, 102, 21], ⟨469, false, (519431/1000000)⟩⟩, ⟨.polynomial 67, [101, 17, 85], ⟨15, true, (334571/1000000)⟩⟩]
def state12 : List Endpoint := [⟨15, true, (334571/1000000)⟩, ⟨469, false, (519431/1000000)⟩, ⟨45, true, (184937/500000)⟩, ⟨39, true, (65531/125000)⟩, ⟨37, true, (215059/500000)⟩, ⟨236, true, (144609/1000000)⟩, ⟨367, true, (5253/50000)⟩, ⟨689, false, (326089/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [102, 14, 81], ⟨59, true, (171899/500000)⟩⟩, ⟨.polynomial 69, [6, 98, 45], ⟨235, true, (416813/1000000)⟩⟩, ⟨.polynomial 70, [7, 50, 95], ⟨239, true, (6779/15625)⟩⟩, ⟨.polynomial 71, [33, 100, 29], ⟨245, true, (180083/500000)⟩⟩, ⟨.polynomial 72, [34, 31, 51], ⟨247, true, (6661/20000)⟩⟩, ⟨.polynomial 73, [51, 18, 91], ⟨125, true, (95113/250000)⟩⟩, ⟨.polynomial 74, [52, 18, 87], ⟨259, true, (8803/25000)⟩⟩, ⟨.polynomial 1, [35, 48, 94], ⟨349, true, (193771/500000)⟩⟩]
def state13 : List Endpoint := [⟨349, true, (193771/500000)⟩, ⟨259, true, (8803/25000)⟩, ⟨125, true, (95113/250000)⟩, ⟨247, true, (6661/20000)⟩, ⟨245, true, (180083/500000)⟩, ⟨239, true, (6779/15625)⟩, ⟨235, true, (416813/1000000)⟩, ⟨59, true, (171899/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [17, 14, 48], ⟨137, true, (9723/31250)⟩⟩, ⟨.polynomial 76, [18, 102, 33], ⟨139, true, (84763/250000)⟩⟩, ⟨.polynomial 77, [27, 97, 87], ⟨489, true, (335639/1000000)⟩⟩, ⟨.polynomial 78, [91, 35, 53], ⟨189, true, (21641/62500)⟩⟩, ⟨.polynomial 6, [124, 106, 45, 10, 86], ⟨123, true, (110367/500000)⟩⟩, ⟨.polynomial 79, [113, 5, 10, 108, 79], ⟨389, true, (2941/25000)⟩⟩, ⟨.polynomial 7, [1, 64, 114, 108, 79], ⟨138, true, (28811/250000)⟩⟩, ⟨.polynomial 80, [111, 0, 110, 109, 47], ⟨358, true, (109579/1000000)⟩⟩]
def state14 : List Endpoint := [⟨358, true, (109579/1000000)⟩, ⟨138, true, (28811/250000)⟩, ⟨389, true, (2941/25000)⟩, ⟨123, true, (110367/500000)⟩, ⟨189, true, (21641/62500)⟩, ⟨489, true, (335639/1000000)⟩, ⟨139, true, (84763/250000)⟩, ⟨137, true, (9723/31250)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 81, [123, 107, 18, 111, 47], ⟨48, true, (202763/1000000)⟩⟩, ⟨.polynomial 82, [60, 108, 13, 112, 48], ⟨248, true, (75649/500000)⟩⟩, ⟨.polynomial 11, [124, 103, 18, 2, 78], ⟨58, true, (488989/1000000)⟩⟩, ⟨.polynomial 83, [105, 35, 104, 102, 27], ⟨578, true, (168383/1000000)⟩⟩, ⟨.polynomial 13, [114, 100, 5, 56, 77], ⟨136, true, (116991/1000000)⟩⟩, ⟨.polynomial 21, [124, 99, 44, 108, 22], ⟨79, true, (82409/500000)⟩⟩, ⟨.polynomial 24, [119, 125, 104, 133, 15, 126, 94], ⟨269, true, (206103/1000000)⟩⟩, ⟨.polynomial 26, [100, 25, 12, 125, 110, 4, 91], ⟨478, true, (168859/1000000)⟩⟩]
def state15 : List Endpoint := [⟨478, true, (168859/1000000)⟩, ⟨269, true, (206103/1000000)⟩, ⟨79, true, (82409/500000)⟩, ⟨136, true, (116991/1000000)⟩, ⟨578, true, (168383/1000000)⟩, ⟨58, true, (488989/1000000)⟩, ⟨248, true, (75649/500000)⟩, ⟨48, true, (202763/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 27, [109, 27, 9, 23, 8, 125, 84], ⟨89, true, (473007/1000000)⟩⟩, ⟨.polynomial 84, [4, 71, 31, 19, 16, 122, 90], ⟨167, true, (27091/250000)⟩⟩, ⟨.polynomial 29, [5, 19, 119, 20, 16, 123, 91], ⟨169, true, (71989/500000)⟩⟩, ⟨.polynomial 85, [121, 48, 27, 32, 60, 124, 101], ⟨126, true, (85151/500000)⟩⟩, ⟨.polynomial 86, [11, 121, 17, 38, 131, 50, 95], ⟨346, true, (10923/62500)⟩⟩, ⟨.polynomial 30, [25, 122, 126, 21, 59, 67, 93], ⟨456, true, (39333/250000)⟩⟩, ⟨.polynomial 31, [60, 71, 57, 22, 25, 123, 94], ⟨467, true, (114347/1000000)⟩⟩, ⟨.polynomial 33, [141, 118, 133, 129, 51, 121, 102], ⟨257, true, (54789/500000)⟩⟩]
def state16 : List Endpoint := [⟨257, true, (54789/500000)⟩, ⟨467, true, (114347/1000000)⟩, ⟨456, true, (39333/250000)⟩, ⟨346, true, (10923/62500)⟩, ⟨126, true, (85151/500000)⟩, ⟨169, true, (71989/500000)⟩, ⟨167, true, (27091/250000)⟩, ⟨89, true, (473007/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨257, true, (54789/500000)⟩, ⟨467, true, (114347/1000000)⟩, ⟨456, true, (39333/250000)⟩, ⟨346, true, (10923/62500)⟩, ⟨126, true, (85151/500000)⟩, ⟨169, true, (71989/500000)⟩, ⟨167, true, (27091/250000)⟩, ⟨89, true, (473007/1000000)⟩, ⟨478, true, (168859/1000000)⟩, ⟨269, true, (206103/1000000)⟩, ⟨79, true, (82409/500000)⟩, ⟨136, true, (116991/1000000)⟩, ⟨578, true, (168383/1000000)⟩, ⟨248, true, (75649/500000)⟩, ⟨358, true, (109579/1000000)⟩, ⟨138, true, (28811/250000)⟩, ⟨389, true, (2941/25000)⟩, ⟨123, true, (110367/500000)⟩, ⟨189, true, (21641/62500)⟩, ⟨125, true, (95113/250000)⟩, ⟨235, true, (416813/1000000)⟩, ⟨15, true, (334571/1000000)⟩, ⟨469, false, (519431/1000000)⟩, ⟨37, true, (215059/500000)⟩, ⟨236, true, (144609/1000000)⟩, ⟨367, true, (5253/50000)⟩, ⟨689, false, (326089/1000000)⟩, ⟨36, true, (204689/1000000)⟩, ⟨378, true, (48383/500000)⟩, ⟨678, true, (30007/250000)⟩, ⟨568, true, (14111/62500)⟩, ⟨237, false, (326057/500000)⟩, ⟨27, true, (120611/1000000)⟩, ⟨26, true, (103569/1000000)⟩, ⟨368, true, (47237/500000)⟩, ⟨69, true, (226559/1000000)⟩, ⟨67, true, (120369/1000000)⟩, ⟨347, true, (193701/1000000)⟩, ⟨37, false, (90031/125000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (308263/1000000)⟩, ⟨469, true, (56133/200000)⟩, ⟨359, true, (371581/1000000)⟩, ⟨129, true, (28019/250000)⟩, ⟨357, true, (8887/50000)⟩, ⟨29, true, (3303/31250)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨589, false, (5281807497/7812500000)⟩, ⟨569, false, (31855762617/62500000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨234, false, (81169018517/125000000000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨59, false, (20558578123/31250000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨29, false, (1693039311/3906250000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (239079289431/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 26, 30, 32, 33, 36, 37, 38, 39, 42, 43, 47, 48, 51, 52, 53, 54, 55, 57, 60, 61, 63, 64, 65, 69, 70, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 34, [103, 75, 95, 90, 46, 2, 54], ⟨56, true, (143879/1000000)⟩⟩, ⟨.polynomial 35, [76, 16, 87, 79, 44, 74, 48], ⟨356, true, (197343/1000000)⟩⟩, ⟨.polynomial 38, [100, 75, 23, 36, 43, 32, 55], ⟨68, true, (175641/1000000)⟩⟩, ⟨.polynomial 87, [23, 76, 22, 37, 20, 33, 56], ⟨268, true, (71209/500000)⟩⟩, ⟨.polynomial 39, [92, 13, 17, 90, 97, 46, 30], ⟨234, true, (7279/40000)⟩⟩, ⟨.polynomial 40, [83, 91, 20, 80, 19, 10, 58], ⟨689, true, (64307/500000)⟩⟩, ⟨.polynomial 41, [93, 76, 21, 80, 20, 78, 56], ⟨379, true, (103353/1000000)⟩⟩, ⟨.polynomial 42, [28, 77, 86, 14, 101, 25, 55], ⟨17, true, (496/3125)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (496/3125)⟩, ⟨379, true, (103353/1000000)⟩, ⟨689, true, (64307/500000)⟩, ⟨234, true, (7279/40000)⟩, ⟨268, true, (71209/500000)⟩, ⟨68, true, (175641/1000000)⟩, ⟨356, true, (197343/1000000)⟩, ⟨56, true, (143879/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [104, 7, 10], ⟨45, true, (394211/1000000)⟩⟩, ⟨.polynomial 46, [103, 1, 88], ⟨15, true, (4309/12500)⟩⟩, ⟨.polynomial 88, [9, 7, 40], ⟨58, true, (34081/62500)⟩⟩, ⟨.polynomial 47, [105, 21, 85], ⟨59, true, (175409/500000)⟩⟩, ⟨.polynomial 48, [48, 9, 41], ⟨78, true, (208019/500000)⟩⟩, ⟨.polynomial 49, [37, 103, 11], ⟨235, true, (54369/125000)⟩⟩, ⟨.polynomial 50, [38, 23, 100], ⟨239, true, (6933/15625)⟩⟩, ⟨.polynomial 89, [105, 11, 45], ⟨258, true, (230597/500000)⟩⟩]
def state18 : List Endpoint := [⟨258, true, (230597/500000)⟩, ⟨239, true, (6933/15625)⟩, ⟨235, true, (54369/125000)⟩, ⟨78, true, (208019/500000)⟩, ⟨59, true, (175409/500000)⟩, ⟨58, true, (34081/62500)⟩, ⟨15, true, (4309/12500)⟩, ⟨45, true, (394211/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 51, [53, 9, 96], ⟨349, true, (195027/500000)⟩⟩, ⟨.polynomial 52, [62, 10, 91], ⟨359, true, (374093/1000000)⟩⟩, ⟨.polynomial 53, [29, 43, 24], ⟨137, true, (66083/200000)⟩⟩, ⟨.polynomial 55, [20, 99, 90], ⟨469, true, (300347/1000000)⟩⟩, ⟨.polynomial 56, [28, 100, 90], ⟨489, true, (354859/1000000)⟩⟩, ⟨.polynomial 57, [100, 97, 27], ⟨156, true, (73591/250000)⟩⟩, ⟨.polynomial 58, [34, 96, 92], ⟨589, true, (354383/1000000)⟩⟩, ⟨.polynomial 59, [29, 96, 52], ⟨178, true, (20087/62500)⟩⟩]
def state19 : List Endpoint := [⟨178, true, (20087/62500)⟩, ⟨589, true, (354383/1000000)⟩, ⟨156, true, (73591/250000)⟩, ⟨489, true, (354859/1000000)⟩, ⟨469, true, (300347/1000000)⟩, ⟨137, true, (66083/200000)⟩, ⟨359, true, (374093/1000000)⟩, ⟨349, true, (195027/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 61, [14], ⟨13, true, (4309/12500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [91, 111, 60, 52, 12, 53, 95], ⟨678, true, (130513/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [91, 28, 25, 122, 126, 39, 10], ⟨268, true, (77391/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [91, 7, 62, 123, 91], ⟨69, false, (445643/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [92, 8, 63, 124, 131, 119], ⟨246, true, (134567/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [92, 108, 21, 123, 20, 114], ⟨457, true, (47583/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [93, 109, 22, 124, 19, 108], ⟨578, true, (17519/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [92, 105, 41, 125, 64, 121, 40], ⟨267, true, (55241/500000)⟩⟩]
def state20 : List Endpoint := [⟨267, true, (55241/500000)⟩, ⟨578, true, (17519/100000)⟩, ⟨457, true, (47583/500000)⟩, ⟨246, true, (134567/1000000)⟩, ⟨69, false, (445643/1000000)⟩, ⟨268, true, (77391/500000)⟩, ⟨678, true, (130513/1000000)⟩, ⟨13, true, (4309/12500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [92, 26, 67, 29, 136, 125, 17], ⟨236, true, (81653/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [91, 31, 123, 0, 65, 56, 127], ⟨67, true, (142011/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,3, true⟩, [65, 59, 2, 1, 138, 72], ⟨36, false, (467203/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,2, true⟩, [92, 121, 44, 2, 104, 103], ⟨26, false, (160197/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [92, 38, 126, 7, 82, 131, 24], ⟨69, true, (232793/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [91, 17, 46, 8, 130, 125, 53], ⟨368, true, (96783/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [78, 120, 49, 41, 142, 141, 139], ⟨26, true, (20807/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [92, 118, 20, 84, 14, 29], ⟨17, true, (41727/250000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (41727/250000)⟩, ⟨26, true, (20807/200000)⟩, ⟨368, true, (96783/1000000)⟩, ⟨69, true, (232793/1000000)⟩, ⟨26, false, (160197/500000)⟩, ⟨36, false, (467203/1000000)⟩, ⟨67, true, (142011/1000000)⟩, ⟨236, true, (81653/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨17, true, (41727/250000)⟩, ⟨26, true, (20807/200000)⟩, ⟨368, true, (96783/1000000)⟩, ⟨69, true, (232793/1000000)⟩, ⟨26, false, (160197/500000)⟩, ⟨36, false, (467203/1000000)⟩, ⟨67, true, (142011/1000000)⟩, ⟨267, true, (55241/500000)⟩, ⟨578, true, (17519/100000)⟩, ⟨457, true, (47583/500000)⟩, ⟨246, true, (134567/1000000)⟩, ⟨69, false, (445643/1000000)⟩, ⟨268, true, (77391/500000)⟩, ⟨678, true, (130513/1000000)⟩, ⟨13, true, (4309/12500)⟩, ⟨178, true, (20087/62500)⟩, ⟨589, true, (354383/1000000)⟩, ⟨156, true, (73591/250000)⟩, ⟨489, true, (354859/1000000)⟩, ⟨469, true, (300347/1000000)⟩, ⟨359, true, (374093/1000000)⟩, ⟨349, true, (195027/500000)⟩, ⟨235, true, (54369/125000)⟩, ⟨45, true, (394211/1000000)⟩, ⟨379, true, (103353/1000000)⟩, ⟨234, true, (7279/40000)⟩, ⟨68, true, (175641/1000000)⟩, ⟨356, true, (197343/1000000)⟩, ⟨56, true, (143879/1000000)⟩, ⟨257, true, (54789/500000)⟩, ⟨467, true, (114347/1000000)⟩, ⟨456, true, (39333/250000)⟩, ⟨126, true, (85151/500000)⟩, ⟨169, true, (71989/500000)⟩, ⟨167, true, (27091/250000)⟩, ⟨269, true, (206103/1000000)⟩, ⟨136, true, (116991/1000000)⟩, ⟨358, true, (109579/1000000)⟩, ⟨138, true, (28811/250000)⟩, ⟨389, true, (2941/25000)⟩, ⟨123, true, (110367/500000)⟩, ⟨469, false, (519431/1000000)⟩, ⟨237, false, (326057/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨129, true, (28019/250000)⟩, ⟨357, true, (8887/50000)⟩, ⟨29, true, (3303/31250)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨589, false, (5281807497/7812500000)⟩, ⟨569, false, (31855762617/62500000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨234, false, (81169018517/125000000000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨59, false, (20558578123/31250000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (239079289431/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 31, 33, 35, 37, 38, 39, 40, 41, 42, 44, 45, 46, 49, 51, 54, 55, 56, 57, 62, 71, 79, 80, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [53, 33, 85, 36, 37, 78, 16], ⟨568, true, (234961/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,6, true⟩, [42, 72, 81, 31, 96, 12], ⟨67, false, (53883/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [43, 73, 82, 32, 93, 34, 47], ⟨127, true, (37609/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [44, 74, 83, 33, 93, 38], ⟨279, true, (40289/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [55, 77, 3, 21, 101, 18, 100], ⟨36, true, (217441/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [56, 78, 4, 22, 27, 45, 97], ⟨236, true, (33553/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [57, 79, 5, 23, 49, 50, 93], ⟨346, false, (48063/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,1, true⟩, [58, 80, 6, 24, 93, 45], ⟨136, true, (23819/200000)⟩⟩]
def state22 : List Endpoint := [⟨136, true, (23819/200000)⟩, ⟨346, false, (48063/125000)⟩, ⟨236, true, (33553/200000)⟩, ⟨36, true, (217441/1000000)⟩, ⟨279, true, (40289/250000)⟩, ⟨127, true, (37609/200000)⟩, ⟨67, false, (53883/200000)⟩, ⟨568, true, (234961/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [59, 81, 7, 25, 24, 56], ⟨689, false, (15681/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [60, 24, 17, 88, 110, 109, 108], ⟨27, true, (7779/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,4, true⟩, [61, 25, 18, 89, 53, 54, 97], ⟨347, false, (93623/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,8, false⟩, [61, 82, 85, 87, 48, 13, 50], ⟨378, true, (102923/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [61, 82, 86, 20, 39, 14, 97], ⟨367, true, (107873/1000000)⟩⟩, ⟨.polynomial 64, [8, 19, 0], ⟨37, true, (18693/40000)⟩⟩, ⟨.polynomial 90, [109, 20, 44], ⟨47, true, (174679/500000)⟩⟩, ⟨.polynomial 0, [80, 110, 18], ⟨469, false, (513197/1000000)⟩⟩]
def state23 : List Endpoint := [⟨469, false, (513197/1000000)⟩, ⟨47, true, (174679/500000)⟩, ⟨37, true, (18693/40000)⟩, ⟨367, true, (107873/1000000)⟩, ⟨378, true, (102923/1000000)⟩, ⟨347, false, (93623/200000)⟩, ⟨27, true, (7779/62500)⟩, ⟨689, false, (15681/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 91, [81, 1, 96], ⟨79, false, (49579/125000)⟩⟩, ⟨.polynomial 67, [110, 17, 96], ⟨15, true, (88227/250000)⟩⟩, ⟨.polynomial 92, [46, 44, 17], ⟨58, true, (554481/1000000)⟩⟩, ⟨.polynomial 93, [25, 45, 32], ⟨78, true, (89633/200000)⟩⟩, ⟨.polynomial 69, [14, 109, 47], ⟨235, true, (114527/250000)⟩⟩, ⟨.polynomial 94, [15, 28, 8], ⟨237, true, (9653/25000)⟩⟩, ⟨.polynomial 70, [16, 57, 107], ⟨239, true, (116717/250000)⟩⟩, ⟨.polynomial 71, [33, 112, 54], ⟨245, true, (384899/1000000)⟩⟩]
def state24 : List Endpoint := [⟨245, true, (384899/1000000)⟩, ⟨239, true, (116717/250000)⟩, ⟨237, true, (9653/25000)⟩, ⟨235, true, (114527/250000)⟩, ⟨78, true, (89633/200000)⟩, ⟨58, true, (554481/1000000)⟩, ⟨15, true, (88227/250000)⟩, ⟨79, false, (49579/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 72, [34, 31, 54], ⟨247, true, (89849/250000)⟩⟩, ⟨.polynomial 73, [54, 22, 104], ⟨125, true, (390623/1000000)⟩⟩, ⟨.polynomial 95, [115, 38, 25], ⟨258, true, (482743/1000000)⟩⟩, ⟨.polynomial 74, [56, 23, 101], ⟨259, true, (181867/500000)⟩⟩, ⟨.polynomial 76, [20, 113, 61], ⟨139, true, (356073/1000000)⟩⟩, ⟨.polynomial 96, [38, 110, 108], ⟨145, true, (140583/500000)⟩⟩, ⟨.polynomial 97, [64, 103, 43], ⟨178, true, (331877/1000000)⟩⟩, ⟨.polynomial 6, [134, 117, 45, 10, 99], ⟨123, true, (254389/1000000)⟩⟩]
def state25 : List Endpoint := [⟨123, true, (254389/1000000)⟩, ⟨178, true, (331877/1000000)⟩, ⟨145, true, (140583/500000)⟩, ⟨139, true, (356073/1000000)⟩, ⟨259, true, (181867/500000)⟩, ⟨258, true, (482743/1000000)⟩, ⟨125, true, (390623/1000000)⟩, ⟨247, true, (89849/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 79, [124, 53, 9, 119, 92], ⟨389, true, (15341/125000)⟩⟩, ⟨.polynomial 7, [1, 70, 125, 119, 92], ⟨138, true, (123081/1000000)⟩⟩, ⟨.polynomial 80, [122, 0, 121, 120, 78], ⟨358, true, (110943/1000000)⟩⟩, ⟨.polynomial 81, [133, 119, 58, 122, 78], ⟨48, true, (2627/12500)⟩⟩, ⟨.polynomial 82, [61, 120, 12, 123, 79], ⟨248, true, (34457/200000)⟩⟩, ⟨.polynomial 98, [60, 116, 130, 7, 101], ⟨457, true, (95473/1000000)⟩⟩, ⟨.polynomial 12, [131, 116, 19, 117, 102], ⟨578, true, (22061/125000)⟩⟩, ⟨.polynomial 99, [53, 117, 21, 5, 93], ⟨18, true, (161621/500000)⟩⟩]
def state26 : List Endpoint := [⟨18, true, (161621/500000)⟩, ⟨578, true, (22061/125000)⟩, ⟨457, true, (95473/1000000)⟩, ⟨248, true, (34457/200000)⟩, ⟨48, true, (2627/12500)⟩, ⟨358, true, (110943/1000000)⟩, ⟨138, true, (123081/1000000)⟩, ⟨389, true, (15341/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨18, true, (161621/500000)⟩, ⟨578, true, (22061/125000)⟩, ⟨457, true, (95473/1000000)⟩, ⟨248, true, (34457/200000)⟩, ⟨48, true, (2627/12500)⟩, ⟨358, true, (110943/1000000)⟩, ⟨138, true, (123081/1000000)⟩, ⟨389, true, (15341/125000)⟩, ⟨123, true, (254389/1000000)⟩, ⟨178, true, (331877/1000000)⟩, ⟨139, true, (356073/1000000)⟩, ⟨259, true, (181867/500000)⟩, ⟨258, true, (482743/1000000)⟩, ⟨125, true, (390623/1000000)⟩, ⟨247, true, (89849/250000)⟩, ⟨245, true, (384899/1000000)⟩, ⟨237, true, (9653/25000)⟩, ⟨235, true, (114527/250000)⟩, ⟨78, true, (89633/200000)⟩, ⟨15, true, (88227/250000)⟩, ⟨79, false, (49579/125000)⟩, ⟨469, false, (513197/1000000)⟩, ⟨47, true, (174679/500000)⟩, ⟨37, true, (18693/40000)⟩, ⟨367, true, (107873/1000000)⟩, ⟨378, true, (102923/1000000)⟩, ⟨347, false, (93623/200000)⟩, ⟨27, true, (7779/62500)⟩, ⟨689, false, (15681/50000)⟩, ⟨346, false, (48063/125000)⟩, ⟨236, true, (33553/200000)⟩, ⟨36, true, (217441/1000000)⟩, ⟨127, true, (37609/200000)⟩, ⟨67, false, (53883/200000)⟩, ⟨568, true, (234961/1000000)⟩, ⟨26, true, (20807/200000)⟩, ⟨368, true, (96783/1000000)⟩, ⟨69, true, (232793/1000000)⟩, ⟨26, false, (160197/500000)⟩, ⟨36, false, (467203/1000000)⟩, ⟨67, true, (142011/1000000)⟩, ⟨267, true, (55241/500000)⟩, ⟨246, true, (134567/1000000)⟩, ⟨678, true, (130513/1000000)⟩, ⟨13, true, (4309/12500)⟩, ⟨156, true, (73591/250000)⟩, ⟨489, true, (354859/1000000)⟩, ⟨469, true, (300347/1000000)⟩, ⟨359, true, (374093/1000000)⟩, ⟨349, true, (195027/500000)⟩, ⟨379, true, (103353/1000000)⟩, ⟨56, true, (143879/1000000)⟩, ⟨269, true, (206103/1000000)⟩, ⟨237, false, (326057/500000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (8887/50000)⟩, ⟨29, true, (3303/31250)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨589, false, (5281807497/7812500000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨234, false, (81169018517/125000000000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨59, false, (20558578123/31250000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 50, 53, 54, 57, 58, 59, 60, 61, 64, 68, 75, 82, 83, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 100, [19, 9, 0, 87, 59], ⟨17, true, (8901/50000)⟩⟩, ⟨.polynomial 13, [95, 82, 7, 46, 60], ⟨136, true, (60943/500000)⟩⟩, ⟨.polynomial 101, [25, 90, 24, 52, 28], ⟨79, true, (21247/125000)⟩⟩, ⟨.polynomial 101, [26, 91, 25, 53, 23], ⟨347, true, (20061/100000)⟩⟩, ⟨.polynomial 102, [26, 82, 22, 92, 24], ⟨478, true, (93499/500000)⟩⟩, ⟨.polynomial 103, [103, 84, 57, 93, 26], ⟨279, true, (163113/1000000)⟩⟩, ⟨.polynomial 104, [19, 109, 92, 116, 18, 50, 82], ⟨128, true, (152821/500000)⟩⟩, ⟨.polynomial 24, [104, 108, 90, 116, 18, 109, 81], ⟨269, true, (51917/250000)⟩⟩]
def state27 : List Endpoint := [⟨269, true, (51917/250000)⟩, ⟨128, true, (152821/500000)⟩, ⟨279, true, (163113/1000000)⟩, ⟨478, true, (93499/500000)⟩, ⟨347, true, (20061/100000)⟩, ⟨79, true, (21247/125000)⟩, ⟨136, true, (60943/500000)⟩, ⟨17, true, (8901/50000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 105, [51, 27, 17, 59, 89, 108, 79], ⟨167, true, (116941/1000000)⟩⟩, ⟨.polynomial 29, [7, 20, 102, 22, 19, 106, 76], ⟨169, true, (151527/1000000)⟩⟩, ⟨.polynomial 85, [104, 45, 29, 40, 54, 107, 86], ⟨126, true, (93463/500000)⟩⟩, ⟨.polynomial 86, [15, 104, 57, 42, 112, 47, 80], ⟨346, true, (187037/1000000)⟩⟩, ⟨.polynomial 30, [27, 105, 109, 61, 54, 60, 78], ⟨456, true, (81513/500000)⟩⟩, ⟨.polynomial 31, [55, 63, 54, 62, 27, 106, 79], ⟨467, true, (30107/250000)⟩⟩, ⟨.polynomial 33, [122, 102, 114, 112, 41, 105, 87], ⟨257, true, (22001/200000)⟩⟩, ⟨.polynomial 34, [124, 98, 116, 112, 71, 2, 78], ⟨56, true, (72283/500000)⟩⟩]
def state28 : List Endpoint := [⟨56, true, (72283/500000)⟩, ⟨257, true, (22001/200000)⟩, ⟨467, true, (30107/250000)⟩, ⟨456, true, (81513/500000)⟩, ⟨346, true, (187037/1000000)⟩, ⟨126, true, (93463/500000)⟩, ⟨169, true, (151527/1000000)⟩, ⟨167, true, (116941/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 35, [99, 22, 109, 102, 64, 97, 73], ⟨356, true, (100491/500000)⟩⟩, ⟨.polynomial 38, [121, 98, 36, 53, 61, 51, 79], ⟨68, true, (191587/1000000)⟩⟩, ⟨.polynomial 87, [35, 99, 31, 54, 26, 52, 80], ⟨268, true, (1603/10000)⟩⟩, ⟨.polynomial 39, [114, 11, 22, 112, 118, 66, 47], ⟨234, true, (100867/500000)⟩⟩, ⟨.polynomial 40, [106, 113, 26, 103, 25, 10, 82], ⟨689, true, (132297/1000000)⟩⟩, ⟨.polynomial 41, [115, 99, 27, 103, 26, 101, 80], ⟨379, true, (26097/250000)⟩⟩, ⟨.polynomial 106, [61, 124, 51], ⟨34, false, (758707/1000000)⟩⟩, ⟨.polynomial 45, [125, 7, 10], ⟨45, true, (25037/62500)⟩⟩]
def state29 : List Endpoint := [⟨45, true, (25037/62500)⟩, ⟨34, false, (758707/1000000)⟩, ⟨379, true, (26097/250000)⟩, ⟨689, true, (132297/1000000)⟩, ⟨234, true, (100867/500000)⟩, ⟨268, true, (1603/10000)⟩, ⟨68, true, (191587/1000000)⟩, ⟨356, true, (100491/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 107, [126, 64, 10], ⟨47, true, (355439/1000000)⟩⟩, ⟨.polynomial 46, [125, 24, 112], ⟨15, true, (18201/50000)⟩⟩, ⟨.polynomial 88, [10, 8, 60], ⟨58, true, (285557/500000)⟩⟩, ⟨.polynomial 47, [127, 24, 109], ⟨59, true, (44497/125000)⟩⟩, ⟨.polynomial 48, [68, 10, 71], ⟨78, true, (464111/1000000)⟩⟩, ⟨.polynomial 108, [11, 66, 8], ⟨89, true, (556677/1000000)⟩⟩, ⟨.polynomial 50, [60, 22, 123], ⟨239, true, (468433/1000000)⟩⟩, ⟨.polynomial 109, [73, 72, 17], ⟨247, true, (365477/1000000)⟩⟩]
def state30 : List Endpoint := [⟨247, true, (365477/1000000)⟩, ⟨239, true, (468433/1000000)⟩, ⟨89, true, (556677/1000000)⟩, ⟨78, true, (464111/1000000)⟩, ⟨59, true, (44497/125000)⟩, ⟨58, true, (285557/500000)⟩, ⟨15, true, (18201/50000)⟩, ⟨47, true, (355439/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 110, [17, 64, 119], ⟨125, true, (7821/20000)⟩⟩, ⟨.polynomial 89, [130, 14, 67], ⟨258, true, (488261/1000000)⟩⟩, ⟨.polynomial 111, [63, 127, 55], ⟨349, false, (804701/1000000)⟩⟩, ⟨.polynomial 51, [31, 13, 123], ⟨349, true, (198999/500000)⟩⟩, ⟨.polynomial 52, [91, 14, 118], ⟨359, true, (46891/125000)⟩⟩, ⟨.polynomial 112, [39, 126, 124], ⟨145, true, (281473/1000000)⟩⟩, ⟨.polynomial 55, [24, 126, 117], ⟨469, true, (76607/250000)⟩⟩, ⟨.polynomial 56, [34, 127, 117], ⟨489, true, (186499/500000)⟩⟩]
def state31 : List Endpoint := [⟨489, true, (186499/500000)⟩, ⟨469, true, (76607/250000)⟩, ⟨145, true, (281473/1000000)⟩, ⟨359, true, (46891/125000)⟩, ⟨349, true, (198999/500000)⟩, ⟨349, false, (804701/1000000)⟩, ⟨258, true, (488261/1000000)⟩, ⟨125, true, (7821/20000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨489, true, (186499/500000)⟩, ⟨469, true, (76607/250000)⟩, ⟨145, true, (281473/1000000)⟩, ⟨359, true, (46891/125000)⟩, ⟨349, true, (198999/500000)⟩, ⟨349, false, (804701/1000000)⟩, ⟨258, true, (488261/1000000)⟩, ⟨125, true, (7821/20000)⟩, ⟨247, true, (365477/1000000)⟩, ⟨239, true, (468433/1000000)⟩, ⟨89, true, (556677/1000000)⟩, ⟨78, true, (464111/1000000)⟩, ⟨59, true, (44497/125000)⟩, ⟨58, true, (285557/500000)⟩, ⟨15, true, (18201/50000)⟩, ⟨47, true, (355439/1000000)⟩, ⟨45, true, (25037/62500)⟩, ⟨34, false, (758707/1000000)⟩, ⟨379, true, (26097/250000)⟩, ⟨689, true, (132297/1000000)⟩, ⟨234, true, (100867/500000)⟩, ⟨68, true, (191587/1000000)⟩, ⟨356, true, (100491/500000)⟩, ⟨56, true, (72283/500000)⟩, ⟨257, true, (22001/200000)⟩, ⟨467, true, (30107/250000)⟩, ⟨456, true, (81513/500000)⟩, ⟨346, true, (187037/1000000)⟩, ⟨126, true, (93463/500000)⟩, ⟨169, true, (151527/1000000)⟩, ⟨167, true, (116941/1000000)⟩, ⟨269, true, (51917/250000)⟩, ⟨128, true, (152821/500000)⟩, ⟨279, true, (163113/1000000)⟩, ⟨478, true, (93499/500000)⟩, ⟨79, true, (21247/125000)⟩, ⟨136, true, (60943/500000)⟩, ⟨17, true, (8901/50000)⟩, ⟨18, true, (161621/500000)⟩, ⟨578, true, (22061/125000)⟩, ⟨248, true, (34457/200000)⟩, ⟨358, true, (110943/1000000)⟩, ⟨138, true, (123081/1000000)⟩, ⟨389, true, (15341/125000)⟩, ⟨123, true, (254389/1000000)⟩, ⟨237, true, (9653/25000)⟩, ⟨469, false, (513197/1000000)⟩, ⟨37, true, (18693/40000)⟩, ⟨367, true, (107873/1000000)⟩, ⟨378, true, (102923/1000000)⟩, ⟨27, true, (7779/62500)⟩, ⟨36, true, (217441/1000000)⟩, ⟨67, false, (53883/200000)⟩, ⟨26, true, (20807/200000)⟩, ⟨69, true, (232793/1000000)⟩, ⟨26, false, (160197/500000)⟩, ⟨678, true, (130513/1000000)⟩, ⟨237, false, (326057/500000)⟩, ⟨345, false, (153/500)⟩, ⟨29, true, (3303/31250)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨589, false, (5281807497/7812500000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨234, false, (81169018517/125000000000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨59, false, (20558578123/31250000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 43, 45, 46, 47, 48, 56, 61, 63, 64, 65, 67, 71, 73, 75, 77, 78, 83, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 145, 146, 147, 148, 149, 150] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 57, [90, 87, 30], ⟨156, true, (302941/1000000)⟩⟩, ⟨.polynomial 58, [40, 86, 82], ⟨589, true, (45311/125000)⟩⟩, ⟨.polynomial 59, [32, 86, 58], ⟨178, true, (170227/500000)⟩⟩, ⟨.polynomial 113, [87, 32, 22], ⟨189, true, (47103/125000)⟩⟩, ⟨.polynomial 114, [56, 59], ⟨27, false, (392271/1000000)⟩⟩, ⟨.polynomial 61, [19], ⟨13, true, (18201/50000)⟩⟩, ⟨.polynomial 62, [8], ⟨134, false, (718527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [85, 103, 61, 58, 18, 56, 88], ⟨678, true, (137711/1000000)⟩⟩]
def state32 : List Endpoint := [⟨678, true, (137711/1000000)⟩, ⟨134, false, (718527/1000000)⟩, ⟨13, true, (18201/50000)⟩, ⟨27, false, (392271/1000000)⟩, ⟨189, true, (47103/125000)⟩, ⟨178, true, (170227/500000)⟩, ⟨589, true, (45311/125000)⟩, ⟨156, true, (302941/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [85, 34, 31, 113, 116, 48, 14], ⟨268, true, (32577/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [85, 10, 63, 114, 85], ⟨69, false, (219781/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [86, 11, 64, 115, 121, 111], ⟨246, true, (67867/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,4, false⟩, [87, 102, 46, 26, 118, 15], ⟨347, true, (40313/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [88, 103, 47, 27, 118, 110, 55], ⟨378, true, (52797/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [88, 103, 50, 116, 29, 15], ⟨457, true, (48209/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [89, 104, 51, 117, 27, 103], ⟨578, true, (4471/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 1,8, true⟩, [90, 105, 52, 118, 53, 77], ⟨178, false, (136833/250000)⟩⟩]
def state33 : List Endpoint := [⟨178, false, (136833/250000)⟩, ⟨578, true, (4471/25000)⟩, ⟨457, true, (48209/500000)⟩, ⟨378, true, (52797/500000)⟩, ⟨347, true, (40313/200000)⟩, ⟨246, true, (67867/500000)⟩, ⟨69, false, (219781/500000)⟩, ⟨268, true, (32577/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [89, 101, 51, 119, 69, 116, 47], ⟨267, true, (110769/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [89, 36, 71, 38, 129, 119, 26], ⟨236, true, (35019/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [88, 40, 118, 0, 68, 65, 121], ⟨67, true, (18473/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,2, true⟩, [76, 67, 2, 1, 99, 14], ⟨26, false, (18603/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [88, 46, 120, 9, 79, 124, 32], ⟨69, true, (234223/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [88, 114, 49, 10, 123, 119, 63], ⟨368, true, (97667/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,3, true⟩, [88, 113, 55, 30, 134, 39, 100], ⟨37, false, (178561/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 116, 59, 50, 135, 134, 132], ⟨26, true, (13067/125000)⟩⟩]
def state34 : List Endpoint := [⟨26, true, (13067/125000)⟩, ⟨37, false, (178561/250000)⟩, ⟨368, true, (97667/1000000)⟩, ⟨69, true, (234223/1000000)⟩, ⟨26, false, (18603/62500)⟩, ⟨67, true, (18473/125000)⟩, ⟨236, true, (35019/200000)⟩, ⟨267, true, (110769/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨26, true, (13067/125000)⟩, ⟨37, false, (178561/250000)⟩, ⟨368, true, (97667/1000000)⟩, ⟨69, true, (234223/1000000)⟩, ⟨26, false, (18603/62500)⟩, ⟨67, true, (18473/125000)⟩, ⟨267, true, (110769/1000000)⟩, ⟨178, false, (136833/250000)⟩, ⟨578, true, (4471/25000)⟩, ⟨457, true, (48209/500000)⟩, ⟨378, true, (52797/500000)⟩, ⟨347, true, (40313/200000)⟩, ⟨246, true, (67867/500000)⟩, ⟨69, false, (219781/500000)⟩, ⟨268, true, (32577/200000)⟩, ⟨678, true, (137711/1000000)⟩, ⟨134, false, (718527/1000000)⟩, ⟨13, true, (18201/50000)⟩, ⟨189, true, (47103/125000)⟩, ⟨178, true, (170227/500000)⟩, ⟨589, true, (45311/125000)⟩, ⟨156, true, (302941/1000000)⟩, ⟨489, true, (186499/500000)⟩, ⟨469, true, (76607/250000)⟩, ⟨359, true, (46891/125000)⟩, ⟨349, false, (804701/1000000)⟩, ⟨125, true, (7821/20000)⟩, ⟨89, true, (556677/1000000)⟩, ⟨15, true, (18201/50000)⟩, ⟨45, true, (25037/62500)⟩, ⟨379, true, (26097/250000)⟩, ⟨689, true, (132297/1000000)⟩, ⟨234, true, (100867/500000)⟩, ⟨68, true, (191587/1000000)⟩, ⟨356, true, (100491/500000)⟩, ⟨56, true, (72283/500000)⟩, ⟨257, true, (22001/200000)⟩, ⟨467, true, (30107/250000)⟩, ⟨456, true, (81513/500000)⟩, ⟨169, true, (151527/1000000)⟩, ⟨167, true, (116941/1000000)⟩, ⟨269, true, (51917/250000)⟩, ⟨128, true, (152821/500000)⟩, ⟨478, true, (93499/500000)⟩, ⟨136, true, (60943/500000)⟩, ⟨18, true, (161621/500000)⟩, ⟨358, true, (110943/1000000)⟩, ⟨123, true, (254389/1000000)⟩, ⟨237, true, (9653/25000)⟩, ⟨469, false, (513197/1000000)⟩, ⟨37, true, (18693/40000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨589, false, (5281807497/7812500000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨234, false, (81169018517/125000000000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨59, false, (20558578123/31250000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 29, 31, 34, 38, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 56, 58, 60, 62, 65, 68, 69, 70, 71, 82, 84, 85, 86, 87, 88, 89, 90, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [56, 39, 86, 44, 46, 79, 20], ⟨568, true, (47837/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,6, true⟩, [50, 73, 82, 38, 96, 14], ⟨67, false, (263397/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [51, 74, 83, 39, 93, 43], ⟨279, true, (163397/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,9, true⟩, [58, 74, 84, 46, 97, 30], ⟨79, true, (170091/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [58, 78, 3, 25, 55, 20, 92], ⟨346, false, (374771/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [59, 79, 4, 26, 25, 57], ⟨689, false, (305809/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [60, 25, 14, 86, 106, 105, 104], ⟨27, true, (12633/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,1, true⟩, [61, 26, 15, 87, 35, 52], ⟨17, true, (186257/1000000)⟩⟩]
def state35 : List Endpoint := [⟨17, true, (186257/1000000)⟩, ⟨27, true, (12633/100000)⟩, ⟨689, false, (305809/1000000)⟩, ⟨346, false, (374771/1000000)⟩, ⟨79, true, (170091/1000000)⟩, ⟨279, true, (163397/1000000)⟩, ⟨67, false, (263397/1000000)⟩, ⟨568, true, (47837/200000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,1, true⟩, [62, 27, 16, 88, 34, 50], ⟨127, true, (12213/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,4, true⟩, [63, 28, 17, 89, 60, 25, 97], ⟨347, false, (45737/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [63, 81, 85, 18, 44, 12, 96], ⟨367, true, (21699/200000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 0,3, false⟩, [18, 26, 85, 51, 28, 61, 107], ⟨36, true, (224793/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [19, 27, 86, 52, 59, 60, 104], ⟨236, true, (183411/1000000)⟩⟩, ⟨.polynomial 115, [1, 48, 47], ⟨35, true, (570341/1000000)⟩⟩, ⟨.polynomial 64, [2, 19, 3], ⟨37, true, (30067/62500)⟩⟩, ⟨.polynomial 64, [16, 20, 4], ⟨36, false, (91593/200000)⟩⟩]
def state36 : List Endpoint := [⟨36, false, (91593/200000)⟩, ⟨37, true, (30067/62500)⟩, ⟨35, true, (570341/1000000)⟩, ⟨236, true, (183411/1000000)⟩, ⟨36, true, (224793/1000000)⟩, ⟨367, true, (21699/200000)⟩, ⟨347, false, (45737/100000)⟩, ⟨127, true, (12213/62500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 90, [111, 21, 53], ⟨47, true, (90303/250000)⟩⟩, ⟨.polynomial 0, [83, 112, 20], ⟨469, false, (511767/1000000)⟩⟩, ⟨.polynomial 91, [84, 1, 99], ⟨79, false, (192389/500000)⟩⟩, ⟨.polynomial 67, [112, 11, 99], ⟨15, true, (372257/1000000)⟩⟩, ⟨.polynomial 92, [55, 53, 19], ⟨58, true, (287669/500000)⟩⟩, ⟨.polynomial 68, [114, 17, 96], ⟨59, true, (356091/1000000)⟩⟩, ⟨.polynomial 93, [27, 55, 37], ⟨78, true, (238541/500000)⟩⟩, ⟨.polynomial 69, [10, 113, 57], ⟨235, true, (477393/1000000)⟩⟩]
def state37 : List Endpoint := [⟨235, true, (477393/1000000)⟩, ⟨78, true, (238541/500000)⟩, ⟨59, true, (356091/1000000)⟩, ⟨58, true, (287669/500000)⟩, ⟨15, true, (372257/1000000)⟩, ⟨79, false, (192389/500000)⟩, ⟨469, false, (511767/1000000)⟩, ⟨47, true, (90303/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 94, [11, 30, 13], ⟨237, true, (16107/40000)⟩⟩, ⟨.polynomial 71, [37, 115, 63], ⟨245, true, (4897/12500)⟩⟩, ⟨.polynomial 72, [38, 32, 63], ⟨247, true, (366931/1000000)⟩⟩, ⟨.polynomial 73, [63, 18, 107], ⟨125, true, (398413/1000000)⟩⟩, ⟨.polynomial 95, [118, 42, 27], ⟨258, true, (49507/100000)⟩⟩, ⟨.polynomial 74, [65, 26, 104], ⟨259, true, (183201/500000)⟩⟩, ⟨.polynomial 1, [41, 60, 111], ⟨349, true, (398953/1000000)⟩⟩, ⟨.polynomial 96, [40, 113, 111], ⟨145, true, (141209/500000)⟩⟩]
def state38 : List Endpoint := [⟨145, true, (141209/500000)⟩, ⟨349, true, (398953/1000000)⟩, ⟨259, true, (183201/500000)⟩, ⟨258, true, (49507/100000)⟩, ⟨125, true, (398413/1000000)⟩, ⟨247, true, (366931/1000000)⟩, ⟨245, true, (4897/12500)⟩, ⟨237, true, (16107/40000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 97, [72, 106, 47], ⟨178, true, (86913/250000)⟩⟩, ⟨.polynomial 6, [135, 120, 50, 9, 102], ⟨123, true, (17033/62500)⟩⟩, ⟨.polynomial 7, [0, 80, 126, 121, 94], ⟨138, true, (126223/1000000)⟩⟩, ⟨.polynomial 80, [124, 0, 123, 122, 51], ⟨358, true, (55937/500000)⟩⟩, ⟨.polynomial 116, [124, 122, 5, 38, 31], ⟨389, true, (127047/1000000)⟩⟩, ⟨.polynomial 117, [134, 59, 131, 125, 62], ⟨48, true, (54501/250000)⟩⟩, ⟨.polynomial 82, [70, 123, 12, 126, 89], ⟨248, true, (1443/8000)⟩⟩, ⟨.polynomial 98, [68, 119, 132, 7, 104], ⟨457, true, (12069/125000)⟩⟩]
def state39 : List Endpoint := [⟨457, true, (12069/125000)⟩, ⟨248, true, (1443/8000)⟩, ⟨48, true, (54501/250000)⟩, ⟨389, true, (127047/1000000)⟩, ⟨358, true, (55937/500000)⟩, ⟨138, true, (126223/1000000)⟩, ⟨123, true, (17033/62500)⟩, ⟨178, true, (86913/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨457, true, (12069/125000)⟩, ⟨248, true, (1443/8000)⟩, ⟨48, true, (54501/250000)⟩, ⟨389, true, (127047/1000000)⟩, ⟨358, true, (55937/500000)⟩, ⟨138, true, (126223/1000000)⟩, ⟨123, true, (17033/62500)⟩, ⟨178, true, (86913/250000)⟩, ⟨349, true, (398953/1000000)⟩, ⟨259, true, (183201/500000)⟩, ⟨258, true, (49507/100000)⟩, ⟨125, true, (398413/1000000)⟩, ⟨247, true, (366931/1000000)⟩, ⟨245, true, (4897/12500)⟩, ⟨237, true, (16107/40000)⟩, ⟨235, true, (477393/1000000)⟩, ⟨78, true, (238541/500000)⟩, ⟨59, true, (356091/1000000)⟩, ⟨58, true, (287669/500000)⟩, ⟨15, true, (372257/1000000)⟩, ⟨79, false, (192389/500000)⟩, ⟨469, false, (511767/1000000)⟩, ⟨47, true, (90303/250000)⟩, ⟨36, false, (91593/200000)⟩, ⟨37, true, (30067/62500)⟩, ⟨35, true, (570341/1000000)⟩, ⟨236, true, (183411/1000000)⟩, ⟨36, true, (224793/1000000)⟩, ⟨367, true, (21699/200000)⟩, ⟨347, false, (45737/100000)⟩, ⟨27, true, (12633/100000)⟩, ⟨689, false, (305809/1000000)⟩, ⟨346, false, (374771/1000000)⟩, ⟨67, false, (263397/1000000)⟩, ⟨568, true, (47837/200000)⟩, ⟨26, true, (13067/125000)⟩, ⟨37, false, (178561/250000)⟩, ⟨368, true, (97667/1000000)⟩, ⟨69, true, (234223/1000000)⟩, ⟨26, false, (18603/62500)⟩, ⟨67, true, (18473/125000)⟩, ⟨267, true, (110769/1000000)⟩, ⟨378, true, (52797/500000)⟩, ⟨246, true, (67867/500000)⟩, ⟨678, true, (137711/1000000)⟩, ⟨13, true, (18201/50000)⟩, ⟨189, true, (47103/125000)⟩, ⟨156, true, (302941/1000000)⟩, ⟨489, true, (186499/500000)⟩, ⟨469, true, (76607/250000)⟩, ⟨359, true, (46891/125000)⟩, ⟨379, true, (26097/250000)⟩, ⟨689, true, (132297/1000000)⟩, ⟨56, true, (72283/500000)⟩, ⟨128, true, (152821/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨589, false, (5281807497/7812500000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨234, false, (81169018517/125000000000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨59, false, (20558578123/31250000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 50, 52, 55, 57, 58, 61, 62, 63, 64, 70, 71, 75, 82, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 12, [96, 83, 18, 84, 69], ⟨578, true, (179437/1000000)⟩⟩, ⟨.polynomial 99, [46, 84, 20, 6, 62], ⟨18, true, (17131/50000)⟩⟩, ⟨.polynomial 100, [21, 9, 0, 86, 60], ⟨17, true, (19507/100000)⟩⟩, ⟨.polynomial 118, [14, 10, 57, 87, 61], ⟨127, true, (201909/1000000)⟩⟩, ⟨.polynomial 13, [94, 82, 9, 51, 62], ⟨136, true, (62157/500000)⟩⟩, ⟨.polynomial 101, [29, 90, 27, 56, 34], ⟨79, true, (9013/50000)⟩⟩, ⟨.polynomial 101, [30, 91, 28, 57, 26], ⟨347, true, (53567/250000)⟩⟩, ⟨.polynomial 102, [29, 82, 23, 92, 27], ⟨478, true, (202613/1000000)⟩⟩]
def state40 : List Endpoint := [⟨478, true, (202613/1000000)⟩, ⟨347, true, (53567/250000)⟩, ⟨79, true, (9013/50000)⟩, ⟨136, true, (62157/500000)⟩, ⟨127, true, (201909/1000000)⟩, ⟨17, true, (19507/100000)⟩, ⟨18, true, (17131/50000)⟩, ⟨578, true, (179437/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 119, [22, 93, 20, 59, 37], ⟨279, true, (53/320)⟩⟩, ⟨.polynomial 104, [20, 108, 92, 114, 19, 54, 82], ⟨128, true, (20141/62500)⟩⟩, ⟨.polynomial 24, [103, 107, 90, 114, 19, 108, 81], ⟨269, true, (52007/250000)⟩⟩, ⟨.polynomial 105, [55, 30, 18, 64, 89, 107, 79], ⟨167, true, (7859/62500)⟩⟩, ⟨.polynomial 120, [90, 29, 64, 31, 58, 65, 80], ⟨169, true, (19523/125000)⟩⟩, ⟨.polynomial 86, [15, 102, 61, 40, 110, 50, 79], ⟨346, true, (196201/1000000)⟩⟩, ⟨.polynomial 30, [27, 103, 107, 22, 57, 64, 77], ⟨456, true, (82873/500000)⟩⟩, ⟨.polynomial 121, [118, 64, 108, 112, 50, 103, 77], ⟨56, true, (72779/500000)⟩⟩]
def state41 : List Endpoint := [⟨56, true, (72779/500000)⟩, ⟨456, true, (82873/500000)⟩, ⟨346, true, (196201/1000000)⟩, ⟨169, true, (19523/125000)⟩, ⟨167, true, (7859/62500)⟩, ⟨269, true, (52007/250000)⟩, ⟨128, true, (20141/62500)⟩, ⟨279, true, (53/320)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 33, [119, 101, 112, 110, 46, 104, 86], ⟨257, true, (27553/250000)⟩⟩, ⟨.polynomial 35, [97, 22, 106, 100, 67, 95, 73], ⟨356, true, (40489/200000)⟩⟩, ⟨.polynomial 38, [43, 96, 37, 55, 63, 52, 79], ⟨68, true, (100897/500000)⟩⟩, ⟨.polynomial 87, [34, 97, 30, 56, 25, 53, 80], ⟨268, true, (84903/500000)⟩⟩, ⟨.polynomial 39, [111, 9, 21, 109, 115, 69, 51], ⟨234, true, (105653/500000)⟩⟩, ⟨.polynomial 40, [104, 110, 26, 101, 25, 8, 82], ⟨689, true, (16757/125000)⟩⟩, ⟨.polynomial 41, [112, 97, 27, 101, 26, 99, 80], ⟨379, true, (52423/500000)⟩⟩, ⟨.polynomial 122, [121, 98, 63, 71, 45, 1, 89], ⟨467, true, (64027/500000)⟩⟩]
def state42 : List Endpoint := [⟨467, true, (64027/500000)⟩, ⟨379, true, (52423/500000)⟩, ⟨689, true, (16757/125000)⟩, ⟨234, true, (105653/500000)⟩, ⟨268, true, (84903/500000)⟩, ⟨68, true, (100897/500000)⟩, ⟨356, true, (40489/200000)⟩, ⟨257, true, (27553/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 106, [47, 122, 56], ⟨34, false, (92467/125000)⟩⟩, ⟨.polynomial 123, [52, 9, 7], ⟨35, true, (143199/250000)⟩⟩, ⟨.polynomial 45, [124, 10, 11], ⟨45, true, (25269/62500)⟩⟩, ⟨.polynomial 107, [125, 67, 3], ⟨47, true, (184419/500000)⟩⟩, ⟨.polynomial 46, [124, 25, 112], ⟨15, true, (38107/100000)⟩⟩, ⟨.polynomial 88, [13, 10, 63], ⟨58, true, (586537/1000000)⟩⟩, ⟨.polynomial 47, [126, 24, 109], ⟨59, true, (18313/50000)⟩⟩, ⟨.polynomial 48, [71, 12, 75], ⟨78, true, (487289/1000000)⟩⟩]
def state43 : List Endpoint := [⟨78, true, (487289/1000000)⟩, ⟨59, true, (18313/50000)⟩, ⟨58, true, (586537/1000000)⟩, ⟨15, true, (38107/100000)⟩, ⟨47, true, (184419/500000)⟩, ⟨45, true, (25269/62500)⟩, ⟨35, true, (143199/250000)⟩, ⟨34, false, (92467/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨78, true, (487289/1000000)⟩, ⟨59, true, (18313/50000)⟩, ⟨58, true, (586537/1000000)⟩, ⟨15, true, (38107/100000)⟩, ⟨47, true, (184419/500000)⟩, ⟨45, true, (25269/62500)⟩, ⟨35, true, (143199/250000)⟩, ⟨34, false, (92467/125000)⟩, ⟨467, true, (64027/500000)⟩, ⟨379, true, (52423/500000)⟩, ⟨689, true, (16757/125000)⟩, ⟨234, true, (105653/500000)⟩, ⟨268, true, (84903/500000)⟩, ⟨68, true, (100897/500000)⟩, ⟨356, true, (40489/200000)⟩, ⟨257, true, (27553/250000)⟩, ⟨56, true, (72779/500000)⟩, ⟨456, true, (82873/500000)⟩, ⟨346, true, (196201/1000000)⟩, ⟨169, true, (19523/125000)⟩, ⟨167, true, (7859/62500)⟩, ⟨269, true, (52007/250000)⟩, ⟨128, true, (20141/62500)⟩, ⟨279, true, (53/320)⟩, ⟨478, true, (202613/1000000)⟩, ⟨347, true, (53567/250000)⟩, ⟨79, true, (9013/50000)⟩, ⟨136, true, (62157/500000)⟩, ⟨127, true, (201909/1000000)⟩, ⟨17, true, (19507/100000)⟩, ⟨18, true, (17131/50000)⟩, ⟨578, true, (179437/1000000)⟩, ⟨457, true, (12069/125000)⟩, ⟨389, true, (127047/1000000)⟩, ⟨358, true, (55937/500000)⟩, ⟨138, true, (126223/1000000)⟩, ⟨123, true, (17033/62500)⟩, ⟨237, true, (16107/40000)⟩, ⟨469, false, (511767/1000000)⟩, ⟨37, true, (30067/62500)⟩, ⟨236, true, (183411/1000000)⟩, ⟨36, true, (224793/1000000)⟩, ⟨367, true, (21699/200000)⟩, ⟨27, true, (12633/100000)⟩, ⟨346, false, (374771/1000000)⟩, ⟨67, false, (263397/1000000)⟩, ⟨26, true, (13067/125000)⟩, ⟨37, false, (178561/250000)⟩, ⟨69, true, (234223/1000000)⟩, ⟨26, false, (18603/62500)⟩, ⟨67, true, (18473/125000)⟩, ⟨267, true, (110769/1000000)⟩, ⟨378, true, (52797/500000)⟩, ⟨246, true, (67867/500000)⟩, ⟨678, true, (137711/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨589, false, (5281807497/7812500000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨234, false, (81169018517/125000000000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨59, false, (20558578123/31250000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 46, 53, 56, 58, 59, 60, 62, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 109, [53, 51, 8], ⟨247, true, (374557/1000000)⟩⟩, ⟨.polynomial 110, [16, 29, 84], ⟨125, true, (405121/1000000)⟩⟩, ⟨.polynomial 124, [17, 25, 80], ⟨259, true, (368837/1000000)⟩⟩, ⟨.polynomial 111, [47, 91, 41], ⟨349, false, (396769/500000)⟩⟩, ⟨.polynomial 51, [29, 13, 88], ⟨349, true, (206057/500000)⟩⟩, ⟨.polynomial 112, [37, 90, 88], ⟨145, true, (35319/125000)⟩⟩, ⟨.polynomial 55, [14, 90, 82], ⟨469, true, (157027/500000)⟩⟩, ⟨.polynomial 56, [31, 91, 82], ⟨489, true, (388613/1000000)⟩⟩]
def state44 : List Endpoint := [⟨489, true, (388613/1000000)⟩, ⟨469, true, (157027/500000)⟩, ⟨145, true, (35319/125000)⟩, ⟨349, true, (206057/500000)⟩, ⟨349, false, (396769/500000)⟩, ⟨259, true, (368837/1000000)⟩, ⟨125, true, (405121/1000000)⟩, ⟨247, true, (374557/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 57, [91, 88, 28], ⟨156, true, (4871/15625)⟩⟩, ⟨.polynomial 58, [40, 87, 84], ⟨589, true, (365437/1000000)⟩⟩, ⟨.polynomial 59, [30, 87, 64], ⟨178, true, (71291/200000)⟩⟩, ⟨.polynomial 113, [88, 30, 21], ⟨189, true, (9581/25000)⟩⟩, ⟨.polynomial 114, [57, 61], ⟨27, false, (185741/500000)⟩⟩, ⟨.polynomial 61, [16], ⟨13, true, (38107/100000)⟩⟩, ⟨.polynomial 62, [8], ⟨134, false, (89681/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,2, true⟩, [62, 57, 65, 56, 89, 2], ⟨26, false, (4424/15625)⟩⟩]
def state45 : List Endpoint := [⟨26, false, (4424/15625)⟩, ⟨134, false, (89681/125000)⟩, ⟨13, true, (38107/100000)⟩, ⟨27, false, (185741/500000)⟩, ⟨189, true, (9581/25000)⟩, ⟨178, true, (71291/200000)⟩, ⟨589, true, (365437/1000000)⟩, ⟨156, true, (4871/15625)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [88, 104, 64, 57, 16, 68, 91], ⟨678, true, (28221/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [87, 10, 65, 114, 87], ⟨69, false, (6749/15625)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [88, 11, 66, 115, 121, 111], ⟨246, true, (68599/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [89, 103, 45, 23, 117, 109, 52], ⟨378, true, (107967/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [89, 103, 49, 115, 26, 109], ⟨357, true, (179077/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [90, 104, 50, 116, 26, 15], ⟨457, true, (19419/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [91, 105, 51, 117, 24, 104], ⟨578, true, (9051/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 1,8, true⟩, [92, 106, 52, 118, 53, 81], ⟨178, false, (34037/62500)⟩⟩]
def state46 : List Endpoint := [⟨178, false, (34037/62500)⟩, ⟨578, true, (9051/50000)⟩, ⟨457, true, (19419/200000)⟩, ⟨357, true, (179077/1000000)⟩, ⟨378, true, (107967/1000000)⟩, ⟨246, true, (68599/500000)⟩, ⟨69, false, (6749/15625)⟩, ⟨678, true, (28221/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [91, 102, 50, 119, 70, 116, 45], ⟨267, true, (110891/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [89, 39, 117, 65, 68, 64, 120], ⟨67, true, (150051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [88, 19, 47, 7, 120, 116, 59], ⟨368, true, (9833/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,3, true⟩, [89, 111, 50, 26, 131, 34, 99], ⟨37, false, (710473/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 114, 55, 46, 132, 131, 129], ⟨26, true, (6549/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [89, 48, 117, 56, 63, 111, 19], ⟨568, true, (241287/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,6, true⟩, [68, 106, 114, 38, 127, 12], ⟨67, false, (258051/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [89, 108, 1, 22, 86, 16, 121], ⟨346, false, (18279/50000)⟩⟩]
def state47 : List Endpoint := [⟨346, false, (18279/50000)⟩, ⟨67, false, (258051/1000000)⟩, ⟨568, true, (241287/1000000)⟩, ⟨26, true, (6549/62500)⟩, ⟨37, false, (710473/1000000)⟩, ⟨368, true, (9833/100000)⟩, ⟨67, true, (150051/1000000)⟩, ⟨267, true, (110891/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨346, false, (18279/50000)⟩, ⟨67, false, (258051/1000000)⟩, ⟨568, true, (241287/1000000)⟩, ⟨26, true, (6549/62500)⟩, ⟨37, false, (710473/1000000)⟩, ⟨368, true, (9833/100000)⟩, ⟨67, true, (150051/1000000)⟩, ⟨267, true, (110891/1000000)⟩, ⟨178, false, (34037/62500)⟩, ⟨578, true, (9051/50000)⟩, ⟨457, true, (19419/200000)⟩, ⟨357, true, (179077/1000000)⟩, ⟨378, true, (107967/1000000)⟩, ⟨246, true, (68599/500000)⟩, ⟨678, true, (28221/200000)⟩, ⟨26, false, (4424/15625)⟩, ⟨134, false, (89681/125000)⟩, ⟨13, true, (38107/100000)⟩, ⟨189, true, (9581/25000)⟩, ⟨178, true, (71291/200000)⟩, ⟨589, true, (365437/1000000)⟩, ⟨156, true, (4871/15625)⟩, ⟨489, true, (388613/1000000)⟩, ⟨469, true, (157027/500000)⟩, ⟨349, true, (206057/500000)⟩, ⟨349, false, (396769/500000)⟩, ⟨259, true, (368837/1000000)⟩, ⟨125, true, (405121/1000000)⟩, ⟨59, true, (18313/50000)⟩, ⟨15, true, (38107/100000)⟩, ⟨45, true, (25269/62500)⟩, ⟨467, true, (64027/500000)⟩, ⟨379, true, (52423/500000)⟩, ⟨689, true, (16757/125000)⟩, ⟨234, true, (105653/500000)⟩, ⟨268, true, (84903/500000)⟩, ⟨68, true, (100897/500000)⟩, ⟨356, true, (40489/200000)⟩, ⟨257, true, (27553/250000)⟩, ⟨56, true, (72779/500000)⟩, ⟨456, true, (82873/500000)⟩, ⟨169, true, (19523/125000)⟩, ⟨167, true, (7859/62500)⟩, ⟨128, true, (20141/62500)⟩, ⟨18, true, (17131/50000)⟩, ⟨358, true, (55937/500000)⟩, ⟨138, true, (126223/1000000)⟩, ⟨123, true, (17033/62500)⟩, ⟨237, true, (16107/40000)⟩, ⟨37, true, (30067/62500)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨589, false, (5281807497/7812500000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨234, false, (81169018517/125000000000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 33, 35, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 54, 62, 66, 67, 68, 69, 71, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 3,1, true⟩, [53, 71, 2, 21, 83, 46], ⟨136, true, (62829/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [54, 72, 3, 22, 21, 52], ⟨689, false, (59679/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [55, 21, 11, 79, 98, 97, 96], ⟨27, true, (127897/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,1, true⟩, [56, 22, 12, 80, 32, 47], ⟨17, true, (202833/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,1, true⟩, [57, 23, 13, 81, 31, 47], ⟨127, true, (6591/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,4, true⟩, [58, 24, 14, 82, 55, 21, 89], ⟨347, false, (224447/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 5,8, false⟩, [59, 25, 15, 83, 59], ⟨578, false, (188661/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [59, 76, 79, 16, 44, 12, 89], ⟨367, true, (27197/250000)⟩⟩]
def state48 : List Endpoint := [⟨367, true, (27197/250000)⟩, ⟨578, false, (188661/500000)⟩, ⟨347, false, (224447/500000)⟩, ⟨127, true, (6591/31250)⟩, ⟨17, true, (202833/1000000)⟩, ⟨27, true, (127897/1000000)⟩, ⟨689, false, (59679/200000)⟩, ⟨136, true, (62829/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(1,8,7), 6, 0,3, false⟩, [16, 22, 79, 50, 25, 57, 100], ⟨36, true, (23391/100000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [17, 23, 80, 51, 56, 57, 97], ⟨236, true, (192399/1000000)⟩⟩, ⟨.polynomial 115, [1, 49, 47], ⟨35, true, (581913/1000000)⟩⟩, ⟨.polynomial 64, [2, 17, 3], ⟨37, true, (492749/1000000)⟩⟩, ⟨.polynomial 64, [16, 18, 4], ⟨36, false, (225817/500000)⟩⟩, ⟨.polynomial 90, [104, 19, 44], ⟨47, true, (74221/200000)⟩⟩, ⟨.polynomial 91, [78, 0, 92], ⟨79, false, (74977/200000)⟩⟩, ⟨.polynomial 67, [104, 11, 92], ⟨15, true, (388833/1000000)⟩⟩]
def state49 : List Endpoint := [⟨15, true, (388833/1000000)⟩, ⟨79, false, (74977/200000)⟩, ⟨47, true, (74221/200000)⟩, ⟨36, false, (225817/500000)⟩, ⟨37, true, (492749/1000000)⟩, ⟨35, true, (581913/1000000)⟩, ⟨236, true, (192399/1000000)⟩, ⟨36, true, (23391/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 92, [55, 52, 18], ⟨58, true, (588639/1000000)⟩⟩, ⟨.polynomial 93, [23, 53, 31], ⟨78, true, (9859/20000)⟩⟩, ⟨.polynomial 69, [8, 104, 55], ⟨235, true, (121961/250000)⟩⟩, ⟨.polynomial 94, [9, 26, 11], ⟨237, true, (206039/500000)⟩⟩, ⟨.polynomial 71, [33, 106, 60], ⟨245, true, (49493/125000)⟩⟩, ⟨.polynomial 72, [34, 28, 52], ⟨247, true, (376143/1000000)⟩⟩, ⟨.polynomial 73, [60, 17, 99], ⟨125, true, (103531/250000)⟩⟩, ⟨.polynomial 95, [109, 58, 25], ⟨258, true, (504093/1000000)⟩⟩]
def state50 : List Endpoint := [⟨258, true, (504093/1000000)⟩, ⟨125, true, (103531/250000)⟩, ⟨247, true, (376143/1000000)⟩, ⟨245, true, (49493/125000)⟩, ⟨237, true, (206039/500000)⟩, ⟨235, true, (121961/250000)⟩, ⟨78, true, (9859/20000)⟩, ⟨58, true, (588639/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 125, [35, 56, 96], ⟨359, true, (376923/1000000)⟩⟩, ⟨.polynomial 75, [24, 17, 67], ⟨137, true, (36019/100000)⟩⟩, ⟨.polynomial 76, [25, 108, 67], ⟨139, true, (187421/500000)⟩⟩, ⟨.polynomial 96, [37, 106, 104], ⟨145, true, (56619/200000)⟩⟩, ⟨.polynomial 97, [70, 99, 42], ⟨178, true, (359849/1000000)⟩⟩, ⟨.polynomial 6, [127, 112, 46, 10, 96], ⟨123, true, (28639/100000)⟩⟩, ⟨.polynomial 7, [0, 75, 118, 113, 89], ⟨138, true, (64313/500000)⟩⟩, ⟨.polynomial 80, [116, 0, 115, 114, 47], ⟨358, true, (56231/500000)⟩⟩]
def state51 : List Endpoint := [⟨358, true, (56231/500000)⟩, ⟨138, true, (64313/500000)⟩, ⟨123, true, (28639/100000)⟩, ⟨178, true, (359849/1000000)⟩, ⟨145, true, (56619/200000)⟩, ⟨139, true, (187421/500000)⟩, ⟨137, true, (36019/100000)⟩, ⟨359, true, (376923/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 116, [116, 114, 56, 37, 32], ⟨389, true, (16813/125000)⟩⟩, ⟨.polynomial 117, [126, 55, 123, 117, 58], ⟨48, true, (5673/25000)⟩⟩, ⟨.polynomial 9, [68, 56, 121, 118, 59], ⟨248, true, (36963/200000)⟩⟩, ⟨.polynomial 98, [65, 112, 124, 7, 98], ⟨457, true, (24293/250000)⟩⟩, ⟨.polynomial 12, [125, 112, 19, 113, 99], ⟨578, true, (181317/1000000)⟩⟩, ⟨.polynomial 99, [54, 113, 21, 6, 93], ⟨18, true, (89903/250000)⟩⟩, ⟨.polynomial 118, [15, 9, 81, 115, 91], ⟨127, true, (216493/1000000)⟩⟩, ⟨.polynomial 101, [27, 117, 25, 71, 33], ⟨79, true, (94381/500000)⟩⟩]
def state52 : List Endpoint := [⟨79, true, (94381/500000)⟩, ⟨127, true, (216493/1000000)⟩, ⟨18, true, (89903/250000)⟩, ⟨578, true, (181317/1000000)⟩, ⟨457, true, (24293/250000)⟩, ⟨248, true, (36963/200000)⟩, ⟨48, true, (5673/25000)⟩, ⟨389, true, (16813/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨79, true, (94381/500000)⟩, ⟨127, true, (216493/1000000)⟩, ⟨18, true, (89903/250000)⟩, ⟨578, true, (181317/1000000)⟩, ⟨457, true, (24293/250000)⟩, ⟨248, true, (36963/200000)⟩, ⟨48, true, (5673/25000)⟩, ⟨389, true, (16813/125000)⟩, ⟨358, true, (56231/500000)⟩, ⟨138, true, (64313/500000)⟩, ⟨123, true, (28639/100000)⟩, ⟨178, true, (359849/1000000)⟩, ⟨139, true, (187421/500000)⟩, ⟨137, true, (36019/100000)⟩, ⟨359, true, (376923/1000000)⟩, ⟨258, true, (504093/1000000)⟩, ⟨125, true, (103531/250000)⟩, ⟨247, true, (376143/1000000)⟩, ⟨245, true, (49493/125000)⟩, ⟨237, true, (206039/500000)⟩, ⟨235, true, (121961/250000)⟩, ⟨78, true, (9859/20000)⟩, ⟨15, true, (388833/1000000)⟩, ⟨79, false, (74977/200000)⟩, ⟨47, true, (74221/200000)⟩, ⟨36, false, (225817/500000)⟩, ⟨37, true, (492749/1000000)⟩, ⟨35, true, (581913/1000000)⟩, ⟨236, true, (192399/1000000)⟩, ⟨36, true, (23391/100000)⟩, ⟨367, true, (27197/250000)⟩, ⟨578, false, (188661/500000)⟩, ⟨347, false, (224447/500000)⟩, ⟨27, true, (127897/1000000)⟩, ⟨689, false, (59679/200000)⟩, ⟨346, false, (18279/50000)⟩, ⟨67, false, (258051/1000000)⟩, ⟨568, true, (241287/1000000)⟩, ⟨26, true, (6549/62500)⟩, ⟨37, false, (710473/1000000)⟩, ⟨368, true, (9833/100000)⟩, ⟨67, true, (150051/1000000)⟩, ⟨267, true, (110891/1000000)⟩, ⟨378, true, (107967/1000000)⟩, ⟨246, true, (68599/500000)⟩, ⟨678, true, (28221/200000)⟩, ⟨26, false, (4424/15625)⟩, ⟨13, true, (38107/100000)⟩, ⟨189, true, (9581/25000)⟩, ⟨489, true, (388613/1000000)⟩, ⟨469, true, (157027/500000)⟩, ⟨349, true, (206057/500000)⟩, ⟨259, true, (368837/1000000)⟩, ⟨59, true, (18313/50000)⟩, ⟨379, true, (52423/500000)⟩, ⟨689, true, (16757/125000)⟩, ⟨56, true, (72779/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨234, false, (81169018517/125000000000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 52, 53, 54, 55, 57, 58, 62, 63, 64, 66, 68, 72, 73, 79, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 101, [26, 84, 24, 54, 23], ⟨347, true, (56507/250000)⟩⟩, ⟨.polynomial 102, [25, 76, 22, 85, 24], ⟨478, true, (214351/1000000)⟩⟩, ⟨.polynomial 126, [97, 13, 23, 85, 33], ⟨17, true, (13137/62500)⟩⟩, ⟨.polynomial 119, [22, 87, 20, 57, 35], ⟨279, true, (86613/500000)⟩⟩, ⟨.polynomial 127, [17, 88, 58, 89, 36], ⟨179, true, (12043/125000)⟩⟩, ⟨.polynomial 104, [21, 103, 87, 109, 20, 52, 78], ⟨128, true, (42189/125000)⟩⟩, ⟨.polynomial 24, [98, 102, 85, 109, 58, 103, 77], ⟨269, true, (52089/250000)⟩⟩, ⟨.polynomial 128, [84, 34, 47, 29, 16, 63, 75], ⟨136, true, (5071/40000)⟩⟩]
def state53 : List Endpoint := [⟨136, true, (5071/40000)⟩, ⟨269, true, (52089/250000)⟩, ⟨128, true, (42189/125000)⟩, ⟨179, true, (12043/125000)⟩, ⟨279, true, (86613/500000)⟩, ⟨17, true, (13137/62500)⟩, ⟨478, true, (214351/1000000)⟩, ⟨347, true, (56507/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 105, [53, 30, 19, 64, 85, 103, 76], ⟨167, true, (33069/250000)⟩⟩, ⟨.polynomial 120, [86, 62, 64, 31, 57, 65, 77], ⟨169, true, (162039/1000000)⟩⟩, ⟨.polynomial 85, [99, 48, 32, 38, 57, 102, 83], ⟨126, true, (209231/1000000)⟩⟩, ⟨.polynomial 129, [67, 23, 90, 58, 64, 3, 73], ⟨69, true, (237067/1000000)⟩⟩, ⟨.polynomial 86, [18, 100, 61, 41, 108, 52, 79], ⟨346, true, (205723/1000000)⟩⟩, ⟨.polynomial 30, [31, 101, 105, 64, 57, 27, 77], ⟨456, true, (84477/500000)⟩⟩, ⟨.polynomial 121, [116, 64, 106, 110, 52, 101, 77], ⟨56, true, (73549/500000)⟩⟩, ⟨.polynomial 33, [117, 99, 110, 108, 48, 102, 85], ⟨257, true, (55193/500000)⟩⟩]
def state54 : List Endpoint := [⟨257, true, (55193/500000)⟩, ⟨56, true, (73549/500000)⟩, ⟨456, true, (84477/500000)⟩, ⟨346, true, (205723/1000000)⟩, ⟨69, true, (237067/1000000)⟩, ⟨126, true, (209231/1000000)⟩, ⟨169, true, (162039/1000000)⟩, ⟨167, true, (33069/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 35, [95, 25, 104, 98, 30, 93, 74], ⟨356, true, (25463/125000)⟩⟩, ⟨.polynomial 38, [44, 94, 39, 57, 64, 54, 79], ⟨68, true, (843/4000)⟩⟩, ⟨.polynomial 87, [38, 95, 34, 58, 28, 55, 80], ⟨268, true, (88733/500000)⟩⟩, ⟨.polynomial 39, [109, 12, 24, 107, 113, 69, 53], ⟨234, true, (110209/500000)⟩⟩, ⟨.polynomial 40, [102, 108, 29, 99, 28, 10, 82], ⟨689, true, (135681/1000000)⟩⟩, ⟨.polynomial 41, [110, 96, 30, 99, 29, 16, 80], ⟨379, true, (52819/500000)⟩⟩, ⟨.polynomial 122, [119, 97, 63, 71, 46, 1, 89], ⟨467, true, (26779/200000)⟩⟩, ⟨.polynomial 106, [48, 120, 58], ⟨34, false, (362107/500000)⟩⟩]
def state55 : List Endpoint := [⟨34, false, (362107/500000)⟩, ⟨467, true, (26779/200000)⟩, ⟨379, true, (52819/500000)⟩, ⟨689, true, (135681/1000000)⟩, ⟨234, true, (110209/500000)⟩, ⟨268, true, (88733/500000)⟩, ⟨68, true, (843/4000)⟩, ⟨356, true, (25463/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨34, false, (362107/500000)⟩, ⟨467, true, (26779/200000)⟩, ⟨379, true, (52819/500000)⟩, ⟨234, true, (110209/500000)⟩, ⟨268, true, (88733/500000)⟩, ⟨68, true, (843/4000)⟩, ⟨356, true, (25463/125000)⟩, ⟨257, true, (55193/500000)⟩, ⟨56, true, (73549/500000)⟩, ⟨456, true, (84477/500000)⟩, ⟨346, true, (205723/1000000)⟩, ⟨69, true, (237067/1000000)⟩, ⟨126, true, (209231/1000000)⟩, ⟨169, true, (162039/1000000)⟩, ⟨167, true, (33069/250000)⟩, ⟨136, true, (5071/40000)⟩, ⟨269, true, (52089/250000)⟩, ⟨128, true, (42189/125000)⟩, ⟨279, true, (86613/500000)⟩, ⟨17, true, (13137/62500)⟩, ⟨478, true, (214351/1000000)⟩, ⟨347, true, (56507/250000)⟩, ⟨79, true, (94381/500000)⟩, ⟨127, true, (216493/1000000)⟩, ⟨18, true, (89903/250000)⟩, ⟨578, true, (181317/1000000)⟩, ⟨457, true, (24293/250000)⟩, ⟨389, true, (16813/125000)⟩, ⟨358, true, (56231/500000)⟩, ⟨138, true, (64313/500000)⟩, ⟨123, true, (28639/100000)⟩, ⟨237, true, (206039/500000)⟩, ⟨37, true, (492749/1000000)⟩, ⟨236, true, (192399/1000000)⟩, ⟨36, true, (23391/100000)⟩, ⟨367, true, (27197/250000)⟩, ⟨27, true, (127897/1000000)⟩, ⟨346, false, (18279/50000)⟩, ⟨67, false, (258051/1000000)⟩, ⟨568, true, (241287/1000000)⟩, ⟨26, true, (6549/62500)⟩, ⟨37, false, (710473/1000000)⟩, ⟨67, true, (150051/1000000)⟩, ⟨267, true, (110891/1000000)⟩, ⟨378, true, (107967/1000000)⟩, ⟨246, true, (68599/500000)⟩, ⟨678, true, (28221/200000)⟩, ⟨26, false, (4424/15625)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨234, false, (81169018517/125000000000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 43, 50, 52, 53, 54, 57, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 45, [88, 8, 9], ⟨45, true, (102263/250000)⟩⟩, ⟨.polynomial 107, [89, 43, 2], ⟨47, true, (188473/500000)⟩⟩, ⟨.polynomial 130, [90, 63, 13], ⟨469, false, (508923/1000000)⟩⟩, ⟨.polynomial 46, [89, 22, 77], ⟨15, true, (12381/31250)⟩⟩, ⟨.polynomial 88, [12, 9, 43], ⟨58, true, (119827/200000)⟩⟩, ⟨.polynomial 47, [91, 27, 74], ⟨59, true, (187381/500000)⟩⟩, ⟨.polynomial 48, [48, 11, 52], ⟨78, true, (250953/500000)⟩⟩, ⟨.polynomial 109, [52, 50, 8], ⟨247, true, (11937/31250)⟩⟩]
def state56 : List Endpoint := [⟨247, true, (11937/31250)⟩, ⟨78, true, (250953/500000)⟩, ⟨59, true, (187381/500000)⟩, ⟨58, true, (119827/200000)⟩, ⟨15, true, (12381/31250)⟩, ⟨469, false, (508923/1000000)⟩, ⟨47, true, (188473/500000)⟩, ⟨45, true, (102263/250000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 110, [15, 31, 82], ⟨125, true, (419879/1000000)⟩⟩, ⟨.polynomial 124, [16, 27, 78], ⟨259, true, (94153/250000)⟩⟩, ⟨.polynomial 111, [47, 89, 7], ⟨349, false, (781503/1000000)⟩⟩, ⟨.polynomial 51, [32, 13, 86], ⟨349, true, (212333/500000)⟩⟩, ⟨.polynomial 112, [38, 88, 86], ⟨145, true, (70793/250000)⟩⟩, ⟨.polynomial 55, [14, 88, 80], ⟨469, true, (63979/200000)⟩⟩, ⟨.polynomial 56, [34, 89, 80], ⟨489, true, (400351/1000000)⟩⟩, ⟨.polynomial 57, [89, 86, 29], ⟨156, true, (79569/250000)⟩⟩]
def state57 : List Endpoint := [⟨156, true, (79569/250000)⟩, ⟨489, true, (400351/1000000)⟩, ⟨469, true, (63979/200000)⟩, ⟨145, true, (70793/250000)⟩, ⟨349, true, (212333/500000)⟩, ⟨349, false, (781503/1000000)⟩, ⟨259, true, (94153/250000)⟩, ⟨125, true, (419879/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 131, [0, 66, 84], ⟨568, false, (415501/1000000)⟩⟩, ⟨.polynomial 58, [42, 86, 83], ⟨589, true, (367317/1000000)⟩⟩, ⟨.polynomial 59, [32, 86, 64], ⟨178, true, (366381/1000000)⟩⟩, ⟨.polynomial 114, [57, 66], ⟨27, false, (89201/250000)⟩⟩, ⟨.polynomial 132, [5, 17], ⟨468, true, (6287/31250)⟩⟩, ⟨.polynomial 61, [17], ⟨13, true, (12381/31250)⟩⟩, ⟨.polynomial 62, [9], ⟨134, false, (179207/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,2, true⟩, [64, 58, 65, 57, 88, 3], ⟨26, false, (272691/1000000)⟩⟩]
def state58 : List Endpoint := [⟨26, false, (272691/1000000)⟩, ⟨134, false, (179207/250000)⟩, ⟨13, true, (12381/31250)⟩, ⟨468, true, (6287/31250)⟩, ⟨27, false, (89201/250000)⟩, ⟨178, true, (366381/1000000)⟩, ⟨589, true, (367317/1000000)⟩, ⟨568, false, (415501/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [87, 103, 35, 58, 17, 68, 90], ⟨678, true, (71741/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [86, 11, 36, 113, 86], ⟨69, false, (85219/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [87, 12, 37, 114, 120, 110], ⟨246, true, (138319/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,1, false⟩, [88, 102, 49, 25, 5, 4, 79], ⟨137, false, (71097/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [89, 103, 50, 26, 117, 109, 55], ⟨378, true, (111647/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [89, 103, 48, 115, 69, 112, 41], ⟨267, true, (13887/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [90, 104, 49, 116, 29, 17], ⟨457, true, (48927/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [91, 105, 50, 117, 26, 104], ⟨578, true, (182801/1000000)⟩⟩]
def state59 : List Endpoint := [⟨578, true, (182801/1000000)⟩, ⟨457, true, (48927/500000)⟩, ⟨267, true, (13887/125000)⟩, ⟨378, true, (111647/1000000)⟩, ⟨137, false, (71097/125000)⟩, ⟨246, true, (138319/1000000)⟩, ⟨69, false, (85219/200000)⟩, ⟨678, true, (71741/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 1,8, true⟩, [92, 106, 51, 118, 56, 82], ⟨178, false, (54219/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [89, 39, 116, 66, 69, 65, 119], ⟨67, true, (75989/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [88, 20, 50, 7, 119, 115, 61], ⟨368, true, (1991/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,3, true⟩, [89, 110, 53, 27, 130, 35, 98], ⟨37, false, (706677/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 113, 51, 46, 131, 130, 128], ⟨26, true, (26257/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,3, true⟩, [26, 112, 39, 58, 94, 92], ⟨237, false, (40487/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [90, 51, 117, 53, 66, 111, 20], ⟨568, true, (242983/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,6, true⟩, [36, 106, 114, 40, 127, 13], ⟨67, false, (253373/1000000)⟩⟩]
def state60 : List Endpoint := [⟨67, false, (253373/1000000)⟩, ⟨568, true, (242983/1000000)⟩, ⟨237, false, (40487/62500)⟩, ⟨26, true, (26257/250000)⟩, ⟨37, false, (706677/1000000)⟩, ⟨368, true, (1991/20000)⟩, ⟨67, true, (75989/500000)⟩, ⟨178, false, (54219/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨67, false, (253373/1000000)⟩, ⟨568, true, (242983/1000000)⟩, ⟨237, false, (40487/62500)⟩, ⟨26, true, (26257/250000)⟩, ⟨37, false, (706677/1000000)⟩, ⟨368, true, (1991/20000)⟩, ⟨67, true, (75989/500000)⟩, ⟨178, false, (54219/100000)⟩, ⟨578, true, (182801/1000000)⟩, ⟨457, true, (48927/500000)⟩, ⟨267, true, (13887/125000)⟩, ⟨378, true, (111647/1000000)⟩, ⟨137, false, (71097/125000)⟩, ⟨246, true, (138319/1000000)⟩, ⟨678, true, (71741/500000)⟩, ⟨26, false, (272691/1000000)⟩, ⟨134, false, (179207/250000)⟩, ⟨13, true, (12381/31250)⟩, ⟨468, true, (6287/31250)⟩, ⟨178, true, (366381/1000000)⟩, ⟨589, true, (367317/1000000)⟩, ⟨568, false, (415501/1000000)⟩, ⟨156, true, (79569/250000)⟩, ⟨489, true, (400351/1000000)⟩, ⟨469, true, (63979/200000)⟩, ⟨349, true, (212333/500000)⟩, ⟨349, false, (781503/1000000)⟩, ⟨259, true, (94153/250000)⟩, ⟨125, true, (419879/1000000)⟩, ⟨59, true, (187381/500000)⟩, ⟨15, true, (12381/31250)⟩, ⟨45, true, (102263/250000)⟩, ⟨467, true, (26779/200000)⟩, ⟨379, true, (52819/500000)⟩, ⟨234, true, (110209/500000)⟩, ⟨268, true, (88733/500000)⟩, ⟨68, true, (843/4000)⟩, ⟨356, true, (25463/125000)⟩, ⟨257, true, (55193/500000)⟩, ⟨56, true, (73549/500000)⟩, ⟨346, true, (205723/1000000)⟩, ⟨169, true, (162039/1000000)⟩, ⟨167, true, (33069/250000)⟩, ⟨128, true, (42189/125000)⟩, ⟨478, true, (214351/1000000)⟩, ⟨18, true, (89903/250000)⟩, ⟨358, true, (56231/500000)⟩, ⟨138, true, (64313/500000)⟩, ⟨123, true, (28639/100000)⟩, ⟨237, true, (206039/500000)⟩, ⟨37, true, (492749/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 34, 36, 39, 41, 42, 43, 44, 45, 46, 47, 48, 50, 53, 54, 57, 60, 64, 68, 69, 70, 71, 72, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [54, 68, 77, 44, 40, 5, 81], ⟨367, true, (109221/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [54, 71, 2, 23, 52, 17, 84], ⟨346, false, (71773/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,1, true⟩, [55, 72, 3, 24, 84, 49], ⟨136, true, (6379/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [56, 73, 4, 25, 23, 55], ⟨689, false, (292929/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [57, 23, 12, 80, 99, 98, 97], ⟨27, true, (128869/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,1, true⟩, [58, 24, 13, 81, 35, 50], ⟨17, true, (216021/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,1, true⟩, [59, 25, 14, 82, 34, 49], ⟨127, true, (224031/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,4, true⟩, [60, 26, 15, 83, 58, 23, 90], ⟨347, false, (443679/1000000)⟩⟩]
def state61 : List Endpoint := [⟨347, false, (443679/1000000)⟩, ⟨127, true, (224031/1000000)⟩, ⟨17, true, (216021/1000000)⟩, ⟨27, true, (128869/1000000)⟩, ⟨689, false, (292929/1000000)⟩, ⟨136, true, (6379/50000)⟩, ⟨346, false, (71773/200000)⟩, ⟨367, true, (109221/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 5,8, false⟩, [61, 27, 16, 84, 61], ⟨578, false, (91849/250000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 0,3, false⟩, [16, 23, 79, 51, 26, 59, 100], ⟨36, true, (120901/500000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [17, 24, 80, 52, 58, 59, 97], ⟨236, true, (198907/1000000)⟩⟩, ⟨.polynomial 115, [1, 50, 48], ⟨35, true, (148151/250000)⟩⟩, ⟨.polynomial 64, [2, 18, 11], ⟨37, true, (503001/1000000)⟩⟩, ⟨.polynomial 64, [17, 19, 12], ⟨36, false, (222739/500000)⟩⟩, ⟨.polynomial 90, [104, 20, 46], ⟨47, true, (378873/1000000)⟩⟩, ⟨.polynomial 91, [78, 0, 92], ⟨79, false, (367117/1000000)⟩⟩]
def state62 : List Endpoint := [⟨79, false, (367117/1000000)⟩, ⟨47, true, (378873/1000000)⟩, ⟨36, false, (222739/500000)⟩, ⟨37, true, (503001/1000000)⟩, ⟨35, true, (148151/250000)⟩, ⟨236, true, (198907/1000000)⟩, ⟨36, true, (120901/500000)⟩, ⟨578, false, (91849/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 67, [104, 10, 92], ⟨15, true, (402021/1000000)⟩⟩, ⟨.polynomial 92, [56, 53, 18], ⟨58, true, (600831/1000000)⟩⟩, ⟨.polynomial 93, [24, 54, 32], ⟨78, true, (50621/100000)⟩⟩, ⟨.polynomial 69, [8, 104, 56], ⟨235, true, (495611/1000000)⟩⟩, ⟨.polynomial 94, [9, 30, 19], ⟨237, true, (52403/125000)⟩⟩, ⟨.polynomial 94, [23, 31, 20], ⟨236, false, (17099/40000)⟩⟩, ⟨.polynomial 72, [35, 32, 54], ⟨247, true, (38331/100000)⟩⟩, ⟨.polynomial 73, [61, 16, 99], ⟨125, true, (427417/1000000)⟩⟩]
def state63 : List Endpoint := [⟨125, true, (427417/1000000)⟩, ⟨247, true, (38331/100000)⟩, ⟨236, false, (17099/40000)⟩, ⟨237, true, (52403/125000)⟩, ⟨235, true, (495611/1000000)⟩, ⟨78, true, (50621/100000)⟩, ⟨58, true, (600831/1000000)⟩, ⟨15, true, (402021/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 95, [109, 59, 25], ⟨258, true, (513449/1000000)⟩⟩, ⟨.polynomial 76, [22, 106, 66], ⟨139, true, (382619/1000000)⟩⟩, ⟨.polynomial 96, [35, 104, 102], ⟨145, true, (141927/500000)⟩⟩, ⟨.polynomial 133, [35, 98, 95], ⟨589, true, (368801/1000000)⟩⟩, ⟨.polynomial 97, [70, 98, 42], ⟨178, true, (184379/500000)⟩⟩, ⟨.polynomial 6, [126, 111, 46, 9, 95], ⟨123, true, (37293/125000)⟩⟩, ⟨.polynomial 7, [0, 76, 117, 112, 89], ⟨138, true, (130641/1000000)⟩⟩, ⟨.polynomial 80, [115, 0, 114, 113, 47], ⟨358, true, (7057/62500)⟩⟩]
def state64 : List Endpoint := [⟨358, true, (7057/62500)⟩, ⟨138, true, (130641/1000000)⟩, ⟨123, true, (37293/125000)⟩, ⟨178, true, (184379/500000)⟩, ⟨589, true, (368801/1000000)⟩, ⟨145, true, (141927/500000)⟩, ⟨139, true, (382619/1000000)⟩, ⟨258, true, (513449/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 116, [115, 113, 57, 37, 30], ⟨389, true, (8869/62500)⟩⟩, ⟨.polynomial 117, [125, 56, 122, 116, 59], ⟨48, true, (734/3125)⟩⟩, ⟨.polynomial 9, [68, 57, 120, 117, 60], ⟨248, true, (195503/1000000)⟩⟩, ⟨.polynomial 98, [66, 111, 123, 8, 97], ⟨457, true, (97951/1000000)⟩⟩, ⟨.polynomial 12, [124, 111, 18, 112, 98], ⟨578, true, (572/3125)⟩⟩, ⟨.polynomial 99, [54, 112, 20, 6, 93], ⟨18, true, (374479/1000000)⟩⟩, ⟨.polynomial 118, [14, 9, 81, 114, 91], ⟨127, true, (228601/1000000)⟩⟩, ⟨.polynomial 134, [44, 63, 120, 57, 37], ⟨689, true, (35219/250000)⟩⟩]
def state65 : List Endpoint := [⟨689, true, (35219/250000)⟩, ⟨127, true, (228601/1000000)⟩, ⟨18, true, (374479/1000000)⟩, ⟨578, true, (572/3125)⟩, ⟨457, true, (97951/1000000)⟩, ⟨248, true, (195503/1000000)⟩, ⟨48, true, (734/3125)⟩, ⟨389, true, (8869/62500)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨689, true, (35219/250000)⟩, ⟨127, true, (228601/1000000)⟩, ⟨18, true, (374479/1000000)⟩, ⟨578, true, (572/3125)⟩, ⟨457, true, (97951/1000000)⟩, ⟨248, true, (195503/1000000)⟩, ⟨48, true, (734/3125)⟩, ⟨389, true, (8869/62500)⟩, ⟨358, true, (7057/62500)⟩, ⟨138, true, (130641/1000000)⟩, ⟨123, true, (37293/125000)⟩, ⟨178, true, (184379/500000)⟩, ⟨589, true, (368801/1000000)⟩, ⟨139, true, (382619/1000000)⟩, ⟨258, true, (513449/1000000)⟩, ⟨125, true, (427417/1000000)⟩, ⟨247, true, (38331/100000)⟩, ⟨236, false, (17099/40000)⟩, ⟨237, true, (52403/125000)⟩, ⟨235, true, (495611/1000000)⟩, ⟨78, true, (50621/100000)⟩, ⟨58, true, (600831/1000000)⟩, ⟨15, true, (402021/1000000)⟩, ⟨79, false, (367117/1000000)⟩, ⟨47, true, (378873/1000000)⟩, ⟨36, false, (222739/500000)⟩, ⟨37, true, (503001/1000000)⟩, ⟨35, true, (148151/250000)⟩, ⟨236, true, (198907/1000000)⟩, ⟨36, true, (120901/500000)⟩, ⟨578, false, (91849/250000)⟩, ⟨347, false, (443679/1000000)⟩, ⟨27, true, (128869/1000000)⟩, ⟨689, false, (292929/1000000)⟩, ⟨346, false, (71773/200000)⟩, ⟨367, true, (109221/1000000)⟩, ⟨67, false, (253373/1000000)⟩, ⟨568, true, (242983/1000000)⟩, ⟨26, true, (26257/250000)⟩, ⟨37, false, (706677/1000000)⟩, ⟨368, true, (1991/20000)⟩, ⟨67, true, (75989/500000)⟩, ⟨267, true, (13887/125000)⟩, ⟨378, true, (111647/1000000)⟩, ⟨137, false, (71097/125000)⟩, ⟨246, true, (138319/1000000)⟩, ⟨678, true, (71741/500000)⟩, ⟨26, false, (272691/1000000)⟩, ⟨13, true, (12381/31250)⟩, ⟨568, false, (415501/1000000)⟩, ⟨156, true, (79569/250000)⟩, ⟨489, true, (400351/1000000)⟩, ⟨469, true, (63979/200000)⟩, ⟨259, true, (94153/250000)⟩, ⟨59, true, (187381/500000)⟩, ⟨45, true, (102263/250000)⟩, ⟨379, true, (52819/500000)⟩, ⟨56, true, (73549/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 38, 39, 40, 41, 43, 44, 45, 46, 50, 51, 52, 53, 54, 55, 57, 61, 62, 63, 64, 67, 69, 71, 73, 79, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 135, [50, 0, 79, 77, 49], ⟨169, true, (170359/1000000)⟩⟩, ⟨.polynomial 101, [27, 85, 25, 57, 32], ⟨79, true, (97821/500000)⟩⟩, ⟨.polynomial 101, [28, 86, 26, 58, 25], ⟨347, true, (236443/1000000)⟩⟩, ⟨.polynomial 102, [27, 78, 23, 87, 26], ⟨478, true, (224213/1000000)⟩⟩, ⟨.polynomial 126, [99, 15, 24, 87, 34], ⟨17, true, (221483/1000000)⟩⟩, ⟨.polynomial 119, [23, 89, 21, 61, 36], ⟨279, true, (89569/500000)⟩⟩, ⟨.polynomial 104, [21, 104, 88, 110, 20, 54, 79], ⟨128, true, (351881/1000000)⟩⟩, ⟨.polynomial 24, [99, 103, 86, 110, 60, 104, 78], ⟨269, true, (52351/250000)⟩⟩]
def state66 : List Endpoint := [⟨269, true, (52351/250000)⟩, ⟨128, true, (351881/1000000)⟩, ⟨279, true, (89569/500000)⟩, ⟨17, true, (221483/1000000)⟩, ⟨478, true, (224213/1000000)⟩, ⟨347, true, (236443/1000000)⟩, ⟨79, true, (97821/500000)⟩, ⟨169, true, (170359/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 128, [85, 35, 48, 30, 17, 65, 76], ⟨136, true, (65257/500000)⟩⟩, ⟨.polynomial 105, [55, 31, 20, 66, 86, 104, 77], ⟨167, true, (137619/1000000)⟩⟩, ⟨.polynomial 85, [99, 48, 32, 38, 58, 102, 83], ⟨126, true, (216927/1000000)⟩⟩, ⟨.polynomial 129, [68, 24, 90, 59, 65, 2, 74], ⟨69, true, (123347/500000)⟩⟩, ⟨.polynomial 86, [18, 100, 63, 41, 108, 52, 79], ⟨346, true, (107137/500000)⟩⟩, ⟨.polynomial 136, [34, 101, 25, 42, 67, 53, 80], ⟨356, true, (208139/1000000)⟩⟩, ⟨.polynomial 121, [116, 66, 106, 110, 52, 101, 78], ⟨56, true, (148283/1000000)⟩⟩, ⟨.polynomial 33, [117, 99, 110, 108, 47, 102, 85], ⟨257, true, (55247/500000)⟩⟩]
def state67 : List Endpoint := [⟨257, true, (55247/500000)⟩, ⟨56, true, (148283/1000000)⟩, ⟨356, true, (208139/1000000)⟩, ⟨346, true, (107137/500000)⟩, ⟨69, true, (123347/500000)⟩, ⟨126, true, (216927/1000000)⟩, ⟨167, true, (137619/1000000)⟩, ⟨136, true, (65257/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 137, [59, 97, 91, 105, 23, 99, 76], ⟨379, true, (21317/200000)⟩⟩, ⟨.polynomial 138, [65, 63, 12, 57, 43, 94, 61], ⟨68, true, (44191/200000)⟩⟩, ⟨.polynomial 87, [37, 95, 33, 58, 28, 55, 81], ⟨268, true, (9213/50000)⟩⟩, ⟨.polynomial 39, [109, 11, 24, 107, 113, 71, 52], ⟨234, true, (7191/31250)⟩⟩, ⟨.polynomial 139, [75, 20, 5, 71, 117, 32, 87], ⟨456, true, (86337/500000)⟩⟩, ⟨.polynomial 122, [118, 96, 62, 72, 45, 21, 88], ⟨467, true, (28047/200000)⟩⟩, ⟨.polynomial 106, [47, 119, 56], ⟨34, false, (711343/1000000)⟩⟩, ⟨.polynomial 45, [120, 8, 2], ⟨45, true, (413957/1000000)⟩⟩]
def state68 : List Endpoint := [⟨45, true, (413957/1000000)⟩, ⟨34, false, (711343/1000000)⟩, ⟨467, true, (28047/200000)⟩, ⟨456, true, (86337/500000)⟩, ⟨234, true, (7191/31250)⟩, ⟨268, true, (9213/50000)⟩, ⟨68, true, (44191/200000)⟩, ⟨379, true, (21317/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨45, true, (413957/1000000)⟩, ⟨34, false, (711343/1000000)⟩, ⟨467, true, (28047/200000)⟩, ⟨234, true, (7191/31250)⟩, ⟨268, true, (9213/50000)⟩, ⟨68, true, (44191/200000)⟩, ⟨379, true, (21317/200000)⟩, ⟨257, true, (55247/500000)⟩, ⟨56, true, (148283/1000000)⟩, ⟨356, true, (208139/1000000)⟩, ⟨346, true, (107137/500000)⟩, ⟨69, true, (123347/500000)⟩, ⟨126, true, (216927/1000000)⟩, ⟨167, true, (137619/1000000)⟩, ⟨136, true, (65257/500000)⟩, ⟨269, true, (52351/250000)⟩, ⟨128, true, (351881/1000000)⟩, ⟨279, true, (89569/500000)⟩, ⟨17, true, (221483/1000000)⟩, ⟨478, true, (224213/1000000)⟩, ⟨347, true, (236443/1000000)⟩, ⟨79, true, (97821/500000)⟩, ⟨169, true, (170359/1000000)⟩, ⟨689, true, (35219/250000)⟩, ⟨127, true, (228601/1000000)⟩, ⟨18, true, (374479/1000000)⟩, ⟨578, true, (572/3125)⟩, ⟨457, true, (97951/1000000)⟩, ⟨389, true, (8869/62500)⟩, ⟨358, true, (7057/62500)⟩, ⟨123, true, (37293/125000)⟩, ⟨236, false, (17099/40000)⟩, ⟨237, true, (52403/125000)⟩, ⟨37, true, (503001/1000000)⟩, ⟨236, true, (198907/1000000)⟩, ⟨36, true, (120901/500000)⟩, ⟨27, true, (128869/1000000)⟩, ⟨346, false, (71773/200000)⟩, ⟨367, true, (109221/1000000)⟩, ⟨67, false, (253373/1000000)⟩, ⟨568, true, (242983/1000000)⟩, ⟨26, true, (26257/250000)⟩, ⟨37, false, (706677/1000000)⟩, ⟨67, true, (75989/500000)⟩, ⟨267, true, (13887/125000)⟩, ⟨378, true, (111647/1000000)⟩, ⟨246, true, (138319/1000000)⟩, ⟨678, true, (71741/500000)⟩, ⟨26, false, (272691/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 34, 41, 42, 50, 52, 53, 56, 58, 59, 60, 61, 62, 63, 65, 66, 67, 69, 70, 71, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 107, [88, 43, 2], ⟨47, true, (385213/1000000)⟩⟩, ⟨.polynomial 130, [89, 62, 12], ⟨469, false, (15603/31250)⟩⟩, ⟨.polynomial 46, [88, 20, 76], ⟨15, true, (407483/1000000)⟩⟩, ⟨.polynomial 88, [11, 8, 43], ⟨58, true, (612221/1000000)⟩⟩, ⟨.polynomial 47, [90, 25, 73], ⟨59, true, (190821/500000)⟩⟩, ⟨.polynomial 48, [48, 10, 52], ⟨78, true, (103283/200000)⟩⟩, ⟨.polynomial 140, [37, 52, 43], ⟨234, false, (648021/1000000)⟩⟩, ⟨.polynomial 109, [53, 51, 9], ⟨247, true, (7793/20000)⟩⟩]
def state69 : List Endpoint := [⟨247, true, (7793/20000)⟩, ⟨234, false, (648021/1000000)⟩, ⟨78, true, (103283/200000)⟩, ⟨59, true, (190821/500000)⟩, ⟨58, true, (612221/1000000)⟩, ⟨15, true, (407483/1000000)⟩, ⟨469, false, (15603/31250)⟩, ⟨47, true, (385213/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 110, [15, 32, 82], ⟨125, true, (86419/200000)⟩⟩, ⟨.polynomial 124, [16, 26, 78], ⟨259, true, (47829/125000)⟩⟩, ⟨.polynomial 111, [47, 89, 8], ⟨349, false, (765161/1000000)⟩⟩, ⟨.polynomial 51, [31, 17, 86], ⟨349, true, (109007/250000)⟩⟩, ⟨.polynomial 54, [26, 91, 34], ⟨139, true, (393873/1000000)⟩⟩, ⟨.polynomial 112, [40, 89, 87], ⟨145, true, (283951/1000000)⟩⟩, ⟨.polynomial 55, [16, 89, 81], ⟨469, true, (65247/200000)⟩⟩, ⟨.polynomial 56, [34, 90, 81], ⟨489, true, (410213/1000000)⟩⟩]
def state70 : List Endpoint := [⟨489, true, (410213/1000000)⟩, ⟨469, true, (65247/200000)⟩, ⟨145, true, (283951/1000000)⟩, ⟨139, true, (393873/1000000)⟩, ⟨349, true, (109007/250000)⟩, ⟨349, false, (765161/1000000)⟩, ⟨259, true, (47829/125000)⟩, ⟨125, true, (86419/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 57, [90, 87, 29], ⟨156, true, (323619/1000000)⟩⟩, ⟨.polynomial 131, [0, 68, 85], ⟨568, false, (205079/500000)⟩⟩, ⟨.polynomial 58, [44, 87, 84], ⟨589, true, (4613/12500)⟩⟩, ⟨.polynomial 59, [32, 87, 66], ⟨178, true, (374101/1000000)⟩⟩, ⟨.polynomial 113, [88, 42, 43], ⟨189, true, (80847/200000)⟩⟩, ⟨.polynomial 114, [60, 69], ⟨27, false, (345459/1000000)⟩⟩, ⟨.polynomial 132, [6, 20], ⟨468, true, (21/100)⟩⟩, ⟨.polynomial 61, [20], ⟨13, true, (407483/1000000)⟩⟩]
def state71 : List Endpoint := [⟨13, true, (407483/1000000)⟩, ⟨468, true, (21/100)⟩, ⟨27, false, (345459/1000000)⟩, ⟨189, true, (80847/200000)⟩, ⟨178, true, (374101/1000000)⟩, ⟨589, true, (4613/12500)⟩, ⟨568, false, (205079/500000)⟩, ⟨156, true, (323619/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 62, [10], ⟨134, false, (716049/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,2, true⟩, [67, 63, 68, 60, 90, 3], ⟨26, false, (33061/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [89, 105, 37, 61, 20, 71, 92], ⟨678, true, (146397/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [88, 12, 38, 115, 88], ⟨69, false, (83951/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [89, 13, 39, 116, 122, 112], ⟨246, true, (8721/62500)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,1, false⟩, [90, 104, 50, 28, 5, 4, 82], ⟨137, false, (70831/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [91, 105, 51, 29, 119, 111, 58], ⟨378, true, (115453/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [91, 105, 49, 117, 72, 114, 43], ⟨267, true, (56109/500000)⟩⟩]
def state72 : List Endpoint := [⟨267, true, (56109/500000)⟩, ⟨378, true, (115453/1000000)⟩, ⟨137, false, (70831/125000)⟩, ⟨246, true, (8721/62500)⟩, ⟨69, false, (83951/200000)⟩, ⟨678, true, (146397/1000000)⟩, ⟨26, false, (33061/125000)⟩, ⟨134, false, (716049/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [92, 106, 50, 118, 32, 18], ⟨457, true, (49329/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [93, 107, 51, 119, 29, 106], ⟨578, true, (184651/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 1,8, true⟩, [94, 108, 52, 120, 59, 85], ⟨178, false, (540089/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [92, 44, 118, 69, 71, 68, 121], ⟨67, true, (38431/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [91, 21, 51, 7, 121, 117, 64], ⟨368, true, (50393/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,3, true⟩, [92, 112, 54, 29, 132, 38, 100], ⟨37, false, (43961/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 115, 52, 48, 133, 132, 130], ⟨26, true, (26349/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,3, true⟩, [28, 114, 45, 59, 32, 95], ⟨237, false, (645279/1000000)⟩⟩]
def state73 : List Endpoint := [⟨237, false, (645279/1000000)⟩, ⟨26, true, (26349/250000)⟩, ⟨37, false, (43961/62500)⟩, ⟨368, true, (50393/500000)⟩, ⟨67, true, (38431/250000)⟩, ⟨178, false, (540089/1000000)⟩, ⟨578, true, (184651/1000000)⟩, ⟨457, true, (49329/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨237, false, (645279/1000000)⟩, ⟨26, true, (26349/250000)⟩, ⟨37, false, (43961/62500)⟩, ⟨368, true, (50393/500000)⟩, ⟨67, true, (38431/250000)⟩, ⟨178, false, (540089/1000000)⟩, ⟨578, true, (184651/1000000)⟩, ⟨457, true, (49329/500000)⟩, ⟨267, true, (56109/500000)⟩, ⟨378, true, (115453/1000000)⟩, ⟨137, false, (70831/125000)⟩, ⟨246, true, (8721/62500)⟩, ⟨69, false, (83951/200000)⟩, ⟨678, true, (146397/1000000)⟩, ⟨26, false, (33061/125000)⟩, ⟨134, false, (716049/1000000)⟩, ⟨13, true, (407483/1000000)⟩, ⟨468, true, (21/100)⟩, ⟨189, true, (80847/200000)⟩, ⟨178, true, (374101/1000000)⟩, ⟨589, true, (4613/12500)⟩, ⟨568, false, (205079/500000)⟩, ⟨156, true, (323619/1000000)⟩, ⟨489, true, (410213/1000000)⟩, ⟨469, true, (65247/200000)⟩, ⟨139, true, (393873/1000000)⟩, ⟨349, true, (109007/250000)⟩, ⟨349, false, (765161/1000000)⟩, ⟨259, true, (47829/125000)⟩, ⟨125, true, (86419/200000)⟩, ⟨59, true, (190821/500000)⟩, ⟨15, true, (407483/1000000)⟩, ⟨469, false, (15603/31250)⟩, ⟨45, true, (413957/1000000)⟩, ⟨467, true, (28047/200000)⟩, ⟨234, true, (7191/31250)⟩, ⟨268, true, (9213/50000)⟩, ⟨68, true, (44191/200000)⟩, ⟨379, true, (21317/200000)⟩, ⟨257, true, (55247/500000)⟩, ⟨56, true, (148283/1000000)⟩, ⟨356, true, (208139/1000000)⟩, ⟨346, true, (107137/500000)⟩, ⟨167, true, (137619/1000000)⟩, ⟨136, true, (65257/500000)⟩, ⟨128, true, (351881/1000000)⟩, ⟨478, true, (224213/1000000)⟩, ⟨169, true, (170359/1000000)⟩, ⟨18, true, (374479/1000000)⟩, ⟨358, true, (7057/62500)⟩, ⟨123, true, (37293/125000)⟩, ⟨237, true, (52403/125000)⟩, ⟨37, true, (503001/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 35, 37, 38, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 56, 59, 62, 65, 69, 70, 72, 73, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [57, 47, 83, 44, 49, 77, 20], ⟨568, true, (12253/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,6, true⟩, [33, 72, 80, 35, 93, 13], ⟨67, false, (15379/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [58, 72, 81, 48, 44, 5, 85], ⟨367, true, (13819/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [58, 75, 2, 25, 56, 18, 88], ⟨346, false, (70649/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [59, 76, 3, 26, 24, 58], ⟨689, false, (288437/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [60, 24, 11, 83, 102, 101, 100], ⟨27, true, (16203/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,1, true⟩, [61, 25, 12, 84, 37, 54], ⟨17, true, (226501/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,1, true⟩, [62, 26, 13, 85, 36, 52], ⟨127, true, (29387/125000)⟩⟩]
def state74 : List Endpoint := [⟨127, true, (29387/125000)⟩, ⟨17, true, (226501/1000000)⟩, ⟨27, true, (16203/125000)⟩, ⟨689, false, (288437/1000000)⟩, ⟨346, false, (70649/200000)⟩, ⟨367, true, (13819/125000)⟩, ⟨67, false, (15379/62500)⟩, ⟨568, true, (12253/50000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,4, true⟩, [63, 27, 14, 86, 61, 23, 93], ⟨347, false, (27469/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 5,8, false⟩, [64, 28, 15, 87, 64], ⟨578, false, (89919/250000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 0,3, false⟩, [15, 23, 82, 53, 26, 62, 103], ⟨36, true, (248843/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [16, 24, 83, 54, 61, 62, 100], ⟨236, true, (102417/500000)⟩⟩, ⟨.polynomial 115, [1, 52, 53], ⟨35, true, (121053/200000)⟩⟩, ⟨.polynomial 64, [2, 17, 10], ⟨37, true, (513119/1000000)⟩⟩, ⟨.polynomial 64, [16, 18, 11], ⟨36, false, (4391/10000)⟩⟩, ⟨.polynomial 90, [107, 19, 49], ⟨47, true, (386959/1000000)⟩⟩]
def state75 : List Endpoint := [⟨47, true, (386959/1000000)⟩, ⟨36, false, (4391/10000)⟩, ⟨37, true, (513119/1000000)⟩, ⟨35, true, (121053/200000)⟩, ⟨236, true, (102417/500000)⟩, ⟨36, true, (248843/1000000)⟩, ⟨578, false, (89919/250000)⟩, ⟨347, false, (27469/62500)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 91, [81, 0, 95], ⟨79, false, (359031/1000000)⟩⟩, ⟨.polynomial 67, [107, 10, 95], ⟨15, true, (412501/1000000)⟩⟩, ⟨.polynomial 92, [58, 55, 17], ⟨58, true, (307149/500000)⟩⟩, ⟨.polynomial 93, [23, 56, 32], ⟨78, true, (130269/250000)⟩⟩, ⟨.polynomial 69, [8, 107, 61], ⟨235, true, (505973/1000000)⟩⟩, ⟨.polynomial 94, [9, 29, 18], ⟨237, true, (106901/250000)⟩⟩, ⟨.polynomial 94, [22, 30, 19], ⟨236, false, (422509/1000000)⟩⟩, ⟨.polynomial 72, [34, 31, 57], ⟨247, true, (391989/1000000)⟩⟩]
def state76 : List Endpoint := [⟨247, true, (391989/1000000)⟩, ⟨236, false, (422509/1000000)⟩, ⟨237, true, (106901/250000)⟩, ⟨235, true, (505973/1000000)⟩, ⟨78, true, (130269/250000)⟩, ⟨58, true, (307149/500000)⟩, ⟨15, true, (412501/1000000)⟩, ⟨79, false, (359031/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 73, [63, 16, 102], ⟨125, true, (43859/100000)⟩⟩, ⟨.polynomial 95, [112, 61, 24], ⟨258, true, (6529/12500)⟩⟩, ⟨.polynomial 96, [33, 106, 104], ⟨145, true, (142329/500000)⟩⟩, ⟨.polynomial 133, [33, 100, 97], ⟨589, true, (370651/1000000)⟩⟩, ⟨.polynomial 97, [71, 100, 41], ⟨178, true, (47127/125000)⟩⟩, ⟨.polynomial 6, [128, 113, 45, 8, 97], ⟨123, true, (77393/250000)⟩⟩, ⟨.polynomial 7, [0, 79, 119, 114, 91], ⟨138, true, (33127/250000)⟩⟩, ⟨.polynomial 80, [117, 0, 116, 115, 46], ⟨358, true, (56681/500000)⟩⟩]
def state77 : List Endpoint := [⟨358, true, (56681/500000)⟩, ⟨138, true, (33127/250000)⟩, ⟨123, true, (77393/250000)⟩, ⟨178, true, (47127/125000)⟩, ⟨589, true, (370651/1000000)⟩, ⟨145, true, (142329/500000)⟩, ⟨258, true, (6529/12500)⟩, ⟨125, true, (43859/100000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 116, [117, 115, 58, 35, 28], ⟨389, true, (148889/1000000)⟩⟩, ⟨.polynomial 117, [127, 56, 124, 118, 60], ⟨48, true, (15233/62500)⟩⟩, ⟨.polynomial 9, [69, 57, 122, 119, 61], ⟨248, true, (51929/250000)⟩⟩, ⟨.polynomial 98, [68, 113, 125, 8, 99], ⟨457, true, (49379/500000)⟩⟩, ⟨.polynomial 12, [126, 113, 17, 114, 100], ⟨578, true, (11559/62500)⟩⟩, ⟨.polynomial 99, [53, 114, 19, 6, 95], ⟨18, true, (192943/500000)⟩⟩, ⟨.polynomial 118, [13, 9, 83, 116, 93], ⟨127, true, (239581/1000000)⟩⟩, ⟨.polynomial 134, [42, 63, 122, 56, 35], ⟨689, true, (148367/1000000)⟩⟩]
def state78 : List Endpoint := [⟨689, true, (148367/1000000)⟩, ⟨127, true, (239581/1000000)⟩, ⟨18, true, (192943/500000)⟩, ⟨578, true, (11559/62500)⟩, ⟨457, true, (49379/500000)⟩, ⟨248, true, (51929/250000)⟩, ⟨48, true, (15233/62500)⟩, ⟨389, true, (148889/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨689, true, (148367/1000000)⟩, ⟨127, true, (239581/1000000)⟩, ⟨18, true, (192943/500000)⟩, ⟨578, true, (11559/62500)⟩, ⟨457, true, (49379/500000)⟩, ⟨248, true, (51929/250000)⟩, ⟨48, true, (15233/62500)⟩, ⟨389, true, (148889/1000000)⟩, ⟨358, true, (56681/500000)⟩, ⟨138, true, (33127/250000)⟩, ⟨123, true, (77393/250000)⟩, ⟨178, true, (47127/125000)⟩, ⟨589, true, (370651/1000000)⟩, ⟨258, true, (6529/12500)⟩, ⟨125, true, (43859/100000)⟩, ⟨247, true, (391989/1000000)⟩, ⟨236, false, (422509/1000000)⟩, ⟨237, true, (106901/250000)⟩, ⟨78, true, (130269/250000)⟩, ⟨58, true, (307149/500000)⟩, ⟨15, true, (412501/1000000)⟩, ⟨79, false, (359031/1000000)⟩, ⟨47, true, (386959/1000000)⟩, ⟨36, false, (4391/10000)⟩, ⟨37, true, (513119/1000000)⟩, ⟨35, true, (121053/200000)⟩, ⟨236, true, (102417/500000)⟩, ⟨36, true, (248843/1000000)⟩, ⟨578, false, (89919/250000)⟩, ⟨347, false, (27469/62500)⟩, ⟨27, true, (16203/125000)⟩, ⟨689, false, (288437/1000000)⟩, ⟨346, false, (70649/200000)⟩, ⟨367, true, (13819/125000)⟩, ⟨67, false, (15379/62500)⟩, ⟨568, true, (12253/50000)⟩, ⟨26, true, (26349/250000)⟩, ⟨37, false, (43961/62500)⟩, ⟨368, true, (50393/500000)⟩, ⟨67, true, (38431/250000)⟩, ⟨267, true, (56109/500000)⟩, ⟨378, true, (115453/1000000)⟩, ⟨137, false, (70831/125000)⟩, ⟨246, true, (8721/62500)⟩, ⟨678, true, (146397/1000000)⟩, ⟨26, false, (33061/125000)⟩, ⟨13, true, (407483/1000000)⟩, ⟨189, true, (80847/200000)⟩, ⟨568, false, (205079/500000)⟩, ⟨156, true, (323619/1000000)⟩, ⟨489, true, (410213/1000000)⟩, ⟨469, true, (65247/200000)⟩, ⟨139, true, (393873/1000000)⟩, ⟨259, true, (47829/125000)⟩, ⟨59, true, (190821/500000)⟩, ⟨45, true, (413957/1000000)⟩, ⟨379, true, (21317/200000)⟩, ⟨56, true, (148283/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 48, 49, 50, 51, 53, 54, 56, 58, 61, 62, 63, 64, 65, 68, 70, 73, 78, 80, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 135, [49, 0, 79, 77, 48], ⟨169, true, (45081/250000)⟩⟩, ⟨.polynomial 101, [25, 85, 23, 57, 30], ⟨79, true, (202419/1000000)⟩⟩, ⟨.polynomial 101, [26, 86, 24, 58, 23], ⟨347, true, (247789/1000000)⟩⟩, ⟨.polynomial 102, [25, 78, 21, 87, 24], ⟨478, true, (29401/125000)⟩⟩, ⟨.polynomial 126, [99, 15, 22, 87, 32], ⟨17, true, (29027/125000)⟩⟩, ⟨.polynomial 119, [22, 89, 20, 61, 34], ⟨279, true, (185543/1000000)⟩⟩, ⟨.polynomial 104, [20, 104, 88, 110, 19, 52, 79], ⟨128, true, (45479/125000)⟩⟩, ⟨.polynomial 128, [84, 32, 45, 27, 16, 64, 75], ⟨136, true, (134123/1000000)⟩⟩]
def state79 : List Endpoint := [⟨136, true, (134123/1000000)⟩, ⟨128, true, (45479/125000)⟩, ⟨279, true, (185543/1000000)⟩, ⟨17, true, (29027/125000)⟩, ⟨478, true, (29401/125000)⟩, ⟨347, true, (247789/1000000)⟩, ⟨79, true, (202419/1000000)⟩, ⟨169, true, (45081/250000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 105, [52, 28, 19, 65, 85, 103, 76], ⟨167, true, (35651/250000)⟩⟩, ⟨.polynomial 85, [98, 45, 29, 35, 55, 101, 82], ⟨126, true, (223599/1000000)⟩⟩, ⟨.polynomial 129, [67, 62, 89, 56, 64, 2, 73], ⟨69, true, (10213/40000)⟩⟩, ⟨.polynomial 86, [17, 99, 61, 38, 107, 49, 78], ⟨346, true, (222211/1000000)⟩⟩, ⟨.polynomial 136, [31, 100, 24, 39, 66, 50, 79], ⟨356, true, (107189/500000)⟩⟩, ⟨.polynomial 121, [115, 64, 105, 109, 49, 100, 77], ⟨56, true, (149581/1000000)⟩⟩, ⟨.polynomial 33, [116, 98, 109, 107, 44, 101, 84], ⟨257, true, (110577/1000000)⟩⟩, ⟨.polynomial 137, [56, 96, 90, 104, 22, 98, 75], ⟨379, true, (107799/1000000)⟩⟩]
def state80 : List Endpoint := [⟨379, true, (107799/1000000)⟩, ⟨257, true, (110577/1000000)⟩, ⟨56, true, (149581/1000000)⟩, ⟨356, true, (107189/500000)⟩, ⟨346, true, (222211/1000000)⟩, ⟨69, true, (10213/40000)⟩, ⟨126, true, (223599/1000000)⟩, ⟨167, true, (35651/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 141, [108, 63, 95, 9, 69, 93, 76], ⟨269, true, (211287/1000000)⟩⟩, ⟨.polynomial 138, [63, 61, 12, 55, 41, 94, 59], ⟨68, true, (230793/1000000)⟩⟩, ⟨.polynomial 142, [28, 62, 19, 56, 35, 95, 60], ⟨268, true, (48193/250000)⟩⟩, ⟨.polynomial 39, [109, 2, 24, 107, 113, 70, 50], ⟨234, true, (48057/200000)⟩⟩, ⟨.polynomial 139, [75, 20, 6, 70, 117, 32, 87], ⟨456, true, (7179/40000)⟩⟩, ⟨.polynomial 122, [118, 96, 60, 71, 43, 21, 88], ⟨467, true, (36843/250000)⟩⟩, ⟨.polynomial 106, [45, 119, 54], ⟨34, false, (139869/200000)⟩⟩, ⟨.polynomial 45, [120, 9, 2], ⟨45, true, (52757/125000)⟩⟩]
def state81 : List Endpoint := [⟨45, true, (52757/125000)⟩, ⟨34, false, (139869/200000)⟩, ⟨467, true, (36843/250000)⟩, ⟨456, true, (7179/40000)⟩, ⟨234, true, (48057/200000)⟩, ⟨268, true, (48193/250000)⟩, ⟨68, true, (230793/1000000)⟩, ⟨269, true, (211287/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨45, true, (52757/125000)⟩, ⟨34, false, (139869/200000)⟩, ⟨467, true, (36843/250000)⟩, ⟨234, true, (48057/200000)⟩, ⟨268, true, (48193/250000)⟩, ⟨68, true, (230793/1000000)⟩, ⟨269, true, (211287/1000000)⟩, ⟨379, true, (107799/1000000)⟩, ⟨257, true, (110577/1000000)⟩, ⟨56, true, (149581/1000000)⟩, ⟨356, true, (107189/500000)⟩, ⟨346, true, (222211/1000000)⟩, ⟨69, true, (10213/40000)⟩, ⟨126, true, (223599/1000000)⟩, ⟨167, true, (35651/250000)⟩, ⟨136, true, (134123/1000000)⟩, ⟨128, true, (45479/125000)⟩, ⟨279, true, (185543/1000000)⟩, ⟨17, true, (29027/125000)⟩, ⟨478, true, (29401/125000)⟩, ⟨347, true, (247789/1000000)⟩, ⟨79, true, (202419/1000000)⟩, ⟨169, true, (45081/250000)⟩, ⟨689, true, (148367/1000000)⟩, ⟨127, true, (239581/1000000)⟩, ⟨18, true, (192943/500000)⟩, ⟨578, true, (11559/62500)⟩, ⟨457, true, (49379/500000)⟩, ⟨389, true, (148889/1000000)⟩, ⟨358, true, (56681/500000)⟩, ⟨123, true, (77393/250000)⟩, ⟨236, false, (422509/1000000)⟩, ⟨237, true, (106901/250000)⟩, ⟨37, true, (513119/1000000)⟩, ⟨236, true, (102417/500000)⟩, ⟨36, true, (248843/1000000)⟩, ⟨27, true, (16203/125000)⟩, ⟨346, false, (70649/200000)⟩, ⟨367, true, (13819/125000)⟩, ⟨67, false, (15379/62500)⟩, ⟨568, true, (12253/50000)⟩, ⟨26, true, (26349/250000)⟩, ⟨37, false, (43961/62500)⟩, ⟨67, true, (38431/250000)⟩, ⟨267, true, (56109/500000)⟩, ⟨378, true, (115453/1000000)⟩, ⟨246, true, (8721/62500)⟩, ⟨678, true, (146397/1000000)⟩, ⟨26, false, (33061/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 34, 40, 41, 48, 50, 51, 54, 56, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 107, [88, 43, 2], ⟨47, true, (24631/62500)⟩⟩, ⟨.polynomial 130, [89, 62, 13], ⟨469, false, (98133/200000)⟩⟩, ⟨.polynomial 46, [88, 20, 76], ⟨15, true, (52277/125000)⟩⟩, ⟨.polynomial 88, [12, 8, 43], ⟨58, true, (312717/500000)⟩⟩, ⟨.polynomial 47, [90, 25, 73], ⟨59, true, (388419/1000000)⟩⟩, ⟨.polynomial 48, [48, 10, 52], ⟨78, true, (265457/500000)⟩⟩, ⟨.polynomial 140, [37, 52, 43], ⟨234, false, (318109/500000)⟩⟩, ⟨.polynomial 109, [53, 51, 9], ⟨247, true, (199563/500000)⟩⟩]
def state82 : List Endpoint := [⟨247, true, (199563/500000)⟩, ⟨234, false, (318109/500000)⟩, ⟨78, true, (265457/500000)⟩, ⟨59, true, (388419/1000000)⟩, ⟨58, true, (312717/500000)⟩, ⟨15, true, (52277/125000)⟩, ⟨469, false, (98133/200000)⟩, ⟨47, true, (24631/62500)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 110, [16, 32, 82], ⟨125, true, (221579/500000)⟩⟩, ⟨.polynomial 124, [17, 26, 78], ⟨259, true, (1216/3125)⟩⟩, ⟨.polynomial 111, [47, 89, 8], ⟨349, false, (75091/100000)⟩⟩, ⟨.polynomial 51, [31, 18, 86], ⟨349, true, (112147/250000)⟩⟩, ⟨.polynomial 54, [27, 91, 34], ⟨139, true, (407447/1000000)⟩⟩, ⟨.polynomial 112, [40, 89, 87], ⟨145, true, (142379/500000)⟩⟩, ⟨.polynomial 55, [16, 89, 81], ⟨469, true, (83343/250000)⟩⟩, ⟨.polynomial 56, [34, 90, 81], ⟨489, true, (52651/125000)⟩⟩]
def state83 : List Endpoint := [⟨489, true, (52651/125000)⟩, ⟨469, true, (83343/250000)⟩, ⟨145, true, (142379/500000)⟩, ⟨139, true, (407447/1000000)⟩, ⟨349, true, (112147/250000)⟩, ⟨349, false, (75091/100000)⟩, ⟨259, true, (1216/3125)⟩, ⟨125, true, (221579/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 57, [90, 87, 30], ⟨156, true, (82151/250000)⟩⟩, ⟨.polynomial 131, [0, 68, 85], ⟨568, false, (405173/1000000)⟩⟩, ⟨.polynomial 58, [44, 87, 84], ⟨589, true, (5796/15625)⟩⟩, ⟨.polynomial 59, [33, 87, 66], ⟨178, true, (382001/1000000)⟩⟩, ⟨.polynomial 113, [88, 42, 43], ⟨189, true, (421691/1000000)⟩⟩, ⟨.polynomial 114, [60, 69], ⟨27, false, (66373/200000)⟩⟩, ⟨.polynomial 132, [6, 20], ⟨468, true, (109591/500000)⟩⟩, ⟨.polynomial 61, [20], ⟨13, true, (52277/125000)⟩⟩]
def state84 : List Endpoint := [⟨13, true, (52277/125000)⟩, ⟨468, true, (109591/500000)⟩, ⟨27, false, (66373/200000)⟩, ⟨189, true, (421691/1000000)⟩, ⟨178, true, (382001/1000000)⟩, ⟨589, true, (5796/15625)⟩, ⟨568, false, (405173/1000000)⟩, ⟨156, true, (82151/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 62, [10], ⟨134, false, (357621/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,2, true⟩, [67, 63, 68, 60, 90, 3], ⟨26, false, (5093/20000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [89, 105, 38, 61, 22, 55, 7], ⟨568, true, (249013/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [90, 106, 39, 62, 21, 72, 93], ⟨678, true, (14941/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [89, 13, 40, 116, 89], ⟨69, false, (206309/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [90, 14, 41, 117, 123, 113], ⟨246, true, (28181/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,1, false⟩, [91, 105, 51, 29, 6, 5, 83], ⟨137, false, (282273/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [92, 106, 52, 30, 120, 112, 59], ⟨378, true, (29813/250000)⟩⟩]
def state85 : List Endpoint := [⟨378, true, (29813/250000)⟩, ⟨137, false, (282273/500000)⟩, ⟨246, true, (28181/200000)⟩, ⟨69, false, (206309/500000)⟩, ⟨678, true, (14941/100000)⟩, ⟨568, true, (249013/1000000)⟩, ⟨26, false, (5093/20000)⟩, ⟨134, false, (357621/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [92, 106, 50, 118, 73, 115, 45], ⟨267, true, (56607/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [93, 107, 51, 119, 33, 19], ⟨457, true, (99917/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [94, 108, 52, 120, 30, 107], ⟨578, true, (93259/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 1,8, true⟩, [95, 109, 53, 121, 60, 86], ⟨178, false, (134619/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [93, 46, 119, 70, 72, 69, 122], ⟨67, true, (15549/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [92, 22, 43, 7, 122, 118, 65], ⟨368, true, (20397/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,3, true⟩, [93, 113, 55, 30, 133, 39, 101], ⟨37, false, (43751/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 116, 54, 50, 134, 133, 131], ⟨26, true, (105753/1000000)⟩⟩]
def state86 : List Endpoint := [⟨26, true, (105753/1000000)⟩, ⟨37, false, (43751/62500)⟩, ⟨368, true, (20397/200000)⟩, ⟨67, true, (15549/100000)⟩, ⟨178, false, (134619/250000)⟩, ⟨578, true, (93259/500000)⟩, ⟨457, true, (99917/1000000)⟩, ⟨267, true, (56607/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨26, true, (105753/1000000)⟩, ⟨37, false, (43751/62500)⟩, ⟨368, true, (20397/200000)⟩, ⟨67, true, (15549/100000)⟩, ⟨178, false, (134619/250000)⟩, ⟨578, true, (93259/500000)⟩, ⟨457, true, (99917/1000000)⟩, ⟨267, true, (56607/500000)⟩, ⟨378, true, (29813/250000)⟩, ⟨137, false, (282273/500000)⟩, ⟨246, true, (28181/200000)⟩, ⟨69, false, (206309/500000)⟩, ⟨678, true, (14941/100000)⟩, ⟨568, true, (249013/1000000)⟩, ⟨26, false, (5093/20000)⟩, ⟨134, false, (357621/500000)⟩, ⟨13, true, (52277/125000)⟩, ⟨468, true, (109591/500000)⟩, ⟨189, true, (421691/1000000)⟩, ⟨178, true, (382001/1000000)⟩, ⟨589, true, (5796/15625)⟩, ⟨568, false, (405173/1000000)⟩, ⟨156, true, (82151/250000)⟩, ⟨489, true, (52651/125000)⟩, ⟨469, true, (83343/250000)⟩, ⟨139, true, (407447/1000000)⟩, ⟨349, true, (112147/250000)⟩, ⟨349, false, (75091/100000)⟩, ⟨259, true, (1216/3125)⟩, ⟨125, true, (221579/500000)⟩, ⟨234, false, (318109/500000)⟩, ⟨59, true, (388419/1000000)⟩, ⟨15, true, (52277/125000)⟩, ⟨469, false, (98133/200000)⟩, ⟨45, true, (52757/125000)⟩, ⟨467, true, (36843/250000)⟩, ⟨234, true, (48057/200000)⟩, ⟨268, true, (48193/250000)⟩, ⟨68, true, (230793/1000000)⟩, ⟨379, true, (107799/1000000)⟩, ⟨257, true, (110577/1000000)⟩, ⟨56, true, (149581/1000000)⟩, ⟨356, true, (107189/500000)⟩, ⟨346, true, (222211/1000000)⟩, ⟨69, true, (10213/40000)⟩, ⟨167, true, (35651/250000)⟩, ⟨128, true, (45479/125000)⟩, ⟨478, true, (29401/125000)⟩, ⟨347, true, (247789/1000000)⟩, ⟨18, true, (192943/500000)⟩, ⟨389, true, (148889/1000000)⟩, ⟨358, true, (56681/500000)⟩, ⟨123, true, (77393/250000)⟩, ⟨237, true, (106901/250000)⟩, ⟨37, true, (513119/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 33, 35, 37, 38, 40, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 54, 56, 59, 60, 65, 68, 69, 70, 72, 73, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,3, true⟩, [27, 81, 39, 48, 30, 62], ⟨237, false, (128283/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,6, true⟩, [34, 74, 82, 36, 95, 12], ⟨67, false, (238577/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [60, 74, 83, 49, 45, 4, 87], ⟨367, true, (55897/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [60, 77, 16, 25, 58, 18, 90], ⟨346, false, (347971/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [61, 78, 17, 26, 24, 60], ⟨689, false, (284213/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [62, 24, 10, 85, 104, 103, 102], ⟨27, true, (65199/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,1, true⟩, [63, 25, 11, 86, 38, 55], ⟨17, true, (236637/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,1, true⟩, [64, 26, 12, 87, 36, 53], ⟨127, true, (3071/12500)⟩⟩]
def state87 : List Endpoint := [⟨127, true, (3071/12500)⟩, ⟨17, true, (236637/1000000)⟩, ⟨27, true, (65199/500000)⟩, ⟨689, false, (284213/1000000)⟩, ⟨346, false, (347971/1000000)⟩, ⟨367, true, (55897/500000)⟩, ⟨67, false, (238577/1000000)⟩, ⟨237, false, (128283/200000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,4, true⟩, [65, 27, 13, 88, 63, 23, 95], ⟨347, false, (435243/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 5,8, false⟩, [66, 28, 14, 89, 66], ⟨578, false, (10993/31250)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 0,3, false⟩, [14, 22, 84, 55, 26, 64, 105], ⟨36, true, (51159/200000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [15, 23, 85, 56, 63, 64, 102], ⟨236, true, (210881/1000000)⟩⟩, ⟨.polynomial 115, [1, 53, 54], ⟨35, true, (309877/500000)⟩⟩, ⟨.polynomial 64, [2, 16, 10], ⟨37, true, (523079/1000000)⟩⟩, ⟨.polynomial 64, [15, 17, 11], ⟨36, false, (108183/250000)⟩⟩, ⟨.polynomial 65, [4, 59, 100], ⟨39, true, (15103/25000)⟩⟩]
def state88 : List Endpoint := [⟨39, true, (15103/25000)⟩, ⟨36, false, (108183/250000)⟩, ⟨37, true, (523079/1000000)⟩, ⟨35, true, (309877/500000)⟩, ⟨236, true, (210881/1000000)⟩, ⟨36, true, (51159/200000)⟩, ⟨578, false, (10993/31250)⟩, ⟨347, false, (435243/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 90, [110, 19, 51], ⟨47, true, (197931/500000)⟩⟩, ⟨.polynomial 91, [84, 0, 98], ⟨79, false, (21883/62500)⟩⟩, ⟨.polynomial 67, [110, 11, 98], ⟨15, true, (422637/1000000)⟩⟩, ⟨.polynomial 92, [60, 57, 32], ⟨58, true, (629387/1000000)⟩⟩, ⟨.polynomial 93, [23, 58, 32], ⟨78, true, (535693/1000000)⟩⟩, ⟨.polynomial 69, [9, 110, 63], ⟨235, true, (518259/1000000)⟩⟩, ⟨.polynomial 94, [10, 29, 19], ⟨237, true, (435889/1000000)⟩⟩, ⟨.polynomial 94, [22, 30, 20], ⟨236, false, (416407/1000000)⟩⟩]
def state89 : List Endpoint := [⟨236, false, (416407/1000000)⟩, ⟨237, true, (435889/1000000)⟩, ⟨235, true, (518259/1000000)⟩, ⟨78, true, (535693/1000000)⟩, ⟨58, true, (629387/1000000)⟩, ⟨15, true, (422637/1000000)⟩, ⟨79, false, (21883/62500)⟩, ⟨47, true, (197931/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 72, [34, 31, 59], ⟨247, true, (401491/1000000)⟩⟩, ⟨.polynomial 73, [65, 17, 105], ⟨125, true, (449257/1000000)⟩⟩, ⟨.polynomial 95, [115, 63, 39], ⟨258, true, (106957/200000)⟩⟩, ⟨.polynomial 96, [33, 109, 107], ⟨145, true, (285917/1000000)⟩⟩, ⟨.polynomial 133, [33, 103, 100], ⟨589, true, (186259/500000)⟩⟩, ⟨.polynomial 97, [74, 103, 41], ⟨178, true, (192507/500000)⟩⟩, ⟨.polynomial 6, [131, 116, 46, 8, 100], ⟨123, true, (160829/500000)⟩⟩, ⟨.polynomial 143, [132, 81, 15, 122, 93], ⟨38, true, (18653/200000)⟩⟩]
def state90 : List Endpoint := [⟨38, true, (18653/200000)⟩, ⟨123, true, (160829/500000)⟩, ⟨178, true, (192507/500000)⟩, ⟨589, true, (186259/500000)⟩, ⟨145, true, (285917/1000000)⟩, ⟨258, true, (106957/200000)⟩, ⟨125, true, (449257/1000000)⟩, ⟨247, true, (401491/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 7, [1, 83, 123, 118, 95], ⟨138, true, (67259/500000)⟩⟩, ⟨.polynomial 80, [121, 0, 120, 119, 48], ⟨358, true, (113843/1000000)⟩⟩, ⟨.polynomial 116, [121, 119, 60, 36, 30], ⟨389, true, (156329/1000000)⟩⟩, ⟨.polynomial 117, [131, 58, 128, 122, 62], ⟨48, true, (126353/500000)⟩⟩, ⟨.polynomial 9, [72, 59, 126, 123, 63], ⟨248, true, (110367/500000)⟩⟩, ⟨.polynomial 98, [71, 117, 129, 9, 103], ⟨457, true, (100081/1000000)⟩⟩, ⟨.polynomial 12, [130, 117, 18, 118, 104], ⟨578, true, (187077/1000000)⟩⟩, ⟨.polynomial 99, [55, 118, 20, 6, 99], ⟨18, true, (396911/1000000)⟩⟩]
def state91 : List Endpoint := [⟨18, true, (396911/1000000)⟩, ⟨578, true, (187077/1000000)⟩, ⟨457, true, (100081/1000000)⟩, ⟨248, true, (110367/500000)⟩, ⟨48, true, (126353/500000)⟩, ⟨389, true, (156329/1000000)⟩, ⟨358, true, (113843/1000000)⟩, ⟨138, true, (67259/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨18, true, (396911/1000000)⟩, ⟨578, true, (187077/1000000)⟩, ⟨457, true, (100081/1000000)⟩, ⟨248, true, (110367/500000)⟩, ⟨48, true, (126353/500000)⟩, ⟨389, true, (156329/1000000)⟩, ⟨358, true, (113843/1000000)⟩, ⟨138, true, (67259/500000)⟩, ⟨38, true, (18653/200000)⟩, ⟨123, true, (160829/500000)⟩, ⟨178, true, (192507/500000)⟩, ⟨589, true, (186259/500000)⟩, ⟨258, true, (106957/200000)⟩, ⟨125, true, (449257/1000000)⟩, ⟨247, true, (401491/1000000)⟩, ⟨236, false, (416407/1000000)⟩, ⟨237, true, (435889/1000000)⟩, ⟨78, true, (535693/1000000)⟩, ⟨58, true, (629387/1000000)⟩, ⟨15, true, (422637/1000000)⟩, ⟨79, false, (21883/62500)⟩, ⟨47, true, (197931/500000)⟩, ⟨36, false, (108183/250000)⟩, ⟨37, true, (523079/1000000)⟩, ⟨35, true, (309877/500000)⟩, ⟨236, true, (210881/1000000)⟩, ⟨36, true, (51159/200000)⟩, ⟨578, false, (10993/31250)⟩, ⟨347, false, (435243/1000000)⟩, ⟨27, true, (65199/500000)⟩, ⟨689, false, (284213/1000000)⟩, ⟨346, false, (347971/1000000)⟩, ⟨367, true, (55897/500000)⟩, ⟨67, false, (238577/1000000)⟩, ⟨237, false, (128283/200000)⟩, ⟨26, true, (105753/1000000)⟩, ⟨368, true, (20397/200000)⟩, ⟨67, true, (15549/100000)⟩, ⟨267, true, (56607/500000)⟩, ⟨378, true, (29813/250000)⟩, ⟨137, false, (282273/500000)⟩, ⟨246, true, (28181/200000)⟩, ⟨678, true, (14941/100000)⟩, ⟨568, true, (249013/1000000)⟩, ⟨26, false, (5093/20000)⟩, ⟨13, true, (52277/125000)⟩, ⟨468, true, (109591/500000)⟩, ⟨189, true, (421691/1000000)⟩, ⟨568, false, (405173/1000000)⟩, ⟨156, true, (82151/250000)⟩, ⟨489, true, (52651/125000)⟩, ⟨469, true, (83343/250000)⟩, ⟨139, true, (407447/1000000)⟩, ⟨259, true, (1216/3125)⟩, ⟨59, true, (388419/1000000)⟩, ⟨45, true, (52757/125000)⟩, ⟨379, true, (107799/1000000)⟩, ⟨56, true, (149581/1000000)⟩, ⟨128, true, (45479/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 40, 42, 43, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58, 61, 62, 63, 64, 65, 68, 71, 74, 79, 81, 86, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138, 139, 140, 141] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 118, [13, 10, 58, 84, 61], ⟨127, true, (31267/125000)⟩⟩, ⟨.polynomial 134, [37, 52, 90, 47, 32], ⟨689, true, (31257/200000)⟩⟩, ⟨.polynomial 135, [51, 0, 82, 80, 50], ⟨169, true, (190789/1000000)⟩⟩, ⟨.polynomial 101, [26, 88, 24, 59, 31], ⟨79, true, (209813/1000000)⟩⟩, ⟨.polynomial 101, [27, 89, 25, 60, 24], ⟨347, true, (130409/500000)⟩⟩, ⟨.polynomial 102, [26, 81, 22, 90, 25], ⟨478, true, (61859/250000)⟩⟩, ⟨.polynomial 126, [102, 16, 23, 90, 33], ⟨17, true, (243409/1000000)⟩⟩, ⟨.polynomial 119, [23, 92, 21, 63, 35], ⟨279, true, (192577/1000000)⟩⟩]
def state92 : List Endpoint := [⟨279, true, (192577/1000000)⟩, ⟨17, true, (243409/1000000)⟩, ⟨478, true, (61859/250000)⟩, ⟨347, true, (130409/500000)⟩, ⟨79, true, (209813/1000000)⟩, ⟨169, true, (190789/1000000)⟩, ⟨689, true, (31257/200000)⟩, ⟨127, true, (31267/125000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 104, [21, 16, 91, 112, 20, 53, 82], ⟨128, true, (15099/40000)⟩⟩, ⟨.polynomial 128, [87, 33, 45, 28, 16, 66, 78], ⟨136, true, (27589/200000)⟩⟩, ⟨.polynomial 105, [52, 29, 20, 67, 88, 106, 79], ⟨167, true, (5907/40000)⟩⟩, ⟨.polynomial 85, [101, 46, 30, 36, 56, 104, 85], ⟨126, true, (2879/12500)⟩⟩, ⟨.polynomial 129, [69, 64, 92, 57, 66, 2, 76], ⟨69, true, (264393/1000000)⟩⟩, ⟨.polynomial 86, [17, 102, 63, 39, 110, 49, 81], ⟨346, true, (115289/500000)⟩⟩, ⟨.polynomial 136, [32, 103, 25, 40, 68, 50, 82], ⟨356, true, (27597/125000)⟩⟩, ⟨.polynomial 121, [117, 66, 108, 112, 50, 103, 80], ⟨56, true, (30207/200000)⟩⟩]
def state93 : List Endpoint := [⟨56, true, (30207/200000)⟩, ⟨356, true, (27597/125000)⟩, ⟨346, true, (115289/500000)⟩, ⟨69, true, (264393/1000000)⟩, ⟨126, true, (2879/12500)⟩, ⟨167, true, (5907/40000)⟩, ⟨136, true, (27589/200000)⟩, ⟨128, true, (15099/40000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 33, [118, 101, 112, 110, 45, 104, 87], ⟨257, true, (110663/1000000)⟩⟩, ⟨.polynomial 137, [56, 99, 93, 107, 22, 101, 78], ⟨379, true, (109063/1000000)⟩⟩, ⟨.polynomial 141, [111, 65, 98, 9, 71, 96, 79], ⟨269, true, (43717/200000)⟩⟩, ⟨.polynomial 138, [64, 61, 12, 55, 42, 97, 59], ⟨68, true, (240823/1000000)⟩⟩, ⟨.polynomial 142, [29, 62, 19, 56, 36, 98, 60], ⟨268, true, (202121/1000000)⟩⟩, ⟨.polynomial 39, [112, 2, 24, 110, 116, 72, 51], ⟨234, true, (252839/1000000)⟩⟩, ⟨.polynomial 139, [77, 20, 6, 72, 120, 33, 90], ⟨456, true, (37487/200000)⟩⟩, ⟨.polynomial 122, [121, 99, 60, 73, 44, 21, 91], ⟨467, true, (31047/200000)⟩⟩]
def state94 : List Endpoint := [⟨467, true, (31047/200000)⟩, ⟨456, true, (37487/200000)⟩, ⟨234, true, (252839/1000000)⟩, ⟨268, true, (202121/1000000)⟩, ⟨68, true, (240823/1000000)⟩, ⟨269, true, (43717/200000)⟩, ⟨379, true, (109063/1000000)⟩, ⟨257, true, (110663/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨467, true, (31047/200000)⟩, ⟨456, true, (37487/200000)⟩, ⟨234, true, (252839/1000000)⟩, ⟨268, true, (202121/1000000)⟩, ⟨68, true, (240823/1000000)⟩, ⟨269, true, (43717/200000)⟩, ⟨379, true, (109063/1000000)⟩, ⟨257, true, (110663/1000000)⟩, ⟨56, true, (30207/200000)⟩, ⟨356, true, (27597/125000)⟩, ⟨346, true, (115289/500000)⟩, ⟨69, true, (264393/1000000)⟩, ⟨126, true, (2879/12500)⟩, ⟨167, true, (5907/40000)⟩, ⟨136, true, (27589/200000)⟩, ⟨128, true, (15099/40000)⟩, ⟨279, true, (192577/1000000)⟩, ⟨17, true, (243409/1000000)⟩, ⟨478, true, (61859/250000)⟩, ⟨347, true, (130409/500000)⟩, ⟨79, true, (209813/1000000)⟩, ⟨169, true, (190789/1000000)⟩, ⟨689, true, (31257/200000)⟩, ⟨127, true, (31267/125000)⟩, ⟨18, true, (396911/1000000)⟩, ⟨578, true, (187077/1000000)⟩, ⟨457, true, (100081/1000000)⟩, ⟨389, true, (156329/1000000)⟩, ⟨358, true, (113843/1000000)⟩, ⟨38, true, (18653/200000)⟩, ⟨123, true, (160829/500000)⟩, ⟨236, false, (416407/1000000)⟩, ⟨237, true, (435889/1000000)⟩, ⟨36, false, (108183/250000)⟩, ⟨37, true, (523079/1000000)⟩, ⟨236, true, (210881/1000000)⟩, ⟨36, true, (51159/200000)⟩, ⟨27, true, (65199/500000)⟩, ⟨346, false, (347971/1000000)⟩, ⟨367, true, (55897/500000)⟩, ⟨67, false, (238577/1000000)⟩, ⟨237, false, (128283/200000)⟩, ⟨26, true, (105753/1000000)⟩, ⟨67, true, (15549/100000)⟩, ⟨267, true, (56607/500000)⟩, ⟨378, true, (29813/250000)⟩, ⟨246, true, (28181/200000)⟩, ⟨678, true, (14941/100000)⟩, ⟨568, true, (249013/1000000)⟩, ⟨26, false, (5093/20000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 33, 39, 40, 46, 47, 49, 50, 53, 55, 56, 57, 58, 59, 61, 62, 63, 65, 66, 67, 68, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 122, 123, 124, 125, 126, 127, 128] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 106, [33, 87, 38], ⟨34, false, (687703/1000000)⟩⟩, ⟨.polynomial 45, [88, 9, 2], ⟨45, true, (43147/100000)⟩⟩, ⟨.polynomial 107, [89, 45, 2], ⟨47, true, (16149/40000)⟩⟩, ⟨.polynomial 130, [90, 65, 14], ⟨469, false, (481597/1000000)⟩⟩, ⟨.polynomial 46, [90, 21, 79], ⟨15, true, (429409/1000000)⟩⟩, ⟨.polynomial 88, [13, 9, 53], ⟨58, true, (640871/1000000)⟩⟩, ⟨.polynomial 47, [92, 26, 76], ⟨59, true, (395813/1000000)⟩⟩, ⟨.polynomial 48, [50, 11, 54], ⟨78, true, (545723/1000000)⟩⟩]
def state95 : List Endpoint := [⟨78, true, (545723/1000000)⟩, ⟨59, true, (395813/1000000)⟩, ⟨58, true, (640871/1000000)⟩, ⟨15, true, (429409/1000000)⟩, ⟨469, false, (481597/1000000)⟩, ⟨47, true, (16149/40000)⟩, ⟨45, true, (43147/100000)⟩, ⟨34, false, (687703/1000000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 140, [39, 54, 46], ⟨234, false, (623473/1000000)⟩⟩, ⟨.polynomial 49, [44, 93, 18], ⟨235, true, (524657/1000000)⟩⟩, ⟨.polynomial 109, [56, 54, 10], ⟨247, true, (204677/500000)⟩⟩, ⟨.polynomial 144, [0, 27, 87], ⟨249, true, (694931/1000000)⟩⟩, ⟨.polynomial 110, [19, 35, 87], ⟨125, true, (453799/1000000)⟩⟩, ⟨.polynomial 124, [20, 29, 83], ⟨259, true, (4953/12500)⟩⟩, ⟨.polynomial 145, [17, 19, 36], ⟨289, true, (576991/1000000)⟩⟩, ⟨.polynomial 111, [53, 95, 11], ⟨349, false, (92071/125000)⟩⟩]
def state96 : List Endpoint := [⟨349, false, (92071/125000)⟩, ⟨289, true, (576991/1000000)⟩, ⟨259, true, (4953/12500)⟩, ⟨125, true, (453799/1000000)⟩, ⟨249, true, (694931/1000000)⟩, ⟨247, true, (204677/500000)⟩, ⟨235, true, (524657/1000000)⟩, ⟨234, false, (623473/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 51, [35, 22, 92], ⟨349, true, (462881/1000000)⟩⟩, ⟨.polynomial 54, [31, 97, 38], ⟨139, true, (210867/500000)⟩⟩, ⟨.polynomial 112, [44, 95, 93], ⟨145, true, (286081/1000000)⟩⟩, ⟨.polynomial 55, [19, 95, 87], ⟨469, true, (68247/200000)⟩⟩, ⟨.polynomial 56, [38, 96, 87], ⟨489, true, (108359/250000)⟩⟩, ⟨.polynomial 57, [96, 93, 34], ⟨156, true, (13347/40000)⟩⟩, ⟨.polynomial 131, [0, 74, 91], ⟨568, false, (200051/500000)⟩⟩, ⟨.polynomial 58, [48, 93, 90], ⟨589, true, (373077/1000000)⟩⟩]
def state97 : List Endpoint := [⟨589, true, (373077/1000000)⟩, ⟨568, false, (200051/500000)⟩, ⟨156, true, (13347/40000)⟩, ⟨489, true, (108359/250000)⟩, ⟨469, true, (68247/200000)⟩, ⟨145, true, (286081/1000000)⟩, ⟨139, true, (210867/500000)⟩, ⟨349, true, (462881/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 59, [37, 93, 71], ⟨178, true, (78017/200000)⟩⟩, ⟨.polynomial 113, [94, 46, 47], ⟨189, true, (220037/500000)⟩⟩, ⟨.polynomial 114, [66, 75], ⟨27, false, (19853/62500)⟩⟩, ⟨.polynomial 132, [6, 23], ⟨468, true, (229387/1000000)⟩⟩, ⟨.polynomial 61, [23], ⟨13, true, (429409/1000000)⟩⟩, ⟨.polynomial 62, [10], ⟨134, false, (713919/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [94, 110, 41, 66, 24, 58, 6], ⟨568, true, (25387/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [95, 111, 42, 67, 23, 76, 98], ⟨678, true, (152549/1000000)⟩⟩]
def state98 : List Endpoint := [⟨678, true, (152549/1000000)⟩, ⟨568, true, (25387/100000)⟩, ⟨134, false, (713919/1000000)⟩, ⟨13, true, (429409/1000000)⟩, ⟨468, true, (229387/1000000)⟩, ⟨27, false, (19853/62500)⟩, ⟨189, true, (220037/500000)⟩, ⟨178, true, (78017/200000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [94, 12, 43, 119, 94], ⟨69, false, (80951/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [95, 13, 44, 120, 125, 21], ⟨246, true, (142517/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,1, false⟩, [96, 110, 54, 31, 5, 4, 88], ⟨137, false, (281077/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [97, 111, 55, 32, 64, 117, 62], ⟨378, true, (123503/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [97, 111, 53, 122, 78, 120, 48], ⟨267, true, (57107/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [98, 112, 54, 123, 35, 18], ⟨457, true, (20287/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [99, 113, 55, 124, 32, 112], ⟨578, true, (188701/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 1,8, true⟩, [100, 114, 56, 125, 63, 91], ⟨178, false, (268459/500000)⟩⟩]
def state99 : List Endpoint := [⟨178, false, (268459/500000)⟩, ⟨578, true, (188701/1000000)⟩, ⟨457, true, (20287/200000)⟩, ⟨267, true, (57107/500000)⟩, ⟨378, true, (123503/1000000)⟩, ⟨137, false, (281077/500000)⟩, ⟨246, true, (142517/1000000)⟩, ⟨69, false, (80951/200000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [100, 9, 44, 48, 133, 30, 125], ⟨236, true, (211647/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [99, 50, 125, 0, 78, 75, 127], ⟨67, true, (9829/62500)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,2, true⟩, [83, 81, 5, 1, 108, 15], ⟨26, false, (244403/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [99, 23, 48, 9, 128, 125, 70], ⟨368, true, (51649/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,3, true⟩, [100, 120, 60, 33, 137, 43, 108], ⟨37, false, (34823/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 123, 59, 55, 138, 137, 135], ⟨26, true, (106141/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,3, true⟩, [30, 122, 52, 65, 37, 103], ⟨237, false, (1593/2500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,6, true⟩, [43, 115, 123, 47, 134, 14], ⟨67, false, (115237/500000)⟩⟩]
def state100 : List Endpoint := [⟨67, false, (115237/500000)⟩, ⟨237, false, (1593/2500)⟩, ⟨26, true, (106141/1000000)⟩, ⟨37, false, (34823/50000)⟩, ⟨368, true, (51649/500000)⟩, ⟨26, false, (244403/1000000)⟩, ⟨67, true, (9829/62500)⟩, ⟨236, true, (211647/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨67, false, (115237/500000)⟩, ⟨237, false, (1593/2500)⟩, ⟨26, true, (106141/1000000)⟩, ⟨37, false, (34823/50000)⟩, ⟨368, true, (51649/500000)⟩, ⟨26, false, (244403/1000000)⟩, ⟨67, true, (9829/62500)⟩, ⟨178, false, (268459/500000)⟩, ⟨578, true, (188701/1000000)⟩, ⟨457, true, (20287/200000)⟩, ⟨267, true, (57107/500000)⟩, ⟨378, true, (123503/1000000)⟩, ⟨137, false, (281077/500000)⟩, ⟨246, true, (142517/1000000)⟩, ⟨678, true, (152549/1000000)⟩, ⟨568, true, (25387/100000)⟩, ⟨134, false, (713919/1000000)⟩, ⟨13, true, (429409/1000000)⟩, ⟨468, true, (229387/1000000)⟩, ⟨189, true, (220037/500000)⟩, ⟨178, true, (78017/200000)⟩, ⟨589, true, (373077/1000000)⟩, ⟨568, false, (200051/500000)⟩, ⟨156, true, (13347/40000)⟩, ⟨489, true, (108359/250000)⟩, ⟨469, true, (68247/200000)⟩, ⟨139, true, (210867/500000)⟩, ⟨349, true, (462881/1000000)⟩, ⟨349, false, (92071/125000)⟩, ⟨289, true, (576991/1000000)⟩, ⟨259, true, (4953/12500)⟩, ⟨125, true, (453799/1000000)⟩, ⟨59, true, (395813/1000000)⟩, ⟨15, true, (429409/1000000)⟩, ⟨45, true, (43147/100000)⟩, ⟨467, true, (31047/200000)⟩, ⟨234, true, (252839/1000000)⟩, ⟨268, true, (202121/1000000)⟩, ⟨68, true, (240823/1000000)⟩, ⟨269, true, (43717/200000)⟩, ⟨379, true, (109063/1000000)⟩, ⟨257, true, (110663/1000000)⟩, ⟨56, true, (30207/200000)⟩, ⟨356, true, (27597/125000)⟩, ⟨346, true, (115289/500000)⟩, ⟨69, true, (264393/1000000)⟩, ⟨167, true, (5907/40000)⟩, ⟨128, true, (15099/40000)⟩, ⟨478, true, (61859/250000)⟩, ⟨79, true, (209813/1000000)⟩, ⟨18, true, (396911/1000000)⟩, ⟨389, true, (156329/1000000)⟩, ⟨358, true, (113843/1000000)⟩, ⟨38, true, (18653/200000)⟩, ⟨123, true, (160829/500000)⟩, ⟨237, true, (435889/1000000)⟩, ⟨37, true, (523079/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (332547292603/500000000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 41, 43, 46, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 63, 66, 68, 72, 75, 76, 77, 78, 80, 82, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [60, 74, 83, 48, 44, 4, 87], ⟨367, true, (113111/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [60, 77, 16, 24, 58, 17, 90], ⟨346, false, (171187/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [61, 78, 17, 25, 23, 60], ⟨689, false, (139947/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [62, 23, 11, 85, 101, 100, 99], ⟨27, true, (131189/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,1, true⟩, [63, 24, 12, 86, 37, 54], ⟨17, true, (247247/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,1, true⟩, [64, 25, 13, 87, 36, 52], ⟨127, true, (256569/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,4, true⟩, [65, 26, 14, 88, 63, 22, 95], ⟨347, false, (430691/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 5,8, false⟩, [66, 27, 15, 89, 66], ⟨578, false, (85923/250000)⟩⟩]
def state101 : List Endpoint := [⟨578, false, (85923/250000)⟩, ⟨347, false, (430691/1000000)⟩, ⟨127, true, (256569/1000000)⟩, ⟨17, true, (247247/1000000)⟩, ⟨27, true, (131189/1000000)⟩, ⟨689, false, (139947/500000)⟩, ⟨346, false, (171187/500000)⟩, ⟨367, true, (113111/1000000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(1,8,7), 6, 0,3, false⟩, [15, 22, 84, 54, 25, 64, 61], ⟨36, true, (131609/500000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [16, 23, 85, 55, 63, 64, 101], ⟨236, true, (108679/500000)⟩⟩, ⟨.polynomial 115, [1, 52, 53], ⟨35, true, (635029/1000000)⟩⟩, ⟨.polynomial 64, [2, 17, 10], ⟨37, true, (533593/1000000)⟩⟩, ⟨.polynomial 64, [15, 18, 11], ⟨36, false, (85217/200000)⟩⟩, ⟨.polynomial 65, [4, 58, 100], ⟨39, true, (620611/1000000)⟩⟩, ⟨.polynomial 90, [108, 20, 49], ⟨47, true, (405499/1000000)⟩⟩, ⟨.polynomial 91, [0, 64, 98], ⟨49, true, (88539/125000)⟩⟩]
def state102 : List Endpoint := [⟨49, true, (88539/125000)⟩, ⟨47, true, (405499/1000000)⟩, ⟨39, true, (620611/1000000)⟩, ⟨36, false, (85217/200000)⟩, ⟨37, true, (533593/1000000)⟩, ⟨35, true, (635029/1000000)⟩, ⟨236, true, (108679/500000)⟩, ⟨36, true, (131609/500000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 91, [85, 1, 99], ⟨79, false, (340491/1000000)⟩⟩, ⟨.polynomial 67, [110, 12, 99], ⟨15, true, (433247/1000000)⟩⟩, ⟨.polynomial 92, [60, 56, 33], ⟨58, true, (20179/31250)⟩⟩, ⟨.polynomial 93, [25, 57, 33], ⟨78, true, (137659/250000)⟩⟩, ⟨.polynomial 69, [10, 111, 63], ⟨235, true, (265567/500000)⟩⟩, ⟨.polynomial 94, [11, 31, 20], ⟨237, true, (444683/1000000)⟩⟩, ⟨.polynomial 72, [35, 32, 57], ⟨247, true, (205983/500000)⟩⟩, ⟨.polynomial 146, [36, 62, 48], ⟨249, true, (702337/1000000)⟩⟩]
def state103 : List Endpoint := [⟨249, true, (702337/1000000)⟩, ⟨247, true, (205983/500000)⟩, ⟨237, true, (444683/1000000)⟩, ⟨235, true, (265567/500000)⟩, ⟨78, true, (137659/250000)⟩, ⟨58, true, (20179/31250)⟩, ⟨15, true, (433247/1000000)⟩, ⟨79, false, (340491/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 73, [65, 18, 106], ⟨125, true, (57529/125000)⟩⟩, ⟨.polynomial 95, [116, 62, 40], ⟨258, true, (548991/1000000)⟩⟩, ⟨.polynomial 96, [35, 110, 108], ⟨145, true, (57487/200000)⟩⟩, ⟨.polynomial 133, [35, 104, 101], ⟨589, true, (374701/1000000)⟩⟩, ⟨.polynomial 97, [74, 104, 42], ⟨178, true, (49153/125000)⟩⟩, ⟨.polynomial 6, [129, 117, 46, 8, 101], ⟨123, true, (334613/1000000)⟩⟩, ⟨.polynomial 143, [130, 81, 16, 122, 94], ⟨38, true, (96229/1000000)⟩⟩, ⟨.polynomial 7, [1, 83, 123, 119, 96], ⟨138, true, (8543/62500)⟩⟩]
def state104 : List Endpoint := [⟨138, true, (8543/62500)⟩, ⟨38, true, (96229/1000000)⟩, ⟨123, true, (334613/1000000)⟩, ⟨178, true, (49153/125000)⟩, ⟨589, true, (374701/1000000)⟩, ⟨145, true, (57487/200000)⟩, ⟨258, true, (548991/1000000)⟩, ⟨125, true, (57529/125000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨138, true, (8543/62500)⟩, ⟨38, true, (96229/1000000)⟩, ⟨123, true, (334613/1000000)⟩, ⟨178, true, (49153/125000)⟩, ⟨589, true, (374701/1000000)⟩, ⟨145, true, (57487/200000)⟩, ⟨258, true, (548991/1000000)⟩, ⟨125, true, (57529/125000)⟩, ⟨249, true, (702337/1000000)⟩, ⟨247, true, (205983/500000)⟩, ⟨237, true, (444683/1000000)⟩, ⟨78, true, (137659/250000)⟩, ⟨58, true, (20179/31250)⟩, ⟨15, true, (433247/1000000)⟩, ⟨79, false, (340491/1000000)⟩, ⟨49, true, (88539/125000)⟩, ⟨47, true, (405499/1000000)⟩, ⟨36, false, (85217/200000)⟩, ⟨37, true, (533593/1000000)⟩, ⟨35, true, (635029/1000000)⟩, ⟨236, true, (108679/500000)⟩, ⟨36, true, (131609/500000)⟩, ⟨578, false, (85923/250000)⟩, ⟨347, false, (430691/1000000)⟩, ⟨27, true, (131189/1000000)⟩, ⟨689, false, (139947/500000)⟩, ⟨346, false, (171187/500000)⟩, ⟨367, true, (113111/1000000)⟩, ⟨67, false, (115237/500000)⟩, ⟨237, false, (1593/2500)⟩, ⟨26, true, (106141/1000000)⟩, ⟨368, true, (51649/500000)⟩, ⟨26, false, (244403/1000000)⟩, ⟨67, true, (9829/62500)⟩, ⟨267, true, (57107/500000)⟩, ⟨378, true, (123503/1000000)⟩, ⟨137, false, (281077/500000)⟩, ⟨678, true, (152549/1000000)⟩, ⟨568, true, (25387/100000)⟩, ⟨134, false, (713919/1000000)⟩, ⟨13, true, (429409/1000000)⟩, ⟨468, true, (229387/1000000)⟩, ⟨189, true, (220037/500000)⟩, ⟨568, false, (200051/500000)⟩, ⟨156, true, (13347/40000)⟩, ⟨489, true, (108359/250000)⟩, ⟨469, true, (68247/200000)⟩, ⟨139, true, (210867/500000)⟩, ⟨349, true, (462881/1000000)⟩, ⟨349, false, (92071/125000)⟩, ⟨289, true, (576991/1000000)⟩, ⟨259, true, (4953/12500)⟩, ⟨59, true, (395813/1000000)⟩, ⟨45, true, (43147/100000)⟩, ⟨234, true, (252839/1000000)⟩, ⟨379, true, (109063/1000000)⟩, ⟨56, true, (30207/200000)⟩, ⟨128, true, (15099/40000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 42, 43, 44, 46, 47, 48, 49, 50, 51, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 66, 68, 72, 74, 79, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 80, [89, 0, 88, 87, 39], ⟨358, true, (22887/200000)⟩⟩, ⟨.polynomial 116, [89, 87, 49, 32, 27], ⟨389, true, (82459/500000)⟩⟩, ⟨.polynomial 117, [96, 47, 17, 90, 51], ⟨48, true, (264369/1000000)⟩⟩, ⟨.polynomial 9, [57, 48, 11, 91, 52], ⟨248, true, (237461/1000000)⟩⟩, ⟨.polynomial 98, [57, 85, 96, 9, 71], ⟨457, true, (50813/500000)⟩⟩, ⟨.polynomial 12, [97, 85, 17, 86, 72], ⟨578, true, (189387/1000000)⟩⟩, ⟨.polynomial 99, [46, 86, 19, 6, 67], ⟨18, true, (408501/1000000)⟩⟩, ⟨.polynomial 118, [14, 10, 64, 88, 65], ⟨127, true, (261351/1000000)⟩⟩]
def state105 : List Endpoint := [⟨127, true, (261351/1000000)⟩, ⟨18, true, (408501/1000000)⟩, ⟨578, true, (189387/1000000)⟩, ⟨457, true, (50813/500000)⟩, ⟨248, true, (237461/1000000)⟩, ⟨48, true, (264369/1000000)⟩, ⟨389, true, (82459/500000)⟩, ⟨358, true, (22887/200000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 134, [39, 54, 94, 49, 34], ⟨689, true, (165263/1000000)⟩⟩, ⟨.polynomial 135, [53, 0, 86, 84, 52], ⟨169, true, (50669/250000)⟩⟩, ⟨.polynomial 101, [28, 92, 26, 65, 33], ⟨79, true, (217903/1000000)⟩⟩, ⟨.polynomial 101, [29, 93, 27, 66, 25], ⟨347, true, (68907/250000)⟩⟩, ⟨.polynomial 102, [28, 85, 23, 94, 26], ⟨478, true, (261153/1000000)⟩⟩, ⟨.polynomial 126, [105, 16, 24, 94, 35], ⟨17, true, (1277/5000)⟩⟩, ⟨.polynomial 119, [24, 96, 23, 69, 37], ⟨279, true, (100171/500000)⟩⟩, ⟨.polynomial 104, [22, 16, 95, 113, 21, 55, 86], ⟨128, true, (197013/500000)⟩⟩]
def state106 : List Endpoint := [⟨128, true, (197013/500000)⟩, ⟨279, true, (100171/500000)⟩, ⟨17, true, (1277/5000)⟩, ⟨478, true, (261153/1000000)⟩, ⟨347, true, (68907/250000)⟩, ⟨79, true, (217903/1000000)⟩, ⟨169, true, (50669/250000)⟩, ⟨689, true, (165263/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 128, [91, 35, 47, 29, 16, 72, 82], ⟨136, true, (4439/31250)⟩⟩, ⟨.polynomial 105, [54, 30, 20, 73, 92, 109, 83], ⟨167, true, (153091/1000000)⟩⟩, ⟨.polynomial 85, [105, 48, 31, 38, 58, 108, 89], ⟨126, true, (118793/500000)⟩⟩, ⟨.polynomial 129, [75, 66, 96, 59, 71, 2, 80], ⟨69, true, (274133/1000000)⟩⟩, ⟨.polynomial 86, [17, 106, 65, 41, 35, 51, 85], ⟨346, true, (120893/500000)⟩⟩, ⟨.polynomial 136, [33, 107, 25, 42, 73, 52, 86], ⟨356, true, (227777/1000000)⟩⟩, ⟨.polynomial 121, [118, 68, 112, 37, 52, 107, 84], ⟨56, true, (38539/250000)⟩⟩, ⟨.polynomial 33, [119, 105, 115, 31, 47, 108, 91], ⟨257, true, (4467/40000)⟩⟩]
def state107 : List Endpoint := [⟨257, true, (4467/40000)⟩, ⟨56, true, (38539/250000)⟩, ⟨356, true, (227777/1000000)⟩, ⟨346, true, (120893/500000)⟩, ⟨69, true, (274133/1000000)⟩, ⟨126, true, (118793/500000)⟩, ⟨167, true, (153091/1000000)⟩, ⟨136, true, (4439/31250)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 137, [59, 103, 97, 111, 22, 105, 82], ⟨379, true, (110507/1000000)⟩⟩, ⟨.polynomial 141, [115, 67, 102, 9, 76, 100, 83], ⟨269, true, (113519/500000)⟩⟩, ⟨.polynomial 138, [66, 63, 12, 57, 44, 101, 62], ⟨68, true, (62933/250000)⟩⟩, ⟨.polynomial 142, [29, 64, 19, 58, 37, 102, 63], ⟨268, true, (26549/125000)⟩⟩, ⟨.polynomial 39, [116, 2, 24, 114, 119, 74, 53], ⟨234, true, (6693/25000)⟩⟩, ⟨.polynomial 147, [126, 20, 122, 79, 59, 74, 94], ⟨246, true, (36031/250000)⟩⟩, ⟨.polynomial 139, [83, 21, 7, 75, 123, 34, 95], ⟨456, true, (9871/50000)⟩⟩, ⟨.polynomial 122, [124, 104, 64, 76, 47, 22, 96], ⟨467, true, (164157/1000000)⟩⟩]
def state108 : List Endpoint := [⟨467, true, (164157/1000000)⟩, ⟨456, true, (9871/50000)⟩, ⟨246, true, (36031/250000)⟩, ⟨234, true, (6693/25000)⟩, ⟨268, true, (26549/125000)⟩, ⟨68, true, (62933/250000)⟩, ⟨269, true, (113519/500000)⟩, ⟨379, true, (110507/1000000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨467, true, (164157/1000000)⟩, ⟨456, true, (9871/50000)⟩, ⟨246, true, (36031/250000)⟩, ⟨234, true, (6693/25000)⟩, ⟨268, true, (26549/125000)⟩, ⟨68, true, (62933/250000)⟩, ⟨269, true, (113519/500000)⟩, ⟨379, true, (110507/1000000)⟩, ⟨257, true, (4467/40000)⟩, ⟨56, true, (38539/250000)⟩, ⟨356, true, (227777/1000000)⟩, ⟨346, true, (120893/500000)⟩, ⟨69, true, (274133/1000000)⟩, ⟨126, true, (118793/500000)⟩, ⟨167, true, (153091/1000000)⟩, ⟨136, true, (4439/31250)⟩, ⟨128, true, (197013/500000)⟩, ⟨279, true, (100171/500000)⟩, ⟨17, true, (1277/5000)⟩, ⟨478, true, (261153/1000000)⟩, ⟨347, true, (68907/250000)⟩, ⟨79, true, (217903/1000000)⟩, ⟨169, true, (50669/250000)⟩, ⟨689, true, (165263/1000000)⟩, ⟨127, true, (261351/1000000)⟩, ⟨18, true, (408501/1000000)⟩, ⟨578, true, (189387/1000000)⟩, ⟨457, true, (50813/500000)⟩, ⟨389, true, (82459/500000)⟩, ⟨358, true, (22887/200000)⟩, ⟨38, true, (96229/1000000)⟩, ⟨123, true, (334613/1000000)⟩, ⟨237, true, (444683/1000000)⟩, ⟨36, false, (85217/200000)⟩, ⟨37, true, (533593/1000000)⟩, ⟨236, true, (108679/500000)⟩, ⟨36, true, (131609/500000)⟩, ⟨27, true, (131189/1000000)⟩, ⟨346, false, (171187/500000)⟩, ⟨367, true, (113111/1000000)⟩, ⟨67, false, (115237/500000)⟩, ⟨237, false, (1593/2500)⟩, ⟨26, true, (106141/1000000)⟩, ⟨26, false, (244403/1000000)⟩, ⟨67, true, (9829/62500)⟩, ⟨267, true, (57107/500000)⟩, ⟨378, true, (123503/1000000)⟩, ⟨678, true, (152549/1000000)⟩, ⟨568, true, (25387/100000)⟩, ⟨156, true, (13347/40000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 33, 34, 42, 49, 50, 52, 53, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 69, 70, 76, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.polynomial 106, [33, 83, 38], ⟨34, false, (675459/1000000)⟩⟩, ⟨.polynomial 45, [84, 10, 2], ⟨45, true, (13893/31250)⟩⟩, ⟨.polynomial 107, [85, 46, 2], ⟨47, true, (414421/1000000)⟩⟩, ⟨.polynomial 130, [86, 63, 15], ⟨469, false, (471857/1000000)⟩⟩, ⟨.polynomial 148, [64, 25, 77], ⟨47, false, (528087/1000000)⟩⟩, ⟨.polynomial 46, [87, 23, 77], ⟨15, true, (2207/5000)⟩⟩, ⟨.polynomial 88, [15, 11, 54], ⟨58, true, (329879/500000)⟩⟩, ⟨.polynomial 47, [89, 28, 75], ⟨59, true, (403903/1000000)⟩⟩]
def state109 : List Endpoint := [⟨59, true, (403903/1000000)⟩, ⟨58, true, (329879/500000)⟩, ⟨15, true, (2207/5000)⟩, ⟨47, false, (528087/1000000)⟩, ⟨469, false, (471857/1000000)⟩, ⟨47, true, (414421/1000000)⟩, ⟨45, true, (13893/31250)⟩, ⟨34, false, (675459/1000000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 48, [52, 13, 55], ⟨78, true, (112309/200000)⟩⟩, ⟨.polynomial 49, [44, 89, 19], ⟨235, true, (107627/200000)⟩⟩, ⟨.polynomial 109, [12, 55, 10], ⟨247, true, (84499/200000)⟩⟩, ⟨.polynomial 144, [0, 28, 84], ⟨249, true, (715837/1000000)⟩⟩, ⟨.polynomial 110, [20, 36, 84], ⟨125, true, (233013/500000)⟩⟩, ⟨.polynomial 124, [21, 30, 81], ⟨259, true, (405017/1000000)⟩⟩, ⟨.polynomial 111, [52, 91, 10], ⟨349, false, (721231/1000000)⟩⟩, ⟨.polynomial 51, [35, 22, 88], ⟨349, true, (95827/200000)⟩⟩]
def state110 : List Endpoint := [⟨349, true, (95827/200000)⟩, ⟨349, false, (721231/1000000)⟩, ⟨259, true, (405017/1000000)⟩, ⟨125, true, (233013/500000)⟩, ⟨249, true, (715837/1000000)⟩, ⟨247, true, (84499/200000)⟩, ⟨235, true, (107627/200000)⟩, ⟨78, true, (112309/200000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 149, [26, 31, 65], ⟨135, true, (1407/2000)⟩⟩, ⟨.polynomial 54, [32, 94, 39], ⟨139, true, (109431/250000)⟩⟩, ⟨.polynomial 112, [45, 92, 90], ⟨145, true, (143813/500000)⟩⟩, ⟨.polynomial 55, [19, 92, 85], ⟨469, true, (350157/1000000)⟩⟩, ⟨.polynomial 56, [39, 93, 85], ⟨489, true, (447153/1000000)⟩⟩, ⟨.polynomial 57, [93, 91, 35], ⟨156, true, (339091/1000000)⟩⟩, ⟨.polynomial 131, [0, 72, 89], ⟨568, false, (197343/500000)⟩⟩, ⟨.polynomial 58, [49, 91, 88], ⟨589, true, (375387/1000000)⟩⟩]
def state111 : List Endpoint := [⟨589, true, (375387/1000000)⟩, ⟨568, false, (197343/500000)⟩, ⟨156, true, (339091/1000000)⟩, ⟨489, true, (447153/1000000)⟩, ⟨469, true, (350157/1000000)⟩, ⟨145, true, (143813/500000)⟩, ⟨139, true, (109431/250000)⟩, ⟨135, true, (1407/2000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 59, [38, 91, 71], ⟨178, true, (4983/12500)⟩⟩, ⟨.polynomial 113, [92, 47, 48], ⟨189, true, (460939/1000000)⟩⟩, ⟨.polynomial 114, [66, 69], ⟨27, false, (302821/1000000)⟩⟩, ⟨.polynomial 132, [6, 23], ⟨468, true, (30113/125000)⟩⟩, ⟨.polynomial 61, [22], ⟨13, true, (2207/5000)⟩⟩, ⟨.polynomial 62, [10], ⟨134, false, (356187/500000)⟩⟩, ⟨.polynomial 63, [13], ⟨345, false, (593/2000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [93, 108, 43, 67, 24, 60, 7], ⟨568, true, (259413/1000000)⟩⟩]
def state112 : List Endpoint := [⟨568, true, (259413/1000000)⟩, ⟨345, false, (593/2000)⟩, ⟨134, false, (356187/500000)⟩, ⟨13, true, (2207/5000)⟩, ⟨468, true, (30113/125000)⟩, ⟨27, false, (302821/1000000)⟩, ⟨189, true, (460939/1000000)⟩, ⟨178, true, (4983/12500)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [94, 109, 44, 68, 23, 78, 97], ⟨678, true, (156061/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,5, false⟩, [93, 13, 45, 116, 94, 25], ⟨56, false, (4387/15625)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [94, 14, 46, 117, 94], ⟨69, false, (395833/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [95, 15, 47, 118, 121, 23], ⟨246, true, (146547/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,1, false⟩, [96, 16, 48, 119, 7, 6, 88], ⟨136, false, (112623/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,1, false⟩, [97, 110, 58, 34, 8, 7, 89], ⟨137, false, (559551/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [97, 110, 56, 120, 80, 118, 51], ⟨267, true, (3603/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [98, 111, 57, 121, 37, 20], ⟨457, true, (51753/500000)⟩⟩]
def state113 : List Endpoint := [⟨457, true, (51753/500000)⟩, ⟨267, true, (3603/31250)⟩, ⟨137, false, (559551/1000000)⟩, ⟨136, false, (112623/500000)⟩, ⟨246, true, (146547/1000000)⟩, ⟨69, false, (395833/1000000)⟩, ⟨56, false, (4387/15625)⟩, ⟨678, true, (156061/1000000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def kept114 : List Endpoint := [⟨457, true, (51753/500000)⟩, ⟨267, true, (3603/31250)⟩, ⟨137, false, (559551/1000000)⟩, ⟨136, false, (112623/500000)⟩, ⟨246, true, (146547/1000000)⟩, ⟨69, false, (395833/1000000)⟩, ⟨56, false, (4387/15625)⟩, ⟨678, true, (156061/1000000)⟩, ⟨568, true, (259413/1000000)⟩, ⟨345, false, (593/2000)⟩, ⟨134, false, (356187/500000)⟩, ⟨13, true, (2207/5000)⟩, ⟨468, true, (30113/125000)⟩, ⟨27, false, (302821/1000000)⟩, ⟨189, true, (460939/1000000)⟩, ⟨178, true, (4983/12500)⟩, ⟨568, false, (197343/500000)⟩, ⟨156, true, (339091/1000000)⟩, ⟨489, true, (447153/1000000)⟩, ⟨469, true, (350157/1000000)⟩, ⟨139, true, (109431/250000)⟩, ⟨349, true, (95827/200000)⟩, ⟨349, false, (721231/1000000)⟩, ⟨259, true, (405017/1000000)⟩, ⟨125, true, (233013/500000)⟩, ⟨247, true, (84499/200000)⟩, ⟨235, true, (107627/200000)⟩, ⟨59, true, (403903/1000000)⟩, ⟨58, true, (329879/500000)⟩, ⟨15, true, (2207/5000)⟩, ⟨47, false, (528087/1000000)⟩, ⟨45, true, (13893/31250)⟩, ⟨34, false, (675459/1000000)⟩, ⟨467, true, (164157/1000000)⟩, ⟨234, true, (6693/25000)⟩, ⟨268, true, (26549/125000)⟩, ⟨68, true, (62933/250000)⟩, ⟨269, true, (113519/500000)⟩, ⟨379, true, (110507/1000000)⟩, ⟨257, true, (4467/40000)⟩, ⟨56, true, (38539/250000)⟩, ⟨356, true, (227777/1000000)⟩, ⟨346, true, (120893/500000)⟩, ⟨69, true, (274133/1000000)⟩, ⟨167, true, (153091/1000000)⟩, ⟨136, true, (4439/31250)⟩, ⟨128, true, (197013/500000)⟩, ⟨279, true, (100171/500000)⟩, ⟨17, true, (1277/5000)⟩, ⟨478, true, (261153/1000000)⟩, ⟨79, true, (217903/1000000)⟩, ⟨18, true, (408501/1000000)⟩, ⟨389, true, (82459/500000)⟩, ⟨358, true, (22887/200000)⟩, ⟨38, true, (96229/1000000)⟩, ⟨123, true, (334613/1000000)⟩, ⟨237, true, (444683/1000000)⟩, ⟨37, true, (533593/1000000)⟩, ⟨27, true, (131189/1000000)⟩, ⟨367, true, (113111/1000000)⟩, ⟨237, false, (1593/2500)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨489, false, (341912054331/500000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨39, false, (10294815419/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨23, false, (3394111077/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked114 : references state113 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 38, 39, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 61, 65, 68, 69, 70, 71, 72, 74, 77, 79, 81, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept114 := by decide +kernel

def steps114 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [69, 80, 48, 90, 28, 79], ⟨578, true, (191371/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 1,8, true⟩, [70, 81, 49, 91, 52, 62], ⟨178, false, (535279/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [70, 10, 38, 42, 97, 28, 91], ⟨236, true, (110447/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [69, 44, 91, 0, 61, 60, 93], ⟨67, true, (31831/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,2, true⟩, [64, 63, 5, 1, 77, 17], ⟨26, false, (233579/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [69, 24, 42, 9, 94, 91, 57], ⟨368, true, (52513/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,3, true⟩, [70, 87, 53, 31, 101, 38, 77], ⟨37, false, (692457/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 90, 52, 49, 102, 101, 99], ⟨26, true, (106561/1000000)⟩⟩]
def state114 : List Endpoint := [⟨26, true, (106561/1000000)⟩, ⟨37, false, (692457/1000000)⟩, ⟨368, true, (52513/500000)⟩, ⟨26, false, (233579/1000000)⟩, ⟨67, true, (31831/200000)⟩, ⟨236, true, (110447/500000)⟩, ⟨178, false, (535279/1000000)⟩, ⟨578, true, (191371/1000000)⟩] ++ kept114
theorem checked114 : replayWithCorners facts clauses kept114 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [70, 82, 89, 57, 50, 2, 93], ⟨367, true, (11487/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [70, 84, 17, 26, 18, 19, 95], ⟨346, false, (167641/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,5, true⟩, [71, 85, 18, 27, 73, 63], ⟨356, false, (11579/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,1, true⟩, [72, 26, 10, 91, 40, 62], ⟨17, true, (32347/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,1, true⟩, [73, 27, 11, 92, 36, 58], ⟨127, true, (269021/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,4, true⟩, [74, 28, 12, 93, 22, 23, 99], ⟨347, false, (421263/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 5,8, false⟩, [75, 29, 13, 94, 75], ⟨578, false, (335137/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 0,3, false⟩, [13, 22, 90, 59, 26, 72, 69], ⟨36, true, (68213/250000)⟩⟩]
def state115 : List Endpoint := [⟨36, true, (68213/250000)⟩, ⟨578, false, (335137/1000000)⟩, ⟨347, false, (421263/1000000)⟩, ⟨127, true, (269021/1000000)⟩, ⟨17, true, (32347/125000)⟩, ⟨356, false, (11579/31250)⟩, ⟨346, false, (167641/500000)⟩, ⟨367, true, (11487/100000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [14, 23, 91, 60, 71, 72, 105], ⟨236, true, (7017/31250)⟩⟩, ⟨.polynomial 115, [1, 57, 58], ⟨35, true, (130957/200000)⟩⟩, ⟨.polynomial 64, [2, 14, 9], ⟨37, true, (546877/1000000)⟩⟩, ⟨.polynomial 64, [12, 15, 10], ⟨36, false, (6538/15625)⟩⟩, ⟨.polynomial 65, [4, 63, 105], ⟨39, true, (127997/200000)⟩⟩, ⟨.polynomial 90, [112, 17, 54], ⟨47, true, (52039/125000)⟩⟩, ⟨.polynomial 91, [0, 72, 103], ⟨49, true, (145443/200000)⟩⟩, ⟨.polynomial 91, [93, 1, 104], ⟨79, false, (164839/500000)⟩⟩]
def state116 : List Endpoint := [⟨79, false, (164839/500000)⟩, ⟨49, true, (145443/200000)⟩, ⟨47, true, (52039/125000)⟩, ⟨39, true, (127997/200000)⟩, ⟨36, false, (6538/15625)⟩, ⟨37, true, (546877/1000000)⟩, ⟨35, true, (130957/200000)⟩, ⟨236, true, (7017/31250)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def kept117 : List Endpoint := [⟨79, false, (164839/500000)⟩, ⟨49, true, (145443/200000)⟩, ⟨47, true, (52039/125000)⟩, ⟨39, true, (127997/200000)⟩, ⟨36, false, (6538/15625)⟩, ⟨37, true, (546877/1000000)⟩, ⟨35, true, (130957/200000)⟩, ⟨236, true, (7017/31250)⟩, ⟨36, true, (68213/250000)⟩, ⟨578, false, (335137/1000000)⟩, ⟨347, false, (421263/1000000)⟩, ⟨127, true, (269021/1000000)⟩, ⟨17, true, (32347/125000)⟩, ⟨356, false, (11579/31250)⟩, ⟨346, false, (167641/500000)⟩, ⟨26, true, (106561/1000000)⟩, ⟨368, true, (52513/500000)⟩, ⟨26, false, (233579/1000000)⟩, ⟨67, true, (31831/200000)⟩, ⟨578, true, (191371/1000000)⟩, ⟨457, true, (51753/500000)⟩, ⟨267, true, (3603/31250)⟩, ⟨137, false, (559551/1000000)⟩, ⟨136, false, (112623/500000)⟩, ⟨69, false, (395833/1000000)⟩, ⟨56, false, (4387/15625)⟩, ⟨678, true, (156061/1000000)⟩, ⟨568, true, (259413/1000000)⟩, ⟨134, false, (356187/500000)⟩, ⟨13, true, (2207/5000)⟩, ⟨468, true, (30113/125000)⟩, ⟨189, true, (460939/1000000)⟩, ⟨568, false, (197343/500000)⟩, ⟨156, true, (339091/1000000)⟩, ⟨489, true, (447153/1000000)⟩, ⟨469, true, (350157/1000000)⟩, ⟨139, true, (109431/250000)⟩, ⟨349, true, (95827/200000)⟩, ⟨349, false, (721231/1000000)⟩, ⟨259, true, (405017/1000000)⟩, ⟨59, true, (403903/1000000)⟩, ⟨47, false, (528087/1000000)⟩, ⟨45, true, (13893/31250)⟩, ⟨234, true, (6693/25000)⟩, ⟨268, true, (26549/125000)⟩, ⟨68, true, (62933/250000)⟩, ⟨379, true, (110507/1000000)⟩, ⟨257, true, (4467/40000)⟩, ⟨56, true, (38539/250000)⟩, ⟨356, true, (227777/1000000)⟩, ⟨167, true, (153091/1000000)⟩, ⟨136, true, (4439/31250)⟩, ⟨389, true, (82459/500000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨239, false, (187717/250000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked117 : references state116 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 47, 51, 54, 55, 58, 59, 60, 62, 63, 64, 65, 68, 69, 76, 85, 87, 88, 89, 91, 92, 93, 94, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119] = some kept117 := by decide +kernel

def steps117 : List Step := [⟨.polynomial 67, [78, 12, 68], ⟨15, true, (55597/125000)⟩⟩, ⟨.polynomial 92, [49, 46, 28], ⟨58, true, (665301/1000000)⟩⟩, ⟨.polynomial 93, [20, 47, 28], ⟨78, true, (141737/250000)⟩⟩, ⟨.polynomial 73, [50, 14, 71], ⟨125, true, (14803/31250)⟩⟩, ⟨.polynomial 95, [80, 48, 31], ⟨258, true, (112961/200000)⟩⟩, ⟨.polynomial 150, [54, 56, 38], ⟨135, true, (177229/250000)⟩⟩, ⟨.polynomial 96, [26, 76, 74], ⟨145, true, (144753/500000)⟩⟩, ⟨.polynomial 133, [26, 71, 69], ⟨589, true, (377371/1000000)⟩⟩]
def state117 : List Endpoint := [⟨589, true, (377371/1000000)⟩, ⟨145, true, (144753/500000)⟩, ⟨135, true, (177229/250000)⟩, ⟨258, true, (112961/200000)⟩, ⟨125, true, (14803/31250)⟩, ⟨78, true, (141737/250000)⟩, ⟨58, true, (665301/1000000)⟩, ⟨15, true, (55597/125000)⟩] ++ kept117
theorem checked117 : replayWithCorners facts clauses kept117 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 97, [58, 71, 34], ⟨178, true, (50269/125000)⟩⟩, ⟨.polynomial 143, [91, 61, 12, 86, 65], ⟨38, true, (24923/250000)⟩⟩, ⟨.polynomial 151, [39, 26, 0, 61, 14], ⟨138, true, (72317/500000)⟩⟩, ⟨.polynomial 80, [86, 0, 85, 5, 39], ⟨358, true, (118031/1000000)⟩⟩, ⟨.polynomial 152, [93, 49, 13, 55, 67], ⟨34, true, (15509/50000)⟩⟩, ⟨.polynomial 117, [0, 47, 14, 87, 51], ⟨48, true, (143039/500000)⟩⟩, ⟨.polynomial 98, [56, 82, 92, 7, 73], ⟨457, true, (103771/1000000)⟩⟩, ⟨.polynomial 153, [44, 48, 14, 66, 69], ⟨16, true, (60851/250000)⟩⟩]
def state118 : List Endpoint := [⟨16, true, (60851/250000)⟩, ⟨457, true, (103771/1000000)⟩, ⟨48, true, (143039/500000)⟩, ⟨34, true, (15509/50000)⟩, ⟨358, true, (118031/1000000)⟩, ⟨138, true, (72317/500000)⟩, ⟨38, true, (24923/250000)⟩, ⟨178, true, (50269/125000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.polynomial 99, [45, 83, 15, 5, 70], ⟨18, true, (21193/50000)⟩⟩, ⟨.polynomial 154, [25, 82, 65, 90, 41], ⟨356, true, (28567/125000)⟩⟩, ⟨.polynomial 134, [34, 53, 91, 48, 32], ⟨689, true, (176507/1000000)⟩⟩, ⟨.polynomial 155, [42, 51, 1, 82, 52], ⟨368, false, (199497/1000000)⟩⟩, ⟨.polynomial 135, [53, 1, 85, 83, 52], ⟨169, true, (43477/200000)⟩⟩, ⟨.polynomial 101, [26, 90, 23, 67, 31], ⟨79, true, (229939/1000000)⟩⟩, ⟨.polynomial 102, [24, 84, 19, 91, 22], ⟨478, true, (277371/1000000)⟩⟩, ⟨.polynomial 126, [101, 14, 20, 91, 32], ⟨17, true, (268923/1000000)⟩⟩]
def state119 : List Endpoint := [⟨17, true, (268923/1000000)⟩, ⟨478, true, (277371/1000000)⟩, ⟨79, true, (229939/1000000)⟩, ⟨169, true, (43477/200000)⟩, ⟨368, false, (199497/1000000)⟩, ⟨689, true, (176507/1000000)⟩, ⟨356, true, (28567/125000)⟩, ⟨18, true, (21193/50000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def kept120 : List Endpoint := [⟨17, true, (268923/1000000)⟩, ⟨478, true, (277371/1000000)⟩, ⟨79, true, (229939/1000000)⟩, ⟨169, true, (43477/200000)⟩, ⟨368, false, (199497/1000000)⟩, ⟨689, true, (176507/1000000)⟩, ⟨18, true, (21193/50000)⟩, ⟨16, true, (60851/250000)⟩, ⟨457, true, (103771/1000000)⟩, ⟨48, true, (143039/500000)⟩, ⟨358, true, (118031/1000000)⟩, ⟨138, true, (72317/500000)⟩, ⟨38, true, (24923/250000)⟩, ⟨589, true, (377371/1000000)⟩, ⟨258, true, (112961/200000)⟩, ⟨125, true, (14803/31250)⟩, ⟨78, true, (141737/250000)⟩, ⟨58, true, (665301/1000000)⟩, ⟨15, true, (55597/125000)⟩, ⟨49, true, (145443/200000)⟩, ⟨47, true, (52039/125000)⟩, ⟨37, true, (546877/1000000)⟩, ⟨35, true, (130957/200000)⟩, ⟨236, true, (7017/31250)⟩, ⟨36, true, (68213/250000)⟩, ⟨356, false, (11579/31250)⟩, ⟨26, true, (106561/1000000)⟩, ⟨368, true, (52513/500000)⟩, ⟨26, false, (233579/1000000)⟩, ⟨67, true, (31831/200000)⟩, ⟨267, true, (3603/31250)⟩, ⟨137, false, (559551/1000000)⟩, ⟨136, false, (112623/500000)⟩, ⟨56, false, (4387/15625)⟩, ⟨678, true, (156061/1000000)⟩, ⟨568, true, (259413/1000000)⟩, ⟨13, true, (2207/5000)⟩, ⟨189, true, (460939/1000000)⟩, ⟨156, true, (339091/1000000)⟩, ⟨489, true, (447153/1000000)⟩, ⟨469, true, (350157/1000000)⟩, ⟨139, true, (109431/250000)⟩, ⟨259, true, (405017/1000000)⟩, ⟨59, true, (403903/1000000)⟩, ⟨47, false, (528087/1000000)⟩, ⟨45, true, (13893/31250)⟩, ⟨56, true, (38539/250000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨135, false, (109311/125000)⟩, ⟨249, false, (43819/50000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked120 : references state119 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16, 19, 20, 21, 22, 23, 25, 26, 29, 30, 31, 32, 37, 39, 40, 41, 42, 45, 46, 47, 49, 50, 51, 53, 55, 57, 58, 59, 60, 63, 64, 65, 66, 72, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 102, 103, 104, 106] = some kept120 := by decide +kernel

def steps120 : List Step := [⟨.polynomial 104, [15, 12, 60, 72, 14, 36, 54], ⟨128, true, (412893/1000000)⟩⟩, ⟨.polynomial 128, [57, 23, 28, 19, 12, 47, 52], ⟨136, true, (74133/500000)⟩⟩, ⟨.polynomial 129, [48, 43, 60, 38, 45, 0, 50], ⟨69, true, (71617/250000)⟩⟩, ⟨.polynomial 86, [12, 69, 42, 27, 22, 30, 53], ⟨346, true, (256791/1000000)⟩⟩, ⟨.polynomial 136, [21, 70, 17, 28, 47, 31, 54], ⟨356, true, (59139/250000)⟩⟩, ⟨.polynomial 156, [21, 71, 60, 29, 7, 32, 55], ⟨367, true, (3647/31250)⟩⟩, ⟨.polynomial 121, [77, 46, 74, 25, 32, 71, 55], ⟨56, true, (157977/1000000)⟩⟩, ⟨.polynomial 157, [58, 39, 29, 63, 17, 14, 45], ⟨38, false, (317689/1000000)⟩⟩]
def state120 : List Endpoint := [⟨38, false, (317689/1000000)⟩, ⟨56, true, (157977/1000000)⟩, ⟨367, true, (3647/31250)⟩, ⟨356, true, (59139/250000)⟩, ⟨346, true, (256791/1000000)⟩, ⟨69, true, (71617/250000)⟩, ⟨136, true, (74133/500000)⟩, ⟨128, true, (412893/1000000)⟩] ++ kept120
theorem checked120 : replayWithCorners facts clauses kept120 steps120 = some state120 := by
  decide +kernel

def steps121 : List Step := [⟨.polynomial 141, [76, 45, 66, 7, 50, 64, 55], ⟨269, true, (236739/1000000)⟩⟩, ⟨.polynomial 138, [45, 43, 9, 36, 30, 65, 40], ⟨68, true, (264477/1000000)⟩⟩, ⟨.polynomial 139, [55, 15, 3, 49, 80, 23, 60], ⟨456, true, (52561/250000)⟩⟩, ⟨.polynomial 122, [81, 66, 40, 50, 31, 16, 61], ⟨467, true, (87483/500000)⟩⟩, ⟨.polynomial 158, [19, 67, 41, 49, 12, 17, 62], ⟨167, true, (163743/1000000)⟩⟩, ⟨.polynomial 159, [41, 46, 81], ⟨25, false, (421347/1000000)⟩⟩, ⟨.polynomial 123, [38, 7, 9], ⟨35, true, (133477/200000)⟩⟩, ⟨.polynomial 160, [39, 12, 81], ⟨39, true, (4077/6250)⟩⟩]
def state121 : List Endpoint := [⟨39, true, (4077/6250)⟩, ⟨35, true, (133477/200000)⟩, ⟨25, false, (421347/1000000)⟩, ⟨167, true, (163743/1000000)⟩, ⟨467, true, (87483/500000)⟩, ⟨456, true, (52561/250000)⟩, ⟨68, true, (264477/1000000)⟩, ⟨269, true, (236739/1000000)⟩] ++ state120
theorem checked121 : replayWithCorners facts clauses state120 steps121 = some state121 := by
  decide +kernel

def kept122 : List Endpoint := [⟨39, true, (4077/6250)⟩, ⟨35, true, (133477/200000)⟩, ⟨25, false, (421347/1000000)⟩, ⟨167, true, (163743/1000000)⟩, ⟨467, true, (87483/500000)⟩, ⟨456, true, (52561/250000)⟩, ⟨68, true, (264477/1000000)⟩, ⟨269, true, (236739/1000000)⟩, ⟨38, false, (317689/1000000)⟩, ⟨56, true, (157977/1000000)⟩, ⟨367, true, (3647/31250)⟩, ⟨356, true, (59139/250000)⟩, ⟨346, true, (256791/1000000)⟩, ⟨69, true, (71617/250000)⟩, ⟨136, true, (74133/500000)⟩, ⟨17, true, (268923/1000000)⟩, ⟨478, true, (277371/1000000)⟩, ⟨79, true, (229939/1000000)⟩, ⟨169, true, (43477/200000)⟩, ⟨368, false, (199497/1000000)⟩, ⟨689, true, (176507/1000000)⟩, ⟨18, true, (21193/50000)⟩, ⟨457, true, (103771/1000000)⟩, ⟨78, true, (141737/250000)⟩, ⟨236, true, (7017/31250)⟩, ⟨356, false, (11579/31250)⟩, ⟨67, true, (31831/200000)⟩, ⟨267, true, (3603/31250)⟩, ⟨136, false, (112623/500000)⟩, ⟨678, true, (156061/1000000)⟩, ⟨568, true, (259413/1000000)⟩, ⟨156, true, (339091/1000000)⟩, ⟨47, false, (528087/1000000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked122 : references state121 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 32, 39, 41, 45, 46, 48, 50, 51, 54, 60, 63, 68, 69, 71, 72, 73, 74, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86] = some kept122 := by decide +kernel

def steps122 : List Step := [⟨.polynomial 107, [49, 26, 4], ⟨47, true, (427121/1000000)⟩⟩, ⟨.polynomial 130, [50, 36, 14], ⟨469, false, (229761/500000)⟩⟩, ⟨.polynomial 161, [34, 25, 18], ⟨48, true, (39529/125000)⟩⟩, ⟨.polynomial 148, [2, 20, 45], ⟨49, true, (37503/50000)⟩⟩, ⟨.polynomial 46, [52, 19, 45], ⟨15, true, (454923/1000000)⟩⟩, ⟨.polynomial 88, [14, 11, 35], ⟨58, true, (681867/1000000)⟩⟩, ⟨.polynomial 47, [54, 23, 44], ⟨59, true, (415939/1000000)⟩⟩, ⟨.polynomial 108, [13, 20, 27], ⟨89, true, (181863/250000)⟩⟩]
def state122 : List Endpoint := [⟨89, true, (181863/250000)⟩, ⟨59, true, (415939/1000000)⟩, ⟨58, true, (681867/1000000)⟩, ⟨15, true, (454923/1000000)⟩, ⟨49, true, (37503/50000)⟩, ⟨48, true, (39529/125000)⟩, ⟨469, false, (229761/500000)⟩, ⟨47, true, (427121/1000000)⟩] ++ kept122
theorem checked122 : replayWithCorners facts clauses kept122 steps122 = some state122 := by
  decide +kernel

def steps123 : List Step := [⟨.polynomial 49, [32, 55, 19], ⟨235, true, (5541/10000)⟩⟩, ⟨.polynomial 162, [33, 36, 19], ⟨237, true, (14267/31250)⟩⟩, ⟨.polynomial 50, [34, 17, 55], ⟨239, true, (554283/1000000)⟩⟩, ⟨.polynomial 149, [22, 25, 42], ⟨135, true, (723913/1000000)⟩⟩, ⟨.polynomial 53, [26, 22, 15], ⟨137, true, (428713/1000000)⟩⟩, ⟨.polynomial 163, [41, 32, 50], ⟨138, false, (331743/1000000)⟩⟩, ⟨.polynomial 54, [28, 59, 32], ⟨139, true, (458651/1000000)⟩⟩, ⟨.polynomial 112, [37, 58, 56], ⟨145, true, (289771/1000000)⟩⟩]
def state123 : List Endpoint := [⟨145, true, (289771/1000000)⟩, ⟨139, true, (458651/1000000)⟩, ⟨138, false, (331743/1000000)⟩, ⟨137, true, (428713/1000000)⟩, ⟨135, true, (723913/1000000)⟩, ⟨239, true, (554283/1000000)⟩, ⟨237, true, (14267/31250)⟩, ⟨235, true, (5541/10000)⟩] ++ state122
theorem checked123 : replayWithCorners facts clauses state122 steps123 = some state123 := by
  decide +kernel

def steps124 : List Step := [⟨.polynomial 56, [32, 58, 52], ⟨489, true, (463371/1000000)⟩⟩, ⟨.polynomial 57, [58, 57, 20], ⟨156, true, (349743/1000000)⟩⟩, ⟨.polynomial 131, [0, 48, 55], ⟨158, true, (175539/250000)⟩⟩, ⟨.polynomial 59, [22, 56, 48], ⟨178, true, (103201/250000)⟩⟩, ⟨.polynomial 113, [57, 38, 40], ⟨189, true, (121723/250000)⟩⟩, ⟨.polynomial 164, [26, 46], ⟨345, true, (67047/500000)⟩⟩, ⟨.polynomial 132, [5, 20], ⟨468, true, (255229/1000000)⟩⟩, ⟨.polynomial 61, [18], ⟨13, true, (454923/1000000)⟩⟩]
def state124 : List Endpoint := [⟨13, true, (454923/1000000)⟩, ⟨468, true, (255229/1000000)⟩, ⟨345, true, (67047/500000)⟩, ⟨189, true, (121723/250000)⟩, ⟨178, true, (103201/250000)⟩, ⟨158, true, (175539/250000)⟩, ⟨156, true, (349743/1000000)⟩, ⟨489, true, (463371/1000000)⟩] ++ state123
theorem checked124 : replayWithCorners facts clauses state123 steps124 = some state124 := by
  decide +kernel

def steps125 : List Step := [⟨.polynomial 62, [8], ⟨134, false, (710229/1000000)⟩⟩, ⟨.polynomial 63, [3], ⟨135, false, (432953/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [60, 67, 41, 74, 20, 7], ⟨578, true, (195649/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [2, 71, 41, 39, 2], ⟨146, false, (76293/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [2, 10, 42, 39, 4, 23], ⟨16, true, (6541/25000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,1, true⟩, [62, 9, 2, 70, 24, 50], ⟨17, true, (274817/1000000)⟩⟩]
def state125 : List Endpoint := [⟨17, true, (274817/1000000)⟩, ⟨16, true, (6541/25000)⟩, ⟨146, false, (76293/250000)⟩, ⟨578, true, (195649/1000000)⟩, ⟨135, false, (432953/500000)⟩, ⟨134, false, (710229/1000000)⟩] ++ state124
theorem checked125 : replayWithCorners facts clauses state124 steps125 = some state125 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[1]), (1,[0, 1]), (-1,[0, 4]), ((421347/1000000),[])]
def factor1 : Polynomial := [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10]), ((317689/1000000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-133477/200000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-4077/6250),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-454923/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-39529/125000),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-681867/1000000),[])]
def factor7 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-181863/250000),[])]
def factor8 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-37503/50000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-415939/1000000),[])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-454923/1000000),[])]
def factor11 : Polynomial := [(1,[2]), (-1,[1]), ((-5541/10000),[])]
def factor12 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-554283/1000000),[])]
def factor13 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[2, 11]), (-1,[5, 10]), (1,[2, 5]), ((331743/1000000),[])]
def factor15 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((710229/1000000),[])]
def factor16 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-723913/1000000),[])]
def factor17 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-458651/1000000),[])]
def factor18 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-463371/1000000),[])]
def factor19 : Polynomial := [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10]), ((-175539/250000),[])]
def factor20 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-121723/250000),[])]
def factor21 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-255229/1000000),[])]
def factor22 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor23 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-6541/25000),[])]
def factor24 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-349743/1000000),[])]
def factor25 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-14267/31250),[])]
def factor26 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-277371/1000000),[])]
def factor27 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-274817/1000000),[])]
def factor29 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-428713/1000000),[])]
def factor30 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-87483/500000),[])]
def factor32 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((76293/250000),[])]
def factor33 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor38 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-427121/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state125, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨25, false, (421347/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,5)) ≤ (((421347/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, false, (317689/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,8)) ≤ (((317689/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (133477/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((133477/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (4077/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((4077/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (454923/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((454923/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (39529/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((39529/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (681867/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((681867/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (181863/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((181863/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (37503/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((37503/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (415939/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((415939/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (454923/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((454923/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (5541/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((5541/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (554283/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((554283/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨138, false, (331743/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,8) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,1,8)) ≤ (((331743/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (710229/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((710229/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (723913/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((723913/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (458651/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((458651/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (463371/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((463371/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨158, true, (175539/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,8) true hs (by decide) (by decide +kernel)
    change (((175539/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (121723/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((121723/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (255229/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((255229/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (6541/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((6541/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (349743/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((349743/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (14267/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((14267/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (277371/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((277371/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (274817/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((274817/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (428713/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((428713/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (87483/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((87483/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, false, (76293/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((76293/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (427121/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((427121/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((15481/125000),(183107/1000000)), ((6181/50000),(161009/1000000)), ((819109/1000000),(109311/125000)), ((648357/1000000),(89841/125000)), ((37009/50000),(784673/1000000)), ((20127/31250),(696191/1000000)), ((498153/1000000),(51847/100000)), ((22831/50000),(48879/100000)), ((480161/1000000),(572643/1000000)), ((5913/8000),(398487/500000)), ((900397/1000000),1), ((2477/20000),(39007/200000)), ((126991/500000),(79971/250000)), ((964547/1000000),1)]

def box0 : Box := [((15481/125000),(18081/62500)), ((6181/50000),(405997/1000000)), ((679013/1000000),(109311/125000)), ((220041/500000),(432401/500000)), ((264971/500000),(109311/125000)), ((20127/31250),(876153/1000000)), ((347129/1000000),(324737/500000)), ((80299/250000),(616207/1000000)), ((143701/500000),(80591/125000)), ((568207/1000000),(17523/20000)), ((755851/1000000),1), ((2477/20000),(15327/31250)), ((6181/50000),(231739/500000)), ((855007/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(405997/1000000)⟩, ⟨1,11,false,(514567/1000000)⟩, ⟨2,2,true,(291541/500000)⟩, ⟨3,2,true,(679013/1000000)⟩, ⟨4,5,true,(20127/31250)⟩, ⟨5,3,true,(220041/500000)⟩, ⟨6,10,true,(755851/1000000)⟩, ⟨6,11,false,(15327/31250)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((15481/125000),(2789/12500)), ((6181/50000),(64041/200000)), ((679013/1000000),(109311/125000)), ((220041/500000),(432401/500000)), ((120941/200000),(109311/125000)), ((20127/31250),(876153/1000000)), ((347129/1000000),(324737/500000)), ((80299/250000),(616207/1000000)), ((143701/500000),(80591/125000)), ((568207/1000000),(17523/20000)), ((20757/25000),1), ((2477/20000),(15327/31250)), ((6181/50000),(398731/1000000)), ((913/1000),1)]
def cutGroup1 : List Cut := [⟨7,10,true,(20757/25000)⟩, ⟨8,0,false,(2789/12500)⟩, ⟨8,12,false,(398731/1000000)⟩, ⟨8,13,true,(913/1000)⟩, ⟨9,4,true,(598353/1000000)⟩, ⟨10,4,true,(120941/200000)⟩, ⟨11,1,false,(80097/250000)⟩, ⟨12,1,false,(64041/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((15481/125000),(2789/12500)), ((6181/50000),(64041/200000)), ((679013/1000000),(109311/125000)), ((648357/1000000),(741507/1000000)), ((640699/1000000),(109311/125000)), ((20127/31250),(437027/500000)), ((347129/1000000),(324737/500000)), ((80299/250000),(616207/1000000)), ((143701/500000),(80591/125000)), ((568207/1000000),(17523/20000)), ((832521/1000000),1), ((2477/20000),(19677/100000)), ((114421/500000),(398731/1000000)), ((913/1000),1)]
def cutGroup2 : List Cut := [⟨13,10,true,(832521/1000000)⟩, ⟨14,11,false,(105351/250000)⟩, ⟨15,3,false,(741507/1000000)⟩, ⟨16,4,true,(640699/1000000)⟩, ⟨17,5,false,(437027/500000)⟩, ⟨17,12,true,(114421/500000)⟩, ⟨18,3,true,(648357/1000000)⟩, ⟨18,11,false,(19677/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((15481/125000),(2789/12500)), ((6181/50000),(64041/200000)), ((679013/1000000),(109311/125000)), ((648357/1000000),(741507/1000000)), ((665533/1000000),(109311/125000)), ((20127/31250),(696191/1000000)), ((347129/1000000),(586779/1000000)), ((80299/250000),(551991/1000000)), ((143701/500000),(80591/125000)), ((568207/1000000),(17523/20000)), ((900397/1000000),1), ((2477/20000),(19677/100000)), ((125867/500000),(79971/250000)), ((964547/1000000),1)]
def cutGroup3 : List Cut := [⟨18,12,false,(79971/250000)⟩, ⟨19,4,true,(665533/1000000)⟩, ⟨20,5,false,(696191/1000000)⟩, ⟨20,10,true,(900397/1000000)⟩, ⟨20,12,true,(125867/500000)⟩, ⟨20,13,true,(964547/1000000)⟩, ⟨21,6,false,(586779/1000000)⟩, ⟨22,7,false,(551991/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((15481/125000),(108141/500000)), ((6181/50000),(64041/200000)), ((679013/1000000),(109311/125000)), ((648357/1000000),(741507/1000000)), ((665533/1000000),(109311/125000)), ((20127/31250),(696191/1000000)), ((228569/500000),(586779/1000000)), ((80299/250000),(250053/500000)), ((480161/1000000),(572643/1000000)), ((356277/500000),(106333/125000)), ((900397/1000000),1), ((2477/20000),(19677/100000)), ((125867/500000),(79971/250000)), ((964547/1000000),1)]
def cutGroup4 : List Cut := [⟨23,6,true,(228569/500000)⟩, ⟨24,7,false,(250053/500000)⟩, ⟨25,9,true,(608021/1000000)⟩, ⟨26,8,false,(572643/1000000)⟩, ⟨27,9,false,(106333/125000)⟩, ⟨28,0,false,(108141/500000)⟩, ⟨28,8,true,(480161/1000000)⟩, ⟨29,9,true,(356277/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((15481/125000),(183107/1000000)), ((6181/50000),(64041/200000)), ((679013/1000000),(109311/125000)), ((648357/1000000),(89841/125000)), ((37009/50000),(109311/125000)), ((20127/31250),(696191/1000000)), ((228569/500000),(51847/100000)), ((170427/500000),(48879/100000)), ((480161/1000000),(572643/1000000)), ((5913/8000),(40893/50000)), ((900397/1000000),1), ((2477/20000),(19677/100000)), ((125867/500000),(79971/250000)), ((964547/1000000),1)]
def cutGroup5 : List Cut := [⟨30,9,false,(40893/50000)⟩, ⟨31,7,false,(48879/100000)⟩, ⟨32,7,true,(170427/500000)⟩, ⟨33,9,true,(5913/8000)⟩, ⟨34,4,true,(37009/50000)⟩, ⟨35,0,false,(183107/1000000)⟩, ⟨35,3,false,(89841/125000)⟩, ⟨35,6,false,(51847/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨35,7,true,(22831/50000)⟩, ⟨36,1,false,(161009/1000000)⟩, ⟨36,4,false,(784673/1000000)⟩, ⟨36,6,true,(498153/1000000)⟩, ⟨37,2,true,(819109/1000000)⟩, ⟨37,12,true,(126991/500000)⟩, ⟨38,9,false,(398487/500000)⟩, ⟨39,11,false,(39007/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state125, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state125, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor40.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor40 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS hHPR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hkept114 := retain_endpoints hstate113 retainChecked114
  have hstate114 := replayWithCorners_sound hs hx hr hkept114 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hkept117 := retain_endpoints hstate116 retainChecked117
  have hstate117 := replayWithCorners_sound hs hx hr hkept117 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hkept120 := retain_endpoints hstate119 retainChecked120
  have hstate120 := replayWithCorners_sound hs hx hr hkept120 checked120
  have hstate121 := replayWithCorners_sound hs hx hr hstate120 checked121
  have hkept122 := retain_endpoints hstate121 retainChecked122
  have hstate122 := replayWithCorners_sound hs hx hr hkept122 checked122
  have hstate123 := replayWithCorners_sound hs hx hr hstate122 checked123
  have hstate124 := replayWithCorners_sound hs hx hr hstate123 checked124
  have hstate125 := replayWithCorners_sound hs hx hr hstate124 checked125
  exact coordinate_false p hbox hs hstate125


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : False := by
  have hbox := BoundsRpmmppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS hHPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmppmmmm
