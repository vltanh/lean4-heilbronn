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

/-! The scalar contradiction of the BC/FS route BoundsRpmmppmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmppmmmp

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true] ++ base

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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb12
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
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
  exact ht20

def seeds : List Endpoint := [⟨158, false, (103347058247/125000000000)⟩, ⟨156, false, (282869321747/500000000000)⟩, ⟨469, false, (282336139869/500000000000)⟩, ⟨456, false, (106072995537/250000000000)⟩, ⟨145, false, (70486204049/125000000000)⟩, ⟨139, false, (66190253073/100000000000)⟩, ⟨359, false, (187717/250000)⟩, ⟨135, false, (109311/125000)⟩, ⟨349, false, (203773483853/250000000000)⟩, ⟨134, false, (434802156487/500000000000)⟩, ⟨345, false, (28981616073/62500000000)⟩, ⟨289, false, (43819/50000)⟩, ⟨128, false, (461448014777/550000000000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨59, false, (20558578123/31250000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨14, false, (150461/200000)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (9221591809/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (21105320583/125000000000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨345, true, (15689/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (166890354547/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (239079289431/500000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (181068077953/500000000000)⟩, ⟨36, true, (14853371323/125000000000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (103347058247/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((103347058247/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (282869321747/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((282869321747/500000000000))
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
    cap_seed hs (3,4,1) true (434802156487/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((434802156487/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (28981616073/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((28981616073/62500000000))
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
    cap_seed hs (2,1,8) false (461448014777/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((461448014777/550000000000))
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
    cap_seed hs (2,3,5) true (187717/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((187717/250000))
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
    cap_seed hs (0,3,7) true (9221591809/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((9221591809/12500000000))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(-1,[24, 469]), (-1,[46, 249]), (1,[49, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,6⟩
def clause : Clause := [[(-1,[29, 469]), (-1,[49, 269]), (1,[69, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (-1,[69, 479]), (1,[79, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (-1,[256, 34]), (1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (-1,[156, 24]), (1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (-1,[569, 24]), (1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 3 5 6 9
def clause : Clause := [[(1,[356, 49]), (-1,[569, 34]), (-1,[369, 45]), (-1,[359, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(1,[347, 59]), (-1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 9 2 4 5 6
def clause : Clause := [[(1,[245, 69]), (-1,[456, 29]), (-1,[256, 49]), (-1,[246, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 9 4 1 6 8
def clause : Clause := [[(1,[146, 89]), (-1,[168, 49]), (-1,[468, 19]), (-1,[148, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 0 4 1 6
def clause : Clause := [[(-1,[14, 256]), (-1,[146, 25]), (1,[16, 245]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 0 4 6 9
def clause : Clause := [[(-1,[46, 259]), (-1,[469, 25]), (1,[69, 245]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 4 1 6 8
def clause : Clause := [[(1,[146, 289]), (-1,[168, 249]), (-1,[468, 129]), (-1,[148, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (1,[257, 49]), (-1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 2 4 9
def clause : Clause := [[(-1,[24, 679]), (1,[249, 67]), (-1,[49, 267]), (-1,[29, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (1,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,0,3,6,9⟩
def clause : Clause := [[(-1,[34, 469]), (-1,[46, 349]), (1,[49, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(1,[345, 68]), (-1,[458, 36]), (-1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 4 9 0 2 5 6
def clause : Clause := [[(-1,[25, 469]), (-1,[256, 49]), (1,[56, 249]), (-1,[26, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,0,4,5,9⟩
def clause : Clause := [[(-1,[46, 569]), (-1,[56, 469]), (1,[69, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 6 7 0 4 1 9
def clause : Clause := [[(-1,[14, 679]), (-1,[149, 67]), (-1,[19, 467]), (1,[49, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨4,0,3,7,9⟩
def clause : Clause := [[(-1,[34, 479]), (-1,[47, 349]), (1,[49, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C50.terms (by simpa [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.1
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.2
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 79, 39], ⟨69, false, (46699/100000)⟩⟩, ⟨.polynomial 1, [14, 69, 40], ⟨269, false, (25219/50000)⟩⟩, ⟨.polynomial 2, [59, 49, 40], ⟨349, true, (177421/500000)⟩⟩, ⟨.polynomial 3, [94, 77, 92, 81, 27], ⟨29, true, (3303/31250)⟩⟩, ⟨.polynomial 4, [75, 69, 74, 70, 15], ⟨234, true, (103253/1000000)⟩⟩, ⟨.polynomial 5, [64, 56, 61, 60, 14], ⟨358, true, (14311/125000)⟩⟩, ⟨.polynomial 6, [61, 54, 60, 59, 11], ⟨356, true, (13671/100000)⟩⟩, ⟨.polynomial 7, [98, 46, 86, 72, 30], ⟨246, true, (130471/1000000)⟩⟩]
def state0 : List Endpoint := [⟨246, true, (130471/1000000)⟩, ⟨356, true, (13671/100000)⟩, ⟨358, true, (14311/125000)⟩, ⟨234, true, (103253/1000000)⟩, ⟨29, true, (3303/31250)⟩, ⟨349, true, (177421/500000)⟩, ⟨269, false, (25219/50000)⟩, ⟨69, false, (46699/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [93, 52, 89, 64, 18], ⟨48, true, (57789/500000)⟩⟩, ⟨.polynomial 9, [0, 52, 87, 53, 34], ⟨489, true, (109117/1000000)⟩⟩, ⟨.polynomial 10, [5, 0, 75, 66, 18], ⟨248, true, (46503/500000)⟩⟩, ⟨.polynomial 11, [69, 55, 67, 57, 21], ⟨148, true, (143421/1000000)⟩⟩, ⟨.polynomial 12, [96, 48, 88, 67, 34], ⟨357, true, (8887/50000)⟩⟩, ⟨.polynomial 13, [5, 45, 76, 52, 16], ⟨269, true, (73473/500000)⟩⟩, ⟨.polynomial 13, [6, 46, 77, 53, 12], ⟨456, true, (123613/1000000)⟩⟩, ⟨.polynomial 14, [11, 56, 89, 80, 38], ⟨129, true, (28019/250000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (28019/250000)⟩, ⟨456, true, (123613/1000000)⟩, ⟨269, true, (73473/500000)⟩, ⟨357, true, (8887/50000)⟩, ⟨148, true, (143421/1000000)⟩, ⟨248, true, (46503/500000)⟩, ⟨489, true, (109117/1000000)⟩, ⟨48, true, (57789/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [12, 55, 94, 2, 29], ⟨69, true, (75007/500000)⟩⟩, ⟨.polynomial 16, [95, 45, 0, 55, 19], ⟨79, true, (69503/500000)⟩⟩, ⟨.polynomial 17, [90, 97, 11, 109, 81, 103, 43], ⟨236, true, (54787/500000)⟩⟩, ⟨.polynomial 18, [83, 98, 56, 110, 82, 99, 44], ⟨126, true, (9231/62500)⟩⟩, ⟨.polynomial 19, [83, 98, 52, 111, 82, 99, 45], ⟨269, true, (196247/1000000)⟩⟩, ⟨.polynomial 20, [53, 106, 69, 102, 75, 100, 44], ⟨356, true, (20089/125000)⟩⟩, ⟨.polynomial 21, [60, 106, 69, 103, 19, 98, 42], ⟨347, true, (169237/1000000)⟩⟩, ⟨.polynomial 22, [8, 19, 86, 101, 15, 98, 38], ⟨69, true, (16523/100000)⟩⟩]
def state2 : List Endpoint := [⟨69, true, (16523/100000)⟩, ⟨347, true, (169237/1000000)⟩, ⟨356, true, (20089/125000)⟩, ⟨269, true, (196247/1000000)⟩, ⟨126, true, (9231/62500)⟩, ⟨236, true, (54787/500000)⟩, ⟨79, true, (69503/500000)⟩, ⟨69, true, (75007/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [53, 102, 64, 98, 12, 0, 42], ⟨146, true, (13823/125000)⟩⟩, ⟨.polynomial 24, [105, 88, 0, 115, 104, 89, 40], ⟨16, true, (110469/1000000)⟩⟩, ⟨.polynomial 25, [105, 88, 65, 116, 104, 89, 41], ⟨69, true, (50369/250000)⟩⟩, ⟨.polynomial 25, [106, 89, 66, 117, 105, 90, 26], ⟨245, true, (297691/1000000)⟩⟩, ⟨.polynomial 26, [81, 90, 76, 92, 78, 91, 45], ⟨169, true, (27613/250000)⟩⟩, ⟨.polynomial 27, [58, 94, 69, 13, 17, 8, 40], ⟨146, true, (23531/200000)⟩⟩, ⟨.polynomial 28, [107, 77, 66, 112, 106, 80, 36], ⟨17, true, (28491/250000)⟩⟩, ⟨.polynomial 29, [3, 79, 94, 28, 23, 85, 47], ⟨456, true, (129299/1000000)⟩⟩]
def state3 : List Endpoint := [⟨456, true, (129299/1000000)⟩, ⟨17, true, (28491/250000)⟩, ⟨146, true, (23531/200000)⟩, ⟨169, true, (27613/250000)⟩, ⟨245, true, (297691/1000000)⟩, ⟨69, true, (50369/250000)⟩, ⟨16, true, (110469/1000000)⟩, ⟨146, true, (13823/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨456, true, (129299/1000000)⟩, ⟨17, true, (28491/250000)⟩, ⟨146, true, (23531/200000)⟩, ⟨169, true, (27613/250000)⟩, ⟨69, true, (50369/250000)⟩, ⟨16, true, (110469/1000000)⟩, ⟨347, true, (169237/1000000)⟩, ⟨356, true, (20089/125000)⟩, ⟨269, true, (196247/1000000)⟩, ⟨126, true, (9231/62500)⟩, ⟨236, true, (54787/500000)⟩, ⟨79, true, (69503/500000)⟩, ⟨129, true, (28019/250000)⟩, ⟨357, true, (8887/50000)⟩, ⟨148, true, (143421/1000000)⟩, ⟨248, true, (46503/500000)⟩, ⟨48, true, (57789/500000)⟩, ⟨246, true, (130471/1000000)⟩, ⟨358, true, (14311/125000)⟩, ⟨29, true, (3303/31250)⟩, ⟨349, true, (177421/500000)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨156, false, (282869321747/500000000000)⟩, ⟨145, false, (70486204049/125000000000)⟩, ⟨359, false, (187717/250000)⟩, ⟨135, false, (109311/125000)⟩, ⟨289, false, (43819/50000)⟩, ⟨128, false, (461448014777/550000000000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187717/250000)⟩, ⟨235, false, (187717/250000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨59, false, (20558578123/31250000000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (9221591809/12500000000)⟩, ⟨35, false, (109311/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨345, true, (15689/125000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨124, true, (239079289431/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (14853371323/125000000000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 9, 10, 11, 12, 13, 14, 16, 19, 20, 21, 23, 24, 26, 28, 29, 32, 33, 36, 38, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 87, 88, 90, 91, 92, 93, 95, 97, 99, 101, 103, 105, 106, 108, 110, 111, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [17, 59, 70, 20, 73, 60, 31], ⟨467, true, (18933/200000)⟩⟩, ⟨.polynomial 31, [89, 53, 79, 73, 86, 56, 39], ⟨257, true, (53259/500000)⟩⟩, ⟨.polynomial 32, [91, 48, 81, 73, 21, 2, 30], ⟨56, true, (70249/500000)⟩⟩, ⟨.polynomial 33, [92, 45, 82, 73, 22, 2, 31], ⟨67, true, (102149/1000000)⟩⟩, ⟨.polynomial 34, [53, 64, 66, 50, 22, 7, 29], ⟨689, true, (16643/125000)⟩⟩, ⟨.polynomial 35, [86, 1, 66], ⟨37, true, (12559/40000)⟩⟩, ⟨.polynomial 36, [86, 3, 6], ⟨45, true, (362797/1000000)⟩⟩, ⟨.polynomial 37, [87, 12, 9], ⟨14, true, (80281/250000)⟩⟩]
def state4 : List Endpoint := [⟨14, true, (80281/250000)⟩, ⟨45, true, (362797/1000000)⟩, ⟨37, true, (12559/40000)⟩, ⟨689, true, (16643/125000)⟩, ⟨67, true, (102149/1000000)⟩, ⟨56, true, (70249/500000)⟩, ⟨257, true, (53259/500000)⟩, ⟨467, true, (18933/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [86, 9, 58], ⟨15, true, (74991/250000)⟩⟩, ⟨.polynomial 39, [87, 20, 54], ⟨59, true, (162503/500000)⟩⟩, ⟨.polynomial 40, [20, 81, 17], ⟨235, true, (181643/500000)⟩⟩, ⟨.polynomial 41, [28, 82, 11], ⟨245, true, (35277/100000)⟩⟩, ⟨.polynomial 42, [29, 82, 11], ⟨247, true, (39767/125000)⟩⟩, ⟨.polynomial 43, [82, 21, 8], ⟨289, true, (422391/1000000)⟩⟩, ⟨.polynomial 44, [20, 73, 66], ⟨349, true, (355237/1000000)⟩⟩, ⟨.polynomial 45, [28, 74, 60], ⟨359, true, (18187/50000)⟩⟩]
def state5 : List Endpoint := [⟨359, true, (18187/50000)⟩, ⟨349, true, (355237/1000000)⟩, ⟨289, true, (422391/1000000)⟩, ⟨247, true, (39767/125000)⟩, ⟨245, true, (35277/100000)⟩, ⟨235, true, (181643/500000)⟩, ⟨59, true, (162503/500000)⟩, ⟨15, true, (74991/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [15, 68, 58], ⟨469, true, (56133/200000)⟩⟩, ⟨.polynomial 47, [8, 39], ⟨16, true, (67039/500000)⟩⟩, ⟨.polynomial 48, [7, 48], ⟨234, true, (59127/500000)⟩⟩, ⟨.polynomial 49, [70, 42], ⟨146, true, (125211/1000000)⟩⟩, ⟨.polynomial 50, [11], ⟨13, true, (74991/250000)⟩⟩, ⟨.polynomial 51, [79], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 52, [87], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [63, 84, 19, 104, 16, 91, 80], ⟨456, true, (131513/1000000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (131513/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (74991/250000)⟩, ⟨146, true, (125211/1000000)⟩, ⟨234, true, (59127/500000)⟩, ⟨16, true, (67039/500000)⟩, ⟨469, true, (56133/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [63, 0, 21, 104, 107, 106], ⟨36, true, (6823/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [64, 1, 22, 105, 115, 6, 14], ⟨236, true, (33643/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,9, true⟩, [65, 2, 23, 106, 64, 81], ⟨469, false, (542539/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [65, 10, 31, 107, 116, 99], ⟨246, true, (13079/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,8, false⟩, [66, 11, 32, 108, 112, 43, 14], ⟨268, true, (129513/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [67, 12, 33, 109, 112, 14], ⟨346, true, (69413/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [67, 80, 31, 108, 113, 98, 97], ⟨347, true, (193701/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [68, 81, 32, 109, 10, 56], ⟨137, false, (116969/200000)⟩⟩]
def state7 : List Endpoint := [⟨137, false, (116969/200000)⟩, ⟨347, true, (193701/1000000)⟩, ⟨346, true, (69413/500000)⟩, ⟨268, true, (129513/1000000)⟩, ⟨246, true, (13079/100000)⟩, ⟨469, false, (542539/1000000)⟩, ⟨236, true, (33643/250000)⟩, ⟨36, true, (6823/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [69, 82, 33, 110, 48, 88, 46], ⟨478, true, (103319/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [68, 78, 44, 111, 119, 104, 41], ⟨267, true, (21519/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [68, 77, 110, 16, 27, 92, 90], ⟨456, true, (29869/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [67, 42, 106, 9, 120, 29, 113], ⟨67, true, (120369/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [66, 1, 107, 8, 123, 28, 27], ⟨16, true, (162977/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [67, 2, 108, 9, 56, 116, 27], ⟨69, true, (226559/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 18, 47, 10, 113, 104, 100], ⟨368, true, (12081/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [66, 82, 10, 48, 27, 97, 95], ⟨456, true, (75253/500000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (75253/500000)⟩, ⟨368, true, (12081/100000)⟩, ⟨69, true, (226559/1000000)⟩, ⟨16, true, (162977/1000000)⟩, ⟨67, true, (120369/1000000)⟩, ⟨456, true, (29869/200000)⟩, ⟨267, true, (21519/200000)⟩, ⟨478, true, (103319/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨456, true, (75253/500000)⟩, ⟨368, true, (12081/100000)⟩, ⟨69, true, (226559/1000000)⟩, ⟨16, true, (162977/1000000)⟩, ⟨67, true, (120369/1000000)⟩, ⟨267, true, (21519/200000)⟩, ⟨478, true, (103319/1000000)⟩, ⟨137, false, (116969/200000)⟩, ⟨347, true, (193701/1000000)⟩, ⟨346, true, (69413/500000)⟩, ⟨268, true, (129513/1000000)⟩, ⟨246, true, (13079/100000)⟩, ⟨469, false, (542539/1000000)⟩, ⟨236, true, (33643/250000)⟩, ⟨36, true, (6823/50000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (74991/250000)⟩, ⟨146, true, (125211/1000000)⟩, ⟨359, true, (18187/50000)⟩, ⟨247, true, (39767/125000)⟩, ⟨15, true, (74991/250000)⟩, ⟨56, true, (70249/500000)⟩, ⟨257, true, (53259/500000)⟩, ⟨269, true, (196247/1000000)⟩, ⟨126, true, (9231/62500)⟩, ⟨129, true, (28019/250000)⟩, ⟨357, true, (8887/50000)⟩, ⟨148, true, (143421/1000000)⟩, ⟨248, true, (46503/500000)⟩, ⟨29, true, (3303/31250)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨359, false, (187717/250000)⟩, ⟨135, false, (109311/125000)⟩, ⟨289, false, (43819/50000)⟩, ⟨128, false, (461448014777/550000000000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187717/250000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (109311/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨345, true, (15689/125000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (239079289431/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 24, 27, 31, 37, 38, 48, 49, 52, 53, 54, 55, 59, 61, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 111, 112, 114, 115, 117, 118, 119, 120, 122, 123, 127, 128, 129, 130] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [35, 48, 10, 25, 20, 58, 6], ⟨467, true, (29943/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 19, 67, 10, 85, 84, 82], ⟨26, true, (25443/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [35, 56, 67, 29, 86, 84, 83], ⟨27, true, (14853/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [35, 53, 65, 30, 20, 24, 78], ⟨17, true, (144267/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [11, 53, 68, 70, 72, 32, 10], ⟨468, true, (51329/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [17, 52, 61, 4, 78, 30, 31], ⟨127, true, (90467/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [18, 53, 62, 5, 78, 30], ⟨279, true, (76301/500000)⟩⟩, ⟨.polynomial 53, [85, 29, 7], ⟨45, true, (96001/250000)⟩⟩]
def state9 : List Endpoint := [⟨45, true, (96001/250000)⟩, ⟨279, true, (76301/500000)⟩, ⟨127, true, (90467/500000)⟩, ⟨468, true, (51329/500000)⟩, ⟨17, true, (144267/1000000)⟩, ⟨27, true, (14853/125000)⟩, ⟨26, true, (25443/250000)⟩, ⟨467, true, (29943/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [86, 11, 26], ⟨14, true, (95297/250000)⟩⟩, ⟨.polynomial 55, [87, 13, 8], ⟨47, true, (333141/1000000)⟩⟩, ⟨.polynomial 0, [54, 88, 12], ⟨469, false, (519431/1000000)⟩⟩, ⟨.polynomial 56, [87, 7, 65], ⟨15, true, (330267/1000000)⟩⟩, ⟨.polynomial 57, [25, 36, 75], ⟨239, true, (423819/1000000)⟩⟩, ⟨.polynomial 58, [24, 84, 13], ⟨245, true, (46787/125000)⟩⟩, ⟨.polynomial 59, [37, 8, 68], ⟨125, true, (95113/250000)⟩⟩, ⟨.polynomial 60, [38, 8, 65], ⟨259, true, (8803/25000)⟩⟩]
def state10 : List Endpoint := [⟨259, true, (8803/25000)⟩, ⟨125, true, (95113/250000)⟩, ⟨245, true, (46787/125000)⟩, ⟨239, true, (423819/1000000)⟩, ⟨15, true, (330267/1000000)⟩, ⟨469, false, (519431/1000000)⟩, ⟨47, true, (333141/1000000)⟩, ⟨14, true, (95297/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 2, [24, 78, 72], ⟨349, true, (379701/1000000)⟩⟩, ⟨.polynomial 61, [83, 18, 65], ⟨138, true, (30681/100000)⟩⟩, ⟨.polynomial 62, [17, 74, 65], ⟨469, true, (76443/250000)⟩⟩, ⟨.polynomial 4, [93, 91, 6, 48, 53], ⟨234, true, (3707/31250)⟩⟩, ⟨.polynomial 5, [90, 2, 88, 87, 36], ⟨358, true, (71463/500000)⟩⟩, ⟨.polynomial 7, [104, 2, 99, 93, 65], ⟨246, true, (135609/1000000)⟩⟩, ⟨.polynomial 8, [102, 82, 14, 90, 37], ⟨48, true, (207057/1000000)⟩⟩, ⟨.polynomial 63, [103, 4, 101, 6, 67], ⟨346, true, (75217/500000)⟩⟩]
def state11 : List Endpoint := [⟨346, true, (75217/500000)⟩, ⟨48, true, (207057/1000000)⟩, ⟨246, true, (135609/1000000)⟩, ⟨358, true, (71463/500000)⟩, ⟨234, true, (3707/31250)⟩, ⟨469, true, (76443/250000)⟩, ⟨138, true, (30681/100000)⟩, ⟨349, true, (379701/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [4, 84, 10, 92, 39], ⟨248, true, (149809/1000000)⟩⟩, ⟨.polynomial 11, [94, 85, 93, 86, 40], ⟨148, true, (217337/1000000)⟩⟩, ⟨.polynomial 65, [18, 80, 102, 87, 69], ⟨457, true, (23431/250000)⟩⟩, ⟨.polynomial 66, [94, 87, 6, 88, 58], ⟨345, true, (25259/200000)⟩⟩, ⟨.polynomial 16, [105, 75, 30, 84, 17], ⟨79, true, (82409/500000)⟩⟩, ⟨.polynomial 18, [14, 107, 84, 112, 100, 20, 74], ⟨126, true, (2097/12500)⟩⟩, ⟨.polynomial 19, [101, 107, 81, 113, 14, 108, 75], ⟨269, true, (206103/1000000)⟩⟩, ⟨.polynomial 20, [82, 111, 94, 23, 50, 109, 75], ⟨356, true, (36349/200000)⟩⟩]
def state12 : List Endpoint := [⟨356, true, (36349/200000)⟩, ⟨269, true, (206103/1000000)⟩, ⟨126, true, (2097/12500)⟩, ⟨79, true, (82409/500000)⟩, ⟨345, true, (25259/200000)⟩, ⟨457, true, (23431/250000)⟩, ⟨148, true, (217337/1000000)⟩, ⟨248, true, (149809/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨356, true, (36349/200000)⟩, ⟨269, true, (206103/1000000)⟩, ⟨126, true, (2097/12500)⟩, ⟨79, true, (82409/500000)⟩, ⟨345, true, (25259/200000)⟩, ⟨457, true, (23431/250000)⟩, ⟨148, true, (217337/1000000)⟩, ⟨248, true, (149809/1000000)⟩, ⟨346, true, (75217/500000)⟩, ⟨48, true, (207057/1000000)⟩, ⟨246, true, (135609/1000000)⟩, ⟨358, true, (71463/500000)⟩, ⟨469, true, (76443/250000)⟩, ⟨138, true, (30681/100000)⟩, ⟨349, true, (379701/1000000)⟩, ⟨245, true, (46787/125000)⟩, ⟨15, true, (330267/1000000)⟩, ⟨469, false, (519431/1000000)⟩, ⟨47, true, (333141/1000000)⟩, ⟨468, true, (51329/500000)⟩, ⟨17, true, (144267/1000000)⟩, ⟨27, true, (14853/125000)⟩, ⟨26, true, (25443/250000)⟩, ⟨467, true, (29943/250000)⟩, ⟨69, true, (226559/1000000)⟩, ⟨16, true, (162977/1000000)⟩, ⟨267, true, (21519/200000)⟩, ⟨236, true, (33643/250000)⟩, ⟨36, true, (6823/50000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (18187/50000)⟩, ⟨56, true, (70249/500000)⟩, ⟨129, true, (28019/250000)⟩, ⟨357, true, (8887/50000)⟩, ⟨29, true, (3303/31250)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨289, false, (43819/50000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (187717/250000)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (109311/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (239079289431/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 20, 21, 22, 27, 28, 29, 30, 31, 34, 35, 37, 45, 46, 47, 51, 54, 58, 59, 62, 63, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 95, 96, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [59, 28, 11, 74, 65, 31, 29], ⟨68, true, (127611/1000000)⟩⟩, ⟨.polynomial 23, [50, 74, 20, 72, 7, 25, 42], ⟨146, true, (140761/1000000)⟩⟩, ⟨.polynomial 29, [17, 63, 69, 16, 12, 32, 42], ⟨456, true, (3977/25000)⟩⟩, ⟨.polynomial 68, [81, 15, 70, 76, 25, 61, 40], ⟨56, true, (29027/200000)⟩⟩, ⟨.polynomial 31, [82, 59, 76, 72, 25, 62, 49], ⟨257, true, (5469/50000)⟩⟩, ⟨.polynomial 69, [74, 53, 61, 31, 37, 28, 42], ⟨167, true, (100311/1000000)⟩⟩, ⟨.polynomial 36, [80, 2, 3], ⟨45, true, (79443/200000)⟩⟩, ⟨.polynomial 37, [81, 32, 5], ⟨14, true, (198369/500000)⟩⟩]
def state13 : List Endpoint := [⟨14, true, (198369/500000)⟩, ⟨45, true, (79443/200000)⟩, ⟨167, true, (100311/1000000)⟩, ⟨257, true, (5469/50000)⟩, ⟨56, true, (29027/200000)⟩, ⟨456, true, (3977/25000)⟩, ⟨146, true, (140761/1000000)⟩, ⟨68, true, (127611/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [82, 53, 20], ⟨69, false, (220109/500000)⟩⟩, ⟨.polynomial 39, [81, 12, 59], ⟨59, true, (175409/500000)⟩⟩, ⟨.polynomial 40, [37, 77, 10], ⟨235, true, (409317/1000000)⟩⟩, ⟨.polynomial 71, [74, 73, 5], ⟨137, true, (286311/1000000)⟩⟩, ⟨.polynomial 72, [17, 69, 66], ⟨145, true, (69931/250000)⟩⟩, ⟨.polynomial 73, [67, 65, 7], ⟨156, true, (286311/1000000)⟩⟩, ⟨.polynomial 48, [3, 53], ⟨234, true, (66619/500000)⟩⟩, ⟨.polynomial 51, [2], ⟨134, false, (180069/250000)⟩⟩]
def state14 : List Endpoint := [⟨134, false, (180069/250000)⟩, ⟨234, true, (66619/500000)⟩, ⟨156, true, (286311/1000000)⟩, ⟨145, true, (69931/250000)⟩, ⟨137, true, (286311/1000000)⟩, ⟨235, true, (409317/1000000)⟩, ⟨59, true, (175409/500000)⟩, ⟨69, false, (220109/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 52, [20], ⟨135, false, (174741/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [63, 14, 13, 91, 93, 92], ⟨36, true, (69229/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [64, 15, 14, 92, 98, 3, 7], ⟨236, true, (144097/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [63, 73, 39, 91, 95, 23, 85], ⟨347, true, (97131/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [64, 74, 40, 92, 13, 7], ⟨457, true, (95693/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [65, 75, 41, 93, 30, 80, 27], ⟨478, true, (1267/10000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [64, 71, 21, 47, 15, 9, 81], ⟨456, true, (4057/25000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [65, 72, 22, 48, 41, 80, 1], ⟨467, true, (64993/500000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (64993/500000)⟩, ⟨456, true, (4057/25000)⟩, ⟨478, true, (1267/10000)⟩, ⟨457, true, (95693/1000000)⟩, ⟨347, true, (97131/500000)⟩, ⟨236, true, (144097/1000000)⟩, ⟨36, true, (69229/500000)⟩, ⟨135, false, (174741/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [63, 1, 91, 34, 101, 16, 40], ⟨16, true, (180569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [64, 2, 92, 35, 46, 43, 97], ⟨67, true, (1643/12500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [65, 3, 93, 36, 60, 99, 16], ⟨69, true, (58291/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 25, 29, 37, 97, 92, 40], ⟨368, true, (63073/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 26, 91, 36, 108, 107, 105], ⟨26, true, (101781/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [12, 15, 92, 29, 94, 88, 35], ⟨468, true, (7429/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 84, 18, 63, 110, 108, 107], ⟨27, true, (29881/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [48, 79, 86, 7, 23, 6, 102], ⟨17, true, (8153/50000)⟩⟩]
def state16 : List Endpoint := [⟨17, true, (8153/50000)⟩, ⟨27, true, (29881/250000)⟩, ⟨468, true, (7429/62500)⟩, ⟨26, true, (101781/1000000)⟩, ⟨368, true, (63073/500000)⟩, ⟨69, true, (58291/250000)⟩, ⟨67, true, (1643/12500)⟩, ⟨16, true, (180569/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨17, true, (8153/50000)⟩, ⟨27, true, (29881/250000)⟩, ⟨468, true, (7429/62500)⟩, ⟨26, true, (101781/1000000)⟩, ⟨368, true, (63073/500000)⟩, ⟨69, true, (58291/250000)⟩, ⟨67, true, (1643/12500)⟩, ⟨16, true, (180569/1000000)⟩, ⟨467, true, (64993/500000)⟩, ⟨456, true, (4057/25000)⟩, ⟨457, true, (95693/1000000)⟩, ⟨347, true, (97131/500000)⟩, ⟨236, true, (144097/1000000)⟩, ⟨36, true, (69229/500000)⟩, ⟨134, false, (180069/250000)⟩, ⟨156, true, (286311/1000000)⟩, ⟨69, false, (220109/500000)⟩, ⟨257, true, (5469/50000)⟩, ⟨56, true, (29027/200000)⟩, ⟨146, true, (140761/1000000)⟩, ⟨269, true, (206103/1000000)⟩, ⟨126, true, (2097/12500)⟩, ⟨345, true, (25259/200000)⟩, ⟨248, true, (149809/1000000)⟩, ⟨246, true, (135609/1000000)⟩, ⟨469, false, (519431/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (18187/50000)⟩, ⟨129, true, (28019/250000)⟩, ⟨357, true, (8887/50000)⟩, ⟨29, true, (3303/31250)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨289, false, (43819/50000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (109311/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (239079289431/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 23, 27, 28, 30, 33, 34, 36, 39, 42, 49, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [25, 43, 50, 8, 64, 21, 28], ⟨127, true, (187589/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [26, 44, 51, 9, 64, 21], ⟨279, true, (40289/250000)⟩⟩, ⟨.polynomial 53, [71, 20, 11], ⟨45, true, (80083/200000)⟩⟩, ⟨.polynomial 54, [72, 10, 22], ⟨14, true, (41433/100000)⟩⟩, ⟨.polynomial 55, [73, 10, 12], ⟨47, true, (177213/500000)⟩⟩, ⟨.polynomial 0, [45, 74, 10], ⟨469, false, (256413/500000)⟩⟩, ⟨.polynomial 56, [73, 6, 55], ⟨15, true, (17453/50000)⟩⟩, ⟨.polynomial 57, [19, 27, 63], ⟨239, true, (277/625)⟩⟩]
def state17 : List Endpoint := [⟨239, true, (277/625)⟩, ⟨15, true, (17453/50000)⟩, ⟨469, false, (256413/500000)⟩, ⟨47, true, (177213/500000)⟩, ⟨14, true, (41433/100000)⟩, ⟨45, true, (80083/200000)⟩, ⟨279, true, (40289/250000)⟩, ⟨127, true, (187589/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 58, [32, 70, 17], ⟨245, true, (390889/1000000)⟩⟩, ⟨.polynomial 59, [26, 8, 58], ⟨125, true, (389969/1000000)⟩⟩, ⟨.polynomial 60, [27, 8, 55], ⟨259, true, (22721/62500)⟩⟩, ⟨.polynomial 2, [22, 66, 61], ⟨349, true, (190131/500000)⟩⟩, ⟨.polynomial 61, [70, 16, 56], ⟨138, true, (156073/500000)⟩⟩, ⟨.polynomial 74, [23, 65, 62], ⟨145, true, (281693/1000000)⟩⟩, ⟨.polynomial 62, [22, 64, 57], ⟨469, true, (157993/500000)⟩⟩, ⟨.polynomial 4, [80, 78, 7, 38, 47], ⟨234, true, (149407/1000000)⟩⟩]
def state18 : List Endpoint := [⟨234, true, (149407/1000000)⟩, ⟨469, true, (157993/500000)⟩, ⟨145, true, (281693/1000000)⟩, ⟨138, true, (156073/500000)⟩, ⟨349, true, (190131/500000)⟩, ⟨259, true, (22721/62500)⟩, ⟨125, true, (389969/1000000)⟩, ⟨245, true, (390889/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 5, [38, 3, 76, 75, 30], ⟨358, true, (144339/1000000)⟩⟩, ⟨.polynomial 7, [91, 2, 86, 80, 57], ⟨246, true, (137569/1000000)⟩⟩, ⟨.polynomial 8, [89, 72, 15, 78, 44], ⟨48, true, (42409/200000)⟩⟩, ⟨.polynomial 63, [90, 4, 88, 7, 59], ⟨346, true, (38529/250000)⟩⟩, ⟨.polynomial 64, [4, 74, 11, 80, 46], ⟨248, true, (164207/1000000)⟩⟩, ⟨.polynomial 11, [82, 75, 81, 7, 47], ⟨148, true, (43631/200000)⟩⟩, ⟨.polynomial 65, [19, 71, 89, 8, 61], ⟨457, true, (12053/125000)⟩⟩, ⟨.polynomial 66, [82, 77, 6, 9, 54], ⟨345, true, (63621/500000)⟩⟩]
def state19 : List Endpoint := [⟨345, true, (63621/500000)⟩, ⟨457, true, (12053/125000)⟩, ⟨148, true, (43631/200000)⟩, ⟨248, true, (164207/1000000)⟩, ⟨346, true, (38529/250000)⟩, ⟨48, true, (42409/200000)⟩, ⟨246, true, (137569/1000000)⟩, ⟨358, true, (144339/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 75, [93, 70, 42, 9, 40], ⟨456, true, (81559/500000)⟩⟩, ⟨.polynomial 16, [93, 68, 30, 75, 19], ⟨79, true, (168139/1000000)⟩⟩, ⟨.polynomial 18, [16, 95, 41, 100, 88, 22, 67], ⟨126, true, (35043/200000)⟩⟩, ⟨.polynomial 19, [89, 95, 73, 101, 16, 96, 68], ⟨269, true, (207641/1000000)⟩⟩, ⟨.polynomial 20, [74, 99, 84, 25, 55, 97, 68], ⟨356, true, (45891/250000)⟩⟩, ⟨.polynomial 67, [83, 42, 12, 98, 89, 47, 55], ⟨68, true, (130057/1000000)⟩⟩, ⟨.polynomial 23, [74, 98, 32, 96, 8, 35, 66], ⟨146, true, (72169/500000)⟩⟩, ⟨.polynomial 68, [104, 16, 93, 99, 34, 84, 64], ⟨56, true, (147163/1000000)⟩⟩]
def state20 : List Endpoint := [⟨56, true, (147163/1000000)⟩, ⟨146, true, (72169/500000)⟩, ⟨68, true, (130057/1000000)⟩, ⟨356, true, (45891/250000)⟩, ⟨269, true, (207641/1000000)⟩, ⟨126, true, (35043/200000)⟩, ⟨79, true, (168139/1000000)⟩, ⟨456, true, (81559/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨56, true, (147163/1000000)⟩, ⟨146, true, (72169/500000)⟩, ⟨68, true, (130057/1000000)⟩, ⟨356, true, (45891/250000)⟩, ⟨269, true, (207641/1000000)⟩, ⟨126, true, (35043/200000)⟩, ⟨79, true, (168139/1000000)⟩, ⟨456, true, (81559/500000)⟩, ⟨345, true, (63621/500000)⟩, ⟨457, true, (12053/125000)⟩, ⟨148, true, (43631/200000)⟩, ⟨248, true, (164207/1000000)⟩, ⟨346, true, (38529/250000)⟩, ⟨48, true, (42409/200000)⟩, ⟨246, true, (137569/1000000)⟩, ⟨234, true, (149407/1000000)⟩, ⟨469, true, (157993/500000)⟩, ⟨138, true, (156073/500000)⟩, ⟨15, true, (17453/50000)⟩, ⟨469, false, (256413/500000)⟩, ⟨47, true, (177213/500000)⟩, ⟨14, true, (41433/100000)⟩, ⟨17, true, (8153/50000)⟩, ⟨27, true, (29881/250000)⟩, ⟨67, true, (1643/12500)⟩, ⟨16, true, (180569/1000000)⟩, ⟨467, true, (64993/500000)⟩, ⟨236, true, (144097/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (18187/50000)⟩, ⟨357, true, (8887/50000)⟩, ⟨29, true, (3303/31250)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨289, false, (43819/50000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (109311/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 25, 26, 27, 28, 32, 33, 38, 39, 40, 44, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 31, [73, 51, 67, 64, 23, 54, 41], ⟨257, true, (54729/500000)⟩⟩, ⟨.polynomial 76, [22, 45, 53, 25, 67, 27, 42], ⟨167, true, (20809/200000)⟩⟩, ⟨.polynomial 36, [71, 2, 9], ⟨45, true, (403281/1000000)⟩⟩, ⟨.polynomial 37, [72, 28, 4], ⟨14, true, (417907/1000000)⟩⟩, ⟨.polynomial 70, [73, 45, 20], ⟨69, false, (107501/250000)⟩⟩, ⟨.polynomial 39, [72, 11, 51], ⟨59, true, (354139/1000000)⟩⟩, ⟨.polynomial 40, [33, 69, 9], ⟨235, true, (420661/1000000)⟩⟩, ⟨.polynomial 71, [66, 65, 5], ⟨137, true, (58009/200000)⟩⟩]
def state21 : List Endpoint := [⟨137, true, (58009/200000)⟩, ⟨235, true, (420661/1000000)⟩, ⟨59, true, (354139/1000000)⟩, ⟨69, false, (107501/250000)⟩, ⟨14, true, (417907/1000000)⟩, ⟨45, true, (403281/1000000)⟩, ⟨167, true, (20809/200000)⟩, ⟨257, true, (54729/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 72, [17, 61, 58], ⟨145, true, (35303/125000)⟩⟩, ⟨.polynomial 73, [59, 57, 7], ⟨156, true, (58009/200000)⟩⟩, ⟨.polynomial 50, [28], ⟨13, true, (17453/50000)⟩⟩, ⟨.polynomial 51, [2], ⟨134, false, (89697/125000)⟩⟩, ⟨.polynomial 52, [20], ⟨135, false, (436379/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [55, 20, 13, 82, 84, 83], ⟨36, true, (34833/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [56, 21, 14, 83, 89, 29, 7], ⟨236, true, (149193/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [55, 65, 37, 82, 86, 23, 77], ⟨347, true, (97471/500000)⟩⟩]
def state22 : List Endpoint := [⟨347, true, (97471/500000)⟩, ⟨236, true, (149193/1000000)⟩, ⟨36, true, (34833/250000)⟩, ⟨135, false, (436379/500000)⟩, ⟨134, false, (89697/125000)⟩, ⟨13, true, (17453/50000)⟩, ⟨156, true, (58009/200000)⟩, ⟨145, true, (35303/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [56, 66, 38, 83, 13, 7], ⟨457, true, (96933/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [57, 67, 39, 84, 30, 72, 27], ⟨478, true, (797/6250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [56, 63, 20, 43, 15, 9, 73], ⟨456, true, (20513/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [57, 64, 21, 44, 39, 72, 1], ⟨467, true, (133603/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [56, 1, 83, 34, 92, 16, 38], ⟨16, true, (187843/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [57, 2, 84, 35, 44, 41, 88], ⟨67, true, (134543/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [58, 3, 85, 36, 53, 90, 16], ⟨69, true, (117261/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 24, 28, 37, 88, 84, 40], ⟨368, true, (15933/125000)⟩⟩]
def state23 : List Endpoint := [⟨368, true, (15933/125000)⟩, ⟨69, true, (117261/500000)⟩, ⟨67, true, (134543/1000000)⟩, ⟨16, true, (187843/1000000)⟩, ⟨467, true, (133603/1000000)⟩, ⟨456, true, (20513/125000)⟩, ⟨478, true, (797/6250)⟩, ⟨457, true, (96933/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 25, 83, 36, 99, 98, 96], ⟨26, true, (50907/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [12, 15, 84, 28, 86, 80, 35], ⟨468, true, (119323/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 76, 18, 56, 101, 99, 98], ⟨27, true, (119899/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [46, 71, 78, 7, 23, 6, 93], ⟨17, true, (1057/6250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [47, 72, 79, 8, 92, 32], ⟨279, true, (16351/100000)⟩⟩, ⟨.polynomial 53, [98, 29, 10], ⟨45, true, (404267/1000000)⟩⟩, ⟨.polynomial 54, [99, 9, 31], ⟨14, true, (425181/1000000)⟩⟩, ⟨.polynomial 55, [100, 9, 11], ⟨47, true, (180573/500000)⟩⟩]
def state24 : List Endpoint := [⟨47, true, (180573/500000)⟩, ⟨14, true, (425181/1000000)⟩, ⟨45, true, (404267/1000000)⟩, ⟨279, true, (16351/100000)⟩, ⟨17, true, (1057/6250)⟩, ⟨27, true, (119899/1000000)⟩, ⟨468, true, (119323/1000000)⟩, ⟨26, true, (50907/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨47, true, (180573/500000)⟩, ⟨14, true, (425181/1000000)⟩, ⟨45, true, (404267/1000000)⟩, ⟨279, true, (16351/100000)⟩, ⟨17, true, (1057/6250)⟩, ⟨27, true, (119899/1000000)⟩, ⟨468, true, (119323/1000000)⟩, ⟨26, true, (50907/500000)⟩, ⟨368, true, (15933/125000)⟩, ⟨69, true, (117261/500000)⟩, ⟨67, true, (134543/1000000)⟩, ⟨16, true, (187843/1000000)⟩, ⟨467, true, (133603/1000000)⟩, ⟨456, true, (20513/125000)⟩, ⟨457, true, (96933/1000000)⟩, ⟨347, true, (97471/500000)⟩, ⟨236, true, (149193/1000000)⟩, ⟨36, true, (34833/250000)⟩, ⟨134, false, (89697/125000)⟩, ⟨13, true, (17453/50000)⟩, ⟨69, false, (107501/250000)⟩, ⟨257, true, (54729/500000)⟩, ⟨56, true, (147163/1000000)⟩, ⟨269, true, (207641/1000000)⟩, ⟨345, true, (63621/500000)⟩, ⟨248, true, (164207/1000000)⟩, ⟨246, true, (137569/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (18187/50000)⟩, ⟨357, true, (8887/50000)⟩, ⟨29, true, (3303/31250)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨289, false, (43819/50000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (109311/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 27, 31, 32, 36, 40, 43, 46, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 0, [40, 68, 9], ⟨469, false, (127867/250000)⟩⟩, ⟨.polynomial 56, [67, 5, 50], ⟨15, true, (4439/12500)⟩⟩, ⟨.polynomial 57, [18, 25, 58], ⟨239, true, (224917/500000)⟩⟩, ⟨.polynomial 58, [29, 65, 16], ⟨245, true, (394673/1000000)⟩⟩, ⟨.polynomial 60, [25, 7, 49], ⟨259, true, (22873/62500)⟩⟩, ⟨.polynomial 2, [20, 60, 55], ⟨349, true, (190471/500000)⟩⟩, ⟨.polynomial 61, [64, 14, 50], ⟨138, true, (39183/125000)⟩⟩, ⟨.polynomial 74, [21, 59, 56], ⟨145, true, (282933/1000000)⟩⟩]
def state25 : List Endpoint := [⟨145, true, (282933/1000000)⟩, ⟨138, true, (39183/125000)⟩, ⟨349, true, (190471/500000)⟩, ⟨259, true, (22873/62500)⟩, ⟨245, true, (394673/1000000)⟩, ⟨239, true, (224917/500000)⟩, ⟨15, true, (4439/12500)⟩, ⟨469, false, (127867/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 62, [20, 58, 51], ⟨469, true, (319603/1000000)⟩⟩, ⟨.polynomial 4, [73, 72, 6, 34, 41], ⟨234, true, (157931/1000000)⟩⟩, ⟨.polynomial 5, [34, 3, 70, 69, 28], ⟨358, true, (18191/125000)⟩⟩, ⟨.polynomial 7, [84, 2, 79, 74, 51], ⟨246, true, (138263/1000000)⟩⟩, ⟨.polynomial 8, [82, 66, 14, 72, 39], ⟨48, true, (6663/31250)⟩⟩, ⟨.polynomial 77, [83, 63, 13, 7, 53], ⟨347, true, (196931/1000000)⟩⟩, ⟨.polynomial 64, [4, 68, 10, 74, 41], ⟨248, true, (41987/250000)⟩⟩, ⟨.polynomial 11, [76, 69, 75, 7, 42], ⟨148, true, (54633/250000)⟩⟩]
def state26 : List Endpoint := [⟨148, true, (54633/250000)⟩, ⟨248, true, (41987/250000)⟩, ⟨347, true, (196931/1000000)⟩, ⟨48, true, (6663/31250)⟩, ⟨246, true, (138263/1000000)⟩, ⟨358, true, (18191/125000)⟩, ⟨234, true, (157931/1000000)⟩, ⟨469, true, (319603/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 65, [18, 65, 82, 8, 55], ⟨457, true, (12143/125000)⟩⟩, ⟨.polynomial 66, [76, 71, 6, 9, 48], ⟨345, true, (63933/500000)⟩⟩, ⟨.polynomial 75, [86, 64, 40, 9, 38], ⟨456, true, (169721/1000000)⟩⟩, ⟨.polynomial 16, [86, 62, 28, 69, 18], ⟨79, true, (2638/15625)⟩⟩, ⟨.polynomial 19, [82, 87, 66, 93, 15, 88, 61], ⟨269, true, (207969/1000000)⟩⟩, ⟨.polynomial 20, [67, 91, 77, 23, 49, 89, 61], ⟨356, true, (183991/1000000)⟩⟩, ⟨.polynomial 67, [76, 39, 11, 90, 82, 44, 49], ⟨68, true, (131301/1000000)⟩⟩, ⟨.polynomial 23, [67, 90, 29, 88, 7, 32, 59], ⟨146, true, (72413/500000)⟩⟩]
def state27 : List Endpoint := [⟨146, true, (72413/500000)⟩, ⟨68, true, (131301/1000000)⟩, ⟨356, true, (183991/1000000)⟩, ⟨269, true, (207969/1000000)⟩, ⟨79, true, (2638/15625)⟩, ⟨456, true, (169721/1000000)⟩, ⟨345, true, (63933/500000)⟩, ⟨457, true, (12143/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 78, [83, 31, 22, 40, 43, 86, 66], ⟨126, true, (178507/1000000)⟩⟩, ⟨.polynomial 68, [97, 16, 87, 92, 32, 78, 58], ⟨56, true, (36971/250000)⟩⟩, ⟨.polynomial 31, [98, 76, 92, 89, 31, 79, 66], ⟨257, true, (109499/1000000)⟩⟩, ⟨.polynomial 76, [28, 70, 78, 37, 92, 39, 67], ⟨167, true, (106681/1000000)⟩⟩, ⟨.polynomial 36, [96, 2, 9], ⟨45, true, (82121/200000)⟩⟩, ⟨.polynomial 37, [97, 40, 5], ⟨14, true, (425669/1000000)⟩⟩, ⟨.polynomial 70, [98, 70, 21], ⟨69, false, (426387/1000000)⟩⟩, ⟨.polynomial 39, [97, 11, 76], ⟨59, true, (22177/62500)⟩⟩]
def state28 : List Endpoint := [⟨59, true, (22177/62500)⟩, ⟨69, false, (426387/1000000)⟩, ⟨14, true, (425669/1000000)⟩, ⟨45, true, (82121/200000)⟩, ⟨167, true, (106681/1000000)⟩, ⟨257, true, (109499/1000000)⟩, ⟨56, true, (36971/250000)⟩, ⟨126, true, (178507/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 40, [48, 94, 10], ⟨235, true, (53273/125000)⟩⟩, ⟨.polynomial 41, [21, 95, 14], ⟨245, true, (50123/125000)⟩⟩, ⟨.polynomial 44, [20, 89, 84], ⟨349, true, (382931/1000000)⟩⟩, ⟨.polynomial 71, [93, 92, 7], ⟨137, true, (292681/1000000)⟩⟩, ⟨.polynomial 72, [19, 88, 85], ⟨145, true, (35393/125000)⟩⟩, ⟨.polynomial 73, [86, 84, 9], ⟨156, true, (292681/1000000)⟩⟩, ⟨.polynomial 50, [36], ⟨13, true, (4439/12500)⟩⟩, ⟨.polynomial 51, [2], ⟨134, false, (89607/125000)⟩⟩]
def state29 : List Endpoint := [⟨134, false, (89607/125000)⟩, ⟨13, true, (4439/12500)⟩, ⟨156, true, (292681/1000000)⟩, ⟨145, true, (35393/125000)⟩, ⟨137, true, (292681/1000000)⟩, ⟨349, true, (382931/1000000)⟩, ⟨245, true, (50123/125000)⟩, ⟨235, true, (53273/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 52, [22], ⟨135, false, (436067/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [82, 22, 15, 109, 111, 110], ⟨36, true, (69821/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [83, 23, 16, 110, 116, 32, 9], ⟨236, true, (151823/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [83, 34, 52, 111, 113, 8], ⟨346, true, (155693/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,4, false⟩, [84, 94, 24, 44, 114, 9], ⟨347, true, (197787/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [84, 94, 49, 111, 16, 8], ⟨457, true, (9807/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [85, 95, 50, 112, 33, 100, 30], ⟨478, true, (127739/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [84, 91, 24, 58, 47, 99, 0], ⟨467, true, (67411/500000)⟩⟩]
def state30 : List Endpoint := [⟨467, true, (67411/500000)⟩, ⟨478, true, (127739/1000000)⟩, ⟨457, true, (9807/100000)⟩, ⟨347, true, (197787/1000000)⟩, ⟨346, true, (155693/1000000)⟩, ⟨236, true, (151823/1000000)⟩, ⟨36, true, (69821/500000)⟩, ⟨135, false, (436067/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨467, true, (67411/500000)⟩, ⟨457, true, (9807/100000)⟩, ⟨347, true, (197787/1000000)⟩, ⟨346, true, (155693/1000000)⟩, ⟨236, true, (151823/1000000)⟩, ⟨36, true, (69821/500000)⟩, ⟨135, false, (436067/500000)⟩, ⟨134, false, (89607/125000)⟩, ⟨13, true, (4439/12500)⟩, ⟨156, true, (292681/1000000)⟩, ⟨137, true, (292681/1000000)⟩, ⟨245, true, (50123/125000)⟩, ⟨59, true, (22177/62500)⟩, ⟨69, false, (426387/1000000)⟩, ⟨14, true, (425669/1000000)⟩, ⟨45, true, (82121/200000)⟩, ⟨257, true, (109499/1000000)⟩, ⟨56, true, (36971/250000)⟩, ⟨126, true, (178507/1000000)⟩, ⟨146, true, (72413/500000)⟩, ⟨356, true, (183991/1000000)⟩, ⟨269, true, (207969/1000000)⟩, ⟨456, true, (169721/1000000)⟩, ⟨345, true, (63933/500000)⟩, ⟨148, true, (54633/250000)⟩, ⟨248, true, (41987/250000)⟩, ⟨246, true, (138263/1000000)⟩, ⟨138, true, (39183/125000)⟩, ⟨15, true, (4439/12500)⟩, ⟨469, false, (127867/250000)⟩, ⟨47, true, (180573/500000)⟩, ⟨27, true, (119899/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (18187/50000)⟩, ⟨357, true, (8887/50000)⟩, ⟨29, true, (3303/31250)⟩, ⟨158, false, (103347058247/125000000000)⟩, ⟨289, false, (43819/50000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (109311/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 29, 30, 32, 33, 36, 41, 46, 47, 48, 53, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [40, 22, 67, 26, 76, 14, 28], ⟨16, true, (190361/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [41, 23, 68, 27, 32, 31, 72], ⟨67, true, (135757/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [42, 24, 69, 28, 37, 74, 14], ⟨69, true, (234911/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [42, 22, 21, 29, 72, 68, 30], ⟨368, true, (63923/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 23, 67, 7, 83, 82, 80], ⟨26, true, (101823/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [11, 14, 68, 25, 70, 64, 29], ⟨468, true, (119483/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 60, 16, 40, 85, 83, 82], ⟨27, true, (120163/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [36, 55, 62, 7, 21, 6, 77], ⟨17, true, (21399/125000)⟩⟩]
def state31 : List Endpoint := [⟨17, true, (21399/125000)⟩, ⟨27, true, (120163/1000000)⟩, ⟨468, true, (119483/1000000)⟩, ⟨26, true, (101823/1000000)⟩, ⟨368, true, (63923/500000)⟩, ⟨69, true, (234911/1000000)⟩, ⟨67, true, (135757/1000000)⟩, ⟨16, true, (190361/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [37, 56, 63, 8, 76, 29], ⟨279, true, (41001/250000)⟩⟩, ⟨.polynomial 54, [82, 8, 28], ⟨14, true, (428187/1000000)⟩⟩, ⟨.polynomial 55, [83, 8, 10], ⟨47, true, (363579/1000000)⟩⟩, ⟨.polynomial 0, [56, 84, 8], ⟨469, false, (511079/1000000)⟩⟩, ⟨.polynomial 56, [83, 4, 66], ⟨15, true, (44649/125000)⟩⟩, ⟨.polynomial 57, [17, 34, 74], ⟨239, true, (56599/125000)⟩⟩, ⟨.polynomial 60, [30, 5, 64], ⟨259, true, (366503/1000000)⟩⟩, ⟨.polynomial 2, [17, 75, 70], ⟨349, true, (383787/1000000)⟩⟩]
def state32 : List Endpoint := [⟨349, true, (383787/1000000)⟩, ⟨259, true, (366503/1000000)⟩, ⟨239, true, (56599/125000)⟩, ⟨15, true, (44649/125000)⟩, ⟨469, false, (511079/1000000)⟩, ⟨47, true, (363579/1000000)⟩, ⟨14, true, (428187/1000000)⟩, ⟨279, true, (41001/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 61, [79, 12, 65], ⟨138, true, (156923/500000)⟩⟩, ⟨.polynomial 74, [18, 74, 71], ⟨145, true, (28407/100000)⟩⟩, ⟨.polynomial 62, [18, 73, 66], ⟨469, true, (160411/500000)⟩⟩, ⟨.polynomial 4, [88, 87, 5, 44, 56], ⟨234, true, (80209/500000)⟩⟩, ⟨.polynomial 5, [43, 3, 85, 84, 27], ⟨358, true, (29203/200000)⟩⟩, ⟨.polynomial 7, [99, 2, 94, 89, 66], ⟨246, true, (138497/1000000)⟩⟩, ⟨.polynomial 8, [97, 81, 37, 87, 54], ⟨48, true, (107571/500000)⟩⟩, ⟨.polynomial 77, [98, 78, 12, 7, 68], ⟨347, true, (49817/250000)⟩⟩]
def state33 : List Endpoint := [⟨347, true, (49817/250000)⟩, ⟨48, true, (107571/500000)⟩, ⟨246, true, (138497/1000000)⟩, ⟨358, true, (29203/200000)⟩, ⟨234, true, (80209/500000)⟩, ⟨469, true, (160411/500000)⟩, ⟨145, true, (28407/100000)⟩, ⟨138, true, (156923/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 64, [4, 83, 35, 89, 56], ⟨248, true, (85311/500000)⟩⟩, ⟨.polynomial 11, [91, 84, 90, 7, 57], ⟨148, true, (109439/500000)⟩⟩, ⟨.polynomial 65, [41, 80, 97, 8, 70], ⟨457, true, (98201/1000000)⟩⟩, ⟨.polynomial 66, [91, 86, 6, 9, 63], ⟨345, true, (128233/1000000)⟩⟩, ⟨.polynomial 75, [101, 79, 45, 9, 41], ⟨456, true, (43031/250000)⟩⟩, ⟨.polynomial 16, [101, 77, 26, 84, 17], ⟨79, true, (21129/125000)⟩⟩, ⟨.polynomial 19, [97, 102, 81, 108, 15, 103, 76], ⟨269, true, (208041/1000000)⟩⟩, ⟨.polynomial 20, [82, 106, 92, 46, 64, 104, 76], ⟨356, true, (184693/1000000)⟩⟩]
def state34 : List Endpoint := [⟨356, true, (184693/1000000)⟩, ⟨269, true, (208041/1000000)⟩, ⟨79, true, (21129/125000)⟩, ⟨456, true, (43031/250000)⟩, ⟨345, true, (128233/1000000)⟩, ⟨457, true, (98201/1000000)⟩, ⟨148, true, (109439/500000)⟩, ⟨248, true, (85311/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨356, true, (184693/1000000)⟩, ⟨269, true, (208041/1000000)⟩, ⟨79, true, (21129/125000)⟩, ⟨456, true, (43031/250000)⟩, ⟨345, true, (128233/1000000)⟩, ⟨457, true, (98201/1000000)⟩, ⟨148, true, (109439/500000)⟩, ⟨248, true, (85311/500000)⟩, ⟨347, true, (49817/250000)⟩, ⟨48, true, (107571/500000)⟩, ⟨246, true, (138497/1000000)⟩, ⟨358, true, (29203/200000)⟩, ⟨234, true, (80209/500000)⟩, ⟨469, true, (160411/500000)⟩, ⟨138, true, (156923/500000)⟩, ⟨15, true, (44649/125000)⟩, ⟨469, false, (511079/1000000)⟩, ⟨47, true, (363579/1000000)⟩, ⟨14, true, (428187/1000000)⟩, ⟨17, true, (21399/125000)⟩, ⟨27, true, (120163/1000000)⟩, ⟨468, true, (119483/1000000)⟩, ⟨26, true, (101823/1000000)⟩, ⟨69, true, (234911/1000000)⟩, ⟨67, true, (135757/1000000)⟩, ⟨16, true, (190361/1000000)⟩, ⟨467, true, (67411/500000)⟩, ⟨236, true, (151823/1000000)⟩, ⟨36, true, (69821/500000)⟩, ⟨13, true, (4439/12500)⟩, ⟨56, true, (36971/250000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (18187/50000)⟩, ⟨357, true, (8887/50000)⟩, ⟨29, true, (3303/31250)⟩, ⟨289, false, (43819/50000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (109311/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 32, 36, 37, 40, 49, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 67, [57, 28, 11, 71, 63, 30, 31], ⟨68, true, (65881/500000)⟩⟩, ⟨.polynomial 23, [48, 71, 22, 69, 7, 24, 40], ⟨146, true, (18129/125000)⟩⟩, ⟨.polynomial 78, [64, 24, 17, 29, 31, 67, 47], ⟨126, true, (180587/1000000)⟩⟩, ⟨.polynomial 68, [78, 16, 68, 73, 25, 59, 39], ⟨56, true, (148127/1000000)⟩⟩, ⟨.polynomial 31, [79, 57, 73, 70, 24, 60, 47], ⟨257, true, (109529/1000000)⟩⟩, ⟨.polynomial 76, [23, 51, 59, 29, 73, 31, 48], ⟨167, true, (107553/1000000)⟩⟩, ⟨.polynomial 36, [77, 2, 9], ⟨45, true, (413251/1000000)⟩⟩, ⟨.polynomial 37, [78, 32, 5], ⟨14, true, (428393/1000000)⟩⟩]
def state35 : List Endpoint := [⟨14, true, (428393/1000000)⟩, ⟨45, true, (413251/1000000)⟩, ⟨167, true, (107553/1000000)⟩, ⟨257, true, (109529/1000000)⟩, ⟨56, true, (148127/1000000)⟩, ⟨126, true, (180587/1000000)⟩, ⟨146, true, (18129/125000)⟩, ⟨68, true, (65881/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 70, [79, 51, 21], ⟨69, false, (26573/62500)⟩⟩, ⟨.polynomial 39, [78, 11, 57], ⟨59, true, (44379/125000)⟩⟩, ⟨.polynomial 40, [37, 75, 10], ⟨235, true, (107379/250000)⟩⟩, ⟨.polynomial 41, [21, 76, 14], ⟨245, true, (403621/1000000)⟩⟩, ⟨.polynomial 44, [20, 70, 65], ⟨349, true, (96317/250000)⟩⟩, ⟨.polynomial 71, [74, 73, 7], ⟨137, true, (293553/1000000)⟩⟩, ⟨.polynomial 72, [19, 69, 66], ⟨145, true, (284201/1000000)⟩⟩, ⟨.polynomial 73, [67, 65, 9], ⟨156, true, (293553/1000000)⟩⟩]
def state36 : List Endpoint := [⟨156, true, (293553/1000000)⟩, ⟨145, true, (284201/1000000)⟩, ⟨137, true, (293553/1000000)⟩, ⟨349, true, (96317/250000)⟩, ⟨245, true, (403621/1000000)⟩, ⟨235, true, (107379/250000)⟩, ⟨59, true, (44379/125000)⟩, ⟨69, false, (26573/62500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 50, [31], ⟨13, true, (44649/125000)⟩⟩, ⟨.polynomial 51, [2], ⟨134, false, (715799/1000000)⟩⟩, ⟨.polynomial 52, [22], ⟨135, false, (871767/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [63, 22, 15, 90, 92, 91], ⟨36, true, (139747/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [64, 23, 16, 91, 97, 32, 9], ⟨236, true, (152829/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [64, 34, 44, 92, 94, 8], ⟨346, true, (4887/31250)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,4, false⟩, [65, 75, 24, 39, 95, 9], ⟨347, true, (19991/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [65, 75, 42, 92, 16, 8], ⟨457, true, (98593/1000000)⟩⟩]
def state37 : List Endpoint := [⟨457, true, (98593/1000000)⟩, ⟨347, true, (19991/100000)⟩, ⟨346, true, (4887/31250)⟩, ⟨236, true, (152829/1000000)⟩, ⟨36, true, (139747/1000000)⟩, ⟨135, false, (871767/1000000)⟩, ⟨134, false, (715799/1000000)⟩, ⟨13, true, (44649/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [66, 76, 43, 93, 33, 81, 30], ⟨478, true, (6403/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [65, 72, 24, 50, 42, 80, 0], ⟨467, true, (3383/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [64, 29, 91, 36, 100, 18, 41], ⟨16, true, (191233/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [65, 30, 92, 37, 47, 44, 96], ⟨67, true, (27249/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [66, 31, 93, 38, 62, 98, 18], ⟨69, true, (47007/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 27, 26, 39, 96, 92, 43], ⟨368, true, (63983/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 28, 91, 8, 107, 106, 104], ⟨26, true, (25459/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [12, 15, 92, 31, 94, 88, 37], ⟨468, true, (29917/250000)⟩⟩]
def state38 : List Endpoint := [⟨468, true, (29917/250000)⟩, ⟨26, true, (25459/250000)⟩, ⟨368, true, (63983/500000)⟩, ⟨69, true, (47007/200000)⟩, ⟨67, true, (27249/200000)⟩, ⟨16, true, (191233/1000000)⟩, ⟨467, true, (3383/25000)⟩, ⟨478, true, (6403/50000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨468, true, (29917/250000)⟩, ⟨26, true, (25459/250000)⟩, ⟨368, true, (63983/500000)⟩, ⟨69, true, (47007/200000)⟩, ⟨67, true, (27249/200000)⟩, ⟨16, true, (191233/1000000)⟩, ⟨467, true, (3383/25000)⟩, ⟨457, true, (98593/1000000)⟩, ⟨347, true, (19991/100000)⟩, ⟨236, true, (152829/1000000)⟩, ⟨36, true, (139747/1000000)⟩, ⟨135, false, (871767/1000000)⟩, ⟨134, false, (715799/1000000)⟩, ⟨13, true, (44649/125000)⟩, ⟨137, true, (293553/1000000)⟩, ⟨245, true, (403621/1000000)⟩, ⟨69, false, (26573/62500)⟩, ⟨14, true, (428393/1000000)⟩, ⟨45, true, (413251/1000000)⟩, ⟨257, true, (109529/1000000)⟩, ⟨56, true, (148127/1000000)⟩, ⟨146, true, (18129/125000)⟩, ⟨269, true, (208041/1000000)⟩, ⟨345, true, (128233/1000000)⟩, ⟨248, true, (85311/500000)⟩, ⟨469, false, (511079/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (18187/50000)⟩, ⟨357, true, (8887/50000)⟩, ⟨29, true, (3303/31250)⟩, ⟨289, false, (43819/50000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (109311/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 18, 20, 23, 24, 25, 27, 28, 30, 33, 36, 39, 48, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 47, 14, 28, 72, 70, 69], ⟨27, true, (24051/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [26, 42, 49, 7, 18, 6, 64], ⟨17, true, (85953/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [27, 43, 50, 8, 63, 24], ⟨279, true, (82071/500000)⟩⟩, ⟨.polynomial 54, [69, 8, 24], ⟨14, true, (85853/200000)⟩⟩, ⟨.polynomial 55, [70, 8, 10], ⟨47, true, (72913/200000)⟩⟩, ⟨.polynomial 0, [43, 71, 8], ⟨469, false, (102191/200000)⟩⟩, ⟨.polynomial 56, [70, 4, 53], ⟨15, true, (178953/500000)⟩⟩, ⟨.polynomial 57, [16, 29, 61], ⟨239, true, (45387/100000)⟩⟩]
def state39 : List Endpoint := [⟨239, true, (45387/100000)⟩, ⟨15, true, (178953/500000)⟩, ⟨469, false, (102191/200000)⟩, ⟨47, true, (72913/200000)⟩, ⟨14, true, (85853/200000)⟩, ⟨279, true, (82071/500000)⟩, ⟨17, true, (85953/500000)⟩, ⟨27, true, (24051/200000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 60, [27, 5, 51], ⟨259, true, (366671/1000000)⟩⟩, ⟨.polynomial 2, [17, 62, 57], ⟨349, true, (38591/100000)⟩⟩, ⟨.polynomial 61, [66, 12, 52], ⟨138, true, (156983/500000)⟩⟩, ⟨.polynomial 74, [18, 61, 58], ⟨145, true, (284593/1000000)⟩⟩, ⟨.polynomial 62, [18, 60, 53], ⟨469, true, (8033/25000)⟩⟩, ⟨.polynomial 4, [75, 74, 5, 37, 43], ⟨234, true, (162009/1000000)⟩⟩, ⟨.polynomial 5, [37, 3, 72, 71, 26], ⟨358, true, (146413/1000000)⟩⟩, ⟨.polynomial 7, [86, 2, 81, 76, 53], ⟨246, true, (4331/31250)⟩⟩]
def state40 : List Endpoint := [⟨246, true, (4331/31250)⟩, ⟨358, true, (146413/1000000)⟩, ⟨234, true, (162009/1000000)⟩, ⟨469, true, (8033/25000)⟩, ⟨145, true, (284593/1000000)⟩, ⟨138, true, (156983/500000)⟩, ⟨349, true, (38591/100000)⟩, ⟨259, true, (366671/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 8, [84, 68, 34, 74, 42], ⟨48, true, (107973/500000)⟩⟩, ⟨.polynomial 77, [85, 65, 12, 7, 55], ⟨347, true, (100321/500000)⟩⟩, ⟨.polynomial 64, [4, 70, 33, 76, 44], ⟨248, true, (171907/1000000)⟩⟩, ⟨.polynomial 11, [78, 71, 77, 7, 45], ⟨148, true, (219037/1000000)⟩⟩, ⟨.polynomial 79, [87, 72, 38, 5, 56], ⟨345, true, (128853/1000000)⟩⟩, ⟨.polynomial 65, [39, 68, 85, 9, 58], ⟨457, true, (98649/1000000)⟩⟩, ⟨.polynomial 75, [88, 66, 42, 9, 38], ⟨456, true, (86487/500000)⟩⟩, ⟨.polynomial 16, [88, 64, 26, 71, 17], ⟨79, true, (33819/200000)⟩⟩]
def state41 : List Endpoint := [⟨79, true, (33819/200000)⟩, ⟨456, true, (86487/500000)⟩, ⟨457, true, (98649/1000000)⟩, ⟨345, true, (128853/1000000)⟩, ⟨148, true, (219037/1000000)⟩, ⟨248, true, (171907/1000000)⟩, ⟨347, true, (100321/500000)⟩, ⟨48, true, (107973/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 19, [84, 89, 68, 95, 15, 90, 63], ⟨269, true, (3251/15625)⟩⟩, ⟨.polynomial 20, [69, 93, 79, 43, 52, 91, 63], ⟨356, true, (184987/1000000)⟩⟩, ⟨.polynomial 67, [78, 36, 11, 92, 84, 46, 52], ⟨68, true, (131989/1000000)⟩⟩, ⟨.polynomial 23, [69, 92, 27, 90, 7, 30, 61], ⟨146, true, (72563/500000)⟩⟩, ⟨.polynomial 78, [85, 29, 21, 37, 41, 88, 68], ⟨126, true, (181353/1000000)⟩⟩, ⟨.polynomial 68, [99, 16, 89, 94, 30, 80, 60], ⟨56, true, (148227/1000000)⟩⟩, ⟨.polynomial 31, [100, 78, 94, 91, 29, 81, 68], ⟨257, true, (109539/1000000)⟩⟩, ⟨.polynomial 76, [27, 72, 80, 35, 94, 37, 69], ⟨167, true, (10789/100000)⟩⟩]
def state42 : List Endpoint := [⟨167, true, (10789/100000)⟩, ⟨257, true, (109539/1000000)⟩, ⟨56, true, (148227/1000000)⟩, ⟨126, true, (181353/1000000)⟩, ⟨146, true, (72563/500000)⟩, ⟨68, true, (131989/1000000)⟩, ⟨356, true, (184987/1000000)⟩, ⟨269, true, (3251/15625)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 36, [98, 2, 9], ⟨45, true, (414201/1000000)⟩⟩, ⟨.polynomial 37, [99, 38, 5], ⟨14, true, (429359/1000000)⟩⟩, ⟨.polynomial 70, [100, 72, 21], ⟨69, false, (42467/100000)⟩⟩, ⟨.polynomial 39, [99, 11, 78], ⟨59, true, (71019/200000)⟩⟩, ⟨.polynomial 40, [45, 96, 10], ⟨235, true, (13463/31250)⟩⟩, ⟨.polynomial 41, [21, 97, 14], ⟨245, true, (202283/500000)⟩⟩, ⟨.polynomial 44, [20, 91, 86], ⟨349, true, (193321/500000)⟩⟩, ⟨.polynomial 71, [95, 94, 7], ⟨137, true, (29389/100000)⟩⟩]
def state43 : List Endpoint := [⟨137, true, (29389/100000)⟩, ⟨349, true, (193321/500000)⟩, ⟨245, true, (202283/500000)⟩, ⟨235, true, (13463/31250)⟩, ⟨59, true, (71019/200000)⟩, ⟨69, false, (42467/100000)⟩, ⟨14, true, (429359/1000000)⟩, ⟨45, true, (414201/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨137, true, (29389/100000)⟩, ⟨349, true, (193321/500000)⟩, ⟨245, true, (202283/500000)⟩, ⟨235, true, (13463/31250)⟩, ⟨59, true, (71019/200000)⟩, ⟨69, false, (42467/100000)⟩, ⟨14, true, (429359/1000000)⟩, ⟨45, true, (414201/1000000)⟩, ⟨167, true, (10789/100000)⟩, ⟨257, true, (109539/1000000)⟩, ⟨56, true, (148227/1000000)⟩, ⟨126, true, (181353/1000000)⟩, ⟨146, true, (72563/500000)⟩, ⟨68, true, (131989/1000000)⟩, ⟨356, true, (184987/1000000)⟩, ⟨269, true, (3251/15625)⟩, ⟨79, true, (33819/200000)⟩, ⟨456, true, (86487/500000)⟩, ⟨457, true, (98649/1000000)⟩, ⟨345, true, (128853/1000000)⟩, ⟨148, true, (219037/1000000)⟩, ⟨248, true, (171907/1000000)⟩, ⟨48, true, (107973/500000)⟩, ⟨246, true, (4331/31250)⟩, ⟨234, true, (162009/1000000)⟩, ⟨469, true, (8033/25000)⟩, ⟨138, true, (156983/500000)⟩, ⟨15, true, (178953/500000)⟩, ⟨469, false, (102191/200000)⟩, ⟨47, true, (72913/200000)⟩, ⟨17, true, (85953/500000)⟩, ⟨27, true, (24051/200000)⟩, ⟨69, true, (47007/200000)⟩, ⟨16, true, (191233/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (18187/50000)⟩, ⟨357, true, (8887/50000)⟩, ⟨29, true, (3303/31250)⟩, ⟨289, false, (43819/50000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (109311/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 29, 33, 34, 35, 38, 39, 43, 45, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 72, [18, 58, 55], ⟨145, true, (284649/1000000)⟩⟩, ⟨.polynomial 73, [56, 54, 9], ⟨156, true, (29389/100000)⟩⟩, ⟨.polynomial 50, [29], ⟨13, true, (178953/500000)⟩⟩, ⟨.polynomial 51, [2], ⟨134, false, (715351/1000000)⟩⟩, ⟨.polynomial 52, [23], ⟨135, false, (871147/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [52, 22, 15, 79, 81, 80], ⟨36, true, (13979/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [53, 23, 16, 80, 86, 30, 9], ⟨236, true, (38339/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [53, 32, 39, 81, 83, 8], ⟨346, true, (156713/1000000)⟩⟩]
def state44 : List Endpoint := [⟨346, true, (156713/1000000)⟩, ⟨236, true, (38339/250000)⟩, ⟨36, true, (13979/100000)⟩, ⟨135, false, (871147/1000000)⟩, ⟨134, false, (715351/1000000)⟩, ⟨13, true, (178953/500000)⟩, ⟨156, true, (29389/100000)⟩, ⟨145, true, (284649/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 3,4, false⟩, [54, 64, 24, 37, 84, 9], ⟨347, true, (628/3125)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [54, 64, 39, 81, 16, 8], ⟨457, true, (98791/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [55, 65, 40, 82, 32, 70, 30], ⟨478, true, (32049/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [54, 61, 24, 44, 40, 69, 0], ⟨467, true, (135517/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [53, 29, 80, 35, 89, 18, 39], ⟨16, true, (191543/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [54, 30, 81, 36, 44, 42, 85], ⟨67, true, (68217/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [55, 31, 82, 37, 51, 87, 18], ⟨69, true, (117541/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 27, 26, 38, 85, 81, 41], ⟨368, true, (128009/1000000)⟩⟩]
def state45 : List Endpoint := [⟨368, true, (128009/1000000)⟩, ⟨69, true, (117541/500000)⟩, ⟨67, true, (68217/500000)⟩, ⟨16, true, (191543/1000000)⟩, ⟨467, true, (135517/1000000)⟩, ⟨478, true, (32049/250000)⟩, ⟨457, true, (98791/1000000)⟩, ⟨347, true, (628/3125)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 28, 80, 8, 96, 95, 93], ⟨26, true, (101841/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [12, 15, 81, 31, 83, 77, 37], ⟨468, true, (119763/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 73, 18, 54, 98, 96, 95], ⟨27, true, (60153/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [47, 68, 75, 7, 25, 6, 90], ⟨17, true, (172157/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [48, 69, 76, 8, 89, 35], ⟨279, true, (82093/500000)⟩⟩, ⟨.polynomial 54, [95, 8, 33], ⟨14, true, (429669/1000000)⟩⟩, ⟨.polynomial 55, [96, 8, 10], ⟨47, true, (364951/1000000)⟩⟩, ⟨.polynomial 0, [69, 97, 8], ⟨469, false, (127727/250000)⟩⟩]
def state46 : List Endpoint := [⟨469, false, (127727/250000)⟩, ⟨47, true, (364951/1000000)⟩, ⟨14, true, (429669/1000000)⟩, ⟨279, true, (82093/500000)⟩, ⟨17, true, (172157/1000000)⟩, ⟨27, true, (60153/500000)⟩, ⟨468, true, (119763/1000000)⟩, ⟨26, true, (101841/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 56, [96, 4, 79], ⟨15, true, (358157/1000000)⟩⟩, ⟨.polynomial 57, [18, 40, 87], ⟨239, true, (22721/50000)⟩⟩, ⟨.polynomial 60, [35, 5, 77], ⟨259, true, (14669/40000)⟩⟩, ⟨.polynomial 2, [18, 88, 83], ⟨349, true, (4837/12500)⟩⟩, ⟨.polynomial 61, [92, 12, 78], ⟨138, true, (314009/1000000)⟩⟩, ⟨.polynomial 74, [19, 87, 84], ⟨145, true, (284791/1000000)⟩⟩, ⟨.polynomial 62, [18, 86, 79], ⟨469, true, (321517/1000000)⟩⟩, ⟨.polynomial 4, [101, 100, 5, 52, 69], ⟨234, true, (162783/1000000)⟩⟩]
def state47 : List Endpoint := [⟨234, true, (162783/1000000)⟩, ⟨469, true, (321517/1000000)⟩, ⟨145, true, (284791/1000000)⟩, ⟨138, true, (314009/1000000)⟩, ⟨349, true, (4837/12500)⟩, ⟨259, true, (14669/40000)⟩, ⟨239, true, (22721/50000)⟩, ⟨15, true, (358157/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨234, true, (162783/1000000)⟩, ⟨469, true, (321517/1000000)⟩, ⟨145, true, (284791/1000000)⟩, ⟨138, true, (314009/1000000)⟩, ⟨349, true, (4837/12500)⟩, ⟨259, true, (14669/40000)⟩, ⟨15, true, (358157/1000000)⟩, ⟨469, false, (127727/250000)⟩, ⟨47, true, (364951/1000000)⟩, ⟨14, true, (429669/1000000)⟩, ⟨17, true, (172157/1000000)⟩, ⟨27, true, (60153/500000)⟩, ⟨468, true, (119763/1000000)⟩, ⟨26, true, (101841/1000000)⟩, ⟨69, true, (117541/500000)⟩, ⟨67, true, (68217/500000)⟩, ⟨16, true, (191543/1000000)⟩, ⟨467, true, (135517/1000000)⟩, ⟨236, true, (38339/250000)⟩, ⟨36, true, (13979/100000)⟩, ⟨134, false, (715351/1000000)⟩, ⟨13, true, (178953/500000)⟩, ⟨245, true, (202283/500000)⟩, ⟨69, false, (42467/100000)⟩, ⟨45, true, (414201/1000000)⟩, ⟨56, true, (148227/1000000)⟩, ⟨345, true, (128853/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (18187/50000)⟩, ⟨357, true, (8887/50000)⟩, ⟨29, true, (3303/31250)⟩, ⟨289, false, (43819/50000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (109311/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 25, 26, 28, 29, 34, 37, 39, 42, 51, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 5, [26, 3, 59, 58, 20], ⟨358, true, (29357/200000)⟩⟩, ⟨.polynomial 7, [73, 2, 68, 63, 40], ⟨246, true, (13863/100000)⟩⟩, ⟨.polynomial 8, [71, 55, 26, 61, 29], ⟨48, true, (43247/200000)⟩⟩, ⟨.polynomial 77, [72, 52, 11, 7, 42], ⟨347, true, (50319/250000)⟩⟩, ⟨.polynomial 64, [4, 57, 26, 63, 31], ⟨248, true, (172429/1000000)⟩⟩, ⟨.polynomial 11, [65, 58, 64, 7, 32], ⟨148, true, (219097/1000000)⟩⟩, ⟨.polynomial 79, [74, 59, 30, 5, 43], ⟨345, true, (32297/250000)⟩⟩, ⟨.polynomial 65, [31, 55, 72, 9, 45], ⟨457, true, (98811/1000000)⟩⟩]
def state48 : List Endpoint := [⟨457, true, (98811/1000000)⟩, ⟨345, true, (32297/250000)⟩, ⟨148, true, (219097/1000000)⟩, ⟨248, true, (172429/1000000)⟩, ⟨347, true, (50319/250000)⟩, ⟨48, true, (43247/200000)⟩, ⟨246, true, (13863/100000)⟩, ⟨358, true, (29357/200000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 75, [75, 53, 33, 9, 31], ⟨456, true, (173321/1000000)⟩⟩, ⟨.polynomial 16, [75, 51, 23, 58, 16], ⟨79, true, (169119/1000000)⟩⟩, ⟨.polynomial 19, [71, 76, 55, 82, 15, 77, 50], ⟨269, true, (208071/1000000)⟩⟩, ⟨.polynomial 20, [56, 80, 66, 35, 39, 78, 50], ⟨356, true, (46273/250000)⟩⟩, ⟨.polynomial 67, [65, 31, 11, 79, 71, 37, 39], ⟨68, true, (26429/200000)⟩⟩, ⟨.polynomial 23, [56, 79, 25, 77, 7, 27, 48], ⟨146, true, (36291/250000)⟩⟩, ⟨.polynomial 78, [72, 27, 20, 32, 35, 75, 55], ⟨126, true, (181693/1000000)⟩⟩, ⟨.polynomial 68, [86, 16, 76, 81, 28, 67, 47], ⟨56, true, (148267/1000000)⟩⟩]
def state49 : List Endpoint := [⟨56, true, (148267/1000000)⟩, ⟨126, true, (181693/1000000)⟩, ⟨146, true, (36291/250000)⟩, ⟨68, true, (26429/200000)⟩, ⟨356, true, (46273/250000)⟩, ⟨269, true, (208071/1000000)⟩, ⟨79, true, (169119/1000000)⟩, ⟨456, true, (173321/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 31, [87, 65, 81, 78, 27, 68, 55], ⟨257, true, (13693/125000)⟩⟩, ⟨.polynomial 76, [26, 59, 67, 32, 81, 34, 56], ⟨167, true, (108019/1000000)⟩⟩, ⟨.polynomial 36, [85, 2, 9], ⟨45, true, (103647/250000)⟩⟩, ⟨.polynomial 37, [86, 35, 5], ⟨14, true, (429707/1000000)⟩⟩, ⟨.polynomial 70, [87, 59, 21], ⟨69, false, (424473/1000000)⟩⟩, ⟨.polynomial 39, [86, 11, 65], ⟨59, true, (355119/1000000)⟩⟩, ⟨.polynomial 40, [40, 83, 10], ⟨235, true, (53931/125000)⟩⟩, ⟨.polynomial 41, [21, 84, 14], ⟨245, true, (404951/1000000)⟩⟩]
def state50 : List Endpoint := [⟨245, true, (404951/1000000)⟩, ⟨235, true, (53931/125000)⟩, ⟨59, true, (355119/1000000)⟩, ⟨69, false, (424473/1000000)⟩, ⟨14, true, (429707/1000000)⟩, ⟨45, true, (103647/250000)⟩, ⟨167, true, (108019/1000000)⟩, ⟨257, true, (13693/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 44, [20, 78, 73], ⟨349, true, (96819/250000)⟩⟩, ⟨.polynomial 71, [82, 81, 7], ⟨137, true, (294019/1000000)⟩⟩, ⟨.polynomial 72, [18, 77, 74], ⟨145, true, (284811/1000000)⟩⟩, ⟨.polynomial 73, [75, 73, 9], ⟨156, true, (294019/1000000)⟩⟩, ⟨.polynomial 50, [34], ⟨13, true, (358157/1000000)⟩⟩, ⟨.polynomial 51, [2], ⟨134, false, (715189/1000000)⟩⟩, ⟨.polynomial 52, [23], ⟨135, false, (217703/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [71, 22, 15, 98, 100, 99], ⟨36, true, (139807/1000000)⟩⟩]
def state51 : List Endpoint := [⟨36, true, (139807/1000000)⟩, ⟨135, false, (217703/250000)⟩, ⟨134, false, (715189/1000000)⟩, ⟨13, true, (358157/1000000)⟩, ⟨156, true, (294019/1000000)⟩, ⟨145, true, (284811/1000000)⟩, ⟨137, true, (294019/1000000)⟩, ⟨349, true, (96819/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [72, 23, 16, 99, 105, 32, 9], ⟨236, true, (153611/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [72, 34, 47, 100, 102, 8], ⟨346, true, (156853/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,4, false⟩, [73, 83, 24, 42, 103, 9], ⟨347, true, (201413/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [73, 83, 45, 100, 16, 8], ⟨457, true, (98869/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [74, 84, 46, 101, 33, 89, 30], ⟨478, true, (64123/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [73, 80, 24, 53, 45, 88, 0], ⟨467, true, (16949/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [72, 29, 99, 36, 108, 18, 44], ⟨16, true, (38331/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [73, 30, 100, 37, 50, 47, 104], ⟨67, true, (136513/1000000)⟩⟩]
def state52 : List Endpoint := [⟨67, true, (136513/1000000)⟩, ⟨16, true, (38331/200000)⟩, ⟨467, true, (16949/125000)⟩, ⟨478, true, (64123/500000)⟩, ⟨457, true, (98869/1000000)⟩, ⟨347, true, (201413/1000000)⟩, ⟨346, true, (156853/1000000)⟩, ⟨236, true, (153611/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨67, true, (136513/1000000)⟩, ⟨16, true, (38331/200000)⟩, ⟨467, true, (16949/125000)⟩, ⟨457, true, (98869/1000000)⟩, ⟨347, true, (201413/1000000)⟩, ⟨346, true, (156853/1000000)⟩, ⟨236, true, (153611/1000000)⟩, ⟨36, true, (139807/1000000)⟩, ⟨135, false, (217703/250000)⟩, ⟨134, false, (715189/1000000)⟩, ⟨13, true, (358157/1000000)⟩, ⟨156, true, (294019/1000000)⟩, ⟨137, true, (294019/1000000)⟩, ⟨245, true, (404951/1000000)⟩, ⟨59, true, (355119/1000000)⟩, ⟨69, false, (424473/1000000)⟩, ⟨14, true, (429707/1000000)⟩, ⟨45, true, (103647/250000)⟩, ⟨257, true, (13693/125000)⟩, ⟨56, true, (148267/1000000)⟩, ⟨126, true, (181693/1000000)⟩, ⟨146, true, (36291/250000)⟩, ⟨356, true, (46273/250000)⟩, ⟨269, true, (208071/1000000)⟩, ⟨456, true, (173321/1000000)⟩, ⟨345, true, (32297/250000)⟩, ⟨148, true, (219097/1000000)⟩, ⟨248, true, (172429/1000000)⟩, ⟨246, true, (13863/100000)⟩, ⟨138, true, (314009/1000000)⟩, ⟨469, false, (127727/250000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (18187/50000)⟩, ⟨357, true, (8887/50000)⟩, ⟨29, true, (3303/31250)⟩, ⟨289, false, (43819/50000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (109311/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 31, 33, 34, 35, 38, 43, 47, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [38, 24, 65, 28, 34, 70, 14], ⟨69, true, (235101/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [38, 22, 21, 29, 68, 64, 30], ⟨368, true, (5121/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 23, 63, 7, 79, 78, 76], ⟨26, true, (101843/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [11, 14, 64, 25, 66, 60, 29], ⟨468, true, (59901/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 56, 16, 37, 81, 79, 78], ⟨27, true, (120329/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [35, 51, 58, 7, 21, 6, 73], ⟨17, true, (21531/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [36, 52, 59, 8, 72, 29], ⟨279, true, (82101/500000)⟩⟩, ⟨.polynomial 54, [78, 8, 28], ⟨14, true, (429819/1000000)⟩⟩]
def state53 : List Endpoint := [⟨14, true, (429819/1000000)⟩, ⟨279, true, (82101/500000)⟩, ⟨17, true, (21531/125000)⟩, ⟨27, true, (120329/1000000)⟩, ⟨468, true, (59901/500000)⟩, ⟨26, true, (101843/1000000)⟩, ⟨368, true, (5121/40000)⟩, ⟨69, true, (235101/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 55, [79, 8, 10], ⟨47, true, (73021/200000)⟩⟩, ⟨.polynomial 0, [52, 80, 8], ⟨469, false, (510889/1000000)⟩⟩, ⟨.polynomial 56, [79, 4, 62], ⟨15, true, (44781/125000)⟩⟩, ⟨.polynomial 57, [17, 34, 70], ⟨239, true, (227341/500000)⟩⟩, ⟨.polynomial 60, [30, 5, 60], ⟨259, true, (183373/500000)⟩⟩, ⟨.polynomial 2, [17, 71, 66], ⟨349, true, (387413/1000000)⟩⟩, ⟨.polynomial 61, [75, 12, 61], ⟨138, true, (12561/40000)⟩⟩, ⟨.polynomial 74, [18, 70, 67], ⟨145, true, (284869/1000000)⟩⟩]
def state54 : List Endpoint := [⟨145, true, (284869/1000000)⟩, ⟨138, true, (12561/40000)⟩, ⟨349, true, (387413/1000000)⟩, ⟨259, true, (183373/500000)⟩, ⟨239, true, (227341/500000)⟩, ⟨15, true, (44781/125000)⟩, ⟨469, false, (510889/1000000)⟩, ⟨47, true, (73021/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 62, [18, 69, 62], ⟨469, true, (40199/125000)⟩⟩, ⟨.polynomial 4, [84, 83, 5, 44, 52], ⟨234, true, (32621/200000)⟩⟩, ⟨.polynomial 5, [43, 3, 81, 80, 27], ⟨358, true, (18371/125000)⟩⟩, ⟨.polynomial 7, [95, 2, 90, 85, 62], ⟨246, true, (27729/200000)⟩⟩, ⟨.polynomial 8, [93, 77, 37, 83, 51], ⟨48, true, (216353/1000000)⟩⟩, ⟨.polynomial 77, [94, 74, 12, 7, 64], ⟨347, true, (25193/125000)⟩⟩, ⟨.polynomial 64, [4, 79, 35, 85, 53], ⟨248, true, (43161/250000)⟩⟩, ⟨.polynomial 11, [87, 80, 86, 7, 54], ⟨148, true, (219121/1000000)⟩⟩]
def state55 : List Endpoint := [⟨148, true, (219121/1000000)⟩, ⟨248, true, (43161/250000)⟩, ⟨347, true, (25193/125000)⟩, ⟨48, true, (216353/1000000)⟩, ⟨246, true, (27729/200000)⟩, ⟨358, true, (18371/125000)⟩, ⟨234, true, (32621/200000)⟩, ⟨469, true, (40199/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 79, [96, 81, 41, 5, 65], ⟨345, true, (129339/1000000)⟩⟩, ⟨.polynomial 65, [42, 77, 94, 9, 67], ⟨457, true, (98877/1000000)⟩⟩, ⟨.polynomial 75, [97, 75, 45, 9, 41], ⟨456, true, (86729/500000)⟩⟩, ⟨.polynomial 16, [97, 73, 26, 80, 17], ⟨79, true, (169129/1000000)⟩⟩, ⟨.polynomial 80, [94, 74, 51, 81, 18], ⟨279, true, (164209/1000000)⟩⟩, ⟨.polynomial 19, [94, 99, 78, 105, 16, 100, 73], ⟨269, true, (104037/500000)⟩⟩, ⟨.polynomial 20, [79, 103, 89, 47, 62, 101, 73], ⟨356, true, (37027/200000)⟩⟩, ⟨.polynomial 67, [88, 38, 12, 102, 94, 50, 62], ⟨68, true, (66109/500000)⟩⟩]
def state56 : List Endpoint := [⟨68, true, (66109/500000)⟩, ⟨356, true, (37027/200000)⟩, ⟨269, true, (104037/500000)⟩, ⟨279, true, (164209/1000000)⟩, ⟨79, true, (169129/1000000)⟩, ⟨456, true, (86729/500000)⟩, ⟨457, true, (98877/1000000)⟩, ⟨345, true, (129339/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨68, true, (66109/500000)⟩, ⟨356, true, (37027/200000)⟩, ⟨269, true, (104037/500000)⟩, ⟨279, true, (164209/1000000)⟩, ⟨79, true, (169129/1000000)⟩, ⟨456, true, (86729/500000)⟩, ⟨457, true, (98877/1000000)⟩, ⟨345, true, (129339/1000000)⟩, ⟨148, true, (219121/1000000)⟩, ⟨248, true, (43161/250000)⟩, ⟨347, true, (25193/125000)⟩, ⟨48, true, (216353/1000000)⟩, ⟨246, true, (27729/200000)⟩, ⟨234, true, (32621/200000)⟩, ⟨469, true, (40199/125000)⟩, ⟨138, true, (12561/40000)⟩, ⟨15, true, (44781/125000)⟩, ⟨469, false, (510889/1000000)⟩, ⟨47, true, (73021/200000)⟩, ⟨14, true, (429819/1000000)⟩, ⟨17, true, (21531/125000)⟩, ⟨27, true, (120329/1000000)⟩, ⟨468, true, (59901/500000)⟩, ⟨26, true, (101843/1000000)⟩, ⟨69, true, (235101/1000000)⟩, ⟨67, true, (136513/1000000)⟩, ⟨16, true, (38331/200000)⟩, ⟨467, true, (16949/125000)⟩, ⟨236, true, (153611/1000000)⟩, ⟨13, true, (358157/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (18187/50000)⟩, ⟨357, true, (8887/50000)⟩, ⟨29, true, (3303/31250)⟩, ⟨289, false, (43819/50000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (109311/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 38, 42, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 23, [46, 69, 22, 67, 8, 24, 38], ⟨146, true, (145179/1000000)⟩⟩, ⟨.polynomial 78, [62, 24, 17, 29, 30, 65, 45], ⟨126, true, (181841/1000000)⟩⟩, ⟨.polynomial 68, [76, 16, 66, 71, 25, 57, 37], ⟨56, true, (74141/500000)⟩⟩, ⟨.polynomial 31, [77, 55, 71, 68, 24, 58, 45], ⟨257, true, (109547/1000000)⟩⟩, ⟨.polynomial 76, [23, 49, 57, 29, 71, 31, 46], ⟨167, true, (10807/100000)⟩⟩, ⟨.polynomial 36, [75, 2, 10], ⟨45, true, (20737/50000)⟩⟩, ⟨.polynomial 37, [76, 32, 5], ⟨14, true, (214917/500000)⟩⟩, ⟨.polynomial 70, [77, 49, 21], ⟨69, false, (212199/500000)⟩⟩]
def state57 : List Endpoint := [⟨69, false, (212199/500000)⟩, ⟨14, true, (214917/500000)⟩, ⟨45, true, (20737/50000)⟩, ⟨167, true, (10807/100000)⟩, ⟨257, true, (109547/1000000)⟩, ⟨56, true, (74141/500000)⟩, ⟨126, true, (181841/1000000)⟩, ⟨146, true, (145179/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 39, [76, 12, 55], ⟨59, true, (355129/1000000)⟩⟩, ⟨.polynomial 40, [37, 73, 10], ⟨235, true, (215873/500000)⟩⟩, ⟨.polynomial 81, [6, 13, 57], ⟨259, true, (91689/250000)⟩⟩, ⟨.polynomial 44, [21, 68, 63], ⟨349, true, (48443/125000)⟩⟩, ⟨.polynomial 71, [72, 71, 7], ⟨137, true, (29407/100000)⟩⟩, ⟨.polynomial 72, [19, 67, 64], ⟨145, true, (284877/1000000)⟩⟩, ⟨.polynomial 73, [65, 63, 9], ⟨156, true, (29407/100000)⟩⟩, ⟨.polynomial 50, [31], ⟨13, true, (44781/125000)⟩⟩]
def state58 : List Endpoint := [⟨13, true, (44781/125000)⟩, ⟨156, true, (29407/100000)⟩, ⟨145, true, (284877/1000000)⟩, ⟨137, true, (29407/100000)⟩, ⟨349, true, (48443/125000)⟩, ⟨259, true, (91689/250000)⟩, ⟨235, true, (215873/500000)⟩, ⟨59, true, (355129/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 51, [2], ⟨134, false, (715123/1000000)⟩⟩, ⟨.polynomial 52, [24], ⟨135, false, (870661/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [61, 23, 15, 88, 90, 89], ⟨36, true, (69907/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [62, 24, 16, 89, 95, 32, 9], ⟨236, true, (76861/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [62, 34, 44, 90, 92, 8], ⟨346, true, (156909/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [62, 72, 41, 89, 15, 7], ⟨457, true, (98899/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [63, 73, 42, 90, 33, 78, 30], ⟨478, true, (64133/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [62, 69, 23, 49, 41, 77, 0], ⟨467, true, (135621/1000000)⟩⟩]
def state59 : List Endpoint := [⟨467, true, (135621/1000000)⟩, ⟨478, true, (64133/500000)⟩, ⟨457, true, (98899/1000000)⟩, ⟨346, true, (156909/1000000)⟩, ⟨236, true, (76861/500000)⟩, ⟨36, true, (69907/500000)⟩, ⟨135, false, (870661/1000000)⟩, ⟨134, false, (715123/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [61, 29, 88, 36, 97, 17, 40], ⟨16, true, (11981/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [62, 30, 89, 37, 46, 43, 93], ⟨67, true, (27309/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [63, 31, 90, 38, 59, 95, 17], ⟨69, true, (58777/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 26, 25, 39, 93, 89, 42], ⟨368, true, (128031/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 27, 88, 7, 104, 103, 101], ⟨26, true, (25461/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [11, 14, 89, 30, 91, 85, 37], ⟨468, true, (59909/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 81, 17, 62, 106, 104, 103], ⟨27, true, (60169/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [48, 76, 83, 7, 24, 6, 98], ⟨17, true, (172281/1000000)⟩⟩]
def state60 : List Endpoint := [⟨17, true, (172281/1000000)⟩, ⟨27, true, (60169/500000)⟩, ⟨468, true, (59909/500000)⟩, ⟨26, true, (25461/250000)⟩, ⟨368, true, (128031/1000000)⟩, ⟨69, true, (58777/250000)⟩, ⟨67, true, (27309/200000)⟩, ⟨16, true, (11981/62500)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨17, true, (172281/1000000)⟩, ⟨27, true, (60169/500000)⟩, ⟨468, true, (59909/500000)⟩, ⟨26, true, (25461/250000)⟩, ⟨368, true, (128031/1000000)⟩, ⟨69, true, (58777/250000)⟩, ⟨67, true, (27309/200000)⟩, ⟨16, true, (11981/62500)⟩, ⟨467, true, (135621/1000000)⟩, ⟨457, true, (98899/1000000)⟩, ⟨236, true, (76861/500000)⟩, ⟨36, true, (69907/500000)⟩, ⟨134, false, (715123/1000000)⟩, ⟨13, true, (44781/125000)⟩, ⟨259, true, (91689/250000)⟩, ⟨69, false, (212199/500000)⟩, ⟨45, true, (20737/50000)⟩, ⟨56, true, (74141/500000)⟩, ⟨146, true, (145179/1000000)⟩, ⟨269, true, (104037/500000)⟩, ⟨345, true, (129339/1000000)⟩, ⟨248, true, (43161/250000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (18187/50000)⟩, ⟨29, true, (3303/31250)⟩, ⟨289, false, (43819/50000)⟩, ⟨249, false, (43819/50000)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨58, false, (219037735029/250000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (109311/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10871385441/62500000000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 21, 24, 26, 29, 31, 34, 39, 41, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 54, [59, 7, 18], ⟨14, true, (3439/8000)⟩⟩, ⟨.polynomial 55, [60, 7, 9], ⟨47, true, (182583/500000)⟩⟩, ⟨.polynomial 0, [35, 61, 7], ⟨469, false, (255441/500000)⟩⟩, ⟨.polynomial 56, [60, 3, 45], ⟨15, true, (358281/1000000)⟩⟩, ⟨.polynomial 57, [14, 23, 52], ⟨239, true, (113699/250000)⟩⟩, ⟨.polynomial 61, [54, 9, 42], ⟨138, true, (314031/1000000)⟩⟩, ⟨.polynomial 74, [15, 51, 48], ⟨145, true, (284899/1000000)⟩⟩, ⟨.polynomial 62, [15, 50, 43], ⟨469, true, (321621/1000000)⟩⟩]
def state61 : List Endpoint := [⟨469, true, (321621/1000000)⟩, ⟨145, true, (284899/1000000)⟩, ⟨138, true, (314031/1000000)⟩, ⟨239, true, (113699/250000)⟩, ⟨15, true, (358281/1000000)⟩, ⟨469, false, (255441/500000)⟩, ⟨47, true, (182583/500000)⟩, ⟨14, true, (3439/8000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 4, [63, 62, 3, 29, 33], ⟨234, true, (163239/1000000)⟩⟩, ⟨.polynomial 5, [29, 3, 60, 59, 21], ⟨358, true, (147049/1000000)⟩⟩, ⟨.polynomial 7, [74, 2, 69, 64, 43], ⟨246, true, (2773/20000)⟩⟩, ⟨.polynomial 8, [72, 58, 27, 62, 33], ⟨48, true, (216399/1000000)⟩⟩, ⟨.polynomial 11, [64, 59, 63, 5, 34], ⟨148, true, (21913/100000)⟩⟩, ⟨.polynomial 79, [73, 60, 29, 3, 44], ⟨345, true, (129403/1000000)⟩⟩, ⟨.polynomial 65, [30, 56, 71, 7, 46], ⟨457, true, (49451/500000)⟩⟩, ⟨.polynomial 75, [74, 54, 32, 7, 30], ⟨456, true, (17351/100000)⟩⟩]
def state62 : List Endpoint := [⟨456, true, (17351/100000)⟩, ⟨457, true, (49451/500000)⟩, ⟨345, true, (129403/1000000)⟩, ⟨148, true, (21913/100000)⟩, ⟨48, true, (216399/1000000)⟩, ⟨246, true, (2773/20000)⟩, ⟨358, true, (147049/1000000)⟩, ⟨234, true, (163239/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 16, [74, 52, 21, 59, 13], ⟨79, true, (169133/1000000)⟩⟩, ⟨.polynomial 19, [70, 75, 56, 81, 31, 76, 51], ⟨269, true, (8323/40000)⟩⟩, ⟨.polynomial 20, [57, 79, 66, 34, 41, 77, 51], ⟨356, true, (2893/15625)⟩⟩, ⟨.polynomial 67, [66, 30, 9, 78, 70, 36, 41], ⟨68, true, (132249/1000000)⟩⟩, ⟨.polynomial 23, [57, 78, 22, 76, 7, 25, 49], ⟨146, true, (29037/200000)⟩⟩, ⟨.polynomial 78, [71, 24, 17, 31, 34, 74, 56], ⟨126, true, (181903/1000000)⟩⟩, ⟨.polynomial 68, [85, 14, 75, 80, 25, 68, 48], ⟨56, true, (2317/15625)⟩⟩, ⟨.polynomial 31, [86, 66, 80, 77, 24, 69, 56], ⟨257, true, (27387/250000)⟩⟩]
def state63 : List Endpoint := [⟨257, true, (27387/250000)⟩, ⟨56, true, (2317/15625)⟩, ⟨126, true, (181903/1000000)⟩, ⟨146, true, (29037/200000)⟩, ⟨68, true, (132249/1000000)⟩, ⟨356, true, (2893/15625)⟩, ⟨269, true, (8323/40000)⟩, ⟨79, true, (169133/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 76, [23, 60, 68, 30, 80, 32, 57], ⟨167, true, (10809/100000)⟩⟩, ⟨.polynomial 36, [84, 2, 9], ⟨45, true, (207399/500000)⟩⟩, ⟨.polynomial 37, [85, 33, 5], ⟨14, true, (429881/1000000)⟩⟩, ⟨.polynomial 39, [84, 10, 65], ⟨59, true, (355133/1000000)⟩⟩, ⟨.polynomial 40, [38, 81, 9], ⟨235, true, (215937/500000)⟩⟩, ⟨.polynomial 72, [14, 74, 71], ⟨145, true, (142451/500000)⟩⟩, ⟨.polynomial 73, [72, 70, 5], ⟨156, true, (29409/100000)⟩⟩, ⟨.polynomial 51, [1], ⟨134, false, (357549/500000)⟩⟩]
def state64 : List Endpoint := [⟨134, false, (357549/500000)⟩, ⟨156, true, (29409/100000)⟩, ⟨145, true, (142451/500000)⟩, ⟨235, true, (215937/500000)⟩, ⟨59, true, (355133/1000000)⟩, ⟨14, true, (429881/1000000)⟩, ⟨45, true, (207399/500000)⟩, ⟨167, true, (10809/100000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨134, false, (357549/500000)⟩, ⟨156, true, (29409/100000)⟩, ⟨145, true, (142451/500000)⟩, ⟨235, true, (215937/500000)⟩, ⟨59, true, (355133/1000000)⟩, ⟨14, true, (429881/1000000)⟩, ⟨45, true, (207399/500000)⟩, ⟨257, true, (27387/250000)⟩, ⟨56, true, (2317/15625)⟩, ⟨126, true, (181903/1000000)⟩, ⟨146, true, (29037/200000)⟩, ⟨68, true, (132249/1000000)⟩, ⟨356, true, (2893/15625)⟩, ⟨269, true, (8323/40000)⟩, ⟨456, true, (17351/100000)⟩, ⟨345, true, (129403/1000000)⟩, ⟨148, true, (21913/100000)⟩, ⟨48, true, (216399/1000000)⟩, ⟨246, true, (2773/20000)⟩, ⟨234, true, (163239/1000000)⟩, ⟨138, true, (314031/1000000)⟩, ⟨15, true, (358281/1000000)⟩, ⟨469, false, (255441/500000)⟩, ⟨47, true, (182583/500000)⟩, ⟨17, true, (172281/1000000)⟩, ⟨27, true, (60169/500000)⟩, ⟨16, true, (11981/62500)⟩, ⟨345, false, (153/500)⟩, ⟨29, true, (3303/31250)⟩, ⟨124, false, (43737489469/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨18, false, (150461/200000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨49, false, (2097473389/2500000000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (2200522331/3906250000)⟩, ⟨34, true, (7432087353/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 23, 26, 28, 29, 30, 32, 33, 39, 54, 56, 59, 60, 61, 62, 64, 65, 66, 68, 69, 70, 71, 73, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 52, [15], ⟨135, false, (870597/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [36, 15, 9, 57, 59, 58], ⟨36, true, (17477/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [37, 16, 10, 58, 63, 21, 5], ⟨236, true, (153769/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [36, 44, 27, 57, 9, 5], ⟨457, true, (98911/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [37, 45, 28, 58, 21, 48, 20], ⟨478, true, (64137/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [37, 42, 16, 31, 28, 48, 0], ⟨467, true, (135633/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [36, 20, 56, 24, 65, 11, 27], ⟨16, true, (191711/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [37, 21, 57, 25, 32, 30, 61], ⟨67, true, (136557/1000000)⟩⟩]
def state65 : List Endpoint := [⟨67, true, (136557/1000000)⟩, ⟨16, true, (191711/1000000)⟩, ⟨467, true, (135633/1000000)⟩, ⟨478, true, (64137/500000)⟩, ⟨457, true, (98911/1000000)⟩, ⟨236, true, (153769/1000000)⟩, ⟨36, true, (17477/125000)⟩, ⟨135, false, (870597/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [38, 22, 58, 26, 36, 63, 12], ⟨69, true, (235111/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [38, 19, 18, 27, 61, 57, 29], ⟨368, true, (128033/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [9, 11, 56, 22, 58, 54, 26], ⟨468, true, (7489/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [33, 47, 53, 5, 16, 4, 64], ⟨17, true, (86147/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [34, 48, 54, 6, 63, 25], ⟨279, true, (41053/250000)⟩⟩, ⟨.polynomial 55, [69, 5, 7], ⟨47, true, (36519/100000)⟩⟩, ⟨.polynomial 0, [48, 70, 5], ⟨469, false, (510879/1000000)⟩⟩, ⟨.polynomial 56, [69, 3, 56], ⟨15, true, (179147/500000)⟩⟩]
def state66 : List Endpoint := [⟨15, true, (179147/500000)⟩, ⟨469, false, (510879/1000000)⟩, ⟨47, true, (36519/100000)⟩, ⟨279, true, (41053/250000)⟩, ⟨17, true, (86147/500000)⟩, ⟨468, true, (7489/62500)⟩, ⟨368, true, (128033/1000000)⟩, ⟨69, true, (235111/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨15, true, (179147/500000)⟩, ⟨469, false, (510879/1000000)⟩, ⟨47, true, (36519/100000)⟩, ⟨279, true, (41053/250000)⟩, ⟨468, true, (7489/62500)⟩, ⟨368, true, (128033/1000000)⟩, ⟨69, true, (235111/1000000)⟩, ⟨16, true, (191711/1000000)⟩, ⟨467, true, (135633/1000000)⟩, ⟨457, true, (98911/1000000)⟩, ⟨236, true, (153769/1000000)⟩, ⟨36, true, (17477/125000)⟩, ⟨134, false, (357549/500000)⟩, ⟨45, true, (207399/500000)⟩, ⟨257, true, (27387/250000)⟩, ⟨56, true, (2317/15625)⟩, ⟨269, true, (8323/40000)⟩, ⟨345, true, (129403/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨89, false, (21903793819/25000000000)⟩, ⟨15, false, (16447042371/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54513795951/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (402526611/2500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 16, 22, 23, 24, 29, 31, 43, 47, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76, 77] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 60, [14, 3, 24], ⟨259, true, (9169/25000)⟩⟩, ⟨.polynomial 61, [33, 6, 24], ⟨138, true, (314033/1000000)⟩⟩, ⟨.polynomial 74, [11, 31, 29], ⟨145, true, (284911/1000000)⟩⟩, ⟨.polynomial 62, [11, 31, 25], ⟨469, true, (321633/1000000)⟩⟩, ⟨.polynomial 5, [21, 2, 38, 37, 16], ⟨358, true, (147083/1000000)⟩⟩, ⟨.polynomial 11, [40, 35, 39, 2, 23], ⟨148, true, (219133/1000000)⟩⟩, ⟨.polynomial 65, [19, 33, 46, 3, 26], ⟨457, true, (3091/31250)⟩⟩, ⟨.polynomial 16, [48, 29, 13, 35, 8], ⟨79, true, (84567/500000)⟩⟩]
def state67 : List Endpoint := [⟨79, true, (84567/500000)⟩, ⟨457, true, (3091/31250)⟩, ⟨148, true, (219133/1000000)⟩, ⟨358, true, (147083/1000000)⟩, ⟨469, true, (321633/1000000)⟩, ⟨145, true, (284911/1000000)⟩, ⟨138, true, (314033/1000000)⟩, ⟨259, true, (9169/25000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 80, [45, 30, 24, 36, 9], ⟨279, true, (164213/1000000)⟩⟩, ⟨.polynomial 19, [45, 50, 34, 53, 8, 51, 30], ⟨269, true, (52019/250000)⟩⟩, ⟨.polynomial 67, [40, 21, 5, 52, 44, 25, 28], ⟨68, true, (66131/500000)⟩⟩, ⟨.polynomial 23, [34, 52, 15, 50, 5, 17, 30], ⟨146, true, (145187/1000000)⟩⟩, ⟨.polynomial 37, [54, 19, 0], ⟨14, true, (214949/500000)⟩⟩, ⟨.polynomial 39, [53, 5, 37], ⟨59, true, (177567/500000)⟩⟩, ⟨.polynomial 82, [21, 3, 37], ⟨18, true, (416973/1000000)⟩⟩, ⟨.polynomial 83, [25, 5, 46], ⟨239, true, (90969/200000)⟩⟩]
def state68 : List Endpoint := [⟨239, true, (90969/200000)⟩, ⟨18, true, (416973/1000000)⟩, ⟨59, true, (177567/500000)⟩, ⟨14, true, (214949/500000)⟩, ⟨146, true, (145187/1000000)⟩, ⟨68, true, (66131/500000)⟩, ⟨269, true, (52019/250000)⟩, ⟨279, true, (164213/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨239, true, (90969/200000)⟩, ⟨18, true, (416973/1000000)⟩, ⟨59, true, (177567/500000)⟩, ⟨14, true, (214949/500000)⟩, ⟨279, true, (164213/1000000)⟩, ⟨457, true, (3091/31250)⟩, ⟨469, true, (321633/1000000)⟩, ⟨15, true, (179147/500000)⟩, ⟨47, true, (36519/100000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 7, 9, 12, 16, 18, 40, 41, 42, 43, 45, 47, 49, 50, 52, 54, 55, 56, 57, 58, 59, 61] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 72, [5, 13, 12], ⟨145, true, (17807/62500)⟩⟩, ⟨.polynomial 50, [8], ⟨13, true, (179147/500000)⟩⟩, ⟨.polynomial 51, [1], ⟨134, false, (44693/62500)⟩⟩]
def state69 : List Endpoint := [⟨134, false, (44693/62500)⟩, ⟨13, true, (179147/500000)⟩, ⟨145, true, (17807/62500)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-179147/500000),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-416973/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-214949/500000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-90969/200000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((44693/62500),[])]
def factor6 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-164213/1000000),[])]
def factor8 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-36519/100000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-321633/1000000),[])]
def factor11 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor17 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-347/500),[])]
def factor20 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-177567/500000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor25 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]
def factor30 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (179147/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((179147/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (416973/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((416973/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (214949/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((214949/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (90969/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((90969/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (44693/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((44693/62500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (164213/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((164213/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (36519/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((36519/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (321633/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((321633/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (177567/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((177567/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((3123/25000),(72303/250000)), ((123967/1000000),(103399/250000)), ((144703/250000),(43421/50000)), ((424641/1000000),(831713/1000000)), ((554029/1000000),(43421/50000)), ((277409/500000),(175017/200000)), ((44573/125000),(641521/1000000)), ((64929/200000),(588167/1000000)), ((14409/50000),(638193/1000000)), ((576483/1000000),(21877/25000)), ((753873/1000000),1), ((3123/25000),(31657/55000)), ((123967/1000000),(227963/500000)), ((34243/40000),1)]

def box0 : Box := [((15481/125000),(18081/62500)), ((6181/50000),(419643/1000000)), ((115693/200000),(109311/125000)), ((106117/250000),(832661/1000000)), ((548547/1000000),(109311/125000)), ((276873/500000),(876153/1000000)), ((347129/1000000),(324737/500000)), ((80299/250000),(616207/1000000)), ((143701/500000),(80591/125000)), ((568207/1000000),(17523/20000)), ((186593/250000),1), ((2477/20000),(31657/55000)), ((6181/50000),(231739/500000)), ((855007/1000000),1)]
def cutGroup0 : List Cut := [⟨0,5,true,(266783/500000)⟩, ⟨1,5,true,(540821/1000000)⟩, ⟨2,5,true,(276873/500000)⟩, ⟨3,1,false,(419643/1000000)⟩, ⟨3,2,true,(115693/200000)⟩, ⟨4,10,true,(186593/250000)⟩, ⟨5,3,false,(832661/1000000)⟩, ⟨6,4,true,(548547/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((15481/125000),(18081/62500)), ((6181/50000),(419643/1000000)), ((115693/200000),(173759/200000)), ((106117/250000),(832661/1000000)), ((548547/1000000),(173759/200000)), ((276873/500000),(437599/500000)), ((22069/62500),(324737/500000)), ((80299/250000),(29459/50000)), ((287833/1000000),(80591/125000)), ((287783/500000),(17523/20000)), ((186593/250000),1), ((2477/20000),(31657/55000)), ((123777/1000000),(231739/500000)), ((855007/1000000),1)]
def cutGroup1 : List Cut := [⟨7,8,true,(287833/1000000)⟩, ⟨8,6,true,(22069/62500)⟩, ⟨9,9,true,(287783/500000)⟩, ⟨10,7,false,(29459/50000)⟩, ⟨11,2,false,(173759/200000)⟩, ⟨12,4,false,(173759/200000)⟩, ⟨13,5,false,(437599/500000)⟩, ⟨14,12,true,(123777/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124829/1000000),(144627/500000)), ((123939/1000000),(419643/1000000)), ((115693/200000),(173759/200000)), ((424549/1000000),(832661/1000000)), ((548547/1000000),(173759/200000)), ((554727/1000000),(437599/500000)), ((22069/62500),(324737/500000)), ((80299/250000),(29459/50000)), ((287833/1000000),(80591/125000)), ((287783/500000),(17523/20000)), ((186593/250000),1), ((2477/20000),(31657/55000)), ((123777/1000000),(463007/1000000)), ((855927/1000000),1)]
def cutGroup2 : List Cut := [⟨15,1,true,(123777/1000000)⟩, ⟨16,3,true,(424549/1000000)⟩, ⟨17,0,true,(124829/1000000)⟩, ⟨18,1,true,(123939/1000000)⟩, ⟨19,0,false,(144627/500000)⟩, ⟨19,13,true,(855927/1000000)⟩, ⟨2,5,true,(554727/1000000)⟩, ⟨20,12,false,(463007/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124829/1000000),(144627/500000)), ((123939/1000000),(8279/20000)), ((18087/31250),(13572/15625)), ((424549/1000000),(831793/1000000)), ((138461/250000),(173759/200000)), ((554727/1000000),(437599/500000)), ((22069/62500),(324737/500000)), ((80299/250000),(29459/50000)), ((287833/1000000),(80591/125000)), ((287783/500000),(17523/20000)), ((376817/500000),1), ((15607/125000),(31657/55000)), ((123939/1000000),(463007/1000000)), ((855927/1000000),1)]
def cutGroup3 : List Cut := [⟨21,12,true,(123939/1000000)⟩, ⟨22,11,true,(15607/125000)⟩, ⟨3,1,false,(8279/20000)⟩, ⟨3,2,true,(18087/31250)⟩, ⟨4,2,false,(13572/15625)⟩, ⟨4,10,true,(376817/500000)⟩, ⟨5,3,false,(831793/1000000)⟩, ⟨6,4,true,(138461/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124829/1000000),(144627/500000)), ((123939/1000000),(8279/20000)), ((18087/31250),(13572/15625)), ((424549/1000000),(831793/1000000)), ((138461/250000),(173759/200000)), ((554727/1000000),(109393/125000)), ((178041/500000),(642639/1000000)), ((323661/1000000),(29459/50000)), ((36019/125000),(79823/125000)), ((287783/500000),(109393/125000)), ((376817/500000),1), ((15607/125000),(31657/55000)), ((123939/1000000),(228889/500000)), ((855927/1000000),1)]
def cutGroup4 : List Cut := [⟨23,5,false,(109393/125000)⟩, ⟨24,12,false,(228889/500000)⟩, ⟨25,9,false,(109393/125000)⟩, ⟨7,8,true,(36019/125000)⟩, ⟨26,8,false,(79823/125000)⟩, ⟨27,7,true,(323661/1000000)⟩, ⟨8,6,true,(178041/500000)⟩, ⟨28,6,false,(642639/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124887/1000000),(144627/500000)), ((123939/1000000),(8279/20000)), ((18087/31250),(868441/1000000)), ((424549/1000000),(831793/1000000)), ((138461/250000),(868441/1000000)), ((554727/1000000),(175017/200000)), ((178041/500000),(642639/1000000)), ((323661/1000000),(588293/1000000)), ((36019/125000),(79823/125000)), ((576383/1000000),(109393/125000)), ((376817/500000),1), ((124887/1000000),(31657/55000)), ((123939/1000000),(228889/500000)), ((855927/1000000),1)]
def cutGroup5 : List Cut := [⟨9,9,true,(576383/1000000)⟩, ⟨10,7,false,(588293/1000000)⟩, ⟨29,4,false,(13572/15625)⟩, ⟨30,0,true,(124887/1000000)⟩, ⟨31,11,true,(124887/1000000)⟩, ⟨11,2,false,(868441/1000000)⟩, ⟨12,4,false,(868441/1000000)⟩, ⟨13,5,false,(175017/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((3123/25000),(72303/250000)), ((123967/1000000),(8279/20000)), ((18087/31250),(868441/1000000)), ((424641/1000000),(831793/1000000)), ((138461/250000),(868441/1000000)), ((277409/500000),(175017/200000)), ((178041/500000),(642639/1000000)), ((323661/1000000),(588293/1000000)), ((36019/125000),(79823/125000)), ((576383/1000000),(109393/125000)), ((376817/500000),1), ((3123/25000),(31657/55000)), ((123967/1000000),(228889/500000)), ((34243/40000),1)]
def cutGroup6 : List Cut := [⟨14,12,true,(123967/1000000)⟩, ⟨15,1,true,(123967/1000000)⟩, ⟨16,3,true,(424641/1000000)⟩, ⟨17,0,true,(3123/25000)⟩, ⟨19,0,false,(72303/250000)⟩, ⟨19,13,true,(34243/40000)⟩, ⟨2,5,true,(277409/500000)⟩, ⟨22,11,true,(3123/25000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((3123/25000),(72303/250000)), ((123967/1000000),(103399/250000)), ((144703/250000),(868441/1000000)), ((424641/1000000),(831713/1000000)), ((554029/1000000),(868441/1000000)), ((277409/500000),(175017/200000)), ((178041/500000),(642639/1000000)), ((323661/1000000),(588293/1000000)), ((14409/50000),(79823/125000)), ((576383/1000000),(21877/25000)), ((753873/1000000),1), ((3123/25000),(31657/55000)), ((123967/1000000),(227963/500000)), ((34243/40000),1)]
def cutGroup7 : List Cut := [⟨3,1,false,(103399/250000)⟩, ⟨3,2,true,(144703/250000)⟩, ⟨4,10,true,(753873/1000000)⟩, ⟨5,3,false,(831713/1000000)⟩, ⟨6,4,true,(554029/1000000)⟩, ⟨24,12,false,(227963/500000)⟩, ⟨25,9,false,(21877/25000)⟩, ⟨7,8,true,(14409/50000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨26,8,false,(638193/1000000)⟩, ⟨27,7,true,(64929/200000)⟩, ⟨8,6,true,(44573/125000)⟩, ⟨28,6,false,(641521/1000000)⟩, ⟨9,9,true,(576483/1000000)⟩, ⟨10,7,false,(588167/1000000)⟩, ⟨11,2,false,(43421/50000)⟩, ⟨12,4,false,(43421/50000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  have hbox := refineBox_sound hbox hf cutCheck7
  have hbox := refineBox_sound hbox hf cutCheck8
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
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
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  exact coordinate_bounds p hbox hs hstate69


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-30909354351/250000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-62405254053/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((58949340693/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-24755911399/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-371873009289/11000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-77329682801/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-421907637/5000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-32170350627/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-735789517901/11000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-712866033/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1434963673/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((152142877/3125000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb12
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((159890225977/250000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (9,3,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨156, false, (111629740103/200000000000)⟩, ⟨469, false, (138121712409/250000000000)⟩, ⟨456, false, (20739525123/50000000000)⟩, ⟨145, false, (27911515517/50000000000)⟩, ⟨139, false, (159890225977/250000000000)⟩, ⟨359, false, (744453/1000000)⟩, ⟨135, false, (43421/50000)⟩, ⟨349, false, (159897699897/200000000000)⟩, ⟨134, false, (53123797871/62500000000)⟩, ⟨345, false, (441800343279/1000000000000)⟩, ⟨289, false, (876033/1000000)⟩, ⟨128, false, (1843504275931/2200000000000)⟩, ⟨249, false, (876033/1000000)⟩, ⟨124, false, (217427075819/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (744453/1000000)⟩, ⟨235, false, (744453/1000000)⟩, ⟨89, false, (21877/25000)⟩, ⟨18, false, (150033/200000)⟩, ⟨59, false, (16286398281/25000000000)⟩, ⟨58, false, (21877/25000)⟩, ⟨15, false, (6514582893/10000000000)⟩, ⟨49, false, (837924486793/1000000000000)⟩, ⟨14, false, (150033/200000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10211140619/12500000000)⟩, ⟨35, false, (43421/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (173617456647/1000000000000)⟩, ⟨134, true, (22088484483/50000000000)⟩, ⟨345, true, (6579/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (90643284679/250000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (125244328377/250000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (5919428119/62500000000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (9098996269/25000000000)⟩, ⟨36, true, (30909354351/250000000000)⟩, ⟨35, true, (142911114751/250000000000)⟩, ⟨34, true, (74600527863/250000000000)⟩, ⟨28, true, (2354345379/25000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2221129313/12500000000)⟩, ⟨24, true, (162075513207/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,6) true (111629740103/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((111629740103/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (138121712409/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((138121712409/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (20739525123/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((20739525123/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (27911515517/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((27911515517/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (159890225977/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((159890225977/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (744453/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((744453/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (43421/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((43421/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (159897699897/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((159897699897/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (53123797871/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((53123797871/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (441800343279/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((441800343279/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (876033/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((876033/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (1843504275931/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((1843504275931/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (876033/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((876033/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (217427075819/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((217427075819/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (744453/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((744453/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (744453/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((744453/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (21877/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((21877/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (150033/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((150033/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (16286398281/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((16286398281/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (21877/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((21877/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (6514582893/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((6514582893/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (837924486793/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((837924486793/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (150033/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((150033/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (10211140619/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((10211140619/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (43421/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((43421/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (173617456647/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-173617456647/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (22088484483/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-22088484483/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (6579/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-6579/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (90643284679/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-90643284679/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (125244328377/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-125244328377/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (5919428119/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-5919428119/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (9098996269/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-9098996269/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (30909354351/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-30909354351/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (142911114751/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-142911114751/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (74600527863/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-74600527863/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (2354345379/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-2354345379/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (2221129313/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-2221129313/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (162075513207/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-162075513207/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(-1,[24, 469]), (-1,[46, 249]), (1,[49, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,4,6⟩
def clause : Clause := [[(-1,[29, 469]), (-1,[49, 269]), (1,[69, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (-1,[69, 479]), (1,[79, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (-1,[256, 34]), (1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (-1,[156, 24]), (1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (-1,[569, 24]), (1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 4 3 5 6 9
def clause : Clause := [[(1,[356, 49]), (-1,[569, 34]), (-1,[369, 45]), (-1,[359, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 9 2 4 5 6
def clause : Clause := [[(1,[245, 69]), (-1,[456, 29]), (-1,[256, 49]), (-1,[246, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 9 4 1 6 8
def clause : Clause := [[(1,[146, 89]), (-1,[168, 49]), (-1,[468, 19]), (-1,[148, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 0 4 1 6
def clause : Clause := [[(-1,[14, 256]), (-1,[146, 25]), (1,[16, 245]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 0 4 6 9
def clause : Clause := [[(-1,[46, 259]), (-1,[469, 25]), (1,[69, 245]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 4 1 6 8
def clause : Clause := [[(1,[146, 289]), (-1,[168, 249]), (-1,[468, 129]), (-1,[148, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (1,[257, 49]), (-1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 2 4 9
def clause : Clause := [[(-1,[24, 679]), (1,[249, 67]), (-1,[49, 267]), (-1,[29, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (1,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 4 2 3 6 9
def clause : Clause := [[(1,[236, 49]), (-1,[369, 24]), (-1,[269, 34]), (-1,[239, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(1,[345, 68]), (-1,[458, 36]), (-1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 4 9 0 2 5 6
def clause : Clause := [[(-1,[25, 469]), (-1,[256, 49]), (1,[56, 249]), (-1,[26, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,0,4,5,9⟩
def clause : Clause := [[(-1,[46, 569]), (-1,[56, 469]), (1,[69, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 6 7 0 4 1 9
def clause : Clause := [[(-1,[14, 679]), (-1,[149, 67]), (-1,[19, 467]), (1,[49, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.1
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have h := p.upper_area.2
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [77, 72, 41], ⟨14, true, (28071/100000)⟩⟩, ⟨.polynomial 1, [23, 78, 38], ⟨69, false, (18637/40000)⟩⟩, ⟨.polynomial 2, [14, 67, 39], ⟨269, false, (504033/1000000)⟩⟩, ⟨.polynomial 3, [57, 48, 39], ⟨349, true, (359617/1000000)⟩⟩, ⟨.polynomial 4, [92, 75, 90, 80, 27], ⟨29, true, (10613/100000)⟩⟩, ⟨.polynomial 5, [73, 67, 72, 68, 15], ⟨234, true, (51647/500000)⟩⟩, ⟨.polynomial 6, [62, 55, 59, 58, 14], ⟨358, true, (119123/1000000)⟩⟩, ⟨.polynomial 7, [59, 53, 58, 57, 11], ⟨356, true, (70743/500000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (70743/500000)⟩, ⟨358, true, (119123/1000000)⟩, ⟨234, true, (51647/500000)⟩, ⟨29, true, (10613/100000)⟩, ⟨349, true, (359617/1000000)⟩, ⟨269, false, (504033/1000000)⟩, ⟨69, false, (18637/40000)⟩, ⟨14, true, (28071/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [96, 45, 85, 70, 30], ⟨246, true, (130991/1000000)⟩⟩, ⟨.polynomial 9, [91, 52, 87, 62, 18], ⟨48, true, (15193/125000)⟩⟩, ⟨.polynomial 10, [0, 52, 86, 53, 34], ⟨489, true, (109921/1000000)⟩⟩, ⟨.polynomial 11, [5, 0, 73, 64, 18], ⟨248, true, (9493/100000)⟩⟩, ⟨.polynomial 12, [67, 55, 65, 56, 21], ⟨148, true, (151723/1000000)⟩⟩, ⟨.polynomial 13, [94, 47, 87, 65, 34], ⟨357, true, (180679/1000000)⟩⟩, ⟨.polynomial 14, [5, 44, 74, 51, 16], ⟨269, true, (75331/500000)⟩⟩, ⟨.polynomial 14, [6, 45, 75, 52, 12], ⟨456, true, (61993/500000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (61993/500000)⟩, ⟨269, true, (75331/500000)⟩, ⟨357, true, (180679/1000000)⟩, ⟨148, true, (151723/1000000)⟩, ⟨248, true, (9493/100000)⟩, ⟨489, true, (109921/1000000)⟩, ⟨48, true, (15193/125000)⟩, ⟨246, true, (130991/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [11, 55, 87, 78, 38], ⟨129, true, (112363/1000000)⟩⟩, ⟨.polynomial 16, [12, 54, 93, 2, 29], ⟨69, true, (30631/200000)⟩⟩, ⟨.polynomial 17, [94, 45, 0, 54, 19], ⟨79, true, (142601/1000000)⟩⟩, ⟨.polynomial 18, [88, 96, 11, 107, 79, 101, 43], ⟨236, true, (111057/1000000)⟩⟩, ⟨.polynomial 19, [81, 97, 55, 108, 80, 19, 44], ⟨126, true, (76119/500000)⟩⟩, ⟨.polynomial 20, [81, 97, 51, 109, 80, 98, 45], ⟨269, true, (98339/500000)⟩⟩, ⟨.polynomial 21, [52, 104, 68, 100, 73, 99, 44], ⟨356, true, (161289/1000000)⟩⟩, ⟨.polynomial 22, [7, 18, 83, 99, 14, 96, 37], ⟨69, true, (6623/40000)⟩⟩]
def state2 : List Endpoint := [⟨69, true, (6623/40000)⟩, ⟨356, true, (161289/1000000)⟩, ⟨269, true, (98339/500000)⟩, ⟨126, true, (76119/500000)⟩, ⟨236, true, (111057/1000000)⟩, ⟨79, true, (142601/1000000)⟩, ⟨69, true, (30631/200000)⟩, ⟨129, true, (112363/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [52, 100, 62, 95, 11, 0, 41], ⟨146, true, (56173/500000)⟩⟩, ⟨.polynomial 24, [24, 85, 0, 112, 102, 86, 39], ⟨16, true, (57817/500000)⟩⟩, ⟨.polynomial 25, [103, 85, 63, 113, 102, 86, 40], ⟨69, true, (12687/62500)⟩⟩, ⟨.polynomial 25, [104, 86, 64, 114, 103, 87, 25], ⟨245, true, (37577/125000)⟩⟩, ⟨.polynomial 26, [78, 87, 74, 89, 76, 88, 44], ⟨169, true, (115001/1000000)⟩⟩, ⟨.polynomial 27, [57, 91, 67, 12, 16, 7, 39], ⟨146, true, (119667/1000000)⟩⟩, ⟨.polynomial 28, [105, 75, 64, 109, 104, 78, 35], ⟨17, true, (57587/500000)⟩⟩, ⟨.polynomial 29, [3, 77, 91, 27, 22, 82, 46], ⟨456, true, (13157/100000)⟩⟩]
def state3 : List Endpoint := [⟨456, true, (13157/100000)⟩, ⟨17, true, (57587/500000)⟩, ⟨146, true, (119667/1000000)⟩, ⟨169, true, (115001/1000000)⟩, ⟨245, true, (37577/125000)⟩, ⟨69, true, (12687/62500)⟩, ⟨16, true, (57817/500000)⟩, ⟨146, true, (56173/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨456, true, (13157/100000)⟩, ⟨17, true, (57587/500000)⟩, ⟨146, true, (119667/1000000)⟩, ⟨169, true, (115001/1000000)⟩, ⟨69, true, (12687/62500)⟩, ⟨16, true, (57817/500000)⟩, ⟨356, true, (161289/1000000)⟩, ⟨269, true, (98339/500000)⟩, ⟨126, true, (76119/500000)⟩, ⟨236, true, (111057/1000000)⟩, ⟨79, true, (142601/1000000)⟩, ⟨129, true, (112363/1000000)⟩, ⟨357, true, (180679/1000000)⟩, ⟨148, true, (151723/1000000)⟩, ⟨248, true, (9493/100000)⟩, ⟨48, true, (15193/125000)⟩, ⟨246, true, (130991/1000000)⟩, ⟨358, true, (119123/1000000)⟩, ⟨29, true, (10613/100000)⟩, ⟨349, true, (359617/1000000)⟩, ⟨156, false, (111629740103/200000000000)⟩, ⟨145, false, (27911515517/50000000000)⟩, ⟨135, false, (43421/50000)⟩, ⟨289, false, (876033/1000000)⟩, ⟨128, false, (1843504275931/2200000000000)⟩, ⟨249, false, (876033/1000000)⟩, ⟨124, false, (217427075819/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (744453/1000000)⟩, ⟨235, false, (744453/1000000)⟩, ⟨89, false, (21877/25000)⟩, ⟨18, false, (150033/200000)⟩, ⟨59, false, (16286398281/25000000000)⟩, ⟨58, false, (21877/25000)⟩, ⟨15, false, (6514582893/10000000000)⟩, ⟨49, false, (837924486793/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10211140619/12500000000)⟩, ⟨35, false, (43421/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22088484483/50000000000)⟩, ⟨345, true, (6579/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨124, true, (125244328377/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (30909354351/250000000000)⟩, ⟨35, true, (142911114751/250000000000)⟩, ⟨34, true, (74600527863/250000000000)⟩, ⟨28, true, (2354345379/25000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2221129313/12500000000)⟩, ⟨24, true, (162075513207/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 9, 10, 11, 12, 13, 15, 18, 19, 20, 22, 23, 25, 27, 28, 32, 35, 38, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85, 87, 88, 89, 90, 92, 94, 96, 98, 100, 102, 103, 106, 108, 109, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [16, 53, 63, 19, 66, 54, 28], ⟨467, true, (48071/500000)⟩⟩, ⟨.polynomial 31, [82, 48, 72, 66, 79, 51, 36], ⟨257, true, (107069/1000000)⟩⟩, ⟨.polynomial 32, [84, 44, 74, 66, 20, 2, 27], ⟨56, true, (8827/62500)⟩⟩, ⟨.polynomial 33, [85, 42, 75, 66, 21, 2, 28], ⟨67, true, (1602/15625)⟩⟩, ⟨.polynomial 34, [71, 43, 52, 67, 15, 3, 29], ⟨167, true, (47567/500000)⟩⟩, ⟨.polynomial 35, [50, 59, 61, 47, 22, 8, 27], ⟨689, true, (16911/125000)⟩⟩, ⟨.polynomial 36, [80, 2, 61], ⟨37, true, (63833/200000)⟩⟩, ⟨.polynomial 37, [80, 4, 7], ⟨45, true, (182901/500000)⟩⟩]
def state4 : List Endpoint := [⟨45, true, (182901/500000)⟩, ⟨37, true, (63833/200000)⟩, ⟨689, true, (16911/125000)⟩, ⟨167, true, (47567/500000)⟩, ⟨67, true, (1602/15625)⟩, ⟨56, true, (8827/62500)⟩, ⟨257, true, (107069/1000000)⟩, ⟨467, true, (48071/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [81, 13, 10], ⟨14, true, (328301/1000000)⟩⟩, ⟨.polynomial 39, [80, 10, 55], ⟨15, true, (150587/500000)⟩⟩, ⟨.polynomial 40, [81, 20, 51], ⟨59, true, (328601/1000000)⟩⟩, ⟨.polynomial 41, [20, 75, 17], ⟨235, true, (182673/500000)⟩⟩, ⟨.polynomial 42, [28, 76, 12], ⟨245, true, (355561/1000000)⟩⟩, ⟨.polynomial 43, [29, 76, 12], ⟨247, true, (320133/1000000)⟩⟩, ⟨.polynomial 44, [76, 21, 8], ⟨289, true, (212483/500000)⟩⟩, ⟨.polynomial 45, [27, 68, 56], ⟨359, true, (366679/1000000)⟩⟩]
def state5 : List Endpoint := [⟨359, true, (366679/1000000)⟩, ⟨289, true, (212483/500000)⟩, ⟨247, true, (320133/1000000)⟩, ⟨245, true, (355561/1000000)⟩, ⟨235, true, (182673/500000)⟩, ⟨59, true, (328601/1000000)⟩, ⟨15, true, (150587/500000)⟩, ⟨14, true, (328301/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [73, 71, 11], ⟨137, true, (140567/500000)⟩⟩, ⟨.polynomial 47, [16, 64, 56], ⟨469, true, (141071/500000)⟩⟩, ⟨.polynomial 48, [64, 61, 13], ⟨156, true, (140567/500000)⟩⟩, ⟨.polynomial 49, [9, 39], ⟨16, true, (136853/1000000)⟩⟩, ⟨.polynomial 50, [8, 47], ⟨234, true, (29731/250000)⟩⟩, ⟨.polynomial 51, [2, 42], ⟨146, true, (31931/250000)⟩⟩, ⟨.polynomial 52, [12], ⟨13, true, (150587/500000)⟩⟩, ⟨.polynomial 53, [75], ⟨134, false, (721/1000)⟩⟩]
def state6 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (150587/500000)⟩, ⟨146, true, (31931/250000)⟩, ⟨234, true, (29731/250000)⟩, ⟨16, true, (136853/1000000)⟩, ⟨156, true, (140567/500000)⟩, ⟨469, true, (141071/500000)⟩, ⟨137, true, (140567/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [82], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [62, 79, 29, 99, 17, 86, 75], ⟨456, true, (33411/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [62, 0, 23, 99, 102, 101], ⟨36, true, (221/1600)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [63, 1, 24, 100, 110, 6, 15], ⟨236, true, (135013/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,9, true⟩, [64, 2, 25, 101, 63, 78], ⟨469, false, (540943/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [64, 11, 33, 102, 111, 94], ⟨246, true, (131599/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,8, false⟩, [65, 12, 34, 103, 107, 44, 15], ⟨268, true, (131071/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [65, 77, 32, 102, 107, 92, 91], ⟨347, true, (49919/250000)⟩⟩]
def state7 : List Endpoint := [⟨347, true, (49919/250000)⟩, ⟨268, true, (131071/1000000)⟩, ⟨246, true, (131599/1000000)⟩, ⟨469, false, (540943/1000000)⟩, ⟨236, true, (135013/1000000)⟩, ⟨36, true, (221/1600)⟩, ⟨456, true, (33411/250000)⟩, ⟨345, false, (153/500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [66, 78, 33, 103, 9, 54], ⟨137, false, (14437/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [67, 79, 34, 104, 48, 84, 46], ⟨478, true, (105457/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [66, 75, 44, 105, 113, 98, 41], ⟨267, true, (539/5000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [66, 75, 104, 15, 27, 87, 86], ⟨456, true, (74939/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [65, 42, 100, 8, 114, 29, 107], ⟨67, true, (121253/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [64, 1, 101, 7, 117, 28, 27], ⟨16, true, (82209/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [65, 2, 102, 8, 56, 110, 27], ⟨69, true, (45559/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 17, 47, 9, 107, 98, 95], ⟨368, true, (15143/125000)⟩⟩]
def state8 : List Endpoint := [⟨368, true, (15143/125000)⟩, ⟨69, true, (45559/200000)⟩, ⟨16, true, (82209/500000)⟩, ⟨67, true, (121253/1000000)⟩, ⟨456, true, (74939/500000)⟩, ⟨267, true, (539/5000)⟩, ⟨478, true, (105457/1000000)⟩, ⟨137, false, (14437/25000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨368, true, (15143/125000)⟩, ⟨69, true, (45559/200000)⟩, ⟨16, true, (82209/500000)⟩, ⟨67, true, (121253/1000000)⟩, ⟨267, true, (539/5000)⟩, ⟨478, true, (105457/1000000)⟩, ⟨137, false, (14437/25000)⟩, ⟨347, true, (49919/250000)⟩, ⟨268, true, (131071/1000000)⟩, ⟨246, true, (131599/1000000)⟩, ⟨469, false, (540943/1000000)⟩, ⟨236, true, (135013/1000000)⟩, ⟨36, true, (221/1600)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨146, true, (31931/250000)⟩, ⟨156, true, (140567/500000)⟩, ⟨137, true, (140567/500000)⟩, ⟨359, true, (366679/1000000)⟩, ⟨247, true, (320133/1000000)⟩, ⟨245, true, (355561/1000000)⟩, ⟨14, true, (328301/1000000)⟩, ⟨167, true, (47567/500000)⟩, ⟨56, true, (8827/62500)⟩, ⟨257, true, (107069/1000000)⟩, ⟨356, true, (161289/1000000)⟩, ⟨269, true, (98339/500000)⟩, ⟨126, true, (76119/500000)⟩, ⟨129, true, (112363/1000000)⟩, ⟨357, true, (180679/1000000)⟩, ⟨148, true, (151723/1000000)⟩, ⟨248, true, (9493/100000)⟩, ⟨29, true, (10613/100000)⟩, ⟨135, false, (43421/50000)⟩, ⟨289, false, (876033/1000000)⟩, ⟨128, false, (1843504275931/2200000000000)⟩, ⟨249, false, (876033/1000000)⟩, ⟨124, false, (217427075819/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (744453/1000000)⟩, ⟨235, false, (744453/1000000)⟩, ⟨89, false, (21877/25000)⟩, ⟨18, false, (150033/200000)⟩, ⟨59, false, (16286398281/25000000000)⟩, ⟨58, false, (21877/25000)⟩, ⟨15, false, (6514582893/10000000000)⟩, ⟨49, false, (837924486793/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (43421/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22088484483/50000000000)⟩, ⟨345, true, (6579/50000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (125244328377/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (142911114751/250000000000)⟩, ⟨34, true, (74600527863/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2221129313/12500000000)⟩, ⟨24, true, (162075513207/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 21, 23, 24, 26, 27, 31, 35, 37, 38, 46, 47, 48, 51, 52, 53, 54, 58, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 104, 105, 107, 108, 110, 111, 112, 113, 115, 116, 120, 121, 122, 123] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [35, 50, 8, 27, 20, 61, 60], ⟨456, true, (151233/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [36, 51, 9, 28, 20, 59, 6], ⟨467, true, (120471/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [35, 18, 67, 27, 85, 83, 82], ⟨26, true, (102069/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [36, 58, 20, 32, 86, 84, 83], ⟨27, true, (3763/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 26, 68, 69, 71, 34, 9], ⟨468, true, (104463/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [15, 54, 61, 3, 26, 7, 79], ⟨17, true, (145731/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [16, 55, 62, 4, 78, 33, 34], ⟨127, true, (186029/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [17, 56, 63, 5, 78, 33], ⟨279, true, (153127/1000000)⟩⟩]
def state9 : List Endpoint := [⟨279, true, (153127/1000000)⟩, ⟨127, true, (186029/1000000)⟩, ⟨17, true, (145731/1000000)⟩, ⟨468, true, (104463/1000000)⟩, ⟨27, true, (3763/31250)⟩, ⟨26, true, (102069/1000000)⟩, ⟨467, true, (120471/1000000)⟩, ⟨456, true, (151233/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [20, 11, 72], ⟨37, true, (176189/500000)⟩⟩, ⟨.polynomial 56, [86, 32, 8], ⟨45, true, (77093/200000)⟩⟩, ⟨.polynomial 0, [87, 12, 25], ⟨14, true, (192571/500000)⟩⟩, ⟨.polynomial 57, [88, 14, 9], ⟨47, true, (83681/250000)⟩⟩, ⟨.polynomial 1, [58, 89, 13], ⟨469, false, (51713/100000)⟩⟩, ⟨.polynomial 58, [88, 7, 68], ⟨15, true, (331731/1000000)⟩⟩, ⟨.polynomial 59, [25, 40, 77], ⟨239, true, (424691/1000000)⟩⟩, ⟨.polynomial 60, [24, 85, 14], ⟨245, true, (46979/125000)⟩⟩]
def state10 : List Endpoint := [⟨245, true, (46979/125000)⟩, ⟨239, true, (424691/1000000)⟩, ⟨15, true, (331731/1000000)⟩, ⟨469, false, (51713/100000)⟩, ⟨47, true, (83681/250000)⟩, ⟨14, true, (192571/500000)⟩, ⟨45, true, (77093/200000)⟩, ⟨37, true, (176189/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [40, 9, 71], ⟨125, true, (193049/500000)⟩⟩, ⟨.polynomial 62, [41, 9, 68], ⟨259, true, (88299/250000)⟩⟩, ⟨.polynomial 3, [25, 80, 74], ⟨349, true, (96419/250000)⟩⟩, ⟨.polynomial 63, [84, 19, 69], ⟨138, true, (38393/125000)⟩⟩, ⟨.polynomial 64, [18, 76, 69], ⟨469, true, (306471/1000000)⟩⟩, ⟨.polynomial 5, [94, 92, 6, 52, 55], ⟨234, true, (7481/62500)⟩⟩, ⟨.polynomial 6, [91, 2, 89, 88, 36], ⟨358, true, (14557/100000)⟩⟩, ⟨.polynomial 8, [105, 2, 100, 94, 69], ⟨246, true, (27261/200000)⟩⟩]
def state11 : List Endpoint := [⟨246, true, (27261/200000)⟩, ⟨358, true, (14557/100000)⟩, ⟨234, true, (7481/62500)⟩, ⟨469, true, (306471/1000000)⟩, ⟨138, true, (38393/125000)⟩, ⟨349, true, (96419/250000)⟩, ⟨259, true, (88299/250000)⟩, ⟨125, true, (193049/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 9, [103, 84, 14, 91, 37], ⟨48, true, (207841/1000000)⟩⟩, ⟨.polynomial 65, [3, 85, 9, 92, 38], ⟨248, true, (150601/1000000)⟩⟩, ⟨.polynomial 12, [94, 86, 93, 87, 39], ⟨148, true, (219057/1000000)⟩⟩, ⟨.polynomial 66, [17, 82, 102, 88, 72], ⟨457, true, (11857/125000)⟩⟩, ⟨.polynomial 17, [104, 77, 29, 84, 15], ⟨79, true, (82887/500000)⟩⟩, ⟨.polynomial 67, [92, 111, 55, 108, 14, 106, 75], ⟨236, true, (27033/200000)⟩⟩, ⟨.polynomial 19, [13, 107, 46, 112, 100, 19, 77], ⟨126, true, (33997/200000)⟩⟩, ⟨.polynomial 20, [101, 107, 83, 113, 13, 108, 78], ⟨269, true, (103339/500000)⟩⟩]
def state12 : List Endpoint := [⟨269, true, (103339/500000)⟩, ⟨126, true, (33997/200000)⟩, ⟨236, true, (27033/200000)⟩, ⟨79, true, (82887/500000)⟩, ⟨457, true, (11857/125000)⟩, ⟨148, true, (219057/1000000)⟩, ⟨248, true, (150601/1000000)⟩, ⟨48, true, (207841/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨269, true, (103339/500000)⟩, ⟨126, true, (33997/200000)⟩, ⟨236, true, (27033/200000)⟩, ⟨79, true, (82887/500000)⟩, ⟨457, true, (11857/125000)⟩, ⟨148, true, (219057/1000000)⟩, ⟨248, true, (150601/1000000)⟩, ⟨48, true, (207841/1000000)⟩, ⟨246, true, (27261/200000)⟩, ⟨358, true, (14557/100000)⟩, ⟨469, true, (306471/1000000)⟩, ⟨138, true, (38393/125000)⟩, ⟨349, true, (96419/250000)⟩, ⟨245, true, (46979/125000)⟩, ⟨15, true, (331731/1000000)⟩, ⟨469, false, (51713/100000)⟩, ⟨47, true, (83681/250000)⟩, ⟨45, true, (77093/200000)⟩, ⟨37, true, (176189/500000)⟩, ⟨17, true, (145731/1000000)⟩, ⟨468, true, (104463/1000000)⟩, ⟨27, true, (3763/31250)⟩, ⟨26, true, (102069/1000000)⟩, ⟨467, true, (120471/1000000)⟩, ⟨69, true, (45559/200000)⟩, ⟨16, true, (82209/500000)⟩, ⟨267, true, (539/5000)⟩, ⟨36, true, (221/1600)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (366679/1000000)⟩, ⟨56, true, (8827/62500)⟩, ⟨129, true, (112363/1000000)⟩, ⟨357, true, (180679/1000000)⟩, ⟨29, true, (10613/100000)⟩, ⟨135, false, (43421/50000)⟩, ⟨289, false, (876033/1000000)⟩, ⟨249, false, (876033/1000000)⟩, ⟨124, false, (217427075819/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (744453/1000000)⟩, ⟨235, false, (744453/1000000)⟩, ⟨89, false, (21877/25000)⟩, ⟨18, false, (150033/200000)⟩, ⟨59, false, (16286398281/25000000000)⟩, ⟨58, false, (21877/25000)⟩, ⟨15, false, (6514582893/10000000000)⟩, ⟨49, false, (837924486793/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (43421/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22088484483/50000000000)⟩, ⟨345, true, (6579/50000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (125244328377/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (142911114751/250000000000)⟩, ⟨34, true, (74600527863/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2221129313/12500000000)⟩, ⟨24, true, (162075513207/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 18, 19, 20, 22, 23, 26, 27, 28, 29, 30, 33, 34, 36, 44, 45, 50, 55, 60, 61, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 21, [52, 77, 61, 17, 29, 75, 46], ⟨356, true, (45709/250000)⟩⟩, ⟨.polynomial 68, [61, 28, 10, 76, 66, 31, 29], ⟨68, true, (16143/125000)⟩⟩, ⟨.polynomial 23, [52, 76, 22, 74, 7, 26, 43], ⟨146, true, (3547/25000)⟩⟩, ⟨.polynomial 29, [16, 64, 71, 15, 11, 32, 42], ⟨456, true, (162267/1000000)⟩⟩, ⟨.polynomial 69, [83, 14, 72, 78, 26, 63, 40], ⟨56, true, (73337/500000)⟩⟩, ⟨.polynomial 31, [84, 61, 78, 74, 26, 64, 51], ⟨257, true, (3441/31250)⟩⟩, ⟨.polynomial 34, [76, 55, 63, 32, 37, 29, 42], ⟨167, true, (12871/125000)⟩⟩, ⟨.polynomial 37, [82, 2, 3], ⟨45, true, (401941/1000000)⟩⟩]
def state13 : List Endpoint := [⟨45, true, (401941/1000000)⟩, ⟨167, true, (12871/125000)⟩, ⟨257, true, (3441/31250)⟩, ⟨56, true, (73337/500000)⟩, ⟨456, true, (162267/1000000)⟩, ⟨146, true, (3547/25000)⟩, ⟨68, true, (16143/125000)⟩, ⟨356, true, (45709/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 38, [83, 33, 5], ⟨14, true, (199649/500000)⟩⟩, ⟨.polynomial 40, [82, 12, 60], ⟨59, true, (175887/500000)⟩⟩, ⟨.polynomial 41, [12, 78, 9], ⟨235, true, (411001/1000000)⟩⟩, ⟨.polynomial 46, [74, 73, 4], ⟨137, true, (36121/125000)⟩⟩, ⟨.polynomial 70, [16, 70, 67], ⟨145, true, (35107/125000)⟩⟩, ⟨.polynomial 48, [68, 66, 6], ⟨156, true, (36121/125000)⟩⟩, ⟨.polynomial 50, [3, 52], ⟨234, true, (66893/500000)⟩⟩, ⟨.polynomial 53, [2], ⟨134, false, (89893/125000)⟩⟩]
def state14 : List Endpoint := [⟨134, false, (89893/125000)⟩, ⟨234, true, (66893/500000)⟩, ⟨156, true, (36121/125000)⟩, ⟨145, true, (35107/125000)⟩, ⟨137, true, (36121/125000)⟩, ⟨235, true, (411001/1000000)⟩, ⟨59, true, (175887/500000)⟩, ⟨14, true, (199649/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [63, 12, 11, 91, 93, 92], ⟨36, true, (140479/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [64, 13, 12, 92, 98, 2, 6], ⟨236, true, (14453/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [63, 73, 37, 91, 10, 5], ⟨457, true, (97473/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [64, 74, 38, 92, 26, 79, 24], ⟨478, true, (127389/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [63, 71, 23, 93, 42, 88, 20], ⟨267, true, (110523/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [63, 71, 19, 46, 13, 8, 81], ⟨456, true, (4091/25000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [64, 72, 20, 47, 38, 80, 2], ⟨467, true, (16313/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [63, 22, 91, 5, 44, 41, 96], ⟨67, true, (26427/200000)⟩⟩]
def state15 : List Endpoint := [⟨67, true, (26427/200000)⟩, ⟨467, true, (16313/125000)⟩, ⟨456, true, (4091/25000)⟩, ⟨267, true, (110523/1000000)⟩, ⟨478, true, (127389/1000000)⟩, ⟨457, true, (97473/1000000)⟩, ⟨236, true, (14453/100000)⟩, ⟨36, true, (140479/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [62, 2, 92, 32, 102, 15, 38], ⟨16, true, (181443/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [63, 3, 93, 33, 58, 99, 15], ⟨69, true, (23389/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 23, 27, 34, 97, 91, 37], ⟨368, true, (126561/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [61, 13, 90, 26, 92, 87, 32], ⟨468, true, (119539/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [62, 83, 16, 60, 109, 107, 106], ⟨27, true, (6059/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [44, 78, 85, 6, 20, 4, 101], ⟨17, true, (163989/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [45, 79, 86, 7, 100, 31, 61], ⟨127, true, (192613/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [46, 80, 87, 8, 100, 31], ⟨279, true, (20247/125000)⟩⟩]
def state16 : List Endpoint := [⟨279, true, (20247/125000)⟩, ⟨127, true, (192613/1000000)⟩, ⟨17, true, (163989/1000000)⟩, ⟨27, true, (6059/50000)⟩, ⟨468, true, (119539/1000000)⟩, ⟨368, true, (126561/1000000)⟩, ⟨69, true, (23389/100000)⟩, ⟨16, true, (181443/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨279, true, (20247/125000)⟩, ⟨127, true, (192613/1000000)⟩, ⟨17, true, (163989/1000000)⟩, ⟨27, true, (6059/50000)⟩, ⟨468, true, (119539/1000000)⟩, ⟨368, true, (126561/1000000)⟩, ⟨69, true, (23389/100000)⟩, ⟨16, true, (181443/1000000)⟩, ⟨67, true, (26427/200000)⟩, ⟨467, true, (16313/125000)⟩, ⟨456, true, (4091/25000)⟩, ⟨267, true, (110523/1000000)⟩, ⟨457, true, (97473/1000000)⟩, ⟨236, true, (14453/100000)⟩, ⟨36, true, (140479/1000000)⟩, ⟨134, false, (89893/125000)⟩, ⟨156, true, (36121/125000)⟩, ⟨257, true, (3441/31250)⟩, ⟨56, true, (73337/500000)⟩, ⟨146, true, (3547/25000)⟩, ⟨269, true, (103339/500000)⟩, ⟨248, true, (150601/1000000)⟩, ⟨246, true, (27261/200000)⟩, ⟨349, true, (96419/250000)⟩, ⟨26, true, (102069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (366679/1000000)⟩, ⟨129, true, (112363/1000000)⟩, ⟨357, true, (180679/1000000)⟩, ⟨29, true, (10613/100000)⟩, ⟨135, false, (43421/50000)⟩, ⟨289, false, (876033/1000000)⟩, ⟨249, false, (876033/1000000)⟩, ⟨124, false, (217427075819/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (744453/1000000)⟩, ⟨89, false, (21877/25000)⟩, ⟨18, false, (150033/200000)⟩, ⟨58, false, (21877/25000)⟩, ⟨15, false, (6514582893/10000000000)⟩, ⟨49, false, (837924486793/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (43421/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22088484483/50000000000)⟩, ⟨345, true, (6579/50000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (125244328377/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (142911114751/250000000000)⟩, ⟨34, true, (74600527863/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2221129313/12500000000)⟩, ⟨24, true, (162075513207/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 26, 27, 29, 32, 38, 40, 44, 54, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 56, [69, 18, 10], ⟨45, true, (201657/500000)⟩⟩, ⟨.polynomial 0, [70, 8, 20], ⟨14, true, (416323/1000000)⟩⟩, ⟨.polynomial 57, [71, 10, 11], ⟨47, true, (355639/1000000)⟩⟩, ⟨.polynomial 1, [43, 72, 9], ⟨469, false, (102207/200000)⟩⟩, ⟨.polynomial 58, [71, 6, 53], ⟨15, true, (349989/1000000)⟩⟩, ⟨.polynomial 59, [18, 25, 60], ⟨239, true, (27763/62500)⟩⟩, ⟨.polynomial 60, [28, 68, 16], ⟨245, true, (78589/200000)⟩⟩, ⟨.polynomial 61, [24, 8, 56], ⟨125, true, (15829/40000)⟩⟩]
def state17 : List Endpoint := [⟨125, true, (15829/40000)⟩, ⟨245, true, (78589/200000)⟩, ⟨239, true, (27763/62500)⟩, ⟨15, true, (349989/1000000)⟩, ⟨469, false, (102207/200000)⟩, ⟨47, true, (355639/1000000)⟩, ⟨14, true, (416323/1000000)⟩, ⟨45, true, (201657/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 62, [25, 8, 53], ⟨259, true, (11409/31250)⟩⟩, ⟨.polynomial 63, [66, 14, 53], ⟨138, true, (312561/1000000)⟩⟩, ⟨.polynomial 71, [22, 62, 59], ⟨145, true, (283473/1000000)⟩⟩, ⟨.polynomial 64, [20, 61, 54], ⟨469, true, (39563/125000)⟩⟩, ⟨.polynomial 5, [77, 75, 6, 33, 43], ⟨234, true, (3751/25000)⟩⟩, ⟨.polynomial 6, [74, 3, 72, 71, 28], ⟨358, true, (18367/125000)⟩⟩, ⟨.polynomial 8, [88, 2, 83, 77, 54], ⟨246, true, (27649/200000)⟩⟩, ⟨.polynomial 9, [86, 69, 14, 74, 40], ⟨48, true, (106633/500000)⟩⟩]
def state18 : List Endpoint := [⟨48, true, (106633/500000)⟩, ⟨246, true, (27649/200000)⟩, ⟨358, true, (18367/125000)⟩, ⟨234, true, (3751/25000)⟩, ⟨469, true, (39563/125000)⟩, ⟨145, true, (283473/1000000)⟩, ⟨138, true, (312561/1000000)⟩, ⟨259, true, (11409/31250)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 65, [3, 70, 9, 75, 41], ⟨248, true, (5157/31250)⟩⟩, ⟨.polynomial 12, [77, 71, 76, 6, 42], ⟨148, true, (3444/15625)⟩⟩, ⟨.polynomial 66, [17, 67, 85, 7, 57], ⟨457, true, (98043/1000000)⟩⟩, ⟨.polynomial 17, [87, 62, 25, 69, 15], ⟨79, true, (8443/50000)⟩⟩, ⟨.polynomial 19, [12, 89, 36, 94, 82, 18, 61], ⟨126, true, (88663/500000)⟩⟩, ⟨.polynomial 20, [83, 89, 67, 95, 12, 90, 62], ⟨269, true, (208281/1000000)⟩⟩, ⟨.polynomial 21, [68, 93, 77, 21, 48, 91, 62], ⟨356, true, (92409/500000)⟩⟩, ⟨.polynomial 68, [77, 37, 9, 92, 82, 41, 48], ⟨68, true, (131929/1000000)⟩⟩]
def state19 : List Endpoint := [⟨68, true, (131929/1000000)⟩, ⟨356, true, (92409/500000)⟩, ⟨269, true, (208281/1000000)⟩, ⟨126, true, (88663/500000)⟩, ⟨79, true, (8443/50000)⟩, ⟨457, true, (98043/1000000)⟩, ⟨148, true, (3444/15625)⟩, ⟨248, true, (5157/31250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 23, [68, 92, 28, 90, 6, 30, 60], ⟨146, true, (36343/250000)⟩⟩, ⟨.polynomial 29, [18, 80, 87, 48, 10, 51, 60], ⟨456, true, (2067/12500)⟩⟩, ⟨.polynomial 69, [99, 14, 88, 94, 50, 79, 58], ⟨56, true, (148709/1000000)⟩⟩, ⟨.polynomial 31, [100, 77, 94, 90, 30, 80, 67], ⟨257, true, (110197/1000000)⟩⟩, ⟨.polynomial 34, [92, 71, 79, 39, 55, 37, 60], ⟨167, true, (52561/500000)⟩⟩, ⟨.polynomial 37, [98, 2, 3], ⟨45, true, (407069/1000000)⟩⟩, ⟨.polynomial 38, [99, 37, 5], ⟨14, true, (83963/200000)⟩⟩, ⟨.polynomial 72, [100, 71, 19], ⟨69, false, (428421/1000000)⟩⟩]
def state20 : List Endpoint := [⟨69, false, (428421/1000000)⟩, ⟨14, true, (83963/200000)⟩, ⟨45, true, (407069/1000000)⟩, ⟨167, true, (52561/500000)⟩, ⟨257, true, (110197/1000000)⟩, ⟨56, true, (148709/1000000)⟩, ⟨456, true, (2067/12500)⟩, ⟨146, true, (36343/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨69, false, (428421/1000000)⟩, ⟨14, true, (83963/200000)⟩, ⟨45, true, (407069/1000000)⟩, ⟨167, true, (52561/500000)⟩, ⟨257, true, (110197/1000000)⟩, ⟨56, true, (148709/1000000)⟩, ⟨456, true, (2067/12500)⟩, ⟨146, true, (36343/250000)⟩, ⟨68, true, (131929/1000000)⟩, ⟨356, true, (92409/500000)⟩, ⟨269, true, (208281/1000000)⟩, ⟨126, true, (88663/500000)⟩, ⟨79, true, (8443/50000)⟩, ⟨457, true, (98043/1000000)⟩, ⟨148, true, (3444/15625)⟩, ⟨248, true, (5157/31250)⟩, ⟨48, true, (106633/500000)⟩, ⟨246, true, (27649/200000)⟩, ⟨234, true, (3751/25000)⟩, ⟨138, true, (312561/1000000)⟩, ⟨15, true, (349989/1000000)⟩, ⟨469, false, (102207/200000)⟩, ⟨47, true, (355639/1000000)⟩, ⟨17, true, (163989/1000000)⟩, ⟨27, true, (6059/50000)⟩, ⟨16, true, (181443/1000000)⟩, ⟨236, true, (14453/100000)⟩, ⟨26, true, (102069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (366679/1000000)⟩, ⟨357, true, (180679/1000000)⟩, ⟨29, true, (10613/100000)⟩, ⟨135, false, (43421/50000)⟩, ⟨289, false, (876033/1000000)⟩, ⟨249, false, (876033/1000000)⟩, ⟨124, false, (217427075819/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21877/25000)⟩, ⟨18, false, (150033/200000)⟩, ⟨58, false, (21877/25000)⟩, ⟨15, false, (6514582893/10000000000)⟩, ⟨49, false, (837924486793/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (43421/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22088484483/50000000000)⟩, ⟨345, true, (6579/50000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (142911114751/250000000000)⟩, ⟨34, true, (74600527863/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2221129313/12500000000)⟩, ⟨24, true, (162075513207/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 27, 28, 29, 34, 35, 39, 45, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 40, [67, 12, 46], ⟨59, true, (17743/50000)⟩⟩, ⟨.polynomial 41, [27, 64, 10], ⟨235, true, (105587/250000)⟩⟩, ⟨.polynomial 46, [60, 59, 5], ⟨137, true, (145561/500000)⟩⟩, ⟨.polynomial 70, [16, 56, 53], ⟨145, true, (284043/1000000)⟩⟩, ⟨.polynomial 48, [54, 52, 7], ⟨156, true, (145561/500000)⟩⟩, ⟨.polynomial 52, [25], ⟨13, true, (349989/1000000)⟩⟩, ⟨.polynomial 53, [2], ⟨134, false, (715957/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [49, 13, 12, 76, 78, 77], ⟨36, true, (141359/1000000)⟩⟩]
def state21 : List Endpoint := [⟨36, true, (141359/1000000)⟩, ⟨134, false, (715957/1000000)⟩, ⟨13, true, (349989/1000000)⟩, ⟨156, true, (145561/500000)⟩, ⟨145, true, (284043/1000000)⟩, ⟨137, true, (145561/500000)⟩, ⟨235, true, (105587/250000)⟩, ⟨59, true, (17743/50000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [50, 14, 13, 77, 83, 26, 6], ⟨236, true, (149683/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [49, 59, 32, 76, 11, 5], ⟨457, true, (4933/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [50, 60, 33, 77, 26, 65, 24], ⟨478, true, (64179/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [49, 56, 19, 36, 13, 7, 66], ⟨456, true, (82767/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [50, 57, 20, 37, 34, 65, 1], ⟨467, true, (4191/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [49, 1, 76, 30, 85, 14, 33], ⟨16, true, (94269/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [50, 2, 77, 31, 38, 36, 81], ⟨67, true, (135159/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [51, 3, 78, 32, 46, 83, 14], ⟨69, true, (117599/500000)⟩⟩]
def state22 : List Endpoint := [⟨69, true, (117599/500000)⟩, ⟨67, true, (135159/1000000)⟩, ⟨16, true, (94269/500000)⟩, ⟨467, true, (4191/31250)⟩, ⟨456, true, (82767/500000)⟩, ⟨478, true, (64179/500000)⟩, ⟨457, true, (4933/50000)⟩, ⟨236, true, (149683/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 23, 27, 33, 81, 76, 35], ⟨368, true, (1279/10000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [49, 12, 75, 26, 77, 72, 31], ⟨468, true, (30029/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [50, 68, 15, 48, 93, 91, 90], ⟨27, true, (12139/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [40, 63, 70, 6, 20, 5, 85], ⟨17, true, (169861/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [41, 64, 71, 7, 84, 30], ⟨279, true, (821/5000)⟩⟩, ⟨.polynomial 56, [90, 26, 9], ⟨45, true, (407243/1000000)⟩⟩, ⟨.polynomial 0, [91, 8, 29], ⟨14, true, (42691/100000)⟩⟩, ⟨.polynomial 57, [92, 8, 10], ⟨47, true, (362271/1000000)⟩⟩]
def state23 : List Endpoint := [⟨47, true, (362271/1000000)⟩, ⟨14, true, (42691/100000)⟩, ⟨45, true, (407243/1000000)⟩, ⟨279, true, (821/5000)⟩, ⟨17, true, (169861/1000000)⟩, ⟨27, true, (12139/100000)⟩, ⟨468, true, (30029/250000)⟩, ⟨368, true, (1279/10000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 1, [65, 93, 8], ⟨469, false, (509727/1000000)⟩⟩, ⟨.polynomial 58, [92, 5, 75], ⟨15, true, (355861/1000000)⟩⟩, ⟨.polynomial 59, [17, 36, 82], ⟨239, true, (112741/250000)⟩⟩, ⟨.polynomial 60, [44, 90, 15], ⟨245, true, (396779/1000000)⟩⟩, ⟨.polynomial 62, [32, 7, 74], ⟨259, true, (367397/1000000)⟩⟩, ⟨.polynomial 63, [87, 12, 74], ⟨138, true, (3139/10000)⟩⟩, ⟨.polynomial 71, [20, 83, 80], ⟨145, true, (14233/50000)⟩⟩, ⟨.polynomial 64, [18, 82, 75], ⟨469, true, (20007/62500)⟩⟩]
def state24 : List Endpoint := [⟨469, true, (20007/62500)⟩, ⟨145, true, (14233/50000)⟩, ⟨138, true, (3139/10000)⟩, ⟨259, true, (367397/1000000)⟩, ⟨245, true, (396779/1000000)⟩, ⟨239, true, (112741/250000)⟩, ⟨15, true, (355861/1000000)⟩, ⟨469, false, (509727/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨469, true, (20007/62500)⟩, ⟨145, true, (14233/50000)⟩, ⟨138, true, (3139/10000)⟩, ⟨259, true, (367397/1000000)⟩, ⟨245, true, (396779/1000000)⟩, ⟨239, true, (112741/250000)⟩, ⟨15, true, (355861/1000000)⟩, ⟨469, false, (509727/1000000)⟩, ⟨47, true, (362271/1000000)⟩, ⟨14, true, (42691/100000)⟩, ⟨45, true, (407243/1000000)⟩, ⟨17, true, (169861/1000000)⟩, ⟨27, true, (12139/100000)⟩, ⟨468, true, (30029/250000)⟩, ⟨69, true, (117599/500000)⟩, ⟨67, true, (135159/1000000)⟩, ⟨16, true, (94269/500000)⟩, ⟨467, true, (4191/31250)⟩, ⟨236, true, (149683/1000000)⟩, ⟨36, true, (141359/1000000)⟩, ⟨134, false, (715957/1000000)⟩, ⟨13, true, (349989/1000000)⟩, ⟨69, false, (428421/1000000)⟩, ⟨56, true, (148709/1000000)⟩, ⟨248, true, (5157/31250)⟩, ⟨26, true, (102069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (366679/1000000)⟩, ⟨357, true, (180679/1000000)⟩, ⟨29, true, (10613/100000)⟩, ⟨135, false, (43421/50000)⟩, ⟨289, false, (876033/1000000)⟩, ⟨249, false, (876033/1000000)⟩, ⟨124, false, (217427075819/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21877/25000)⟩, ⟨18, false, (150033/200000)⟩, ⟨58, false, (21877/25000)⟩, ⟨15, false, (6514582893/10000000000)⟩, ⟨49, false, (837924486793/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (43421/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22088484483/50000000000)⟩, ⟨345, true, (6579/50000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (142911114751/250000000000)⟩, ⟨34, true, (74600527863/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2221129313/12500000000)⟩, ⟨24, true, (162075513207/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 23, 24, 25, 26, 32, 37, 47, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 5, [63, 62, 5, 24, 31], ⟨234, true, (79313/500000)⟩⟩, ⟨.polynomial 6, [61, 3, 59, 58, 21], ⟨358, true, (147837/1000000)⟩⟩, ⟨.polynomial 8, [74, 2, 69, 64, 41], ⟨246, true, (138943/1000000)⟩⟩, ⟨.polynomial 9, [72, 56, 13, 61, 29], ⟨48, true, (10723/50000)⟩⟩, ⟨.polynomial 65, [3, 57, 8, 62, 30], ⟨248, true, (168799/1000000)⟩⟩, ⟨.polynomial 12, [64, 58, 63, 6, 31], ⟨148, true, (220777/1000000)⟩⟩, ⟨.polynomial 66, [16, 54, 71, 7, 44], ⟨457, true, (98773/1000000)⟩⟩, ⟨.polynomial 73, [74, 52, 30, 7, 29], ⟨456, true, (85839/500000)⟩⟩]
def state25 : List Endpoint := [⟨456, true, (85839/500000)⟩, ⟨457, true, (98773/1000000)⟩, ⟨148, true, (220777/1000000)⟩, ⟨248, true, (168799/1000000)⟩, ⟨48, true, (10723/50000)⟩, ⟨246, true, (138943/1000000)⟩, ⟨358, true, (147837/1000000)⟩, ⟨234, true, (79313/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 17, [74, 50, 22, 57, 15], ⟨79, true, (42383/250000)⟩⟩, ⟨.polynomial 20, [70, 75, 54, 81, 12, 76, 49], ⟨269, true, (13037/62500)⟩⟩, ⟨.polynomial 21, [55, 79, 64, 20, 37, 77, 49], ⟨356, true, (92627/500000)⟩⟩, ⟨.polynomial 68, [64, 30, 9, 78, 69, 34, 37], ⟨68, true, (4159/31250)⟩⟩, ⟨.polynomial 23, [55, 78, 25, 76, 6, 26, 47], ⟨146, true, (145859/1000000)⟩⟩, ⟨.polynomial 74, [70, 38, 19, 31, 34, 74, 54], ⟨126, true, (90193/500000)⟩⟩, ⟨.polynomial 69, [85, 14, 75, 80, 39, 66, 46], ⟨56, true, (467/3125)⟩⟩, ⟨.polynomial 31, [86, 64, 80, 77, 27, 67, 54], ⟨257, true, (5511/50000)⟩⟩]
def state26 : List Endpoint := [⟨257, true, (5511/50000)⟩, ⟨56, true, (467/3125)⟩, ⟨126, true, (90193/500000)⟩, ⟨146, true, (145859/1000000)⟩, ⟨68, true, (4159/31250)⟩, ⟨356, true, (92627/500000)⟩, ⟨269, true, (13037/62500)⟩, ⟨79, true, (42383/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 75, [25, 58, 66, 31, 80, 33, 55], ⟨167, true, (10727/100000)⟩⟩, ⟨.polynomial 37, [84, 2, 9], ⟨45, true, (207059/500000)⟩⟩, ⟨.polynomial 38, [85, 34, 5], ⟨14, true, (427397/1000000)⟩⟩, ⟨.polynomial 72, [86, 58, 19], ⟨69, false, (424813/1000000)⟩⟩, ⟨.polynomial 40, [85, 11, 64], ⟨59, true, (88883/250000)⟩⟩, ⟨.polynomial 41, [39, 82, 10], ⟨235, true, (427937/1000000)⟩⟩, ⟨.polynomial 42, [19, 83, 14], ⟨245, true, (403621/1000000)⟩⟩, ⟨.polynomial 46, [79, 78, 6], ⟨137, true, (29327/100000)⟩⟩]
def state27 : List Endpoint := [⟨137, true, (29327/100000)⟩, ⟨245, true, (403621/1000000)⟩, ⟨235, true, (427937/1000000)⟩, ⟨59, true, (88883/250000)⟩, ⟨69, false, (424813/1000000)⟩, ⟨14, true, (427397/1000000)⟩, ⟨45, true, (207059/500000)⟩, ⟨167, true, (10727/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 70, [17, 75, 72], ⟨145, true, (284773/1000000)⟩⟩, ⟨.polynomial 48, [73, 71, 8], ⟨156, true, (29327/100000)⟩⟩, ⟨.polynomial 52, [32], ⟨13, true, (355861/1000000)⟩⟩, ⟨.polynomial 53, [2], ⟨134, false, (715227/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [68, 20, 13, 95, 97, 96], ⟨36, true, (5667/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [69, 21, 14, 96, 102, 28, 7], ⟨236, true, (38089/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [68, 78, 41, 95, 12, 5], ⟨457, true, (99771/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [69, 79, 42, 96, 27, 84, 25], ⟨478, true, (6429/50000)⟩⟩]
def state28 : List Endpoint := [⟨478, true, (6429/50000)⟩, ⟨457, true, (99771/1000000)⟩, ⟨236, true, (38089/250000)⟩, ⟨36, true, (5667/40000)⟩, ⟨134, false, (715227/1000000)⟩, ⟨13, true, (355861/1000000)⟩, ⟨156, true, (29327/100000)⟩, ⟨145, true, (284773/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [68, 75, 20, 48, 40, 83, 0], ⟨467, true, (33831/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [67, 25, 94, 30, 103, 14, 39], ⟨16, true, (95501/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [68, 26, 95, 31, 46, 42, 99], ⟨67, true, (34089/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [69, 27, 96, 32, 64, 101, 14], ⟨69, true, (47117/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 23, 22, 33, 99, 94, 38], ⟨368, true, (12829/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [67, 11, 93, 26, 95, 90, 31], ⟨468, true, (120257/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [68, 86, 14, 66, 111, 109, 108], ⟨27, true, (76/625)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [46, 81, 88, 6, 20, 5, 103], ⟨17, true, (171891/1000000)⟩⟩]
def state29 : List Endpoint := [⟨17, true, (171891/1000000)⟩, ⟨27, true, (76/625)⟩, ⟨468, true, (120257/1000000)⟩, ⟨368, true, (12829/100000)⟩, ⟨69, true, (47117/200000)⟩, ⟨67, true, (34089/250000)⟩, ⟨16, true, (95501/500000)⟩, ⟨467, true, (33831/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨17, true, (171891/1000000)⟩, ⟨27, true, (76/625)⟩, ⟨468, true, (120257/1000000)⟩, ⟨368, true, (12829/100000)⟩, ⟨69, true, (47117/200000)⟩, ⟨67, true, (34089/250000)⟩, ⟨16, true, (95501/500000)⟩, ⟨467, true, (33831/250000)⟩, ⟨457, true, (99771/1000000)⟩, ⟨236, true, (38089/250000)⟩, ⟨36, true, (5667/40000)⟩, ⟨134, false, (715227/1000000)⟩, ⟨13, true, (355861/1000000)⟩, ⟨245, true, (403621/1000000)⟩, ⟨69, false, (424813/1000000)⟩, ⟨45, true, (207059/500000)⟩, ⟨257, true, (5511/50000)⟩, ⟨56, true, (467/3125)⟩, ⟨146, true, (145859/1000000)⟩, ⟨269, true, (13037/62500)⟩, ⟨248, true, (168799/1000000)⟩, ⟨469, false, (509727/1000000)⟩, ⟨26, true, (102069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (366679/1000000)⟩, ⟨357, true, (180679/1000000)⟩, ⟨29, true, (10613/100000)⟩, ⟨135, false, (43421/50000)⟩, ⟨289, false, (876033/1000000)⟩, ⟨249, false, (876033/1000000)⟩, ⟨124, false, (217427075819/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21877/25000)⟩, ⟨18, false, (150033/200000)⟩, ⟨58, false, (21877/25000)⟩, ⟨15, false, (6514582893/10000000000)⟩, ⟨49, false, (837924486793/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (43421/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22088484483/50000000000)⟩, ⟨345, true, (6579/50000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (142911114751/250000000000)⟩, ⟨34, true, (74600527863/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2221129313/12500000000)⟩, ⟨24, true, (162075513207/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 17, 20, 22, 24, 25, 27, 30, 35, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [21, 39, 46, 7, 59, 19], ⟨279, true, (82339/500000)⟩⟩, ⟨.polynomial 0, [65, 7, 19], ⟨14, true, (429861/1000000)⟩⟩, ⟨.polynomial 57, [66, 7, 9], ⟨47, true, (9117/25000)⟩⟩, ⟨.polynomial 1, [39, 67, 7], ⟨469, false, (25467/50000)⟩⟩, ⟨.polynomial 58, [66, 4, 49], ⟨15, true, (357891/1000000)⟩⟩, ⟨.polynomial 59, [14, 24, 56], ⟨239, true, (113487/250000)⟩⟩, ⟨.polynomial 62, [22, 5, 47], ⟨259, true, (183949/500000)⟩⟩, ⟨.polynomial 63, [60, 10, 47], ⟨138, true, (31429/100000)⟩⟩]
def state30 : List Endpoint := [⟨138, true, (31429/100000)⟩, ⟨259, true, (183949/500000)⟩, ⟨239, true, (113487/250000)⟩, ⟨15, true, (357891/1000000)⟩, ⟨469, false, (25467/50000)⟩, ⟨47, true, (9117/25000)⟩, ⟨14, true, (429861/1000000)⟩, ⟨279, true, (82339/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 71, [16, 56, 53], ⟨145, true, (285771/1000000)⟩⟩, ⟨.polynomial 64, [16, 55, 48], ⟨469, true, (80331/250000)⟩⟩, ⟨.polynomial 5, [70, 69, 4, 30, 38], ⟨234, true, (20143/125000)⟩⟩, ⟨.polynomial 6, [68, 3, 66, 65, 22], ⟨358, true, (148059/1000000)⟩⟩, ⟨.polynomial 8, [81, 2, 76, 71, 48], ⟨246, true, (69589/500000)⟩⟩, ⟨.polynomial 9, [79, 63, 28, 68, 36], ⟨48, true, (4331/20000)⟩⟩, ⟨.polynomial 65, [3, 64, 27, 69, 37], ⟨248, true, (42911/250000)⟩⟩, ⟨.polynomial 12, [71, 65, 70, 6, 38], ⟨148, true, (44223/200000)⟩⟩]
def state31 : List Endpoint := [⟨148, true, (44223/200000)⟩, ⟨248, true, (42911/250000)⟩, ⟨48, true, (4331/20000)⟩, ⟨246, true, (69589/500000)⟩, ⟨358, true, (148059/1000000)⟩, ⟨234, true, (20143/125000)⟩, ⟨469, true, (80331/250000)⟩, ⟨145, true, (285771/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 66, [31, 61, 78, 7, 51], ⟨457, true, (99913/1000000)⟩⟩, ⟨.polynomial 73, [81, 59, 34, 7, 31], ⟨456, true, (174113/1000000)⟩⟩, ⟨.polynomial 17, [81, 57, 22, 64, 14], ⟨79, true, (42433/250000)⟩⟩, ⟨.polynomial 20, [77, 82, 61, 88, 12, 83, 56], ⟨269, true, (10433/50000)⟩⟩, ⟨.polynomial 21, [62, 86, 71, 35, 44, 84, 56], ⟨356, true, (186017/1000000)⟩⟩, ⟨.polynomial 68, [71, 31, 9, 85, 76, 38, 44], ⟨68, true, (66737/500000)⟩⟩, ⟨.polynomial 23, [62, 85, 24, 83, 6, 26, 54], ⟨146, true, (146063/1000000)⟩⟩, ⟨.polynomial 74, [77, 45, 18, 32, 35, 81, 61], ⟨126, true, (91233/500000)⟩⟩]
def state32 : List Endpoint := [⟨126, true, (91233/500000)⟩, ⟨146, true, (146063/1000000)⟩, ⟨68, true, (66737/500000)⟩, ⟨356, true, (186017/1000000)⟩, ⟨269, true, (10433/50000)⟩, ⟨79, true, (42433/250000)⟩, ⟨456, true, (174113/1000000)⟩, ⟨457, true, (99913/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 69, [92, 14, 82, 87, 46, 73, 53], ⟨56, true, (74843/500000)⟩⟩, ⟨.polynomial 31, [93, 71, 87, 84, 26, 74, 61], ⟨257, true, (110243/1000000)⟩⟩, ⟨.polynomial 75, [24, 65, 73, 31, 87, 33, 62], ⟨167, true, (10813/100000)⟩⟩, ⟨.polynomial 37, [91, 2, 9], ⟨45, true, (416799/1000000)⟩⟩, ⟨.polynomial 38, [92, 34, 5], ⟨14, true, (86013/200000)⟩⟩, ⟨.polynomial 72, [93, 65, 19], ⟨69, false, (423601/1000000)⟩⟩, ⟨.polynomial 40, [92, 11, 71], ⟨59, true, (88933/250000)⟩⟩, ⟨.polynomial 41, [40, 89, 10], ⟨235, true, (431373/1000000)⟩⟩]
def state33 : List Endpoint := [⟨235, true, (431373/1000000)⟩, ⟨59, true, (88933/250000)⟩, ⟨69, false, (423601/1000000)⟩, ⟨14, true, (86013/200000)⟩, ⟨45, true, (416799/1000000)⟩, ⟨167, true, (10813/100000)⟩, ⟨257, true, (110243/1000000)⟩, ⟨56, true, (74843/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 42, [19, 90, 14], ⟨245, true, (406291/1000000)⟩⟩, ⟨.polynomial 46, [86, 85, 6], ⟨137, true, (29413/100000)⟩⟩, ⟨.polynomial 70, [17, 82, 79], ⟨145, true, (285913/1000000)⟩⟩, ⟨.polynomial 48, [80, 78, 8], ⟨156, true, (29413/100000)⟩⟩, ⟨.polynomial 52, [31], ⟨13, true, (357891/1000000)⟩⟩, ⟨.polynomial 53, [2], ⟨134, false, (714087/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [75, 20, 13, 102, 104, 103], ⟨36, true, (141781/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [76, 21, 14, 103, 109, 28, 7], ⟨236, true, (153389/1000000)⟩⟩]
def state34 : List Endpoint := [⟨236, true, (153389/1000000)⟩, ⟨36, true, (141781/1000000)⟩, ⟨134, false, (714087/1000000)⟩, ⟨13, true, (357891/1000000)⟩, ⟨156, true, (29413/100000)⟩, ⟨145, true, (285913/1000000)⟩, ⟨137, true, (29413/100000)⟩, ⟨245, true, (406291/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [75, 85, 40, 102, 12, 5], ⟨457, true, (25079/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [76, 86, 41, 103, 27, 91, 25], ⟨478, true, (64463/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [75, 82, 20, 48, 39, 90, 0], ⟨467, true, (33957/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [74, 25, 101, 30, 110, 14, 38], ⟨16, true, (9593/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [75, 26, 102, 31, 45, 41, 106], ⟨67, true, (68417/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [76, 27, 103, 32, 71, 108, 14], ⟨69, true, (235711/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [76, 23, 22, 33, 106, 101, 38], ⟨368, true, (32103/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [74, 11, 100, 26, 102, 97, 31], ⟨468, true, (60221/500000)⟩⟩]
def state35 : List Endpoint := [⟨468, true, (60221/500000)⟩, ⟨368, true, (32103/250000)⟩, ⟨69, true, (235711/1000000)⟩, ⟨67, true, (68417/500000)⟩, ⟨16, true, (9593/50000)⟩, ⟨467, true, (33957/250000)⟩, ⟨478, true, (64463/500000)⟩, ⟨457, true, (25079/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨468, true, (60221/500000)⟩, ⟨368, true, (32103/250000)⟩, ⟨69, true, (235711/1000000)⟩, ⟨67, true, (68417/500000)⟩, ⟨16, true, (9593/50000)⟩, ⟨467, true, (33957/250000)⟩, ⟨457, true, (25079/250000)⟩, ⟨236, true, (153389/1000000)⟩, ⟨36, true, (141781/1000000)⟩, ⟨134, false, (714087/1000000)⟩, ⟨13, true, (357891/1000000)⟩, ⟨137, true, (29413/100000)⟩, ⟨245, true, (406291/1000000)⟩, ⟨69, false, (423601/1000000)⟩, ⟨14, true, (86013/200000)⟩, ⟨45, true, (416799/1000000)⟩, ⟨257, true, (110243/1000000)⟩, ⟨56, true, (74843/500000)⟩, ⟨146, true, (146063/1000000)⟩, ⟨269, true, (10433/50000)⟩, ⟨248, true, (42911/250000)⟩, ⟨469, false, (25467/50000)⟩, ⟨26, true, (102069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (366679/1000000)⟩, ⟨357, true, (180679/1000000)⟩, ⟨29, true, (10613/100000)⟩, ⟨135, false, (43421/50000)⟩, ⟨289, false, (876033/1000000)⟩, ⟨249, false, (876033/1000000)⟩, ⟨124, false, (217427075819/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21877/25000)⟩, ⟨18, false, (150033/200000)⟩, ⟨58, false, (21877/25000)⟩, ⟨15, false, (6514582893/10000000000)⟩, ⟨49, false, (837924486793/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (43421/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22088484483/50000000000)⟩, ⟨345, true, (6579/50000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (142911114751/250000000000)⟩, ⟨34, true, (74600527863/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2221129313/12500000000)⟩, ⟨24, true, (162075513207/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 14, 15, 18, 19, 20, 22, 23, 25, 28, 33, 44, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [27, 45, 11, 25, 70, 68, 67], ⟨27, true, (30421/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [22, 40, 47, 6, 15, 5, 62], ⟨17, true, (34519/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [23, 41, 48, 7, 61, 21], ⟨279, true, (32963/200000)⟩⟩, ⟨.polynomial 0, [67, 7, 21], ⟨14, true, (430923/1000000)⟩⟩, ⟨.polynomial 57, [68, 7, 9], ⟨47, true, (182831/500000)⟩⟩, ⟨.polynomial 1, [41, 69, 7], ⟨469, false, (254607/500000)⟩⟩, ⟨.polynomial 58, [68, 4, 51], ⟨15, true, (71719/200000)⟩⟩, ⟨.polynomial 59, [14, 26, 58], ⟨239, true, (455049/1000000)⟩⟩]
def state36 : List Endpoint := [⟨239, true, (455049/1000000)⟩, ⟨15, true, (71719/200000)⟩, ⟨469, false, (254607/500000)⟩, ⟨47, true, (182831/500000)⟩, ⟨14, true, (430923/1000000)⟩, ⟨279, true, (32963/200000)⟩, ⟨17, true, (34519/200000)⟩, ⟨27, true, (30421/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 62, [24, 5, 49], ⟨259, true, (184029/500000)⟩⟩, ⟨.polynomial 63, [62, 10, 49], ⟨138, true, (78603/250000)⟩⟩, ⟨.polynomial 71, [16, 58, 55], ⟨145, true, (71579/250000)⟩⟩, ⟨.polynomial 64, [16, 57, 50], ⟨469, true, (80457/250000)⟩⟩, ⟨.polynomial 5, [72, 71, 4, 32, 40], ⟨234, true, (81417/500000)⟩⟩, ⟨.polynomial 6, [70, 3, 68, 67, 22], ⟨358, true, (74159/500000)⟩⟩, ⟨.polynomial 8, [83, 2, 78, 73, 50], ⟨246, true, (5571/40000)⟩⟩, ⟨.polynomial 9, [81, 65, 30, 70, 38], ⟨48, true, (43473/200000)⟩⟩]
def state37 : List Endpoint := [⟨48, true, (43473/200000)⟩, ⟨246, true, (5571/40000)⟩, ⟨358, true, (74159/500000)⟩, ⟨234, true, (81417/500000)⟩, ⟨469, true, (80457/250000)⟩, ⟨145, true, (71579/250000)⟩, ⟨138, true, (78603/250000)⟩, ⟨259, true, (184029/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 65, [3, 66, 28, 71, 39], ⟨248, true, (172969/1000000)⟩⟩, ⟨.polynomial 12, [73, 67, 72, 6, 40], ⟨148, true, (1383/6250)⟩⟩, ⟨.polynomial 66, [33, 63, 80, 7, 53], ⟨457, true, (50187/500000)⟩⟩, ⟨.polynomial 73, [83, 61, 36, 7, 32], ⟨456, true, (2734/15625)⟩⟩, ⟨.polynomial 17, [83, 59, 22, 66, 14], ⟨79, true, (169797/1000000)⟩⟩, ⟨.polynomial 20, [79, 84, 63, 90, 12, 85, 58], ⟨269, true, (208681/1000000)⟩⟩, ⟨.polynomial 21, [64, 88, 73, 37, 46, 86, 58], ⟨356, true, (93157/500000)⟩⟩, ⟨.polynomial 68, [73, 31, 9, 87, 78, 40, 46], ⟨68, true, (6683/50000)⟩⟩]
def state38 : List Endpoint := [⟨68, true, (6683/50000)⟩, ⟨356, true, (93157/500000)⟩, ⟨269, true, (208681/1000000)⟩, ⟨79, true, (169797/1000000)⟩, ⟨456, true, (2734/15625)⟩, ⟨457, true, (50187/500000)⟩, ⟨148, true, (1383/6250)⟩, ⟨248, true, (172969/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 23, [64, 87, 24, 85, 6, 26, 56], ⟨146, true, (146159/1000000)⟩⟩, ⟨.polynomial 74, [79, 47, 18, 32, 35, 83, 63], ⟨126, true, (91617/500000)⟩⟩, ⟨.polynomial 69, [94, 14, 84, 89, 48, 75, 55], ⟨56, true, (149789/1000000)⟩⟩, ⟨.polynomial 31, [95, 73, 89, 86, 26, 76, 63], ⟨257, true, (110253/1000000)⟩⟩, ⟨.polynomial 75, [24, 67, 75, 31, 89, 33, 64], ⟨167, true, (108463/1000000)⟩⟩, ⟨.polynomial 37, [93, 2, 9], ⟨45, true, (83553/200000)⟩⟩, ⟨.polynomial 38, [94, 34, 5], ⟨14, true, (431019/1000000)⟩⟩, ⟨.polynomial 72, [95, 67, 19], ⟨69, false, (423097/1000000)⟩⟩]
def state39 : List Endpoint := [⟨69, false, (423097/1000000)⟩, ⟨14, true, (431019/1000000)⟩, ⟨45, true, (83553/200000)⟩, ⟨167, true, (108463/1000000)⟩, ⟨257, true, (110253/1000000)⟩, ⟨56, true, (149789/1000000)⟩, ⟨126, true, (91617/500000)⟩, ⟨146, true, (146159/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 40, [94, 11, 73], ⟨59, true, (355797/1000000)⟩⟩, ⟨.polynomial 41, [40, 91, 10], ⟨235, true, (432703/1000000)⟩⟩, ⟨.polynomial 42, [19, 92, 14], ⟨245, true, (407251/1000000)⟩⟩, ⟨.polynomial 46, [88, 87, 6], ⟨137, true, (294463/1000000)⟩⟩, ⟨.polynomial 70, [17, 84, 81], ⟨145, true, (143187/500000)⟩⟩, ⟨.polynomial 48, [82, 80, 8], ⟨156, true, (294463/1000000)⟩⟩, ⟨.polynomial 52, [31], ⟨13, true, (71719/200000)⟩⟩, ⟨.polynomial 53, [2], ⟨134, false, (356813/500000)⟩⟩]
def state40 : List Endpoint := [⟨134, false, (356813/500000)⟩, ⟨13, true, (71719/200000)⟩, ⟨156, true, (294463/1000000)⟩, ⟨145, true, (143187/500000)⟩, ⟨137, true, (294463/1000000)⟩, ⟨245, true, (407251/1000000)⟩, ⟨235, true, (432703/1000000)⟩, ⟨59, true, (355797/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [77, 20, 13, 104, 106, 105], ⟨36, true, (70913/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [78, 21, 14, 105, 111, 28, 7], ⟨236, true, (76973/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [77, 87, 40, 104, 12, 5], ⟨457, true, (2513/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [78, 88, 41, 105, 27, 93, 25], ⟨478, true, (64533/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [77, 84, 20, 48, 39, 92, 0], ⟨467, true, (68013/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [76, 25, 103, 30, 112, 14, 38], ⟨16, true, (24021/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [77, 26, 104, 31, 45, 41, 108], ⟨67, true, (2141/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [78, 27, 105, 32, 73, 110, 14], ⟨69, true, (235759/1000000)⟩⟩]
def state41 : List Endpoint := [⟨69, true, (235759/1000000)⟩, ⟨67, true, (2141/15625)⟩, ⟨16, true, (24021/125000)⟩, ⟨467, true, (68013/500000)⟩, ⟨478, true, (64533/500000)⟩, ⟨457, true, (2513/25000)⟩, ⟨236, true, (76973/500000)⟩, ⟨36, true, (70913/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨69, true, (235759/1000000)⟩, ⟨67, true, (2141/15625)⟩, ⟨16, true, (24021/125000)⟩, ⟨467, true, (68013/500000)⟩, ⟨457, true, (2513/25000)⟩, ⟨236, true, (76973/500000)⟩, ⟨36, true, (70913/500000)⟩, ⟨134, false, (356813/500000)⟩, ⟨13, true, (71719/200000)⟩, ⟨156, true, (294463/1000000)⟩, ⟨137, true, (294463/1000000)⟩, ⟨245, true, (407251/1000000)⟩, ⟨69, false, (423097/1000000)⟩, ⟨14, true, (431019/1000000)⟩, ⟨45, true, (83553/200000)⟩, ⟨257, true, (110253/1000000)⟩, ⟨56, true, (149789/1000000)⟩, ⟨126, true, (91617/500000)⟩, ⟨146, true, (146159/1000000)⟩, ⟨356, true, (93157/500000)⟩, ⟨269, true, (208681/1000000)⟩, ⟨148, true, (1383/6250)⟩, ⟨248, true, (172969/1000000)⟩, ⟨246, true, (5571/40000)⟩, ⟨138, true, (78603/250000)⟩, ⟨469, false, (254607/500000)⟩, ⟨26, true, (102069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (366679/1000000)⟩, ⟨357, true, (180679/1000000)⟩, ⟨29, true, (10613/100000)⟩, ⟨135, false, (43421/50000)⟩, ⟨289, false, (876033/1000000)⟩, ⟨249, false, (876033/1000000)⟩, ⟨124, false, (217427075819/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21877/25000)⟩, ⟨18, false, (150033/200000)⟩, ⟨58, false, (21877/25000)⟩, ⟨15, false, (6514582893/10000000000)⟩, ⟨49, false, (837924486793/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (43421/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22088484483/50000000000)⟩, ⟨345, true, (6579/50000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (142911114751/250000000000)⟩, ⟨34, true, (74600527863/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2221129313/12500000000)⟩, ⟨24, true, (162075513207/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 18, 20, 21, 22, 23, 25, 26, 30, 31, 33, 38, 42, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [34, 18, 17, 23, 64, 59, 24], ⟨368, true, (16057/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [32, 10, 58, 20, 60, 55, 22], ⟨468, true, (120521/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [33, 51, 12, 31, 76, 74, 73], ⟨27, true, (30429/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [28, 46, 53, 6, 16, 5, 68], ⟨17, true, (34569/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [29, 47, 54, 7, 67, 24], ⟨279, true, (8243/50000)⟩⟩, ⟨.polynomial 0, [73, 7, 23], ⟨14, true, (431327/1000000)⟩⟩, ⟨.polynomial 57, [74, 7, 9], ⟨47, true, (7321/20000)⟩⟩, ⟨.polynomial 1, [47, 75, 7], ⟨469, false, (254583/500000)⟩⟩]
def state42 : List Endpoint := [⟨469, false, (254583/500000)⟩, ⟨47, true, (7321/20000)⟩, ⟨14, true, (431327/1000000)⟩, ⟨279, true, (8243/50000)⟩, ⟨17, true, (34569/200000)⟩, ⟨27, true, (30429/250000)⟩, ⟨468, true, (120521/1000000)⟩, ⟨368, true, (16057/125000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 58, [74, 4, 57], ⟨15, true, (71769/200000)⟩⟩, ⟨.polynomial 59, [14, 29, 64], ⟨239, true, (455627/1000000)⟩⟩, ⟨.polynomial 62, [25, 5, 55], ⟨259, true, (368113/1000000)⟩⟩, ⟨.polynomial 63, [68, 10, 55], ⟨138, true, (39307/125000)⟩⟩, ⟨.polynomial 71, [16, 64, 61], ⟨145, true, (7163/25000)⟩⟩, ⟨.polynomial 64, [16, 63, 56], ⟨469, true, (161013/500000)⟩⟩, ⟨.polynomial 5, [78, 77, 4, 36, 46], ⟨234, true, (40909/250000)⟩⟩, ⟨.polynomial 6, [76, 3, 74, 73, 22], ⟨358, true, (74211/500000)⟩⟩]
def state43 : List Endpoint := [⟨358, true, (74211/500000)⟩, ⟨234, true, (40909/250000)⟩, ⟨469, true, (161013/500000)⟩, ⟨145, true, (7163/25000)⟩, ⟨138, true, (39307/125000)⟩, ⟨259, true, (368113/1000000)⟩, ⟨239, true, (455627/1000000)⟩, ⟨15, true, (71769/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 8, [89, 2, 84, 79, 56], ⟨246, true, (139313/1000000)⟩⟩, ⟨.polynomial 9, [87, 71, 31, 76, 44], ⟨48, true, (108829/500000)⟩⟩, ⟨.polynomial 65, [3, 72, 29, 77, 45], ⟨248, true, (2711/15625)⟩⟩, ⟨.polynomial 12, [79, 73, 78, 6, 46], ⟨148, true, (110671/500000)⟩⟩, ⟨.polynomial 76, [89, 74, 34, 4, 58], ⟨345, true, (131609/1000000)⟩⟩, ⟨.polynomial 66, [35, 70, 87, 8, 60], ⟨457, true, (100541/1000000)⟩⟩, ⟨.polynomial 73, [90, 68, 38, 8, 34], ⟨456, true, (175333/1000000)⟩⟩, ⟨.polynomial 17, [90, 66, 23, 73, 15], ⟨79, true, (169821/1000000)⟩⟩]
def state44 : List Endpoint := [⟨79, true, (169821/1000000)⟩, ⟨456, true, (175333/1000000)⟩, ⟨457, true, (100541/1000000)⟩, ⟨345, true, (131609/1000000)⟩, ⟨148, true, (110671/500000)⟩, ⟨248, true, (2711/15625)⟩, ⟨48, true, (108829/500000)⟩, ⟨246, true, (139313/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 20, [86, 91, 70, 97, 13, 92, 65], ⟨269, true, (208689/1000000)⟩⟩, ⟨.polynomial 21, [71, 95, 80, 39, 53, 93, 65], ⟨356, true, (186421/1000000)⟩⟩, ⟨.polynomial 68, [80, 32, 10, 94, 85, 42, 53], ⟨68, true, (16717/125000)⟩⟩, ⟨.polynomial 23, [71, 94, 25, 92, 7, 27, 63], ⟨146, true, (36549/250000)⟩⟩, ⟨.polynomial 74, [86, 54, 19, 33, 36, 90, 70], ⟨126, true, (183583/1000000)⟩⟩, ⟨.polynomial 69, [101, 15, 91, 96, 55, 82, 62], ⟨56, true, (149829/1000000)⟩⟩, ⟨.polynomial 31, [102, 80, 96, 93, 27, 83, 70], ⟨257, true, (6891/62500)⟩⟩, ⟨.polynomial 75, [25, 74, 82, 32, 96, 34, 71], ⟨167, true, (108593/1000000)⟩⟩]
def state45 : List Endpoint := [⟨167, true, (108593/1000000)⟩, ⟨257, true, (6891/62500)⟩, ⟨56, true, (149829/1000000)⟩, ⟨126, true, (183583/1000000)⟩, ⟨146, true, (36549/250000)⟩, ⟨68, true, (16717/125000)⟩, ⟨356, true, (186421/1000000)⟩, ⟨269, true, (208689/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨167, true, (108593/1000000)⟩, ⟨257, true, (6891/62500)⟩, ⟨56, true, (149829/1000000)⟩, ⟨126, true, (183583/1000000)⟩, ⟨146, true, (36549/250000)⟩, ⟨68, true, (16717/125000)⟩, ⟨356, true, (186421/1000000)⟩, ⟨269, true, (208689/1000000)⟩, ⟨79, true, (169821/1000000)⟩, ⟨456, true, (175333/1000000)⟩, ⟨457, true, (100541/1000000)⟩, ⟨345, true, (131609/1000000)⟩, ⟨148, true, (110671/500000)⟩, ⟨248, true, (2711/15625)⟩, ⟨48, true, (108829/500000)⟩, ⟨246, true, (139313/1000000)⟩, ⟨234, true, (40909/250000)⟩, ⟨469, true, (161013/500000)⟩, ⟨138, true, (39307/125000)⟩, ⟨15, true, (71769/200000)⟩, ⟨469, false, (254583/500000)⟩, ⟨47, true, (7321/20000)⟩, ⟨17, true, (34569/200000)⟩, ⟨27, true, (30429/250000)⟩, ⟨16, true, (24021/125000)⟩, ⟨236, true, (76973/500000)⟩, ⟨26, true, (102069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (366679/1000000)⟩, ⟨357, true, (180679/1000000)⟩, ⟨29, true, (10613/100000)⟩, ⟨289, false, (876033/1000000)⟩, ⟨249, false, (876033/1000000)⟩, ⟨124, false, (217427075819/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21877/25000)⟩, ⟨18, false, (150033/200000)⟩, ⟨58, false, (21877/25000)⟩, ⟨15, false, (6514582893/10000000000)⟩, ⟨49, false, (837924486793/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (43421/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22088484483/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (142911114751/250000000000)⟩, ⟨34, true, (74600527863/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2221129313/12500000000)⟩, ⟨24, true, (162075513207/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 23, 24, 25, 28, 29, 34, 37, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 37, [66, 2, 9], ⟨45, true, (209081/500000)⟩⟩, ⟨.polynomial 38, [67, 25, 5], ⟨14, true, (107841/250000)⟩⟩, ⟨.polynomial 72, [68, 41, 19], ⟨69, false, (422899/1000000)⟩⟩, ⟨.polynomial 40, [67, 11, 47], ⟨59, true, (355821/1000000)⟩⟩, ⟨.polynomial 41, [29, 64, 10], ⟨235, true, (433367/1000000)⟩⟩, ⟨.polynomial 42, [20, 65, 14], ⟨245, true, (203823/500000)⟩⟩, ⟨.polynomial 46, [62, 61, 6], ⟨137, true, (294593/1000000)⟩⟩, ⟨.polynomial 70, [17, 58, 55], ⟨145, true, (286541/1000000)⟩⟩]
def state46 : List Endpoint := [⟨145, true, (286541/1000000)⟩, ⟨137, true, (294593/1000000)⟩, ⟨245, true, (203823/500000)⟩, ⟨235, true, (433367/1000000)⟩, ⟨59, true, (355821/1000000)⟩, ⟨69, false, (422899/1000000)⟩, ⟨14, true, (107841/250000)⟩, ⟨45, true, (209081/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 48, [56, 54, 8], ⟨156, true, (294593/1000000)⟩⟩, ⟨.polynomial 52, [28], ⟨13, true, (71769/200000)⟩⟩, ⟨.polynomial 53, [2], ⟨134, false, (713459/1000000)⟩⟩, ⟨.polynomial 54, [22], ⟨135, false, (868391/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [52, 21, 14, 78, 80, 79], ⟨36, true, (141843/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [53, 22, 15, 79, 85, 29, 8], ⟨236, true, (154213/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [52, 62, 36, 78, 13, 6], ⟨457, true, (100601/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [53, 63, 37, 79, 29, 68, 27], ⟨478, true, (129117/1000000)⟩⟩]
def state47 : List Endpoint := [⟨478, true, (129117/1000000)⟩, ⟨457, true, (100601/1000000)⟩, ⟨236, true, (154213/1000000)⟩, ⟨36, true, (141843/1000000)⟩, ⟨135, false, (868391/1000000)⟩, ⟨134, false, (713459/1000000)⟩, ⟨13, true, (71769/200000)⟩, ⟨156, true, (294593/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [52, 59, 21, 40, 37, 67, 0], ⟨467, true, (68051/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [51, 26, 77, 32, 86, 15, 36], ⟨16, true, (4807/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [52, 27, 78, 33, 41, 39, 82], ⟨67, true, (137099/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [53, 28, 79, 34, 49, 84, 15], ⟨69, true, (235777/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 24, 23, 35, 82, 78, 38], ⟨368, true, (128473/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [9, 12, 77, 27, 79, 74, 33], ⟨468, true, (120551/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [10, 70, 15, 51, 94, 92, 91], ⟨27, true, (12173/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [43, 65, 72, 6, 21, 5, 86], ⟨17, true, (21617/125000)⟩⟩]
def state48 : List Endpoint := [⟨17, true, (21617/125000)⟩, ⟨27, true, (12173/100000)⟩, ⟨468, true, (120551/1000000)⟩, ⟨368, true, (128473/1000000)⟩, ⟨69, true, (235777/1000000)⟩, ⟨67, true, (137099/1000000)⟩, ⟨16, true, (4807/25000)⟩, ⟨467, true, (68051/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [44, 66, 73, 7, 85, 31], ⟨279, true, (164877/1000000)⟩⟩, ⟨.polynomial 0, [91, 7, 29], ⟨14, true, (107869/250000)⟩⟩, ⟨.polynomial 57, [92, 7, 9], ⟨47, true, (366201/1000000)⟩⟩, ⟨.polynomial 1, [66, 93, 7], ⟨469, false, (127287/250000)⟩⟩, ⟨.polynomial 58, [92, 4, 76], ⟨15, true, (44867/125000)⟩⟩, ⟨.polynomial 59, [15, 36, 83], ⟨239, true, (227951/500000)⟩⟩, ⟨.polynomial 62, [31, 5, 74], ⟨259, true, (368133/1000000)⟩⟩, ⟨.polynomial 63, [87, 10, 74], ⟨138, true, (314473/1000000)⟩⟩]
def state49 : List Endpoint := [⟨138, true, (314473/1000000)⟩, ⟨259, true, (368133/1000000)⟩, ⟨239, true, (227951/500000)⟩, ⟨15, true, (44867/125000)⟩, ⟨469, false, (127287/250000)⟩, ⟨47, true, (366201/1000000)⟩, ⟨14, true, (107869/250000)⟩, ⟨279, true, (164877/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨138, true, (314473/1000000)⟩, ⟨259, true, (368133/1000000)⟩, ⟨239, true, (227951/500000)⟩, ⟨15, true, (44867/125000)⟩, ⟨469, false, (127287/250000)⟩, ⟨47, true, (366201/1000000)⟩, ⟨14, true, (107869/250000)⟩, ⟨17, true, (21617/125000)⟩, ⟨27, true, (12173/100000)⟩, ⟨468, true, (120551/1000000)⟩, ⟨69, true, (235777/1000000)⟩, ⟨67, true, (137099/1000000)⟩, ⟨16, true, (4807/25000)⟩, ⟨467, true, (68051/500000)⟩, ⟨457, true, (100601/1000000)⟩, ⟨236, true, (154213/1000000)⟩, ⟨36, true, (141843/1000000)⟩, ⟨134, false, (713459/1000000)⟩, ⟨13, true, (71769/200000)⟩, ⟨245, true, (203823/500000)⟩, ⟨69, false, (422899/1000000)⟩, ⟨45, true, (209081/500000)⟩, ⟨56, true, (149829/1000000)⟩, ⟨269, true, (208689/1000000)⟩, ⟨345, true, (131609/1000000)⟩, ⟨248, true, (2711/15625)⟩, ⟨26, true, (102069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (366679/1000000)⟩, ⟨357, true, (180679/1000000)⟩, ⟨29, true, (10613/100000)⟩, ⟨289, false, (876033/1000000)⟩, ⟨249, false, (876033/1000000)⟩, ⟨124, false, (217427075819/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21877/25000)⟩, ⟨18, false, (150033/200000)⟩, ⟨58, false, (21877/25000)⟩, ⟨15, false, (6514582893/10000000000)⟩, ⟨49, false, (837924486793/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (43421/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22088484483/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (142911114751/250000000000)⟩, ⟨34, true, (74600527863/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2221129313/12500000000)⟩, ⟨24, true, (162075513207/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 21, 22, 26, 29, 31, 34, 39, 43, 45, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 71, [14, 51, 48], ⟨145, true, (286601/1000000)⟩⟩, ⟨.polynomial 64, [14, 50, 43], ⟨469, true, (161051/500000)⟩⟩, ⟨.polynomial 5, [64, 63, 4, 27, 33], ⟨234, true, (163969/1000000)⟩⟩, ⟨.polynomial 6, [27, 3, 61, 60, 20], ⟨358, true, (148473/1000000)⟩⟩, ⟨.polynomial 8, [75, 2, 70, 65, 43], ⟨246, true, (2177/15625)⟩⟩, ⟨.polynomial 9, [73, 58, 26, 63, 32], ⟨48, true, (217779/1000000)⟩⟩, ⟨.polynomial 65, [3, 59, 25, 64, 33], ⟨248, true, (86863/500000)⟩⟩, ⟨.polynomial 12, [66, 60, 65, 6, 34], ⟨148, true, (221367/1000000)⟩⟩]
def state50 : List Endpoint := [⟨148, true, (221367/1000000)⟩, ⟨248, true, (86863/500000)⟩, ⟨48, true, (217779/1000000)⟩, ⟨246, true, (2177/15625)⟩, ⟨358, true, (148473/1000000)⟩, ⟨234, true, (163969/1000000)⟩, ⟨469, true, (161051/500000)⟩, ⟨145, true, (286601/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 76, [75, 61, 29, 4, 45], ⟨345, true, (1317/10000)⟩⟩, ⟨.polynomial 66, [30, 57, 73, 8, 47], ⟨457, true, (100609/1000000)⟩⟩, ⟨.polynomial 73, [76, 55, 32, 8, 30], ⟨456, true, (10967/62500)⟩⟩, ⟨.polynomial 17, [76, 53, 21, 60, 15], ⟨79, true, (169831/1000000)⟩⟩, ⟨.polynomial 77, [73, 54, 35, 61, 16], ⟨279, true, (164883/1000000)⟩⟩, ⟨.polynomial 20, [73, 78, 58, 84, 14, 79, 53], ⟨269, true, (208691/1000000)⟩⟩, ⟨.polynomial 21, [59, 82, 68, 35, 42, 80, 53], ⟨356, true, (37293/200000)⟩⟩, ⟨.polynomial 68, [68, 31, 11, 81, 73, 37, 42], ⟨68, true, (133769/1000000)⟩⟩]
def state51 : List Endpoint := [⟨68, true, (133769/1000000)⟩, ⟨356, true, (37293/200000)⟩, ⟨269, true, (208691/1000000)⟩, ⟨279, true, (164883/1000000)⟩, ⟨79, true, (169831/1000000)⟩, ⟨456, true, (10967/62500)⟩, ⟨457, true, (100609/1000000)⟩, ⟨345, true, (1317/10000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 23, [59, 81, 25, 79, 8, 26, 51], ⟨146, true, (146211/1000000)⟩⟩, ⟨.polynomial 74, [74, 43, 20, 32, 35, 77, 58], ⟨126, true, (183737/1000000)⟩⟩, ⟨.polynomial 69, [88, 16, 78, 83, 44, 70, 50], ⟨56, true, (37461/250000)⟩⟩, ⟨.polynomial 31, [89, 68, 83, 80, 27, 71, 58], ⟨257, true, (55129/500000)⟩⟩, ⟨.polynomial 75, [26, 62, 70, 31, 83, 33, 59], ⟨167, true, (108643/1000000)⟩⟩, ⟨.polynomial 37, [87, 2, 10], ⟨45, true, (104579/250000)⟩⟩, ⟨.polynomial 38, [88, 34, 5], ⟨14, true, (431491/1000000)⟩⟩, ⟨.polynomial 72, [89, 62, 21], ⟨69, false, (422823/1000000)⟩⟩]
def state52 : List Endpoint := [⟨69, false, (422823/1000000)⟩, ⟨14, true, (431491/1000000)⟩, ⟨45, true, (104579/250000)⟩, ⟨167, true, (108643/1000000)⟩, ⟨257, true, (55129/500000)⟩, ⟨56, true, (37461/250000)⟩, ⟨126, true, (183737/1000000)⟩, ⟨146, true, (146211/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 40, [88, 12, 68], ⟨59, true, (355831/1000000)⟩⟩, ⟨.polynomial 41, [40, 85, 10], ⟨235, true, (216839/500000)⟩⟩, ⟨.polynomial 78, [6, 13, 70], ⟨259, true, (368141/1000000)⟩⟩, ⟨.polynomial 46, [83, 82, 6], ⟨137, true, (294643/1000000)⟩⟩, ⟨.polynomial 70, [18, 79, 76], ⟨145, true, (286609/1000000)⟩⟩, ⟨.polynomial 48, [77, 75, 8], ⟨156, true, (294643/1000000)⟩⟩, ⟨.polynomial 53, [1], ⟨134, false, (713391/1000000)⟩⟩, ⟨.polynomial 54, [22], ⟨135, false, (8683/10000)⟩⟩]
def state53 : List Endpoint := [⟨135, false, (8683/10000)⟩, ⟨134, false, (713391/1000000)⟩, ⟨156, true, (294643/1000000)⟩, ⟨145, true, (286609/1000000)⟩, ⟨137, true, (294643/1000000)⟩, ⟨259, true, (368141/1000000)⟩, ⟨235, true, (216839/500000)⟩, ⟨59, true, (355831/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [72, 21, 13, 98, 100, 99], ⟨36, true, (2837/20000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [73, 22, 14, 99, 105, 30, 7], ⟨236, true, (154329/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [72, 82, 41, 98, 12, 5], ⟨457, true, (12579/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [73, 83, 42, 99, 29, 88, 27], ⟨478, true, (64569/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [72, 79, 20, 48, 41, 87, 0], ⟨467, true, (34033/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [71, 26, 97, 32, 106, 14, 40], ⟨16, true, (192321/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [72, 27, 98, 33, 46, 43, 102], ⟨67, true, (17141/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [73, 28, 99, 34, 69, 104, 14], ⟨69, true, (47157/200000)⟩⟩]
def state54 : List Endpoint := [⟨69, true, (47157/200000)⟩, ⟨67, true, (17141/125000)⟩, ⟨16, true, (192321/1000000)⟩, ⟨467, true, (34033/250000)⟩, ⟨478, true, (64569/500000)⟩, ⟨457, true, (12579/125000)⟩, ⟨236, true, (154329/1000000)⟩, ⟨36, true, (2837/20000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨69, true, (47157/200000)⟩, ⟨67, true, (17141/125000)⟩, ⟨16, true, (192321/1000000)⟩, ⟨467, true, (34033/250000)⟩, ⟨457, true, (12579/125000)⟩, ⟨236, true, (154329/1000000)⟩, ⟨36, true, (2837/20000)⟩, ⟨135, false, (8683/10000)⟩, ⟨134, false, (713391/1000000)⟩, ⟨156, true, (294643/1000000)⟩, ⟨137, true, (294643/1000000)⟩, ⟨259, true, (368141/1000000)⟩, ⟨69, false, (422823/1000000)⟩, ⟨14, true, (431491/1000000)⟩, ⟨45, true, (104579/250000)⟩, ⟨56, true, (37461/250000)⟩, ⟨126, true, (183737/1000000)⟩, ⟨146, true, (146211/1000000)⟩, ⟨356, true, (37293/200000)⟩, ⟨269, true, (208691/1000000)⟩, ⟨345, true, (1317/10000)⟩, ⟨148, true, (221367/1000000)⟩, ⟨248, true, (86863/500000)⟩, ⟨246, true, (2177/15625)⟩, ⟨138, true, (314473/1000000)⟩, ⟨469, false, (127287/250000)⟩, ⟨345, false, (153/500)⟩, ⟨359, true, (366679/1000000)⟩, ⟨357, true, (180679/1000000)⟩, ⟨29, true, (10613/100000)⟩, ⟨289, false, (876033/1000000)⟩, ⟨249, false, (876033/1000000)⟩, ⟨124, false, (217427075819/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21877/25000)⟩, ⟨18, false, (150033/200000)⟩, ⟨58, false, (21877/25000)⟩, ⟨15, false, (6514582893/10000000000)⟩, ⟨49, false, (837924486793/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22088484483/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (142911114751/250000000000)⟩, ⟨34, true, (74600527863/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2221129313/12500000000)⟩, ⟨24, true, (162075513207/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 18, 21, 22, 23, 25, 26, 31, 32, 33, 35, 40, 44, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [32, 17, 16, 23, 59, 55, 24], ⟨368, true, (803/6250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [8, 10, 54, 19, 70, 68, 67], ⟨26, true, (10207/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [9, 11, 55, 20, 57, 53, 23], ⟨468, true, (60283/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [10, 49, 13, 31, 72, 70, 69], ⟨27, true, (60869/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [29, 44, 51, 7, 17, 6, 64], ⟨17, true, (172969/1000000)⟩⟩, ⟨.polynomial 0, [68, 7, 22], ⟨14, true, (107883/250000)⟩⟩, ⟨.polynomial 57, [69, 7, 9], ⟨47, true, (18313/50000)⟩⟩, ⟨.polynomial 1, [45, 70, 7], ⟨469, false, (25457/50000)⟩⟩]
def state55 : List Endpoint := [⟨469, false, (25457/50000)⟩, ⟨47, true, (18313/50000)⟩, ⟨14, true, (107883/250000)⟩, ⟨17, true, (172969/1000000)⟩, ⟨27, true, (60869/500000)⟩, ⟨468, true, (60283/500000)⟩, ⟨26, true, (10207/100000)⟩, ⟨368, true, (803/6250)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 58, [69, 3, 54], ⟨15, true, (358969/1000000)⟩⟩, ⟨.polynomial 59, [14, 28, 61], ⟨239, true, (22801/50000)⟩⟩, ⟨.polynomial 63, [63, 9, 51], ⟨138, true, (3931/12500)⟩⟩, ⟨.polynomial 71, [15, 60, 57], ⟨145, true, (35829/125000)⟩⟩, ⟨.polynomial 64, [15, 59, 52], ⟨469, true, (80533/250000)⟩⟩, ⟨.polynomial 5, [72, 71, 3, 35, 43], ⟨234, true, (41027/250000)⟩⟩, ⟨.polynomial 6, [34, 3, 69, 68, 22], ⟨358, true, (9283/62500)⟩⟩, ⟨.polynomial 8, [83, 2, 78, 73, 53], ⟨246, true, (69667/500000)⟩⟩]
def state56 : List Endpoint := [⟨246, true, (69667/500000)⟩, ⟨358, true, (9283/62500)⟩, ⟨234, true, (41027/250000)⟩, ⟨469, true, (80533/250000)⟩, ⟨145, true, (35829/125000)⟩, ⟨138, true, (3931/12500)⟩, ⟨239, true, (22801/50000)⟩, ⟨15, true, (358969/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 9, [81, 67, 30, 71, 42], ⟨48, true, (108913/500000)⟩⟩, ⟨.polynomial 12, [73, 68, 72, 5, 43], ⟨148, true, (3459/15625)⟩⟩, ⟨.polynomial 76, [82, 69, 32, 3, 54], ⟨345, true, (131753/1000000)⟩⟩, ⟨.polynomial 66, [33, 65, 80, 7, 56], ⟨457, true, (25159/250000)⟩⟩, ⟨.polynomial 73, [83, 63, 35, 7, 32], ⟨456, true, (87763/500000)⟩⟩, ⟨.polynomial 17, [83, 61, 21, 68, 13], ⟨79, true, (33967/200000)⟩⟩, ⟨.polynomial 20, [79, 84, 65, 90, 33, 85, 61], ⟨269, true, (208693/1000000)⟩⟩, ⟨.polynomial 21, [66, 88, 75, 37, 50, 86, 61], ⟨356, true, (186483/1000000)⟩⟩]
def state57 : List Endpoint := [⟨356, true, (186483/1000000)⟩, ⟨269, true, (208693/1000000)⟩, ⟨79, true, (33967/200000)⟩, ⟨456, true, (87763/500000)⟩, ⟨457, true, (25159/250000)⟩, ⟨345, true, (131753/1000000)⟩, ⟨148, true, (3459/15625)⟩, ⟨48, true, (108913/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨356, true, (186483/1000000)⟩, ⟨269, true, (208693/1000000)⟩, ⟨79, true, (33967/200000)⟩, ⟨456, true, (87763/500000)⟩, ⟨457, true, (25159/250000)⟩, ⟨345, true, (131753/1000000)⟩, ⟨148, true, (3459/15625)⟩, ⟨48, true, (108913/500000)⟩, ⟨246, true, (69667/500000)⟩, ⟨358, true, (9283/62500)⟩, ⟨234, true, (41027/250000)⟩, ⟨469, true, (80533/250000)⟩, ⟨15, true, (358969/1000000)⟩, ⟨47, true, (18313/50000)⟩, ⟨14, true, (107883/250000)⟩, ⟨17, true, (172969/1000000)⟩, ⟨27, true, (60869/500000)⟩, ⟨468, true, (60283/500000)⟩, ⟨26, true, (10207/100000)⟩, ⟨69, true, (47157/200000)⟩, ⟨67, true, (17141/125000)⟩, ⟨16, true, (192321/1000000)⟩, ⟨467, true, (34033/250000)⟩, ⟨236, true, (154329/1000000)⟩, ⟨36, true, (2837/20000)⟩, ⟨56, true, (37461/250000)⟩, ⟨345, false, (153/500)⟩, ⟨29, true, (10613/100000)⟩, ⟨249, false, (876033/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21877/25000)⟩, ⟨18, false, (150033/200000)⟩, ⟨15, false, (6514582893/10000000000)⟩, ⟨49, false, (837924486793/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22088484483/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2221129313/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 39, 50, 53, 55, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 90, 91, 93] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 68, [46, 24, 9, 58, 50, 25, 26], ⟨68, true, (4181/31250)⟩⟩, ⟨.polynomial 23, [37, 58, 18, 56, 7, 20, 31], ⟨146, true, (146217/1000000)⟩⟩, ⟨.polynomial 69, [62, 13, 54, 59, 20, 47, 30], ⟨56, true, (2997/20000)⟩⟩, ⟨.polynomial 75, [17, 38, 46, 23, 58, 25, 36], ⟨167, true, (108663/1000000)⟩⟩, ⟨.polynomial 37, [62, 1, 7], ⟨45, true, (52297/125000)⟩⟩, ⟨.polynomial 38, [63, 26, 3], ⟨14, true, (215769/500000)⟩⟩, ⟨.polynomial 40, [62, 8, 43], ⟨59, true, (71167/200000)⟩⟩, ⟨.polynomial 41, [30, 59, 7], ⟨235, true, (108453/250000)⟩⟩]
def state58 : List Endpoint := [⟨235, true, (108453/250000)⟩, ⟨59, true, (71167/200000)⟩, ⟨14, true, (215769/500000)⟩, ⟨45, true, (52297/125000)⟩, ⟨167, true, (108663/1000000)⟩, ⟨56, true, (2997/20000)⟩, ⟨146, true, (146217/1000000)⟩, ⟨68, true, (4181/31250)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 70, [12, 52, 49], ⟨145, true, (71659/250000)⟩⟩, ⟨.polynomial 48, [50, 48, 5], ⟨156, true, (294663/1000000)⟩⟩, ⟨.polynomial 54, [15], ⟨135, false, (868247/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [45, 14, 8, 69, 72, 21, 3], ⟨236, true, (77189/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [44, 53, 27, 68, 7, 3], ⟨457, true, (20129/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [45, 54, 28, 69, 20, 59, 19], ⟨478, true, (64573/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [45, 50, 13, 35, 27, 58, 0], ⟨467, true, (136143/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [44, 18, 67, 23, 74, 9, 27], ⟨16, true, (192337/1000000)⟩⟩]
def state59 : List Endpoint := [⟨16, true, (192337/1000000)⟩, ⟨467, true, (136143/1000000)⟩, ⟨478, true, (64573/500000)⟩, ⟨457, true, (20129/200000)⟩, ⟨236, true, (77189/500000)⟩, ⟨135, false, (868247/1000000)⟩, ⟨156, true, (294663/1000000)⟩, ⟨145, true, (71659/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨16, true, (192337/1000000)⟩, ⟨467, true, (136143/1000000)⟩, ⟨457, true, (20129/200000)⟩, ⟨236, true, (77189/500000)⟩, ⟨135, false, (868247/1000000)⟩, ⟨156, true, (294663/1000000)⟩, ⟨59, true, (71167/200000)⟩, ⟨45, true, (52297/125000)⟩, ⟨356, true, (186483/1000000)⟩, ⟨269, true, (208693/1000000)⟩, ⟨456, true, (87763/500000)⟩, ⟨148, true, (3459/15625)⟩, ⟨246, true, (69667/500000)⟩, ⟨47, true, (18313/50000)⟩, ⟨27, true, (60869/500000)⟩, ⟨345, false, (153/500)⟩, ⟨29, true, (10613/100000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21877/25000)⟩, ⟨15, false, (6514582893/10000000000)⟩, ⟨49, false, (837924486793/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22088484483/50000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 3, 4, 5, 6, 9, 11, 16, 17, 19, 22, 24, 29, 32, 42, 43, 45, 46, 48, 49, 51, 52, 53, 54, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [17, 10, 35, 12, 14, 13, 39], ⟨67, true, (137141/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [18, 11, 36, 13, 17, 41, 7], ⟨69, true, (58947/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [6, 7, 33, 10, 35, 31, 13], ⟨468, true, (30143/250000)⟩⟩, ⟨.polynomial 57, [44, 2, 4], ⟨47, true, (91571/250000)⟩⟩, ⟨.polynomial 1, [24, 45, 2], ⟨469, false, (509137/1000000)⟩⟩, ⟨.polynomial 59, [8, 14, 35], ⟨239, true, (456071/1000000)⟩⟩, ⟨.polynomial 71, [8, 34, 32], ⟨145, true, (57329/200000)⟩⟩, ⟨.polynomial 64, [8, 34, 28], ⟨469, true, (322143/1000000)⟩⟩]
def state60 : List Endpoint := [⟨469, true, (322143/1000000)⟩, ⟨145, true, (57329/200000)⟩, ⟨239, true, (456071/1000000)⟩, ⟨469, false, (509137/1000000)⟩, ⟨47, true, (91571/250000)⟩, ⟨468, true, (30143/250000)⟩, ⟨69, true, (58947/250000)⟩, ⟨67, true, (137141/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 12, [42, 37, 41, 1, 23], ⟨148, true, (11069/50000)⟩⟩, ⟨.polynomial 66, [16, 35, 48, 2, 28], ⟨457, true, (50323/500000)⟩⟩, ⟨.polynomial 77, [46, 31, 19, 37, 5], ⟨279, true, (164887/1000000)⟩⟩, ⟨.polynomial 23, [33, 51, 8, 49, 2, 9, 29], ⟨146, true, (146219/1000000)⟩⟩, ⟨.polynomial 38, [53, 12, 0], ⟨14, true, (107889/250000)⟩⟩, ⟨.polynomial 70, [3, 41, 39], ⟨145, true, (143323/500000)⟩⟩, ⟨.polynomial 53, [0], ⟨134, false, (356677/500000)⟩⟩]
def state61 : List Endpoint := [⟨134, false, (356677/500000)⟩, ⟨145, true, (143323/500000)⟩, ⟨14, true, (107889/250000)⟩, ⟨146, true, (146219/1000000)⟩, ⟨279, true, (164887/1000000)⟩, ⟨457, true, (50323/500000)⟩, ⟨148, true, (11069/50000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-107889/250000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-456071/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((356677/500000),[])]
def factor4 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor5 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor6 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-164887/1000000),[])]
def factor7 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-91571/250000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-322143/1000000),[])]
def factor13 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor19 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-347/500),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (107889/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((107889/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (456071/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((456071/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (356677/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((356677/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (164887/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((164887/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (91571/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((91571/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (322143/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((322143/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((125089/1000000),(289199/1000000)), ((4961/40000),(102849/250000)), ((9064/15625),(867467/1000000)), ((424669/1000000),(206699/250000)), ((555837/1000000),(867467/1000000)), ((111329/200000),(218729/250000)), ((357427/1000000),(640071/1000000)), ((325147/1000000),(586097/1000000)), ((18057/62500),(637151/1000000)), ((23117/40000),(218729/250000)), ((94513/125000),1), ((31271/250000),(31657/55000)), ((4961/40000),(3633/8000)), ((214061/250000),1)]

def box0 : Box := [((3123/25000),(72303/250000)), ((123967/1000000),(412349/1000000)), ((290019/500000),(43421/50000)), ((424641/1000000),(413469/500000)), ((554983/1000000),(43421/50000)), ((139119/250000),(175017/200000)), ((44573/125000),(641521/1000000)), ((64929/200000),(588167/1000000)), ((144427/500000),(638193/1000000)), ((576483/1000000),(21877/25000)), ((188733/250000),1), ((3123/25000),(31657/55000)), ((123967/1000000),(56913/125000)), ((34243/40000),1)]
def cutGroup0 : List Cut := [⟨0,5,true,(139119/250000)⟩, ⟨1,1,false,(412349/1000000)⟩, ⟨1,2,true,(290019/500000)⟩, ⟨2,10,true,(188733/250000)⟩, ⟨3,3,false,(413469/500000)⟩, ⟨4,4,true,(554983/1000000)⟩, ⟨5,12,false,(56913/125000)⟩, ⟨6,8,true,(144427/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((3123/25000),(72303/250000)), ((123967/1000000),(412349/1000000)), ((290019/500000),(34701/40000)), ((424641/1000000),(413469/500000)), ((554983/1000000),(34701/40000)), ((139119/250000),(175017/200000)), ((178479/500000),(320621/500000)), ((64959/200000),(586243/1000000)), ((144427/500000),(25527/40000)), ((577779/1000000),(21877/25000)), ((188733/250000),1), ((3123/25000),(31657/55000)), ((123967/1000000),(56913/125000)), ((34243/40000),1)]
def cutGroup1 : List Cut := [⟨7,8,false,(25527/40000)⟩, ⟨8,7,true,(64959/200000)⟩, ⟨9,6,true,(178479/500000)⟩, ⟨10,6,false,(320621/500000)⟩, ⟨11,9,true,(577779/1000000)⟩, ⟨12,7,false,(586243/1000000)⟩, ⟨13,2,false,(34701/40000)⟩, ⟨14,4,false,(34701/40000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125079/1000000),(72303/250000)), ((4961/40000),(412349/1000000)), ((290019/500000),(34701/40000)), ((424657/1000000),(413469/500000)), ((554983/1000000),(34701/40000)), ((111327/200000),(437463/500000)), ((178479/500000),(320621/500000)), ((64959/200000),(586243/1000000)), ((144427/500000),(25527/40000)), ((577779/1000000),(21877/25000)), ((188733/250000),1), ((3123/25000),(31657/55000)), ((123999/1000000),(56913/125000)), ((428113/500000),1)]
def cutGroup2 : List Cut := [⟨15,5,false,(437463/500000)⟩, ⟨16,12,true,(123999/1000000)⟩, ⟨17,1,true,(123999/1000000)⟩, ⟨18,3,true,(424657/1000000)⟩, ⟨19,0,true,(125079/1000000)⟩, ⟨20,1,true,(4961/40000)⟩, ⟨21,13,true,(428113/500000)⟩, ⟨0,5,true,(111327/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((125079/1000000),(72303/250000)), ((4961/40000),(205727/500000)), ((9064/15625),(433747/500000)), ((424657/1000000),(206699/250000)), ((55581/100000),(34701/40000)), ((111327/200000),(437463/500000)), ((178479/500000),(320621/500000)), ((64959/200000),(586243/1000000)), ((144427/500000),(25527/40000)), ((577779/1000000),(21877/25000)), ((378037/500000),1), ((31271/250000),(31657/55000)), ((4961/40000),(56913/125000)), ((428113/500000),1)]
def cutGroup3 : List Cut := [⟨22,12,true,(4961/40000)⟩, ⟨23,11,true,(31271/250000)⟩, ⟨1,1,false,(205727/500000)⟩, ⟨1,2,true,(9064/15625)⟩, ⟨2,2,false,(433747/500000)⟩, ⟨2,10,true,(378037/500000)⟩, ⟨3,3,false,(206699/250000)⟩, ⟨4,4,true,(55581/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125079/1000000),(72303/250000)), ((4961/40000),(205727/500000)), ((9064/15625),(433747/500000)), ((424657/1000000),(206699/250000)), ((55581/100000),(34701/40000)), ((111327/200000),(218729/250000)), ((357361/1000000),(320103/500000)), ((65003/200000),(586243/1000000)), ((18057/62500),(159301/250000)), ((577779/1000000),(218729/250000)), ((378037/500000),1), ((31271/250000),(31657/55000)), ((4961/40000),(227159/500000)), ((428113/500000),1)]
def cutGroup4 : List Cut := [⟨24,5,false,(218729/250000)⟩, ⟨5,12,false,(227159/500000)⟩, ⟨25,9,false,(218729/250000)⟩, ⟨6,8,true,(18057/62500)⟩, ⟨7,8,false,(159301/250000)⟩, ⟨8,7,true,(65003/200000)⟩, ⟨9,6,true,(357361/1000000)⟩, ⟨10,6,false,(320103/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((125089/1000000),(289199/1000000)), ((4961/40000),(205727/500000)), ((9064/15625),(867467/1000000)), ((424669/1000000),(206699/250000)), ((55581/100000),(867467/1000000)), ((111327/200000),(218729/250000)), ((357361/1000000),(320103/500000)), ((65003/200000),(58611/100000)), ((18057/62500),(159301/250000)), ((288957/500000),(218729/250000)), ((378037/500000),1), ((31271/250000),(31657/55000)), ((4961/40000),(227159/500000)), ((428113/500000),1)]
def cutGroup5 : List Cut := [⟨11,9,true,(288957/500000)⟩, ⟨12,7,false,(58611/100000)⟩, ⟨26,4,false,(433747/500000)⟩, ⟨27,0,true,(125089/1000000)⟩, ⟨13,2,false,(867467/1000000)⟩, ⟨14,4,false,(867467/1000000)⟩, ⟨18,3,true,(424669/1000000)⟩, ⟨21,0,false,(289199/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((125089/1000000),(289199/1000000)), ((4961/40000),(102849/250000)), ((9064/15625),(867467/1000000)), ((424669/1000000),(206699/250000)), ((555837/1000000),(867467/1000000)), ((111329/200000),(218729/250000)), ((357361/1000000),(320103/500000)), ((325147/1000000),(58611/100000)), ((18057/62500),(637151/1000000)), ((288957/500000),(218729/250000)), ((94513/125000),1), ((31271/250000),(31657/55000)), ((4961/40000),(3633/8000)), ((214061/250000),1)]
def cutGroup6 : List Cut := [⟨21,13,true,(214061/250000)⟩, ⟨0,5,true,(111329/200000)⟩, ⟨1,1,false,(102849/250000)⟩, ⟨2,10,true,(94513/125000)⟩, ⟨4,4,true,(555837/1000000)⟩, ⟨5,12,false,(3633/8000)⟩, ⟨7,8,false,(637151/1000000)⟩, ⟨8,7,true,(325147/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨9,6,true,(357427/1000000)⟩, ⟨10,6,false,(640071/1000000)⟩, ⟨11,9,true,(23117/40000)⟩, ⟨12,7,false,(586097/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  have hbox := refineBox_sound hbox hf cutCheck7
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  exact coordinate_bounds p hbox hs hstate61


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS hHPR
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS hHPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmppmmmp
