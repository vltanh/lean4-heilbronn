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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmppmmmp

/-! The scalar contradiction of the BC/FS route Rpmmppmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmppmmmpm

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

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (6,8,0) false, Bracket.fact (3,7,9) true, Bracket.fact (6,8,9) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-124220821981/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-15690116199/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((53804466147/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-10395856037/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-394215629683/11000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-81997327579/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-10818229201/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-32648205489/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((1006589147657/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7620238729/110000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-111435727/8000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-9193437757/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((11523180549/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb20 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb13
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨589, false, (33475085741/50000000000)⟩, ⟨158, false, (817719925987/1000000000000)⟩, ⟨156, false, (556969106087/1000000000000)⟩, ⟨489, false, (41057870749/62500000000)⟩, ⟨469, false, (550728196667/1000000000000)⟩, ⟨456, false, (413896156749/1000000000000)⟩, ⟨145, false, (69729978099/125000000000)⟩, ⟨139, false, (63738224241/100000000000)⟩, ⟨359, false, (371721/500000)⟩, ⟨135, false, (867467/1000000)⟩, ⟨349, false, (199245419629/250000000000)⟩, ⟨134, false, (661720141/781250000)⟩, ⟨289, false, (35039/40000)⟩, ⟨128, false, (8377910781/10000000000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨123, false, (81306162609/125000000000)⟩, ⟨235, false, (371721/500000)⟩, ⟨234, false, (76834358979/125000000000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨14, false, (749827/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (407881231281/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (94241703083/1000000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (174402199429/1000000000000)⟩, ⟨134, true, (55270021901/125000000000)⟩, ⟨345, true, (132533/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (18219549537/50000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (15698456297/31250000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (47796210721/500000000000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (72961688459/200000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (124220821981/1000000000000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨28, true, (23644559069/250000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (33475085741/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((33475085741/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (817719925987/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((817719925987/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (556969106087/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((556969106087/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (41057870749/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((41057870749/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (550728196667/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((550728196667/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (413896156749/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((413896156749/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (69729978099/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((69729978099/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (63738224241/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((63738224241/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (371721/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((371721/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (867467/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((867467/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (199245419629/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((199245419629/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (661720141/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((661720141/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (35039/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((35039/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (8377910781/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((8377910781/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (51372639237/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((51372639237/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (35039/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((35039/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (868947917/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((868947917/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (371721/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((371721/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (81306162609/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((81306162609/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (371721/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((371721/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (76834358979/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((76834358979/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (1399861233/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((1399861233/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (749827/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((749827/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (325222791831/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((325222791831/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (174983067467/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((174983067467/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (650450178209/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((650450178209/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (1675511181/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((1675511181/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (749827/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((749827/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (407881231281/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((407881231281/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (94241703083/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-94241703083/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (3,4,7) true (174402199429/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-174402199429/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (55270021901/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-55270021901/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (132533/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-132533/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (18219549537/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-18219549537/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (15698456297/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-15698456297/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (47796210721/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-47796210721/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (72961688459/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-72961688459/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,6) true (124220821981/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-124220821981/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (573080321459/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-573080321459/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (933981749/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-933981749/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (23644559069/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-23644559069/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (44509982817/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-44509982817/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (324488819/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmppmmmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-324488819/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(-1,[24, 469]), (-1,[46, 249]), (1,[49, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,3,8,9⟩
def clause : Clause := [[(-1,[34, 489]), (1,[48, 349]), (-1,[49, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,2,4,6⟩
def clause : Clause := [[(-1,[29, 469]), (-1,[49, 269]), (1,[69, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,4,6,7⟩
def clause : Clause := [[(-1,[49, 679]), (-1,[69, 479]), (1,[79, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (-1,[256, 34]), (1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (-1,[156, 24]), (1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (-1,[569, 24]), (1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 3 5 6 9
def clause : Clause := [[(1,[356, 49]), (-1,[569, 34]), (-1,[369, 45]), (-1,[359, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [[(-1,[136, 48]), (-1,[168, 34]), (1,[368, 14]), (-1,[138, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 4 5 1 6 8
def clause : Clause := [[(-1,[156, 48]), (-1,[168, 45]), (1,[568, 14]), (-1,[158, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 3 4 8 9
def clause : Clause := [[(-1,[348, 59]), (-1,[489, 35]), (-1,[389, 45]), (1,[349, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 9 2 4 5 6
def clause : Clause := [[(1,[245, 69]), (-1,[456, 29]), (-1,[256, 49]), (-1,[246, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 9 4 1 6 8
def clause : Clause := [[(1,[146, 89]), (-1,[168, 49]), (-1,[468, 19]), (-1,[148, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 0 4 1 6
def clause : Clause := [[(-1,[14, 256]), (-1,[146, 25]), (1,[16, 245]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 0 4 6 9
def clause : Clause := [[(-1,[46, 259]), (-1,[469, 25]), (1,[69, 245]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (1,[257, 49]), (-1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 9 0 3 5 8
def clause : Clause := [[(-1,[35, 489]), (-1,[358, 49]), (1,[58, 349]), (-1,[38, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(-1,[57, 489]), (1,[578, 49]), (-1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 9 3 5 1 8
def clause : Clause := [[(-1,[135, 489]), (1,[158, 349]), (-1,[138, 459]), (-1,[358, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 1 6 2 4 8 9
def clause : Clause := [[(-1,[248, 169]), (-1,[489, 126]), (1,[289, 146]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 7 0 2 4 9
def clause : Clause := [[(-1,[24, 679]), (1,[249, 67]), (-1,[49, 267]), (-1,[29, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (4,8,3,6,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,0,4,5,9⟩
def clause : Clause := [[(-1,[46, 569]), (-1,[56, 469]), (1,[69, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 4 2 3 6 7
def clause : Clause := [[(1,[236, 47]), (-1,[367, 24]), (-1,[267, 34]), (-1,[237, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(1,[347, 59]), (-1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(1,[345, 68]), (-1,[458, 36]), (-1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 4 9 0 2 5 6
def clause : Clause := [[(-1,[25, 469]), (-1,[256, 49]), (1,[56, 249]), (-1,[26, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(-1,[257, 489]), (1,[578, 249]), (-1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 1 6 0 4 8 9
def clause : Clause := [[(-1,[48, 169]), (-1,[489, 16]), (1,[89, 146]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 8 9 2 4 6 7
def clause : Clause := [[(-1,[246, 789]), (1,[467, 289]), (-1,[267, 489]), (-1,[247, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C113

namespace C114
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨4,0,3,6,9⟩
def clause : Clause := [[(-1,[34, 469]), (-1,[46, 349]), (1,[49, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨4,0,1,8,9⟩
def clause : Clause := [[(-1,[14, 489]), (-1,[48, 149]), (1,[49, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 2 7 0 3 4 6
def clause : Clause := [[(-1,[34, 267]), (-1,[346, 27]), (-1,[46, 237]), (1,[36, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (-1,[468, 13]), (1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [[(-1,[37, 479]), (-1,[47, 379]), (1,[79, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨7,0,4,8,9⟩
def clause : Clause := [[(-1,[47, 789]), (-1,[78, 479]), (1,[79, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 6 7 0 2 3 1
def clause : Clause := [[(-1,[23, 167]), (1,[123, 67]), (-1,[13, 267]), (-1,[12, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 8 9 0 4 5 6
def clause : Clause := [[(-1,[45, 689]), (1,[456, 89]), (-1,[56, 489]), (-1,[46, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 8 9 0 4 6 7
def clause : Clause := [[(-1,[46, 789]), (1,[467, 89]), (-1,[67, 489]), (-1,[47, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(-1,[26, 469]), (-1,[46, 269]), (1,[69, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 2 7 0 4 6 9
def clause : Clause := [[(-1,[46, 279]), (-1,[469, 27]), (1,[69, 247]), (-1,[49, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 3 1 0 4 8 9
def clause : Clause := [[(-1,[48, 139]), (-1,[489, 13]), (1,[89, 134]), (-1,[49, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (-1,[468, 123]), (1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (1,[246, 89]), (-1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨7,0,4,6,9⟩
def clause : Clause := [[(-1,[47, 679]), (-1,[67, 479]), (1,[79, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 0 7 2 5 6 9
def clause : Clause := [[(-1,[256, 79]), (-1,[569, 27]), (-1,[269, 57]), (1,[259, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 2 6 0 4 5 1
def clause : Clause := [[(1,[45, 126]), (-1,[145, 26]), (-1,[15, 246]), (-1,[14, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 5 7 4 6 8 9
def clause : Clause := [[(-1,[468, 579]), (-1,[689, 457]), (-1,[489, 567]), (1,[469, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 6 7 0 4 1 9
def clause : Clause := [[(-1,[14, 679]), (-1,[149, 67]), (-1,[19, 467]), (1,[49, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 7 9 0 4 5 6
def clause : Clause := [[(-1,[45, 679]), (1,[456, 79]), (-1,[56, 479]), (-1,[46, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.affine (0,4,8,9)
def clause : Clause := [[(1,[48]), (-1,[89]), (1,[49]), (-1,[489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨9,0,4,7,8⟩
def clause : Clause := [[(-1,[49, 789]), (1,[79, 489]), (-1,[89, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 0 7 2 4 5 6
def clause : Clause := [[(1,[245, 67]), (-1,[456, 27]), (-1,[256, 47]), (-1,[246, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 0 7 2 5 1 6
def clause : Clause := [[(1,[125, 67]), (-1,[156, 27]), (-1,[126, 57]), (-1,[256, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause]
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,6,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C72.terms (by simpa [C72.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C73.terms (by
      have h := p.upper_area.1
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C74.terms (by
      have h := p.upper_area.2
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [88, 85, 51], ⟨45, true, (280241/1000000)⟩⟩, ⟨.polynomial 1, [89, 83, 49], ⟨14, true, (35199/125000)⟩⟩, ⟨.polynomial 2, [29, 90, 46], ⟨69, false, (116439/250000)⟩⟩, ⟨.polynomial 3, [18, 77, 47], ⟨269, false, (20159/40000)⟩⟩, ⟨.polynomial 4, [66, 57, 47], ⟨349, true, (180201/500000)⟩⟩, ⟨.polynomial 5, [104, 86, 102, 92, 33], ⟨29, true, (53099/500000)⟩⟩, ⟨.polynomial 6, [83, 77, 82, 78, 18], ⟨234, true, (1033/10000)⟩⟩, ⟨.polynomial 7, [71, 64, 68, 67, 18], ⟨358, true, (7491/62500)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (7491/62500)⟩, ⟨234, true, (1033/10000)⟩, ⟨29, true, (53099/500000)⟩, ⟨349, true, (180201/500000)⟩, ⟨269, false, (20159/40000)⟩, ⟨69, false, (116439/250000)⟩, ⟨14, true, (35199/125000)⟩, ⟨45, true, (280241/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 64, 3, 65, 19], ⟨389, true, (149349/1000000)⟩⟩, ⟨.polynomial 9, [69, 63, 68, 67, 16], ⟨356, true, (141969/1000000)⟩⟩, ⟨.polynomial 10, [109, 54, 98, 81, 37], ⟨246, true, (65537/500000)⟩⟩, ⟨.polynomial 11, [104, 53, 98, 72, 21], ⟨48, true, (18561/100000)⟩⟩, ⟨.polynomial 12, [5, 54, 83, 73, 22], ⟨248, true, (23429/200000)⟩⟩, ⟨.polynomial 13, [88, 55, 0, 59, 28], ⟨148, true, (19731/100000)⟩⟩, ⟨.polynomial 14, [106, 54, 98, 74, 40], ⟨357, true, (45291/250000)⟩⟩, ⟨.polynomial 15, [4, 51, 84, 59, 20], ⟨269, true, (37761/250000)⟩⟩]
def state1 : List Endpoint := [⟨269, true, (37761/250000)⟩, ⟨357, true, (45291/250000)⟩, ⟨148, true, (19731/100000)⟩, ⟨248, true, (23429/200000)⟩, ⟨48, true, (18561/100000)⟩, ⟨246, true, (65537/500000)⟩, ⟨356, true, (141969/1000000)⟩, ⟨389, true, (149349/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [5, 52, 85, 60, 12], ⟨456, true, (124047/1000000)⟩⟩, ⟨.polynomial 16, [11, 63, 98, 88, 44], ⟨129, true, (14051/125000)⟩⟩, ⟨.polynomial 17, [12, 62, 105, 2, 33], ⟨69, true, (15349/100000)⟩⟩, ⟨.polynomial 18, [106, 51, 0, 62, 23], ⟨79, true, (143113/1000000)⟩⟩, ⟨.polynomial 19, [98, 108, 10, 119, 89, 113, 49], ⟨236, true, (111269/1000000)⟩⟩, ⟨.polynomial 20, [91, 109, 62, 120, 90, 19, 50], ⟨126, true, (15267/100000)⟩⟩, ⟨.polynomial 21, [91, 109, 58, 121, 90, 110, 51], ⟨269, true, (98373/500000)⟩⟩, ⟨.polynomial 22, [59, 116, 77, 22, 82, 111, 50], ⟨356, true, (10101/62500)⟩⟩]
def state2 : List Endpoint := [⟨356, true, (10101/62500)⟩, ⟨269, true, (98373/500000)⟩, ⟨126, true, (15267/100000)⟩, ⟨236, true, (111269/1000000)⟩, ⟨79, true, (143113/1000000)⟩, ⟨69, true, (15349/100000)⟩, ⟨129, true, (14051/125000)⟩, ⟨456, true, (124047/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [82, 12, 58, 117, 81, 112, 52], ⟨368, true, (94693/1000000)⟩⟩, ⟨.polynomial 24, [66, 13, 59, 24, 64, 113, 53], ⟨568, true, (17303/125000)⟩⟩, ⟨.polynomial 25, [87, 109, 68, 118, 17, 25, 36], ⟨58, true, (28569/100000)⟩⟩, ⟨.polynomial 26, [58, 26, 69, 111, 70, 0, 51], ⟨478, true, (120807/1000000)⟩⟩, ⟨.polynomial 27, [11, 22, 97, 115, 17, 111, 45], ⟨69, true, (16563/100000)⟩⟩, ⟨.polynomial 28, [63, 116, 74, 110, 15, 0, 51], ⟨146, true, (121007/1000000)⟩⟩, ⟨.polynomial 29, [28, 99, 0, 128, 118, 100, 47], ⟨16, true, (11829/100000)⟩⟩, ⟨.polynomial 30, [119, 99, 75, 129, 118, 100, 48], ⟨69, true, (203133/1000000)⟩⟩]
def state3 : List Endpoint := [⟨69, true, (203133/1000000)⟩, ⟨16, true, (11829/100000)⟩, ⟨146, true, (121007/1000000)⟩, ⟨69, true, (16563/100000)⟩, ⟨478, true, (120807/1000000)⟩, ⟨58, true, (28569/100000)⟩, ⟨568, true, (17303/125000)⟩, ⟨368, true, (94693/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [120, 100, 76, 130, 119, 101, 29], ⟨245, true, (150467/500000)⟩⟩, ⟨.polynomial 31, [91, 101, 87, 103, 89, 102, 53], ⟨169, true, (23077/200000)⟩⟩, ⟨.polynomial 32, [120, 87, 74, 123, 118, 90, 42], ⟨17, true, (115437/1000000)⟩⟩, ⟨.polynomial 33, [2, 89, 104, 30, 24, 94, 53], ⟨456, true, (65959/500000)⟩⟩, ⟨.polynomial 34, [25, 89, 103, 31, 109, 90, 54], ⟨467, true, (96381/1000000)⟩⟩, ⟨.polynomial 35, [135, 80, 121, 108, 132, 86, 64], ⟨257, true, (107129/1000000)⟩⟩, ⟨.polynomial 36, [130, 80, 30, 125, 128, 87, 48], ⟨58, true, (315839/1000000)⟩⟩, ⟨.polynomial 37, [123, 81, 118, 88, 0, 82, 66], ⟨578, true, (19401/200000)⟩⟩]
def state4 : List Endpoint := [⟨578, true, (19401/200000)⟩, ⟨58, true, (315839/1000000)⟩, ⟨257, true, (107129/1000000)⟩, ⟨467, true, (96381/1000000)⟩, ⟨456, true, (65959/500000)⟩, ⟨17, true, (115437/1000000)⟩, ⟨169, true, (23077/200000)⟩, ⟨245, true, (150467/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨578, true, (19401/200000)⟩, ⟨257, true, (107129/1000000)⟩, ⟨467, true, (96381/1000000)⟩, ⟨456, true, (65959/500000)⟩, ⟨17, true, (115437/1000000)⟩, ⟨169, true, (23077/200000)⟩, ⟨69, true, (203133/1000000)⟩, ⟨16, true, (11829/100000)⟩, ⟨478, true, (120807/1000000)⟩, ⟨568, true, (17303/125000)⟩, ⟨368, true, (94693/1000000)⟩, ⟨356, true, (10101/62500)⟩, ⟨269, true, (98373/500000)⟩, ⟨126, true, (15267/100000)⟩, ⟨236, true, (111269/1000000)⟩, ⟨79, true, (143113/1000000)⟩, ⟨129, true, (14051/125000)⟩, ⟨357, true, (45291/250000)⟩, ⟨248, true, (23429/200000)⟩, ⟨48, true, (18561/100000)⟩, ⟨246, true, (65537/500000)⟩, ⟨358, true, (7491/62500)⟩, ⟨29, true, (53099/500000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨158, false, (817719925987/1000000000000)⟩, ⟨156, false, (556969106087/1000000000000)⟩, ⟨489, false, (41057870749/62500000000)⟩, ⟨145, false, (69729978099/125000000000)⟩, ⟨139, false, (63738224241/100000000000)⟩, ⟨359, false, (371721/500000)⟩, ⟨135, false, (867467/1000000)⟩, ⟨349, false, (199245419629/250000000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨128, false, (8377910781/10000000000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨123, false, (81306162609/125000000000)⟩, ⟨235, false, (371721/500000)⟩, ⟨234, false, (76834358979/125000000000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨14, false, (749827/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (407881231281/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (55270021901/125000000000)⟩, ⟨345, true, (132533/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (15698456297/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (124220821981/1000000000000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨28, true, (23644559069/250000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 2, 3, 4, 5, 6, 8, 9, 12, 14, 15, 16, 17, 18, 19, 20, 22, 25, 27, 28, 29, 32, 34, 40, 41, 42, 43, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 86, 87, 89, 90, 92, 94, 95, 97, 98, 100, 101, 103, 104, 105, 106, 107, 109, 111, 115, 117, 120, 121, 124, 127, 128, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [71, 60, 69, 64, 21, 62, 31], ⟨158, true, (317463/1000000)⟩⟩, ⟨.polynomial 39, [97, 57, 86, 79, 23, 4, 36], ⟨56, true, (35337/250000)⟩⟩, ⟨.polynomial 40, [20, 7, 62, 15, 81, 56, 34], ⟨146, true, (17217/125000)⟩⟩, ⟨.polynomial 41, [99, 55, 88, 80, 25, 5, 38], ⟨67, true, (102589/1000000)⟩⟩, ⟨.polynomial 42, [84, 56, 66, 81, 20, 6, 39], ⟨167, true, (95321/1000000)⟩⟩, ⟨.polynomial 43, [4, 72, 74, 61, 26, 10, 35], ⟨689, true, (13971/100000)⟩⟩, ⟨.polynomial 44, [86, 57, 68, 81, 22, 14, 41], ⟨178, true, (157697/1000000)⟩⟩, ⟨.polynomial 45, [78, 58, 76, 62, 28, 60, 31], ⟨379, true, (124291/1000000)⟩⟩]
def state5 : List Endpoint := [⟨379, true, (124291/1000000)⟩, ⟨178, true, (157697/1000000)⟩, ⟨689, true, (13971/100000)⟩, ⟨167, true, (95321/1000000)⟩, ⟨67, true, (102589/1000000)⟩, ⟨146, true, (17217/125000)⟩, ⟨56, true, (35337/250000)⟩, ⟨158, true, (317463/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [96, 4, 76], ⟨37, true, (319809/1000000)⟩⟩, ⟨.polynomial 47, [95, 7, 12], ⟨45, true, (183133/500000)⟩⟩, ⟨.polynomial 48, [96, 17, 7], ⟨14, true, (174513/500000)⟩⟩, ⟨.polynomial 49, [97, 58, 17], ⟨469, false, (541623/1000000)⟩⟩, ⟨.polynomial 50, [96, 16, 71], ⟨15, true, (301437/1000000)⟩⟩, ⟨.polynomial 51, [11, 95, 22], ⟨58, true, (93193/250000)⟩⟩, ⟨.polynomial 52, [98, 29, 69], ⟨59, true, (329113/1000000)⟩⟩, ⟨.polynomial 53, [22, 97, 69], ⟨18, true, (30429/100000)⟩⟩]
def state6 : List Endpoint := [⟨18, true, (30429/100000)⟩, ⟨59, true, (329113/1000000)⟩, ⟨58, true, (93193/250000)⟩, ⟨15, true, (301437/1000000)⟩, ⟨469, false, (541623/1000000)⟩, ⟨14, true, (174513/500000)⟩, ⟨45, true, (183133/500000)⟩, ⟨37, true, (319809/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [98, 22, 10], ⟨89, true, (435843/1000000)⟩⟩, ⟨.polynomial 55, [31, 95, 28], ⟨235, true, (73177/200000)⟩⟩, ⟨.polynomial 56, [38, 96, 21], ⟨245, true, (44499/125000)⟩⟩, ⟨.polynomial 57, [39, 96, 21], ⟨247, true, (64091/200000)⟩⟩, ⟨.polynomial 58, [33, 96, 74], ⟨128, true, (33867/100000)⟩⟩, ⟨.polynomial 59, [97, 33, 15], ⟨289, true, (26841/62500)⟩⟩, ⟨.polynomial 60, [39, 14, 77], ⟨359, true, (79691/200000)⟩⟩, ⟨.polynomial 61, [93, 91, 18], ⟨137, true, (281321/1000000)⟩⟩]
def state7 : List Endpoint := [⟨137, true, (281321/1000000)⟩, ⟨359, true, (79691/200000)⟩, ⟨289, true, (26841/62500)⟩, ⟨128, true, (33867/100000)⟩, ⟨247, true, (64091/200000)⟩, ⟨245, true, (44499/125000)⟩, ⟨235, true, (73177/200000)⟩, ⟨89, true, (435843/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 62, [94, 34, 78], ⟨138, true, (280693/1000000)⟩⟩, ⟨.polynomial 63, [95, 92, 30], ⟨139, true, (60277/200000)⟩⟩, ⟨.polynomial 64, [28, 87, 78], ⟨469, true, (282381/1000000)⟩⟩, ⟨.polynomial 65, [35, 88, 78], ⟨489, true, (306807/1000000)⟩⟩, ⟨.polynomial 66, [87, 85, 23], ⟨156, true, (281321/1000000)⟩⟩, ⟨.polynomial 67, [88, 29, 22], ⟨158, true, (173851/500000)⟩⟩, ⟨.polynomial 68, [30, 85, 81], ⟨589, true, (56601/200000)⟩⟩, ⟨.polynomial 69, [18, 56], ⟨16, true, (3433/25000)⟩⟩]
def state8 : List Endpoint := [⟨16, true, (3433/25000)⟩, ⟨589, true, (56601/200000)⟩, ⟨158, true, (173851/500000)⟩, ⟨156, true, (281321/1000000)⟩, ⟨489, true, (306807/1000000)⟩, ⟨469, true, (282381/1000000)⟩, ⟨139, true, (60277/200000)⟩, ⟨138, true, (280693/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 70, [14, 69], ⟨234, true, (1191/10000)⟩⟩, ⟨.polynomial 71, [5, 21], ⟨468, true, (144369/1000000)⟩⟩, ⟨.polynomial 72, [21], ⟨13, true, (301437/1000000)⟩⟩, ⟨.polynomial 73, [101], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 74, [107], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [87, 104, 43, 125, 27, 111, 101], ⟨456, true, (133997/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [87, 0, 36, 124, 128, 127], ⟨36, true, (69233/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [88, 1, 37, 125, 136, 6, 21], ⟨236, true, (67563/500000)⟩⟩]
def state9 : List Endpoint := [⟨236, true, (67563/500000)⟩, ⟨36, true, (69233/500000)⟩, ⟨456, true, (133997/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (301437/1000000)⟩, ⟨468, true, (144369/1000000)⟩, ⟨234, true, (1191/10000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 4,9, true⟩, [89, 2, 38, 126, 87, 104], ⟨469, false, (54069/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,1, true⟩, [90, 3, 39, 127, 87, 68], ⟨156, false, (54381/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 1,9, true⟩, [91, 4, 40, 128, 125, 104, 100], ⟨169, true, (65551/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,8, false⟩, [90, 16, 49, 129, 62, 26], ⟨68, true, (23347/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [91, 17, 50, 130, 140, 123], ⟨246, true, (131729/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,8, false⟩, [92, 18, 51, 131, 136, 63, 23], ⟨268, true, (5489/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [92, 105, 50, 130, 136, 120, 119], ⟨347, true, (40117/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [93, 106, 51, 131, 134, 68, 22], ⟨378, true, (62301/500000)⟩⟩]
def state10 : List Endpoint := [⟨378, true, (62301/500000)⟩, ⟨347, true, (40117/200000)⟩, ⟨268, true, (5489/40000)⟩, ⟨246, true, (131729/1000000)⟩, ⟨68, true, (23347/250000)⟩, ⟨169, true, (65551/500000)⟩, ⟨156, false, (54381/100000)⟩, ⟨469, false, (54069/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨378, true, (62301/500000)⟩, ⟨347, true, (40117/200000)⟩, ⟨268, true, (5489/40000)⟩, ⟨246, true, (131729/1000000)⟩, ⟨68, true, (23347/250000)⟩, ⟨169, true, (65551/500000)⟩, ⟨156, false, (54381/100000)⟩, ⟨469, false, (54069/100000)⟩, ⟨236, true, (67563/500000)⟩, ⟨36, true, (69233/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (301437/1000000)⟩, ⟨468, true, (144369/1000000)⟩, ⟨16, true, (3433/25000)⟩, ⟨589, true, (56601/200000)⟩, ⟨158, true, (173851/500000)⟩, ⟨156, true, (281321/1000000)⟩, ⟨489, true, (306807/1000000)⟩, ⟨139, true, (60277/200000)⟩, ⟨138, true, (280693/1000000)⟩, ⟨137, true, (281321/1000000)⟩, ⟨359, true, (79691/200000)⟩, ⟨128, true, (33867/100000)⟩, ⟨247, true, (64091/200000)⟩, ⟨245, true, (44499/125000)⟩, ⟨18, true, (30429/100000)⟩, ⟨59, true, (329113/1000000)⟩, ⟨58, true, (93193/250000)⟩, ⟨15, true, (301437/1000000)⟩, ⟨14, true, (174513/500000)⟩, ⟨45, true, (183133/500000)⟩, ⟨37, true, (319809/1000000)⟩, ⟨379, true, (124291/1000000)⟩, ⟨146, true, (17217/125000)⟩, ⟨56, true, (35337/250000)⟩, ⟨257, true, (107129/1000000)⟩, ⟨17, true, (115437/1000000)⟩, ⟨356, true, (10101/62500)⟩, ⟨269, true, (98373/500000)⟩, ⟨126, true, (15267/100000)⟩, ⟨79, true, (143113/1000000)⟩, ⟨129, true, (14051/125000)⟩, ⟨357, true, (45291/250000)⟩, ⟨248, true, (23429/200000)⟩, ⟨48, true, (18561/100000)⟩, ⟨358, true, (7491/62500)⟩, ⟨29, true, (53099/500000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨158, false, (817719925987/1000000000000)⟩, ⟨489, false, (41057870749/62500000000)⟩, ⟨145, false, (69729978099/125000000000)⟩, ⟨139, false, (63738224241/100000000000)⟩, ⟨359, false, (371721/500000)⟩, ⟨135, false, (867467/1000000)⟩, ⟨349, false, (199245419629/250000000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨128, false, (8377910781/10000000000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨123, false, (81306162609/125000000000)⟩, ⟨235, false, (371721/500000)⟩, ⟨234, false, (76834358979/125000000000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨14, false, (749827/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132533/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (15698456297/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨28, true, (23644559069/250000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 40, 45, 46, 49, 52, 59, 60, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101, 102, 103, 105, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 120, 122, 123, 126, 127, 128, 129, 131, 132, 133, 134, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [70, 79, 37, 97, 28, 16], ⟨578, true, (103011/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [69, 78, 42, 98, 105, 93, 40], ⟨267, true, (107833/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [70, 79, 43, 99, 47, 86, 20], ⟨478, true, (136811/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [70, 79, 7, 17, 34, 88, 87], ⟨456, true, (75029/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [71, 80, 8, 18, 102, 85, 22], ⟨469, true, (83891/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [72, 81, 9, 19, 46, 80, 79], ⟨679, true, (19843/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [70, 44, 98, 14, 109, 38, 103], ⟨67, true, (30343/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [69, 93, 46, 15, 98, 7, 81], ⟨678, true, (12463/100000)⟩⟩]
def state11 : List Endpoint := [⟨678, true, (12463/100000)⟩, ⟨67, true, (30343/250000)⟩, ⟨679, true, (19843/200000)⟩, ⟨469, true, (83891/250000)⟩, ⟨456, true, (75029/500000)⟩, ⟨478, true, (136811/1000000)⟩, ⟨267, true, (107833/1000000)⟩, ⟨578, true, (103011/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [69, 4, 100, 11, 113, 38, 37], ⟨16, true, (1673/10000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [70, 5, 101, 12, 56, 107, 36], ⟨69, true, (11399/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 44, 50, 13, 105, 99, 30], ⟨368, true, (121453/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [68, 87, 13, 51, 36, 96, 95], ⟨456, true, (152659/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [69, 88, 14, 52, 36, 94, 9], ⟨467, true, (15779/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,3, true⟩, [68, 93, 46, 14, 78, 75], ⟨237, false, (636609/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [68, 31, 101, 52, 122, 120, 119], ⟨26, true, (102117/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [69, 94, 36, 58, 123, 121, 120], ⟨27, true, (60289/500000)⟩⟩]
def state12 : List Endpoint := [⟨27, true, (60289/500000)⟩, ⟨26, true, (102117/1000000)⟩, ⟨237, false, (636609/1000000)⟩, ⟨467, true, (15779/125000)⟩, ⟨456, true, (152659/1000000)⟩, ⟨368, true, (121453/1000000)⟩, ⟨69, true, (11399/50000)⟩, ⟨16, true, (1673/10000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [69, 93, 49, 59, 105, 100, 34], ⟨478, true, (145101/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [69, 22, 103, 104, 63, 33, 32], ⟨568, true, (35381/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [25, 12, 98, 5, 111, 57], ⟨279, true, (161187/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,4, true⟩, [69, 93, 99, 2, 64, 90], ⟨47, false, (14357/25000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [70, 94, 100, 3, 50, 46, 116], ⟨17, true, (159157/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,4, true⟩, [71, 95, 101, 4, 65, 80], ⟨247, false, (611371/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [72, 96, 102, 5, 116, 45, 64], ⟨127, true, (199643/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [73, 97, 103, 6, 57, 99, 28], ⟨167, true, (107749/1000000)⟩⟩]
def state13 : List Endpoint := [⟨167, true, (107749/1000000)⟩, ⟨127, true, (199643/1000000)⟩, ⟨247, false, (611371/1000000)⟩, ⟨17, true, (159157/1000000)⟩, ⟨47, false, (14357/25000)⟩, ⟨279, true, (161187/1000000)⟩, ⟨568, true, (35381/200000)⟩, ⟨478, true, (145101/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [30, 0, 102, 103, 70, 44, 13], ⟨378, true, (73817/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [73, 99, 102, 24, 113, 45, 44], ⟨137, true, (42661/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [74, 100, 103, 25, 64, 15, 112], ⟨367, true, (106483/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [75, 101, 104, 26, 44, 103, 32], ⟨167, true, (125021/1000000)⟩⟩, ⟨.polynomial 0, [127, 63, 16], ⟨45, true, (387007/1000000)⟩⟩, ⟨.polynomial 1, [128, 20, 63], ⟨14, true, (99509/250000)⟩⟩, ⟨.polynomial 2, [101, 129, 25], ⟨69, false, (51149/125000)⟩⟩, ⟨.polynomial 2, [102, 130, 21], ⟨469, false, (64597/125000)⟩⟩]
def state14 : List Endpoint := [⟨469, false, (64597/125000)⟩, ⟨69, false, (51149/125000)⟩, ⟨14, true, (99509/250000)⟩, ⟨45, true, (387007/1000000)⟩, ⟨167, true, (125021/1000000)⟩, ⟨367, true, (106483/1000000)⟩, ⟨137, true, (42661/125000)⟩, ⟨378, true, (73817/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨469, false, (64597/125000)⟩, ⟨69, false, (51149/125000)⟩, ⟨14, true, (99509/250000)⟩, ⟨45, true, (387007/1000000)⟩, ⟨167, true, (125021/1000000)⟩, ⟨367, true, (106483/1000000)⟩, ⟨137, true, (42661/125000)⟩, ⟨378, true, (73817/500000)⟩, ⟨127, true, (199643/1000000)⟩, ⟨247, false, (611371/1000000)⟩, ⟨17, true, (159157/1000000)⟩, ⟨47, false, (14357/25000)⟩, ⟨279, true, (161187/1000000)⟩, ⟨568, true, (35381/200000)⟩, ⟨478, true, (145101/1000000)⟩, ⟨27, true, (60289/500000)⟩, ⟨26, true, (102117/1000000)⟩, ⟨237, false, (636609/1000000)⟩, ⟨467, true, (15779/125000)⟩, ⟨456, true, (152659/1000000)⟩, ⟨368, true, (121453/1000000)⟩, ⟨69, true, (11399/50000)⟩, ⟨16, true, (1673/10000)⟩, ⟨678, true, (12463/100000)⟩, ⟨67, true, (30343/250000)⟩, ⟨679, true, (19843/200000)⟩, ⟨469, true, (83891/250000)⟩, ⟨267, true, (107833/1000000)⟩, ⟨347, true, (40117/200000)⟩, ⟨268, true, (5489/40000)⟩, ⟨246, true, (131729/1000000)⟩, ⟨169, true, (65551/500000)⟩, ⟨236, true, (67563/500000)⟩, ⟨36, true, (69233/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (301437/1000000)⟩, ⟨468, true, (144369/1000000)⟩, ⟨359, true, (79691/200000)⟩, ⟨379, true, (124291/1000000)⟩, ⟨56, true, (35337/250000)⟩, ⟨257, true, (107129/1000000)⟩, ⟨269, true, (98373/500000)⟩, ⟨129, true, (14051/125000)⟩, ⟨357, true, (45291/250000)⟩, ⟨248, true, (23429/200000)⟩, ⟨29, true, (53099/500000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨158, false, (817719925987/1000000000000)⟩, ⟨489, false, (41057870749/62500000000)⟩, ⟨145, false, (69729978099/125000000000)⟩, ⟨135, false, (867467/1000000)⟩, ⟨349, false, (199245419629/250000000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨128, false, (8377910781/10000000000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨123, false, (81306162609/125000000000)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨14, false, (749827/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132533/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (15698456297/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨28, true, (23644559069/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 33, 34, 35, 37, 40, 41, 42, 43, 44, 45, 54, 65, 67, 68, 71, 74, 75, 76, 79, 80, 81, 82, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 137, 138, 139, 140] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [92, 10, 75], ⟨15, true, (345157/1000000)⟩⟩, ⟨.polynomial 76, [33, 28, 6], ⟨237, true, (174721/500000)⟩⟩, ⟨.polynomial 77, [34, 44, 84], ⟨239, true, (53109/125000)⟩⟩, ⟨.polynomial 78, [33, 90, 22], ⟨245, true, (94347/250000)⟩⟩, ⟨.polynomial 79, [34, 31, 22], ⟨247, true, (182897/500000)⟩⟩, ⟨.polynomial 80, [61, 0, 81], ⟨279, false, (417181/1000000)⟩⟩, ⟨.polynomial 81, [47, 14, 81], ⟨125, true, (99943/250000)⟩⟩, ⟨.polynomial 82, [94, 36, 20], ⟨258, true, (40713/100000)⟩⟩]
def state15 : List Endpoint := [⟨258, true, (40713/100000)⟩, ⟨125, true, (99943/250000)⟩, ⟨279, false, (417181/1000000)⟩, ⟨247, true, (182897/500000)⟩, ⟨245, true, (94347/250000)⟩, ⟨239, true, (53109/125000)⟩, ⟨237, true, (174721/500000)⟩, ⟨15, true, (345157/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 83, [49, 20, 81], ⟨259, true, (90329/250000)⟩⟩, ⟨.polynomial 84, [36, 38, 32], ⟨278, true, (46211/125000)⟩⟩, ⟨.polynomial 4, [38, 49, 86], ⟨349, true, (104469/250000)⟩⟩, ⟨.polynomial 85, [94, 31, 83], ⟨138, true, (307453/1000000)⟩⟩, ⟨.polynomial 86, [95, 94, 43], ⟨139, true, (158551/500000)⟩⟩, ⟨.polynomial 87, [27, 89, 83], ⟨489, true, (331101/1000000)⟩⟩, ⟨.polynomial 88, [89, 88, 18], ⟨156, true, (311021/1000000)⟩⟩, ⟨.polynomial 89, [89, 88, 40], ⟨569, true, (57043/200000)⟩⟩]
def state16 : List Endpoint := [⟨569, true, (57043/200000)⟩, ⟨156, true, (311021/1000000)⟩, ⟨489, true, (331101/1000000)⟩, ⟨139, true, (158551/500000)⟩, ⟨138, true, (307453/1000000)⟩, ⟨349, true, (104469/250000)⟩, ⟨278, true, (46211/125000)⟩, ⟨259, true, (90329/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 6, [106, 104, 13, 61, 69], ⟨234, true, (65249/500000)⟩⟩, ⟨.polynomial 7, [103, 5, 102, 101, 52], ⟨358, true, (9127/62500)⟩⟩, ⟨.polynomial 10, [118, 44, 112, 106, 85], ⟨246, true, (35507/250000)⟩⟩, ⟨.polynomial 90, [115, 99, 22, 104, 53], ⟨48, true, (104227/500000)⟩⟩, ⟨.polynomial 91, [3, 100, 16, 105, 54], ⟨248, true, (154357/1000000)⟩⟩, ⟨.polynomial 13, [110, 7, 0, 98, 77], ⟨148, true, (239041/1000000)⟩⟩, ⟨.polynomial 92, [25, 97, 114, 103, 88], ⟨457, true, (11903/125000)⟩⟩, ⟨.polynomial 93, [59, 98, 22, 29, 74], ⟨17, true, (168111/1000000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (168111/1000000)⟩, ⟨457, true, (11903/125000)⟩, ⟨148, true, (239041/1000000)⟩, ⟨248, true, (154357/1000000)⟩, ⟨48, true, (104227/500000)⟩, ⟨246, true, (35507/250000)⟩, ⟨358, true, (9127/62500)⟩, ⟨234, true, (65249/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 94, [118, 8, 64, 50, 25], ⟨456, true, (180737/1000000)⟩⟩, ⟨.polynomial 95, [20, 95, 15, 101, 19], ⟨478, true, (163957/1000000)⟩⟩, ⟨.polynomial 18, [119, 51, 47, 102, 26], ⟨79, true, (174267/1000000)⟩⟩, ⟨.polynomial 96, [115, 52, 69, 103, 27], ⟨279, true, (84323/500000)⟩⟩, ⟨.polynomial 97, [33, 128, 55, 124, 26, 122, 39], ⟨236, true, (17849/125000)⟩⟩, ⟨.polynomial 20, [22, 123, 14, 129, 116, 31, 98], ⟨126, true, (180663/1000000)⟩⟩, ⟨.polynomial 21, [117, 123, 14, 130, 21, 124, 99], ⟨269, true, (104651/500000)⟩⟩, ⟨.polynomial 22, [15, 127, 113, 34, 69, 125, 98], ⟨356, true, (94473/500000)⟩⟩]
def state18 : List Endpoint := [⟨356, true, (94473/500000)⟩, ⟨269, true, (104651/500000)⟩, ⟨126, true, (180663/1000000)⟩, ⟨236, true, (17849/125000)⟩, ⟨279, true, (84323/500000)⟩, ⟨79, true, (174267/1000000)⟩, ⟨478, true, (163957/1000000)⟩, ⟨456, true, (180737/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 98, [108, 127, 71, 35, 21, 124, 96], ⟨347, true, (215637/1000000)⟩⟩, ⟨.polynomial 99, [113, 66, 15, 127, 118, 73, 67], ⟨68, true, (129423/1000000)⟩⟩, ⟨.polynomial 30, [128, 25, 60, 133, 127, 121, 92], ⟨69, true, (228823/1000000)⟩⟩, ⟨.polynomial 31, [118, 26, 117, 28, 22, 122, 96], ⟨169, true, (67437/500000)⟩⟩, ⟨.polynomial 100, [116, 7, 18, 17, 121, 123, 70], ⟨268, true, (69721/500000)⟩⟩, ⟨.polynomial 101, [136, 63, 124, 130, 53, 116, 93], ⟨56, true, (38181/250000)⟩⟩, ⟨.polynomial 35, [137, 114, 130, 126, 53, 117, 105], ⟨257, true, (110191/1000000)⟩⟩, ⟨.polynomial 102, [0, 25, 29, 118, 31, 115, 95], ⟨578, true, (62061/500000)⟩⟩]
def state19 : List Endpoint := [⟨578, true, (62061/500000)⟩, ⟨257, true, (110191/1000000)⟩, ⟨56, true, (38181/250000)⟩, ⟨268, true, (69721/500000)⟩, ⟨169, true, (67437/500000)⟩, ⟨69, true, (228823/1000000)⟩, ⟨68, true, (129423/1000000)⟩, ⟨347, true, (215637/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨578, true, (62061/500000)⟩, ⟨257, true, (110191/1000000)⟩, ⟨56, true, (38181/250000)⟩, ⟨268, true, (69721/500000)⟩, ⟨169, true, (67437/500000)⟩, ⟨69, true, (228823/1000000)⟩, ⟨68, true, (129423/1000000)⟩, ⟨347, true, (215637/1000000)⟩, ⟨356, true, (94473/500000)⟩, ⟨269, true, (104651/500000)⟩, ⟨126, true, (180663/1000000)⟩, ⟨236, true, (17849/125000)⟩, ⟨279, true, (84323/500000)⟩, ⟨79, true, (174267/1000000)⟩, ⟨478, true, (163957/1000000)⟩, ⟨456, true, (180737/1000000)⟩, ⟨17, true, (168111/1000000)⟩, ⟨457, true, (11903/125000)⟩, ⟨148, true, (239041/1000000)⟩, ⟨248, true, (154357/1000000)⟩, ⟨48, true, (104227/500000)⟩, ⟨246, true, (35507/250000)⟩, ⟨358, true, (9127/62500)⟩, ⟨156, true, (311021/1000000)⟩, ⟨489, true, (331101/1000000)⟩, ⟨138, true, (307453/1000000)⟩, ⟨278, true, (46211/125000)⟩, ⟨247, true, (182897/500000)⟩, ⟨167, true, (125021/1000000)⟩, ⟨367, true, (106483/1000000)⟩, ⟨137, true, (42661/125000)⟩, ⟨378, true, (73817/500000)⟩, ⟨247, false, (611371/1000000)⟩, ⟨27, true, (60289/500000)⟩, ⟨26, true, (102117/1000000)⟩, ⟨237, false, (636609/1000000)⟩, ⟨368, true, (121453/1000000)⟩, ⟨16, true, (1673/10000)⟩, ⟨678, true, (12463/100000)⟩, ⟨67, true, (30343/250000)⟩, ⟨469, true, (83891/250000)⟩, ⟨267, true, (107833/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨468, true, (144369/1000000)⟩, ⟨129, true, (14051/125000)⟩, ⟨357, true, (45291/250000)⟩, ⟨29, true, (53099/500000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨158, false, (817719925987/1000000000000)⟩, ⟨489, false, (41057870749/62500000000)⟩, ⟨145, false, (69729978099/125000000000)⟩, ⟨135, false, (867467/1000000)⟩, ⟨349, false, (199245419629/250000000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨128, false, (8377910781/10000000000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨123, false, (81306162609/125000000000)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨14, false, (749827/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132533/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (15698456297/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨28, true, (23644559069/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 28, 30, 35, 44, 45, 46, 47, 49, 55, 56, 57, 60, 62, 63, 64, 66, 67, 74, 75, 77, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 103, [20, 4, 24, 37, 94, 73, 63], ⟨146, true, (169217/1000000)⟩⟩, ⟨.polynomial 104, [88, 74, 83, 37, 86, 45, 44], ⟨568, true, (40611/200000)⟩⟩, ⟨.polynomial 105, [20, 85, 27, 42, 88, 6, 45], ⟨689, true, (191323/1000000)⟩⟩, ⟨.polynomial 44, [93, 74, 81, 29, 48, 17, 60], ⟨178, true, (192119/1000000)⟩⟩, ⟨.polynomial 45, [89, 75, 29, 78, 26, 76, 53], ⟨379, true, (16313/125000)⟩⟩, ⟨.polynomial 106, [26, 76, 46, 29, 32, 2, 59], ⟨467, true, (135731/1000000)⟩⟩, ⟨.polynomial 47, [101, 8, 21], ⟨45, true, (426461/1000000)⟩⟩, ⟨.polynomial 48, [102, 44, 6], ⟨14, true, (429517/1000000)⟩⟩]
def state20 : List Endpoint := [⟨14, true, (429517/1000000)⟩, ⟨45, true, (426461/1000000)⟩, ⟨467, true, (135731/1000000)⟩, ⟨379, true, (16313/125000)⟩, ⟨178, true, (192119/1000000)⟩, ⟨689, true, (191323/1000000)⟩, ⟨568, true, (40611/200000)⟩, ⟨146, true, (169217/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 107, [103, 47, 2], ⟨47, true, (350103/1000000)⟩⟩, ⟨.polynomial 49, [104, 77, 14], ⟨469, false, (515933/1000000)⟩⟩, ⟨.polynomial 50, [103, 26, 86], ⟨15, true, (354111/1000000)⟩⟩, ⟨.polynomial 51, [13, 17, 9], ⟨58, true, (242601/500000)⟩⟩, ⟨.polynomial 52, [105, 25, 86], ⟨59, true, (360267/1000000)⟩⟩, ⟨.polynomial 53, [50, 19, 86], ⟨18, true, (389723/1000000)⟩⟩, ⟨.polynomial 55, [25, 102, 22], ⟨235, true, (212369/500000)⟩⟩, ⟨.polynomial 108, [26, 56, 44], ⟨237, true, (89277/250000)⟩⟩]
def state21 : List Endpoint := [⟨237, true, (89277/250000)⟩, ⟨235, true, (212369/500000)⟩, ⟨18, true, (389723/1000000)⟩, ⟨59, true, (360267/1000000)⟩, ⟨58, true, (242601/500000)⟩, ⟨15, true, (354111/1000000)⟩, ⟨469, false, (515933/1000000)⟩, ⟨47, true, (350103/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 57, [37, 57, 10], ⟨247, true, (48199/125000)⟩⟩, ⟨.polynomial 109, [105, 20, 15], ⟨258, true, (435497/1000000)⟩⟩, ⟨.polynomial 58, [28, 21, 91], ⟨128, true, (82621/200000)⟩⟩, ⟨.polynomial 110, [60, 22, 57], ⟨278, true, (74381/200000)⟩⟩, ⟨.polynomial 59, [23, 29, 17], ⟨289, true, (540067/1000000)⟩⟩, ⟨.polynomial 111, [28, 16, 98], ⟨349, true, (439141/1000000)⟩⟩, ⟨.polynomial 60, [68, 17, 96], ⟨359, true, (101167/250000)⟩⟩, ⟨.polynomial 63, [107, 106, 27], ⟨139, true, (160437/500000)⟩⟩]
def state22 : List Endpoint := [⟨139, true, (160437/500000)⟩, ⟨359, true, (101167/250000)⟩, ⟨349, true, (439141/1000000)⟩, ⟨289, true, (540067/1000000)⟩, ⟨278, true, (74381/200000)⟩, ⟨128, true, (82621/200000)⟩, ⟨258, true, (435497/1000000)⟩, ⟨247, true, (48199/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 112, [41, 103, 100], ⟨145, true, (35153/125000)⟩⟩, ⟨.polynomial 65, [39, 102, 96], ⟨489, true, (349957/1000000)⟩⟩, ⟨.polynomial 67, [102, 26, 22], ⟨158, true, (409241/1000000)⟩⟩, ⟨.polynomial 68, [27, 101, 98], ⟨589, true, (155061/500000)⟩⟩, ⟨.polynomial 113, [12, 60], ⟨234, true, (143691/1000000)⟩⟩, ⟨.polynomial 71, [3, 19], ⟨468, true, (86731/500000)⟩⟩, ⟨.polynomial 72, [19], ⟨13, true, (354111/1000000)⟩⟩, ⟨.polynomial 73, [6], ⟨134, false, (89847/125000)⟩⟩]
def state23 : List Endpoint := [⟨134, false, (89847/125000)⟩, ⟨13, true, (354111/1000000)⟩, ⟨468, true, (86731/500000)⟩, ⟨234, true, (143691/1000000)⟩, ⟨589, true, (155061/500000)⟩, ⟨158, true, (409241/1000000)⟩, ⟨489, true, (349957/1000000)⟩, ⟨145, true, (35153/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [102, 47, 34, 127, 134, 3, 17], ⟨236, true, (37233/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,1, true⟩, [103, 48, 35, 128, 100, 84], ⟨156, false, (542283/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,8, false⟩, [102, 74, 39, 129, 132, 53, 13], ⟨268, true, (4009/25000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,5, false⟩, [103, 75, 40, 130, 28, 115], ⟨456, true, (181143/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,4, false⟩, [104, 113, 49, 27, 133, 14], ⟨347, true, (216697/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [104, 113, 53, 130, 30, 12], ⟨457, true, (101183/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [105, 114, 54, 131, 26, 11], ⟨578, true, (25577/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [104, 113, 52, 132, 73, 127, 48], ⟨267, true, (27733/250000)⟩⟩]
def state24 : List Endpoint := [⟨267, true, (27733/250000)⟩, ⟨578, true, (25577/200000)⟩, ⟨457, true, (101183/1000000)⟩, ⟨347, true, (216697/1000000)⟩, ⟨456, true, (181143/1000000)⟩, ⟨268, true, (4009/25000)⟩, ⟨156, false, (542283/1000000)⟩, ⟨236, true, (37233/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨267, true, (27733/250000)⟩, ⟨578, true, (25577/200000)⟩, ⟨457, true, (101183/1000000)⟩, ⟨347, true, (216697/1000000)⟩, ⟨456, true, (181143/1000000)⟩, ⟨268, true, (4009/25000)⟩, ⟨156, false, (542283/1000000)⟩, ⟨236, true, (37233/250000)⟩, ⟨134, false, (89847/125000)⟩, ⟨13, true, (354111/1000000)⟩, ⟨468, true, (86731/500000)⟩, ⟨589, true, (155061/500000)⟩, ⟨489, true, (349957/1000000)⟩, ⟨139, true, (160437/500000)⟩, ⟨359, true, (101167/250000)⟩, ⟨278, true, (74381/200000)⟩, ⟨128, true, (82621/200000)⟩, ⟨258, true, (435497/1000000)⟩, ⟨247, true, (48199/125000)⟩, ⟨18, true, (389723/1000000)⟩, ⟨59, true, (360267/1000000)⟩, ⟨15, true, (354111/1000000)⟩, ⟨469, false, (515933/1000000)⟩, ⟨47, true, (350103/1000000)⟩, ⟨14, true, (429517/1000000)⟩, ⟨379, true, (16313/125000)⟩, ⟨146, true, (169217/1000000)⟩, ⟨257, true, (110191/1000000)⟩, ⟨56, true, (38181/250000)⟩, ⟨68, true, (129423/1000000)⟩, ⟨356, true, (94473/500000)⟩, ⟨269, true, (104651/500000)⟩, ⟨126, true, (180663/1000000)⟩, ⟨279, true, (84323/500000)⟩, ⟨79, true, (174267/1000000)⟩, ⟨248, true, (154357/1000000)⟩, ⟨246, true, (35507/250000)⟩, ⟨358, true, (9127/62500)⟩, ⟨156, true, (311021/1000000)⟩, ⟨138, true, (307453/1000000)⟩, ⟨167, true, (125021/1000000)⟩, ⟨367, true, (106483/1000000)⟩, ⟨137, true, (42661/125000)⟩, ⟨378, true, (73817/500000)⟩, ⟨27, true, (60289/500000)⟩, ⟨26, true, (102117/1000000)⟩, ⟨237, false, (636609/1000000)⟩, ⟨16, true, (1673/10000)⟩, ⟨345, false, (153/500)⟩, ⟨129, true, (14051/125000)⟩, ⟨357, true, (45291/250000)⟩, ⟨29, true, (53099/500000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨158, false, (817719925987/1000000000000)⟩, ⟨489, false, (41057870749/62500000000)⟩, ⟨135, false, (867467/1000000)⟩, ⟨349, false, (199245419629/250000000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨128, false, (8377910781/10000000000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨123, false, (81306162609/125000000000)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨14, false, (749827/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132533/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (15698456297/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨28, true, (23644559069/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 20, 21, 22, 23, 26, 27, 29, 30, 31, 32, 35, 39, 41, 42, 46, 48, 49, 50, 52, 53, 59, 61, 62, 63, 65, 68, 69, 70, 71, 73, 74, 75, 77, 82, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [67, 76, 29, 47, 96, 81, 12], ⟨469, true, (346303/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [68, 77, 30, 48, 35, 76, 75], ⟨679, true, (103079/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [48, 43, 2, 9, 51, 15, 77], ⟨169, true, (67977/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [66, 88, 34, 10, 20, 40, 14], ⟨568, true, (107557/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [67, 89, 35, 11, 19, 47, 78], ⟨678, true, (14327/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [67, 9, 95, 41, 106, 29, 26], ⟨16, true, (192103/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [68, 10, 96, 42, 50, 29, 101], ⟨67, true, (33723/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [69, 11, 97, 43, 58, 103, 27], ⟨69, true, (5943/25000)⟩⟩]
def state25 : List Endpoint := [⟨69, true, (5943/25000)⟩, ⟨67, true, (33723/250000)⟩, ⟨16, true, (192103/1000000)⟩, ⟨678, true, (14327/100000)⟩, ⟨568, true, (107557/500000)⟩, ⟨169, true, (67977/500000)⟩, ⟨679, true, (103079/1000000)⟩, ⟨469, true, (346303/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 34, 40, 44, 101, 96, 47], ⟨368, true, (128051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [69, 8, 40, 45, 112, 80], ⟨46, false, (60563/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [70, 9, 41, 46, 70], ⟨246, false, (32037/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [71, 91, 44, 29, 46, 23], ⟨478, true, (170433/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [70, 88, 17, 44, 30, 94, 0], ⟨467, true, (142177/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [68, 92, 55, 63, 117, 115, 114], ⟨27, true, (126457/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [69, 93, 56, 64, 62, 22], ⟨347, false, (479319/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,4, true⟩, [37, 13, 95, 2, 5, 86], ⟨47, false, (563037/1000000)⟩⟩]
def state26 : List Endpoint := [⟨47, false, (563037/1000000)⟩, ⟨347, false, (479319/1000000)⟩, ⟨27, true, (126457/1000000)⟩, ⟨467, true, (142177/1000000)⟩, ⟨478, true, (170433/1000000)⟩, ⟨246, false, (32037/100000)⟩, ⟨46, false, (60563/250000)⟩, ⟨368, true, (128051/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,4, true⟩, [38, 14, 96, 3, 5, 76], ⟨247, false, (150203/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [39, 15, 97, 4, 108, 48], ⟨279, true, (176383/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [72, 92, 98, 6, 42, 37, 112], ⟨17, true, (91323/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [73, 93, 99, 7, 111, 35, 68], ⟨127, true, (10509/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [26, 60, 98, 99, 57, 59, 11], ⟨378, true, (162963/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [73, 95, 98, 22, 108, 60, 34], ⟨137, true, (363711/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [74, 96, 99, 23, 52, 13, 107], ⟨367, true, (27799/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [75, 97, 100, 24, 61, 99, 20], ⟨167, true, (13149/100000)⟩⟩]
def state27 : List Endpoint := [⟨167, true, (13149/100000)⟩, ⟨367, true, (27799/250000)⟩, ⟨137, true, (363711/1000000)⟩, ⟨378, true, (162963/1000000)⟩, ⟨127, true, (10509/50000)⟩, ⟨17, true, (91323/500000)⟩, ⟨279, true, (176383/1000000)⟩, ⟨247, false, (150203/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨167, true, (13149/100000)⟩, ⟨367, true, (27799/250000)⟩, ⟨137, true, (363711/1000000)⟩, ⟨378, true, (162963/1000000)⟩, ⟨127, true, (10509/50000)⟩, ⟨17, true, (91323/500000)⟩, ⟨279, true, (176383/1000000)⟩, ⟨247, false, (150203/250000)⟩, ⟨47, false, (563037/1000000)⟩, ⟨347, false, (479319/1000000)⟩, ⟨27, true, (126457/1000000)⟩, ⟨467, true, (142177/1000000)⟩, ⟨478, true, (170433/1000000)⟩, ⟨368, true, (128051/1000000)⟩, ⟨69, true, (5943/25000)⟩, ⟨67, true, (33723/250000)⟩, ⟨16, true, (192103/1000000)⟩, ⟨678, true, (14327/100000)⟩, ⟨568, true, (107557/500000)⟩, ⟨169, true, (67977/500000)⟩, ⟨679, true, (103079/1000000)⟩, ⟨469, true, (346303/1000000)⟩, ⟨267, true, (27733/250000)⟩, ⟨457, true, (101183/1000000)⟩, ⟨347, true, (216697/1000000)⟩, ⟨456, true, (181143/1000000)⟩, ⟨268, true, (4009/25000)⟩, ⟨236, true, (37233/250000)⟩, ⟨134, false, (89847/125000)⟩, ⟨13, true, (354111/1000000)⟩, ⟨468, true, (86731/500000)⟩, ⟨359, true, (101167/250000)⟩, ⟨379, true, (16313/125000)⟩, ⟨146, true, (169217/1000000)⟩, ⟨257, true, (110191/1000000)⟩, ⟨56, true, (38181/250000)⟩, ⟨68, true, (129423/1000000)⟩, ⟨269, true, (104651/500000)⟩, ⟨248, true, (154357/1000000)⟩, ⟨246, true, (35507/250000)⟩, ⟨26, true, (102117/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (45291/250000)⟩, ⟨29, true, (53099/500000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨158, false, (817719925987/1000000000000)⟩, ⟨489, false, (41057870749/62500000000)⟩, ⟨135, false, (867467/1000000)⟩, ⟨349, false, (199245419629/250000000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨123, false, (81306162609/125000000000)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨14, false, (749827/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (132533/1000000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (15698456297/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨28, true, (23644559069/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 38, 49, 50, 51, 52, 53, 55, 59, 60, 69, 72, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 0, [86, 35, 25], ⟨45, true, (426867/1000000)⟩⟩, ⟨.polynomial 1, [87, 17, 34], ⟨14, true, (5679/12500)⟩⟩, ⟨.polynomial 2, [64, 88, 23], ⟨69, false, (398453/1000000)⟩⟩, ⟨.polynomial 2, [65, 89, 17], ⟨469, false, (126759/250000)⟩⟩, ⟨.polynomial 75, [88, 9, 73], ⟨15, true, (184323/500000)⟩⟩, ⟨.polynomial 114, [40, 41, 23], ⟨58, true, (497261/1000000)⟩⟩, ⟨.polynomial 115, [21, 42, 23], ⟨78, true, (81517/200000)⟩⟩, ⟨.polynomial 76, [34, 29, 8], ⟨237, true, (18553/50000)⟩⟩]
def state28 : List Endpoint := [⟨237, true, (18553/50000)⟩, ⟨78, true, (81517/200000)⟩, ⟨58, true, (497261/1000000)⟩, ⟨15, true, (184323/500000)⟩, ⟨469, false, (126759/250000)⟩, ⟨69, false, (398453/1000000)⟩, ⟨14, true, (5679/12500)⟩, ⟨45, true, (426867/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 77, [35, 45, 83], ⟨239, true, (225617/500000)⟩⟩, ⟨.polynomial 78, [48, 89, 34], ⟨245, true, (416171/1000000)⟩⟩, ⟨.polynomial 79, [49, 32, 21], ⟨247, true, (395137/1000000)⟩⟩, ⟨.polynomial 3, [50, 48, 32], ⟨249, true, (697633/1000000)⟩⟩, ⟨.polynomial 80, [63, 1, 82], ⟨279, false, (193919/500000)⟩⟩, ⟨.polynomial 81, [47, 17, 82], ⟨125, true, (413371/1000000)⟩⟩, ⟨.polynomial 83, [48, 20, 81], ⟨259, true, (189787/500000)⟩⟩, ⟨.polynomial 84, [37, 41, 32], ⟨278, true, (207281/500000)⟩⟩]
def state29 : List Endpoint := [⟨278, true, (207281/500000)⟩, ⟨259, true, (189787/500000)⟩, ⟨125, true, (413371/1000000)⟩, ⟨279, false, (193919/500000)⟩, ⟨249, true, (697633/1000000)⟩, ⟨247, true, (395137/1000000)⟩, ⟨245, true, (416171/1000000)⟩, ⟨239, true, (225617/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 4, [40, 48, 86], ⟨349, true, (440201/1000000)⟩⟩, ⟨.polynomial 85, [93, 30, 83], ⟨138, true, (314051/1000000)⟩⟩, ⟨.polynomial 86, [94, 93, 37], ⟨139, true, (160977/500000)⟩⟩, ⟨.polynomial 116, [42, 91, 88], ⟨145, true, (287183/1000000)⟩⟩, ⟨.polynomial 87, [32, 90, 85], ⟨489, true, (356433/1000000)⟩⟩, ⟨.polynomial 88, [90, 89, 21], ⟨156, true, (31749/100000)⟩⟩, ⟨.polynomial 89, [90, 89, 42], ⟨569, true, (289079/1000000)⟩⟩, ⟨.polynomial 6, [105, 11, 14, 61, 72], ⟨234, true, (76789/500000)⟩⟩]
def state30 : List Endpoint := [⟨234, true, (76789/500000)⟩, ⟨569, true, (289079/1000000)⟩, ⟨156, true, (31749/100000)⟩, ⟨489, true, (356433/1000000)⟩, ⟨145, true, (287183/1000000)⟩, ⟨139, true, (160977/500000)⟩, ⟨138, true, (314051/1000000)⟩, ⟨349, true, (440201/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 7, [103, 6, 102, 101, 52], ⟨358, true, (147701/1000000)⟩⟩, ⟨.polynomial 10, [117, 46, 111, 13, 87], ⟨246, true, (144511/1000000)⟩⟩, ⟨.polynomial 90, [114, 100, 25, 104, 67], ⟨48, true, (27571/125000)⟩⟩, ⟨.polynomial 117, [115, 48, 113, 10, 89], ⟨346, true, (43103/250000)⟩⟩, ⟨.polynomial 118, [26, 7, 1, 99, 90], ⟨148, true, (4168/15625)⟩⟩, ⟨.polynomial 91, [5, 103, 19, 107, 70], ⟨248, true, (173159/1000000)⟩⟩, ⟨.polynomial 119, [117, 104, 29, 5, 90], ⟨345, true, (66489/500000)⟩⟩, ⟨.polynomial 92, [30, 100, 115, 11, 92], ⟨457, true, (102093/1000000)⟩⟩]
def state31 : List Endpoint := [⟨457, true, (102093/1000000)⟩, ⟨345, true, (66489/500000)⟩, ⟨248, true, (173159/1000000)⟩, ⟨148, true, (4168/15625)⟩, ⟨346, true, (43103/250000)⟩, ⟨48, true, (27571/125000)⟩, ⟨246, true, (144511/1000000)⟩, ⟨358, true, (147701/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 93, [61, 101, 27, 34, 79], ⟨17, true, (192529/1000000)⟩⟩, ⟨.polynomial 94, [119, 10, 68, 54, 30], ⟨456, true, (200207/1000000)⟩⟩, ⟨.polynomial 95, [23, 99, 18, 104, 21], ⟨478, true, (97079/500000)⟩⟩, ⟨.polynomial 120, [37, 105, 67, 107, 44], ⟨179, true, (9589/100000)⟩⟩, ⟨.polynomial 16, [79, 107, 119, 24, 98], ⟨129, true, (28203/250000)⟩⟩, ⟨.polynomial 18, [122, 57, 51, 107, 33], ⟨79, true, (18469/100000)⟩⟩, ⟨.polynomial 97, [39, 130, 60, 126, 30, 124, 46], ⟨236, true, (152217/1000000)⟩⟩, ⟨.polynomial 20, [25, 125, 17, 131, 119, 37, 103], ⟨126, true, (191603/1000000)⟩⟩]
def state32 : List Endpoint := [⟨126, true, (191603/1000000)⟩, ⟨236, true, (152217/1000000)⟩, ⟨79, true, (18469/100000)⟩, ⟨129, true, (28203/250000)⟩, ⟨179, true, (9589/100000)⟩, ⟨478, true, (97079/500000)⟩, ⟨456, true, (200207/1000000)⟩, ⟨17, true, (192529/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨126, true, (191603/1000000)⟩, ⟨236, true, (152217/1000000)⟩, ⟨79, true, (18469/100000)⟩, ⟨129, true, (28203/250000)⟩, ⟨179, true, (9589/100000)⟩, ⟨478, true, (97079/500000)⟩, ⟨456, true, (200207/1000000)⟩, ⟨17, true, (192529/1000000)⟩, ⟨457, true, (102093/1000000)⟩, ⟨345, true, (66489/500000)⟩, ⟨248, true, (173159/1000000)⟩, ⟨148, true, (4168/15625)⟩, ⟨346, true, (43103/250000)⟩, ⟨48, true, (27571/125000)⟩, ⟨246, true, (144511/1000000)⟩, ⟨358, true, (147701/1000000)⟩, ⟨569, true, (289079/1000000)⟩, ⟨156, true, (31749/100000)⟩, ⟨489, true, (356433/1000000)⟩, ⟨145, true, (287183/1000000)⟩, ⟨139, true, (160977/500000)⟩, ⟨138, true, (314051/1000000)⟩, ⟨349, true, (440201/1000000)⟩, ⟨278, true, (207281/500000)⟩, ⟨259, true, (189787/500000)⟩, ⟨125, true, (413371/1000000)⟩, ⟨249, true, (697633/1000000)⟩, ⟨247, true, (395137/1000000)⟩, ⟨237, true, (18553/50000)⟩, ⟨78, true, (81517/200000)⟩, ⟨58, true, (497261/1000000)⟩, ⟨469, false, (126759/250000)⟩, ⟨45, true, (426867/1000000)⟩, ⟨137, true, (363711/1000000)⟩, ⟨378, true, (162963/1000000)⟩, ⟨247, false, (150203/250000)⟩, ⟨27, true, (126457/1000000)⟩, ⟨368, true, (128051/1000000)⟩, ⟨69, true, (5943/25000)⟩, ⟨67, true, (33723/250000)⟩, ⟨16, true, (192103/1000000)⟩, ⟨679, true, (103079/1000000)⟩, ⟨469, true, (346303/1000000)⟩, ⟨267, true, (27733/250000)⟩, ⟨268, true, (4009/25000)⟩, ⟨134, false, (89847/125000)⟩, ⟨13, true, (354111/1000000)⟩, ⟨468, true, (86731/500000)⟩, ⟨359, true, (101167/250000)⟩, ⟨379, true, (16313/125000)⟩, ⟨26, true, (102117/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (45291/250000)⟩, ⟨29, true, (53099/500000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨158, false, (817719925987/1000000000000)⟩, ⟨489, false, (41057870749/62500000000)⟩, ⟨349, false, (199245419629/250000000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨123, false, (81306162609/125000000000)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨14, false, (749827/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (15698456297/31250000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨28, true, (23644559069/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 32, 33, 34, 36, 39, 42, 43, 47, 50, 53, 54, 55, 56, 60, 61, 62, 66, 68, 69, 70, 71, 72, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 21, [88, 93, 16, 100, 24, 94, 73], ⟨269, true, (3323/15625)⟩⟩, ⟨.polynomial 22, [17, 97, 85, 33, 49, 95, 72], ⟨356, true, (2443/12500)⟩⟩, ⟨.polynomial 98, [81, 97, 51, 34, 24, 94, 70], ⟨347, true, (230523/1000000)⟩⟩, ⟨.polynomial 31, [88, 27, 87, 28, 23, 91, 68], ⟨169, true, (69733/500000)⟩⟩, ⟨.polynomial 121, [100, 47, 16, 40, 98, 32, 39], ⟨36, true, (37227/250000)⟩⟩, ⟨.polynomial 122, [99, 26, 52, 51, 18, 90, 50], ⟨68, true, (15463/100000)⟩⟩, ⟨.polynomial 123, [19, 90, 24, 1, 99, 43, 72], ⟨346, true, (92841/500000)⟩⟩, ⟨.polynomial 101, [106, 49, 95, 100, 57, 89, 67], ⟨56, true, (77453/500000)⟩⟩]
def state33 : List Endpoint := [⟨56, true, (77453/500000)⟩, ⟨346, true, (92841/500000)⟩, ⟨68, true, (15463/100000)⟩, ⟨36, true, (37227/250000)⟩, ⟨169, true, (69733/500000)⟩, ⟨347, true, (230523/1000000)⟩, ⟨356, true, (2443/12500)⟩, ⟨269, true, (3323/15625)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 35, [107, 87, 100, 34, 44, 90, 79], ⟨257, true, (111247/1000000)⟩⟩, ⟨.polynomial 37, [101, 27, 38, 91, 39, 88, 80], ⟨578, true, (28003/200000)⟩⟩, ⟨.polynomial 103, [23, 6, 28, 50, 103, 85, 76], ⟨146, true, (18719/100000)⟩⟩, ⟨.polynomial 104, [20, 86, 30, 48, 97, 58, 56], ⟨568, true, (4717/20000)⟩⟩, ⟨.polynomial 105, [23, 96, 33, 54, 99, 8, 57], ⟨689, true, (203867/1000000)⟩⟩, ⟨.polynomial 44, [102, 87, 93, 36, 16, 18, 73], ⟨178, true, (26297/125000)⟩⟩, ⟨.polynomial 45, [100, 88, 35, 90, 29, 18, 69], ⟨379, true, (65983/500000)⟩⟩, ⟨.polynomial 106, [29, 89, 58, 33, 42, 2, 73], ⟨467, true, (152441/1000000)⟩⟩]
def state34 : List Endpoint := [⟨467, true, (152441/1000000)⟩, ⟨379, true, (65983/500000)⟩, ⟨178, true, (26297/125000)⟩, ⟨689, true, (203867/1000000)⟩, ⟨568, true, (4717/20000)⟩, ⟨146, true, (18719/100000)⟩, ⟨578, true, (28003/200000)⟩, ⟨257, true, (111247/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 47, [110, 8, 22], ⟨45, true, (448113/1000000)⟩⟩, ⟨.polynomial 48, [111, 57, 6], ⟨14, true, (472293/1000000)⟩⟩, ⟨.polynomial 107, [112, 57, 2], ⟨47, true, (380333/1000000)⟩⟩, ⟨.polynomial 50, [111, 26, 97], ⟨15, true, (378529/1000000)⟩⟩, ⟨.polynomial 51, [12, 14, 8], ⟨58, true, (272693/500000)⟩⟩, ⟨.polynomial 52, [113, 23, 97], ⟨59, true, (37069/100000)⟩⟩, ⟨.polynomial 124, [23, 21, 106], ⟨239, true, (457889/1000000)⟩⟩, ⟨.polynomial 125, [37, 23, 12], ⟨124, true, (65413/125000)⟩⟩]
def state35 : List Endpoint := [⟨124, true, (65413/125000)⟩, ⟨239, true, (457889/1000000)⟩, ⟨59, true, (37069/100000)⟩, ⟨58, true, (272693/500000)⟩, ⟨15, true, (378529/1000000)⟩, ⟨47, true, (380333/1000000)⟩, ⟨14, true, (472293/1000000)⟩, ⟨45, true, (448113/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 126, [38, 23, 66], ⟨249, true, (351743/500000)⟩⟩, ⟨.polynomial 58, [25, 69, 100], ⟨128, true, (444963/1000000)⟩⟩, ⟨.polynomial 59, [70, 25, 13], ⟨289, true, (576899/1000000)⟩⟩, ⟨.polynomial 111, [24, 12, 106], ⟨349, true, (455489/1000000)⟩⟩, ⟨.polynomial 60, [80, 13, 104], ⟨359, true, (40613/100000)⟩⟩, ⟨.polynomial 63, [114, 113, 25], ⟨139, true, (162733/500000)⟩⟩, ⟨.polynomial 112, [38, 111, 108], ⟨145, true, (288093/1000000)⟩⟩, ⟨.polynomial 127, [112, 110, 35], ⟨149, true, (28189/100000)⟩⟩]
def state36 : List Endpoint := [⟨149, true, (28189/100000)⟩, ⟨145, true, (288093/1000000)⟩, ⟨139, true, (162733/500000)⟩, ⟨359, true, (40613/100000)⟩, ⟨349, true, (455489/1000000)⟩, ⟨289, true, (576899/1000000)⟩, ⟨128, true, (444963/1000000)⟩, ⟨249, true, (351743/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨149, true, (28189/100000)⟩, ⟨145, true, (288093/1000000)⟩, ⟨139, true, (162733/500000)⟩, ⟨359, true, (40613/100000)⟩, ⟨349, true, (455489/1000000)⟩, ⟨289, true, (576899/1000000)⟩, ⟨128, true, (444963/1000000)⟩, ⟨249, true, (351743/500000)⟩, ⟨124, true, (65413/125000)⟩, ⟨239, true, (457889/1000000)⟩, ⟨59, true, (37069/100000)⟩, ⟨58, true, (272693/500000)⟩, ⟨15, true, (378529/1000000)⟩, ⟨47, true, (380333/1000000)⟩, ⟨14, true, (472293/1000000)⟩, ⟨45, true, (448113/1000000)⟩, ⟨467, true, (152441/1000000)⟩, ⟨379, true, (65983/500000)⟩, ⟨178, true, (26297/125000)⟩, ⟨689, true, (203867/1000000)⟩, ⟨146, true, (18719/100000)⟩, ⟨578, true, (28003/200000)⟩, ⟨257, true, (111247/1000000)⟩, ⟨346, true, (92841/500000)⟩, ⟨68, true, (15463/100000)⟩, ⟨36, true, (37227/250000)⟩, ⟨169, true, (69733/500000)⟩, ⟨356, true, (2443/12500)⟩, ⟨269, true, (3323/15625)⟩, ⟨126, true, (191603/1000000)⟩, ⟨79, true, (18469/100000)⟩, ⟨129, true, (28203/250000)⟩, ⟨179, true, (9589/100000)⟩, ⟨478, true, (97079/500000)⟩, ⟨456, true, (200207/1000000)⟩, ⟨17, true, (192529/1000000)⟩, ⟨345, true, (66489/500000)⟩, ⟨248, true, (173159/1000000)⟩, ⟨48, true, (27571/125000)⟩, ⟨156, true, (31749/100000)⟩, ⟨138, true, (314051/1000000)⟩, ⟨278, true, (207281/500000)⟩, ⟨469, false, (126759/250000)⟩, ⟨137, true, (363711/1000000)⟩, ⟨378, true, (162963/1000000)⟩, ⟨27, true, (126457/1000000)⟩, ⟨69, true, (5943/25000)⟩, ⟨16, true, (192103/1000000)⟩, ⟨679, true, (103079/1000000)⟩, ⟨26, true, (102117/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (45291/250000)⟩, ⟨29, true, (53099/500000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨158, false, (817719925987/1000000000000)⟩, ⟨489, false, (41057870749/62500000000)⟩, ⟨349, false, (199245419629/250000000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨123, false, (81306162609/125000000000)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨14, false, (749827/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨28, true, (23644559069/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 34, 35, 36, 37, 38, 39, 41, 42, 45, 49, 53, 55, 63, 65, 66, 68, 70, 72, 73, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 64, [16, 78, 48], ⟨469, true, (8713/25000)⟩⟩, ⟨.polynomial 65, [34, 79, 74], ⟨489, true, (190079/500000)⟩⟩, ⟨.polynomial 67, [79, 23, 20], ⟨158, true, (443391/1000000)⟩⟩, ⟨.polynomial 71, [1, 45], ⟨468, true, (191737/1000000)⟩⟩, ⟨.polynomial 72, [16], ⟨13, true, (378529/1000000)⟩⟩, ⟨.polynomial 73, [6], ⟨134, false, (711907/1000000)⟩⟩, ⟨.polynomial 74, [42], ⟨135, false, (433511/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [77, 6, 53, 98, 77], ⟨69, false, (99059/250000)⟩⟩]
def state37 : List Endpoint := [⟨69, false, (99059/250000)⟩, ⟨135, false, (433511/500000)⟩, ⟨134, false, (711907/1000000)⟩, ⟨13, true, (378529/1000000)⟩, ⟨468, true, (191737/1000000)⟩, ⟨158, true, (443391/1000000)⟩, ⟨489, true, (190079/500000)⟩, ⟨469, true, (8713/25000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [78, 7, 54, 99, 105, 15], ⟨246, true, (14559/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,8, false⟩, [79, 8, 55, 100, 103, 46, 14], ⟨268, true, (170419/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,4, false⟩, [80, 88, 40, 23, 103, 14], ⟨347, true, (47993/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 4,8, true⟩, [81, 89, 41, 24, 49, 9], ⟨478, true, (197073/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [81, 89, 47, 101, 27, 13], ⟨457, true, (105261/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [82, 90, 48, 102, 24, 10], ⟨578, true, (141373/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [81, 89, 44, 103, 63, 100, 42], ⟨267, true, (55707/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [81, 89, 39, 62, 28, 94, 3], ⟨467, true, (1553/10000)⟩⟩]
def state38 : List Endpoint := [⟨467, true, (1553/10000)⟩, ⟨267, true, (55707/500000)⟩, ⟨578, true, (141373/1000000)⟩, ⟨457, true, (105261/1000000)⟩, ⟨478, true, (197073/1000000)⟩, ⟨347, true, (47993/200000)⟩, ⟨268, true, (170419/1000000)⟩, ⟨246, true, (14559/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [82, 90, 40, 63, 106, 16, 14], ⟨469, true, (358179/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [83, 91, 41, 64, 47, 49, 90], ⟨679, true, (13121/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [83, 37, 64, 42, 116, 105, 27], ⟨236, true, (157489/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [81, 101, 47, 0, 60, 63, 92], ⟨678, true, (153239/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [81, 54, 106, 11, 115, 34, 32], ⟨16, true, (12773/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [82, 55, 107, 12, 66, 34, 110], ⟨67, true, (28287/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [83, 56, 108, 13, 74, 112, 32], ⟨69, true, (241231/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [83, 43, 52, 14, 110, 108, 63], ⟨368, true, (32509/250000)⟩⟩]
def state39 : List Endpoint := [⟨368, true, (32509/250000)⟩, ⟨69, true, (241231/1000000)⟩, ⟨67, true, (28287/200000)⟩, ⟨16, true, (12773/62500)⟩, ⟨678, true, (153239/1000000)⟩, ⟨236, true, (157489/1000000)⟩, ⟨679, true, (13121/125000)⟩, ⟨469, true, (358179/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [83, 7, 52, 15, 121, 94], ⟨46, false, (225471/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [84, 8, 53, 16, 84], ⟨246, false, (76281/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [19, 65, 109, 53, 124, 122, 121], ⟨26, true, (102121/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [20, 104, 70, 78, 125, 123, 122], ⟨27, true, (128673/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [21, 105, 71, 79, 23, 40], ⟨17, true, (199393/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [22, 106, 72, 80, 79, 23], ⟨347, false, (46527/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,4, true⟩, [72, 12, 108, 14, 5, 100], ⟨47, false, (552017/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,6, true⟩, [73, 13, 109, 15, 122, 23], ⟨67, false, (55569/250000)⟩⟩]
def state40 : List Endpoint := [⟨67, false, (55569/250000)⟩, ⟨47, false, (552017/1000000)⟩, ⟨347, false, (46527/100000)⟩, ⟨17, true, (199393/1000000)⟩, ⟨27, true, (128673/1000000)⟩, ⟨26, true, (102121/1000000)⟩, ⟨246, false, (76281/250000)⟩, ⟨46, false, (225471/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,4, true⟩, [74, 14, 110, 16, 6, 91], ⟨247, false, (147481/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [75, 15, 111, 17, 40, 61], ⟨279, true, (36929/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [89, 107, 112, 22, 42, 40, 65], ⟨127, true, (108973/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [88, 108, 110, 21, 119, 75, 37], ⟨137, true, (369239/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [89, 109, 111, 22, 63, 12, 118], ⟨367, true, (56187/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [90, 110, 112, 23, 76, 111, 63], ⟨167, true, (26799/200000)⟩⟩, ⟨.polynomial 128, [63, 16, 1], ⟨37, true, (402717/1000000)⟩⟩, ⟨.polynomial 1, [130, 18, 59], ⟨14, true, (242279/500000)⟩⟩]
def state41 : List Endpoint := [⟨14, true, (242279/500000)⟩, ⟨37, true, (402717/1000000)⟩, ⟨167, true, (26799/200000)⟩, ⟨367, true, (56187/500000)⟩, ⟨137, true, (369239/1000000)⟩, ⟨127, true, (108973/500000)⟩, ⟨279, true, (36929/200000)⟩, ⟨247, false, (147481/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨14, true, (242279/500000)⟩, ⟨37, true, (402717/1000000)⟩, ⟨167, true, (26799/200000)⟩, ⟨367, true, (56187/500000)⟩, ⟨137, true, (369239/1000000)⟩, ⟨127, true, (108973/500000)⟩, ⟨279, true, (36929/200000)⟩, ⟨247, false, (147481/250000)⟩, ⟨67, false, (55569/250000)⟩, ⟨47, false, (552017/1000000)⟩, ⟨347, false, (46527/100000)⟩, ⟨17, true, (199393/1000000)⟩, ⟨27, true, (128673/1000000)⟩, ⟨26, true, (102121/1000000)⟩, ⟨368, true, (32509/250000)⟩, ⟨69, true, (241231/1000000)⟩, ⟨67, true, (28287/200000)⟩, ⟨16, true, (12773/62500)⟩, ⟨678, true, (153239/1000000)⟩, ⟨236, true, (157489/1000000)⟩, ⟨679, true, (13121/125000)⟩, ⟨469, true, (358179/1000000)⟩, ⟨467, true, (1553/10000)⟩, ⟨267, true, (55707/500000)⟩, ⟨578, true, (141373/1000000)⟩, ⟨457, true, (105261/1000000)⟩, ⟨478, true, (197073/1000000)⟩, ⟨347, true, (47993/200000)⟩, ⟨268, true, (170419/1000000)⟩, ⟨246, true, (14559/100000)⟩, ⟨135, false, (433511/500000)⟩, ⟨134, false, (711907/1000000)⟩, ⟨13, true, (378529/1000000)⟩, ⟨468, true, (191737/1000000)⟩, ⟨149, true, (28189/100000)⟩, ⟨139, true, (162733/500000)⟩, ⟨359, true, (40613/100000)⟩, ⟨58, true, (272693/500000)⟩, ⟨45, true, (448113/1000000)⟩, ⟨379, true, (65983/500000)⟩, ⟨257, true, (111247/1000000)⟩, ⟨346, true, (92841/500000)⟩, ⟨68, true, (15463/100000)⟩, ⟨269, true, (3323/15625)⟩, ⟨456, true, (200207/1000000)⟩, ⟨345, true, (66489/500000)⟩, ⟨248, true, (173159/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (45291/250000)⟩, ⟨29, true, (53099/500000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨158, false, (817719925987/1000000000000)⟩, ⟨489, false, (41057870749/62500000000)⟩, ⟨349, false, (199245419629/250000000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨123, false, (81306162609/125000000000)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨14, false, (749827/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨28, true, (23644559069/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 40, 42, 43, 51, 55, 57, 62, 63, 64, 68, 74, 76, 77, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 129, [88, 16, 22], ⟨47, true, (77947/200000)⟩⟩, ⟨.polynomial 2, [68, 89, 16], ⟨469, false, (20141/40000)⟩⟩, ⟨.polynomial 130, [69, 1, 77], ⟨79, false, (355021/1000000)⟩⟩, ⟨.polynomial 75, [89, 14, 77], ⟨15, true, (385393/1000000)⟩⟩, ⟨.polynomial 115, [20, 46, 22], ⟨78, true, (56163/125000)⟩⟩, ⟨.polynomial 76, [24, 28, 8], ⟨237, true, (381277/1000000)⟩⟩, ⟨.polynomial 77, [25, 49, 85], ⟨239, true, (463161/1000000)⟩⟩, ⟨.polynomial 78, [36, 90, 51], ⟨245, true, (438797/1000000)⟩⟩]
def state42 : List Endpoint := [⟨245, true, (438797/1000000)⟩, ⟨239, true, (463161/1000000)⟩, ⟨237, true, (381277/1000000)⟩, ⟨78, true, (56163/125000)⟩, ⟨15, true, (385393/1000000)⟩, ⟨79, false, (355021/1000000)⟩, ⟨469, false, (20141/40000)⟩, ⟨47, true, (77947/200000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 79, [37, 31, 30], ⟨247, true, (25769/62500)⟩⟩, ⟨.polynomial 3, [38, 52, 30], ⟨249, true, (716441/1000000)⟩⟩, ⟨.polynomial 81, [50, 15, 84], ⟨125, true, (422193/1000000)⟩⟩, ⟨.polynomial 83, [51, 17, 83], ⟨259, true, (97223/250000)⟩⟩, ⟨.polynomial 84, [35, 40, 30], ⟨278, true, (6798/15625)⟩⟩, ⟨.polynomial 4, [40, 52, 88], ⟨349, true, (464931/1000000)⟩⟩, ⟨.polynomial 85, [94, 28, 85], ⟨138, true, (79009/250000)⟩⟩, ⟨.polynomial 116, [40, 91, 89], ⟨145, true, (291261/1000000)⟩⟩]
def state43 : List Endpoint := [⟨145, true, (291261/1000000)⟩, ⟨138, true, (79009/250000)⟩, ⟨349, true, (464931/1000000)⟩, ⟨278, true, (6798/15625)⟩, ⟨259, true, (97223/250000)⟩, ⟨125, true, (422193/1000000)⟩, ⟨249, true, (716441/1000000)⟩, ⟨247, true, (25769/62500)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 87, [42, 91, 86], ⟨489, true, (383073/1000000)⟩⟩, ⟨.polynomial 88, [91, 90, 19], ⟨156, true, (63999/200000)⟩⟩, ⟨.polynomial 89, [91, 90, 38], ⟨569, true, (36371/125000)⟩⟩, ⟨.polynomial 131, [43, 91, 89], ⟨589, true, (327373/1000000)⟩⟩, ⟨.polynomial 6, [104, 10, 13, 66, 74], ⟨234, true, (83809/500000)⟩⟩, ⟨.polynomial 132, [116, 6, 53, 105, 81], ⟨38, true, (99307/1000000)⟩⟩, ⟨.polynomial 7, [67, 7, 104, 103, 53], ⟨358, true, (149693/1000000)⟩⟩, ⟨.polynomial 8, [105, 58, 9, 8, 54], ⟨389, true, (248913/1000000)⟩⟩]
def state44 : List Endpoint := [⟨389, true, (248913/1000000)⟩, ⟨358, true, (149693/1000000)⟩, ⟨38, true, (99307/1000000)⟩, ⟨234, true, (83809/500000)⟩, ⟨589, true, (327373/1000000)⟩, ⟨569, true, (36371/125000)⟩, ⟨156, true, (63999/200000)⟩, ⟨489, true, (383073/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 10, [118, 45, 112, 14, 91], ⟨246, true, (148899/1000000)⟩⟩, ⟨.polynomial 90, [115, 103, 63, 107, 72], ⟨48, true, (9081/40000)⟩⟩, ⟨.polynomial 118, [26, 9, 0, 60, 93], ⟨148, true, (297959/1000000)⟩⟩, ⟨.polynomial 91, [6, 105, 19, 109, 74], ⟨248, true, (92151/500000)⟩⟩, ⟨.polynomial 119, [117, 106, 66, 5, 93], ⟨345, true, (27517/200000)⟩⟩, ⟨.polynomial 92, [67, 103, 115, 13, 95], ⟨457, true, (52857/500000)⟩⟩, ⟨.polynomial 93, [62, 104, 26, 34, 60], ⟨17, true, (204729/1000000)⟩⟩, ⟨.polynomial 133, [32, 106, 30, 70, 41], ⟨79, true, (95519/500000)⟩⟩]
def state45 : List Endpoint := [⟨79, true, (95519/500000)⟩, ⟨17, true, (204729/1000000)⟩, ⟨457, true, (52857/500000)⟩, ⟨345, true, (27517/200000)⟩, ⟨248, true, (92151/500000)⟩, ⟨148, true, (297959/1000000)⟩, ⟨48, true, (9081/40000)⟩, ⟨246, true, (148899/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 133, [33, 107, 31, 71, 29], ⟨347, true, (250363/1000000)⟩⟩, ⟨.polynomial 134, [32, 103, 28, 108, 30], ⟨478, true, (219791/1000000)⟩⟩, ⟨.polynomial 135, [28, 109, 25, 73, 44], ⟨279, true, (96577/500000)⟩⟩, ⟨.polynomial 120, [39, 110, 74, 111, 45], ⟨179, true, (50091/500000)⟩⟩, ⟨.polynomial 16, [85, 70, 121, 26, 103], ⟨129, true, (57633/500000)⟩⟩, ⟨.polynomial 97, [40, 131, 60, 127, 31, 125, 46], ⟨236, true, (9849/62500)⟩⟩, ⟨.polynomial 20, [27, 126, 20, 132, 121, 38, 107], ⟨126, true, (12341/62500)⟩⟩, ⟨.polynomial 21, [122, 126, 20, 133, 27, 127, 108], ⟨269, true, (53593/250000)⟩⟩]
def state46 : List Endpoint := [⟨269, true, (53593/250000)⟩, ⟨126, true, (12341/62500)⟩, ⟨236, true, (9849/62500)⟩, ⟨129, true, (57633/500000)⟩, ⟨179, true, (50091/500000)⟩, ⟨279, true, (96577/500000)⟩, ⟨478, true, (219791/1000000)⟩, ⟨347, true, (250363/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 22, [21, 130, 119, 78, 76, 128, 107], ⟨356, true, (99317/500000)⟩⟩, ⟨.polynomial 31, [121, 29, 120, 30, 76, 124, 102], ⟨169, true, (5687/40000)⟩⟩, ⟨.polynomial 121, [132, 65, 83, 54, 130, 36, 49], ⟨36, true, (157053/1000000)⟩⟩, ⟨.polynomial 122, [131, 28, 76, 75, 17, 123, 74], ⟨68, true, (172891/1000000)⟩⟩, ⟨.polynomial 123, [18, 123, 27, 1, 131, 58, 106], ⟨346, true, (196043/1000000)⟩⟩, ⟨.polynomial 101, [138, 66, 128, 132, 58, 122, 101], ⟨56, true, (157321/1000000)⟩⟩, ⟨.polynomial 35, [139, 121, 132, 36, 58, 123, 113], ⟨257, true, (113581/1000000)⟩⟩, ⟨.polynomial 37, [133, 30, 42, 124, 84, 122, 114], ⟨578, true, (76473/500000)⟩⟩]
def state47 : List Endpoint := [⟨578, true, (76473/500000)⟩, ⟨257, true, (113581/1000000)⟩, ⟨56, true, (157321/1000000)⟩, ⟨346, true, (196043/1000000)⟩, ⟨68, true, (172891/1000000)⟩, ⟨36, true, (157053/1000000)⟩, ⟨169, true, (5687/40000)⟩, ⟨356, true, (99317/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨578, true, (76473/500000)⟩, ⟨257, true, (113581/1000000)⟩, ⟨56, true, (157321/1000000)⟩, ⟨346, true, (196043/1000000)⟩, ⟨68, true, (172891/1000000)⟩, ⟨36, true, (157053/1000000)⟩, ⟨169, true, (5687/40000)⟩, ⟨356, true, (99317/500000)⟩, ⟨269, true, (53593/250000)⟩, ⟨126, true, (12341/62500)⟩, ⟨236, true, (9849/62500)⟩, ⟨129, true, (57633/500000)⟩, ⟨179, true, (50091/500000)⟩, ⟨279, true, (96577/500000)⟩, ⟨478, true, (219791/1000000)⟩, ⟨347, true, (250363/1000000)⟩, ⟨79, true, (95519/500000)⟩, ⟨17, true, (204729/1000000)⟩, ⟨457, true, (52857/500000)⟩, ⟨345, true, (27517/200000)⟩, ⟨248, true, (92151/500000)⟩, ⟨148, true, (297959/1000000)⟩, ⟨48, true, (9081/40000)⟩, ⟨246, true, (148899/1000000)⟩, ⟨389, true, (248913/1000000)⟩, ⟨358, true, (149693/1000000)⟩, ⟨38, true, (99307/1000000)⟩, ⟨589, true, (327373/1000000)⟩, ⟨156, true, (63999/200000)⟩, ⟨489, true, (383073/1000000)⟩, ⟨145, true, (291261/1000000)⟩, ⟨138, true, (79009/250000)⟩, ⟨278, true, (6798/15625)⟩, ⟨469, false, (20141/40000)⟩, ⟨47, true, (77947/200000)⟩, ⟨167, true, (26799/200000)⟩, ⟨367, true, (56187/500000)⟩, ⟨137, true, (369239/1000000)⟩, ⟨67, false, (55569/250000)⟩, ⟨47, false, (552017/1000000)⟩, ⟨27, true, (128673/1000000)⟩, ⟨26, true, (102121/1000000)⟩, ⟨368, true, (32509/250000)⟩, ⟨69, true, (241231/1000000)⟩, ⟨67, true, (28287/200000)⟩, ⟨16, true, (12773/62500)⟩, ⟨678, true, (153239/1000000)⟩, ⟨679, true, (13121/125000)⟩, ⟨469, true, (358179/1000000)⟩, ⟨267, true, (55707/500000)⟩, ⟨268, true, (170419/1000000)⟩, ⟨134, false, (711907/1000000)⟩, ⟨13, true, (378529/1000000)⟩, ⟨468, true, (191737/1000000)⟩, ⟨45, true, (448113/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (45291/250000)⟩, ⟨29, true, (53099/500000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨158, false, (817719925987/1000000000000)⟩, ⟨489, false, (41057870749/62500000000)⟩, ⟨349, false, (199245419629/250000000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨123, false, (81306162609/125000000000)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨14, false, (749827/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨28, true, (23644559069/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 35, 46, 47, 50, 51, 52, 56, 57, 60, 61, 62, 63, 64, 65, 66, 68, 69, 71, 76, 79, 80, 81, 86, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 103, [22, 6, 29, 45, 95, 79, 70], ⟨146, true, (100071/500000)⟩⟩, ⟨.polynomial 136, [104, 36, 53, 50, 101, 37, 39], ⟨123, true, (58563/200000)⟩⟩, ⟨.polynomial 104, [21, 81, 32, 44, 91, 55, 53], ⟨568, true, (32261/125000)⟩⟩, ⟨.polynomial 105, [24, 90, 34, 51, 93, 9, 54], ⟨689, true, (108251/500000)⟩⟩, ⟨.polynomial 45, [93, 82, 35, 84, 29, 16, 63], ⟨379, true, (133211/1000000)⟩⟩, ⟨.polynomial 137, [59, 1, 7, 34, 101, 32, 75], ⟨456, true, (26821/125000)⟩⟩, ⟨.polynomial 138, [102, 84, 50, 35, 40, 2, 76], ⟨467, true, (168253/1000000)⟩⟩, ⟨.polynomial 47, [103, 9, 1], ⟨45, true, (464889/1000000)⟩⟩]
def state48 : List Endpoint := [⟨45, true, (464889/1000000)⟩, ⟨467, true, (168253/1000000)⟩, ⟨456, true, (26821/125000)⟩, ⟨379, true, (133211/1000000)⟩, ⟨689, true, (108251/500000)⟩, ⟨568, true, (32261/125000)⟩, ⟨123, true, (58563/200000)⟩, ⟨146, true, (100071/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 48, [104, 53, 7], ⟨14, true, (49751/100000)⟩⟩, ⟨.polynomial 107, [105, 53, 2], ⟨47, true, (6292/15625)⟩⟩, ⟨.polynomial 50, [104, 27, 92], ⟨15, true, (390729/1000000)⟩⟩, ⟨.polynomial 51, [13, 15, 8], ⟨58, true, (5883/10000)⟩⟩, ⟨.polynomial 52, [106, 28, 92], ⟨59, true, (188519/500000)⟩⟩, ⟨.polynomial 139, [57, 17, 59], ⟨78, true, (93513/200000)⟩⟩, ⟨.polynomial 124, [24, 22, 101], ⟨239, true, (116239/250000)⟩⟩, ⟨.polynomial 125, [38, 24, 14], ⟨124, true, (546497/1000000)⟩⟩]
def state49 : List Endpoint := [⟨124, true, (546497/1000000)⟩, ⟨239, true, (116239/250000)⟩, ⟨78, true, (93513/200000)⟩, ⟨59, true, (188519/500000)⟩, ⟨58, true, (5883/10000)⟩, ⟨15, true, (390729/1000000)⟩, ⟨47, true, (6292/15625)⟩, ⟨14, true, (49751/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 126, [39, 24, 64], ⟨249, true, (14429/20000)⟩⟩, ⟨.polynomial 140, [18, 30, 97], ⟨259, true, (79947/200000)⟩⟩, ⟨.polynomial 58, [27, 68, 97], ⟨128, true, (3687/8000)⟩⟩, ⟨.polynomial 59, [69, 27, 15], ⟨289, true, (601293/1000000)⟩⟩, ⟨.polynomial 111, [35, 15, 103], ⟨349, true, (238287/500000)⟩⟩, ⟨.polynomial 60, [77, 16, 101], ⟨359, true, (3259/8000)⟩⟩, ⟨.polynomial 63, [110, 109, 28], ⟨139, true, (13127/40000)⟩⟩, ⟨.polynomial 112, [41, 107, 105], ⟨145, true, (145857/500000)⟩⟩]
def state50 : List Endpoint := [⟨145, true, (145857/500000)⟩, ⟨139, true, (13127/40000)⟩, ⟨359, true, (3259/8000)⟩, ⟨349, true, (238287/500000)⟩, ⟨289, true, (601293/1000000)⟩, ⟨128, true, (3687/8000)⟩, ⟨259, true, (79947/200000)⟩, ⟨249, true, (14429/20000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 127, [108, 107, 36], ⟨149, true, (143091/500000)⟩⟩, ⟨.polynomial 64, [18, 108, 72], ⟨469, true, (366221/1000000)⟩⟩, ⟨.polynomial 65, [40, 109, 104], ⟨489, true, (405791/1000000)⟩⟩, ⟨.polynomial 68, [27, 107, 105], ⟨589, true, (169473/500000)⟩⟩, ⟨.polynomial 71, [1, 61], ⟨468, true, (103029/500000)⟩⟩, ⟨.polynomial 72, [18], ⟨13, true, (390729/1000000)⟩⟩, ⟨.polynomial 73, [6], ⟨134, false, (354143/500000)⟩⟩, ⟨.polynomial 74, [50], ⟨135, false, (172483/200000)⟩⟩]
def state51 : List Endpoint := [⟨135, false, (172483/200000)⟩, ⟨134, false, (354143/500000)⟩, ⟨13, true, (390729/1000000)⟩, ⟨468, true, (103029/500000)⟩, ⟨589, true, (169473/500000)⟩, ⟨489, true, (405791/1000000)⟩, ⟨469, true, (366221/1000000)⟩, ⟨149, true, (143091/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 1,9, true⟩, [71, 25, 76, 128, 125, 7, 44], ⟨169, true, (71853/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 8,9, true⟩, [72, 26, 77, 129, 103, 6, 111], ⟨689, false, (383711/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [109, 8, 77, 130, 109], ⟨69, false, (75707/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [110, 9, 78, 131, 137, 18], ⟨246, true, (151013/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,8, false⟩, [111, 10, 79, 132, 135, 56, 16], ⟨268, true, (22083/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,4, false⟩, [112, 120, 53, 27, 135, 16], ⟨347, true, (52451/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [113, 121, 54, 28, 64, 128, 62], ⟨378, true, (168643/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 4,8, true⟩, [114, 122, 55, 29, 61, 12], ⟨478, true, (44051/200000)⟩⟩]
def state52 : List Endpoint := [⟨478, true, (44051/200000)⟩, ⟨378, true, (168643/1000000)⟩, ⟨347, true, (52451/200000)⟩, ⟨268, true, (22083/125000)⟩, ⟨246, true, (151013/1000000)⟩, ⟨69, false, (75707/200000)⟩, ⟨689, false, (383711/1000000)⟩, ⟨169, true, (71853/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨478, true, (44051/200000)⟩, ⟨378, true, (168643/1000000)⟩, ⟨347, true, (52451/200000)⟩, ⟨268, true, (22083/125000)⟩, ⟨246, true, (151013/1000000)⟩, ⟨69, false, (75707/200000)⟩, ⟨689, false, (383711/1000000)⟩, ⟨169, true, (71853/500000)⟩, ⟨135, false, (172483/200000)⟩, ⟨134, false, (354143/500000)⟩, ⟨13, true, (390729/1000000)⟩, ⟨468, true, (103029/500000)⟩, ⟨589, true, (169473/500000)⟩, ⟨489, true, (405791/1000000)⟩, ⟨149, true, (143091/500000)⟩, ⟨145, true, (145857/500000)⟩, ⟨139, true, (13127/40000)⟩, ⟨359, true, (3259/8000)⟩, ⟨128, true, (3687/8000)⟩, ⟨259, true, (79947/200000)⟩, ⟨124, true, (546497/1000000)⟩, ⟨239, true, (116239/250000)⟩, ⟨78, true, (93513/200000)⟩, ⟨59, true, (188519/500000)⟩, ⟨58, true, (5883/10000)⟩, ⟨15, true, (390729/1000000)⟩, ⟨14, true, (49751/100000)⟩, ⟨45, true, (464889/1000000)⟩, ⟨467, true, (168253/1000000)⟩, ⟨456, true, (26821/125000)⟩, ⟨379, true, (133211/1000000)⟩, ⟨689, true, (108251/500000)⟩, ⟨568, true, (32261/125000)⟩, ⟨123, true, (58563/200000)⟩, ⟨146, true, (100071/500000)⟩, ⟨578, true, (76473/500000)⟩, ⟨257, true, (113581/1000000)⟩, ⟨346, true, (196043/1000000)⟩, ⟨68, true, (172891/1000000)⟩, ⟨36, true, (157053/1000000)⟩, ⟨356, true, (99317/500000)⟩, ⟨269, true, (53593/250000)⟩, ⟨126, true, (12341/62500)⟩, ⟨129, true, (57633/500000)⟩, ⟨179, true, (50091/500000)⟩, ⟨79, true, (95519/500000)⟩, ⟨17, true, (204729/1000000)⟩, ⟨345, true, (27517/200000)⟩, ⟨248, true, (92151/500000)⟩, ⟨156, true, (63999/200000)⟩, ⟨138, true, (79009/250000)⟩, ⟨278, true, (6798/15625)⟩, ⟨469, false, (20141/40000)⟩, ⟨137, true, (369239/1000000)⟩, ⟨27, true, (128673/1000000)⟩, ⟨26, true, (102121/1000000)⟩, ⟨69, true, (241231/1000000)⟩, ⟨16, true, (12773/62500)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (45291/250000)⟩, ⟨29, true, (53099/500000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨158, false, (817719925987/1000000000000)⟩, ⟨489, false, (41057870749/62500000000)⟩, ⟨349, false, (199245419629/250000000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨123, false, (81306162609/125000000000)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨14, false, (749827/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨28, true, (23644559069/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 47, 48, 49, 51, 52, 56, 57, 59, 60, 68, 71, 72, 73, 77, 80, 81, 83, 85, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [77, 85, 46, 97, 27, 15], ⟨457, true, (108177/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [76, 84, 46, 98, 56, 95, 42], ⟨267, true, (111657/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [76, 84, 40, 59, 100, 16, 15], ⟨469, true, (184681/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [77, 85, 41, 60, 48, 47, 84], ⟨679, true, (21363/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [77, 35, 60, 42, 110, 99, 25], ⟨236, true, (166501/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [75, 95, 46, 0, 56, 6, 86], ⟨678, true, (78801/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [75, 35, 100, 10, 109, 32, 31], ⟨16, true, (212681/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [76, 36, 101, 11, 67, 105, 30], ⟨69, true, (244699/1000000)⟩⟩]
def state53 : List Endpoint := [⟨69, true, (244699/1000000)⟩, ⟨16, true, (212681/1000000)⟩, ⟨678, true, (78801/500000)⟩, ⟨236, true, (166501/1000000)⟩, ⟨679, true, (21363/200000)⟩, ⟨469, true, (184681/500000)⟩, ⟨267, true, (111657/1000000)⟩, ⟨457, true, (108177/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [76, 42, 50, 12, 103, 101, 58], ⟨368, true, (131761/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [76, 6, 50, 13, 76], ⟨246, false, (292241/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [76, 42, 13, 104, 64, 107, 32], ⟨67, true, (7329/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [19, 60, 102, 51, 117, 115, 114], ⟨26, true, (10217/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [20, 97, 65, 71, 118, 116, 115], ⟨27, true, (129409/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [21, 98, 66, 72, 23, 38], ⟨17, true, (209423/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [22, 99, 67, 73, 72, 23], ⟨347, false, (45967/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,6, true⟩, [67, 11, 101, 43, 114, 20], ⟨67, false, (13037/62500)⟩⟩]
def state54 : List Endpoint := [⟨67, false, (13037/62500)⟩, ⟨347, false, (45967/100000)⟩, ⟨17, true, (209423/1000000)⟩, ⟨27, true, (129409/1000000)⟩, ⟨26, true, (10217/100000)⟩, ⟨67, true, (7329/50000)⟩, ⟨246, false, (292241/1000000)⟩, ⟨368, true, (131761/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,4, true⟩, [68, 12, 102, 44, 6, 83], ⟨247, false, (582337/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [80, 98, 103, 17, 37, 35, 60], ⟨127, true, (112621/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [81, 99, 104, 18, 55, 9, 108], ⟨367, true, (56537/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [80, 100, 102, 54, 111, 69, 35], ⟨137, true, (371311/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [81, 101, 103, 55, 69, 102, 27], ⟨167, true, (27223/200000)⟩⟩, ⟨.polynomial 128, [60, 10, 2], ⟨37, true, (416707/1000000)⟩⟩, ⟨.polynomial 1, [121, 15, 56], ⟨14, true, (505823/1000000)⟩⟩, ⟨.polynomial 129, [122, 12, 51], ⟨47, true, (407833/1000000)⟩⟩]
def state55 : List Endpoint := [⟨47, true, (407833/1000000)⟩, ⟨14, true, (505823/1000000)⟩, ⟨37, true, (416707/1000000)⟩, ⟨167, true, (27223/200000)⟩, ⟨137, true, (371311/1000000)⟩, ⟨367, true, (56537/500000)⟩, ⟨127, true, (112621/500000)⟩, ⟨247, false, (582337/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨47, true, (407833/1000000)⟩, ⟨14, true, (505823/1000000)⟩, ⟨37, true, (416707/1000000)⟩, ⟨167, true, (27223/200000)⟩, ⟨137, true, (371311/1000000)⟩, ⟨367, true, (56537/500000)⟩, ⟨127, true, (112621/500000)⟩, ⟨247, false, (582337/1000000)⟩, ⟨67, false, (13037/62500)⟩, ⟨347, false, (45967/100000)⟩, ⟨17, true, (209423/1000000)⟩, ⟨27, true, (129409/1000000)⟩, ⟨26, true, (10217/100000)⟩, ⟨67, true, (7329/50000)⟩, ⟨368, true, (131761/1000000)⟩, ⟨69, true, (244699/1000000)⟩, ⟨16, true, (212681/1000000)⟩, ⟨678, true, (78801/500000)⟩, ⟨236, true, (166501/1000000)⟩, ⟨679, true, (21363/200000)⟩, ⟨469, true, (184681/500000)⟩, ⟨267, true, (111657/1000000)⟩, ⟨457, true, (108177/1000000)⟩, ⟨478, true, (44051/200000)⟩, ⟨347, true, (52451/200000)⟩, ⟨268, true, (22083/125000)⟩, ⟨246, true, (151013/1000000)⟩, ⟨689, false, (383711/1000000)⟩, ⟨169, true, (71853/500000)⟩, ⟨135, false, (172483/200000)⟩, ⟨134, false, (354143/500000)⟩, ⟨13, true, (390729/1000000)⟩, ⟨468, true, (103029/500000)⟩, ⟨589, true, (169473/500000)⟩, ⟨149, true, (143091/500000)⟩, ⟨359, true, (3259/8000)⟩, ⟨259, true, (79947/200000)⟩, ⟨58, true, (5883/10000)⟩, ⟨45, true, (464889/1000000)⟩, ⟨467, true, (168253/1000000)⟩, ⟨456, true, (26821/125000)⟩, ⟨379, true, (133211/1000000)⟩, ⟨689, true, (108251/500000)⟩, ⟨123, true, (58563/200000)⟩, ⟨257, true, (113581/1000000)⟩, ⟨346, true, (196043/1000000)⟩, ⟨68, true, (172891/1000000)⟩, ⟨269, true, (53593/250000)⟩, ⟨345, true, (27517/200000)⟩, ⟨248, true, (92151/500000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (45291/250000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨158, false, (817719925987/1000000000000)⟩, ⟨489, false, (41057870749/62500000000)⟩, ⟨349, false, (199245419629/250000000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨123, false, (81306162609/125000000000)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨14, false, (749827/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨28, true, (23644559069/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 38, 41, 43, 48, 51, 52, 53, 54, 55, 57, 60, 61, 62, 65, 71, 72, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 2, [89, 15, 20], ⟨49, true, (707061/1000000)⟩⟩, ⟨.polynomial 2, [70, 90, 21], ⟨69, false, (187697/500000)⟩⟩, ⟨.polynomial 130, [71, 2, 79], ⟨79, false, (336923/1000000)⟩⟩, ⟨.polynomial 75, [91, 13, 79], ⟨15, true, (395423/1000000)⟩⟩, ⟨.polynomial 115, [17, 50, 21], ⟨78, true, (477073/1000000)⟩⟩, ⟨.polynomial 76, [23, 26, 10], ⟨237, true, (6113/15625)⟩⟩, ⟨.polynomial 77, [24, 53, 87], ⟨239, true, (473873/1000000)⟩⟩, ⟨.polynomial 78, [33, 92, 47], ⟨245, true, (458581/1000000)⟩⟩]
def state56 : List Endpoint := [⟨245, true, (458581/1000000)⟩, ⟨239, true, (473873/1000000)⟩, ⟨237, true, (6113/15625)⟩, ⟨78, true, (477073/1000000)⟩, ⟨15, true, (395423/1000000)⟩, ⟨79, false, (336923/1000000)⟩, ⟨69, false, (187697/500000)⟩, ⟨49, true, (707061/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 79, [34, 29, 47], ⟨247, true, (430923/1000000)⟩⟩, ⟨.polynomial 3, [35, 56, 29], ⟨249, true, (734747/1000000)⟩⟩, ⟨.polynomial 81, [54, 16, 86], ⟨125, true, (431823/1000000)⟩⟩, ⟨.polynomial 141, [36, 58, 53], ⟨289, true, (303769/500000)⟩⟩, ⟨.polynomial 4, [36, 53, 89], ⟨349, true, (244233/500000)⟩⟩, ⟨.polynomial 85, [95, 27, 86], ⟨138, true, (317761/1000000)⟩⟩, ⟨.polynomial 86, [96, 95, 42], ⟨139, true, (164853/500000)⟩⟩, ⟨.polynomial 116, [37, 93, 91], ⟨145, true, (294177/1000000)⟩⟩]
def state57 : List Endpoint := [⟨145, true, (294177/1000000)⟩, ⟨139, true, (164853/500000)⟩, ⟨138, true, (317761/1000000)⟩, ⟨349, true, (244233/500000)⟩, ⟨289, true, (303769/500000)⟩, ⟨125, true, (431823/1000000)⟩, ⟨249, true, (734747/1000000)⟩, ⟨247, true, (430923/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 87, [39, 93, 88], ⟨489, true, (81251/200000)⟩⟩, ⟨.polynomial 88, [93, 92, 20], ⟨156, true, (64423/200000)⟩⟩, ⟨.polynomial 89, [93, 92, 37], ⟨569, true, (58563/200000)⟩⟩, ⟨.polynomial 5, [114, 106, 112, 18, 89], ⟨29, true, (53909/500000)⟩⟩, ⟨.polynomial 6, [106, 10, 13, 69, 76], ⟨234, true, (177707/1000000)⟩⟩, ⟨.polynomial 132, [117, 7, 52, 107, 83], ⟨38, true, (50649/500000)⟩⟩, ⟨.polynomial 7, [70, 8, 106, 105, 52], ⟨358, true, (152849/1000000)⟩⟩, ⟨.polynomial 8, [107, 8, 10, 9, 53], ⟨389, true, (262433/1000000)⟩⟩]
def state58 : List Endpoint := [⟨389, true, (262433/1000000)⟩, ⟨358, true, (152849/1000000)⟩, ⟨38, true, (50649/500000)⟩, ⟨234, true, (177707/1000000)⟩, ⟨29, true, (53909/500000)⟩, ⟨569, true, (58563/200000)⟩, ⟨156, true, (64423/200000)⟩, ⟨489, true, (81251/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 11, [115, 7, 23, 108, 79], ⟨48, true, (46971/200000)⟩⟩, ⟨.polynomial 118, [26, 8, 0, 59, 94], ⟨148, true, (325517/1000000)⟩⟩, ⟨.polynomial 91, [5, 106, 18, 110, 76], ⟨248, true, (193381/1000000)⟩⟩, ⟨.polynomial 119, [117, 107, 65, 4, 94], ⟨345, true, (35533/250000)⟩⟩, ⟨.polynomial 92, [66, 104, 116, 12, 96], ⟨457, true, (108529/1000000)⟩⟩, ⟨.polynomial 93, [60, 105, 25, 33, 58], ⟨17, true, (212383/1000000)⟩⟩, ⟨.polynomial 142, [42, 50, 119, 77, 28], ⟨246, true, (38409/250000)⟩⟩, ⟨.polynomial 133, [33, 108, 31, 72, 40], ⟨79, true, (3164/15625)⟩⟩]
def state59 : List Endpoint := [⟨79, true, (3164/15625)⟩, ⟨246, true, (38409/250000)⟩, ⟨17, true, (212383/1000000)⟩, ⟨457, true, (108529/1000000)⟩, ⟨345, true, (35533/250000)⟩, ⟨248, true, (193381/1000000)⟩, ⟨148, true, (325517/1000000)⟩, ⟨48, true, (46971/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 133, [34, 109, 32, 73, 29], ⟨347, true, (276269/1000000)⟩⟩, ⟨.polynomial 134, [33, 105, 28, 110, 30], ⟨478, true, (122129/500000)⟩⟩, ⟨.polynomial 135, [28, 111, 25, 75, 43], ⟨279, true, (204033/1000000)⟩⟩, ⟨.polynomial 120, [39, 112, 76, 113, 44], ⟨179, true, (51037/500000)⟩⟩, ⟨.polynomial 16, [16, 70, 123, 26, 105], ⟨129, true, (29599/250000)⟩⟩, ⟨.polynomial 20, [26, 126, 19, 132, 122, 38, 108], ⟨126, true, (202119/1000000)⟩⟩, ⟨.polynomial 21, [123, 37, 19, 133, 74, 127, 109], ⟨269, true, (54507/250000)⟩⟩, ⟨.polynomial 22, [20, 130, 120, 77, 74, 128, 108], ⟨356, true, (100647/500000)⟩⟩]
def state60 : List Endpoint := [⟨356, true, (100647/500000)⟩, ⟨269, true, (54507/250000)⟩, ⟨126, true, (202119/1000000)⟩, ⟨129, true, (29599/250000)⟩, ⟨179, true, (51037/500000)⟩, ⟨279, true, (204033/1000000)⟩, ⟨478, true, (122129/500000)⟩, ⟨347, true, (276269/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨356, true, (100647/500000)⟩, ⟨269, true, (54507/250000)⟩, ⟨126, true, (202119/1000000)⟩, ⟨129, true, (29599/250000)⟩, ⟨179, true, (51037/500000)⟩, ⟨279, true, (204033/1000000)⟩, ⟨478, true, (122129/500000)⟩, ⟨347, true, (276269/1000000)⟩, ⟨79, true, (3164/15625)⟩, ⟨246, true, (38409/250000)⟩, ⟨17, true, (212383/1000000)⟩, ⟨457, true, (108529/1000000)⟩, ⟨345, true, (35533/250000)⟩, ⟨248, true, (193381/1000000)⟩, ⟨148, true, (325517/1000000)⟩, ⟨48, true, (46971/200000)⟩, ⟨389, true, (262433/1000000)⟩, ⟨358, true, (152849/1000000)⟩, ⟨38, true, (50649/500000)⟩, ⟨29, true, (53909/500000)⟩, ⟨156, true, (64423/200000)⟩, ⟨489, true, (81251/200000)⟩, ⟨145, true, (294177/1000000)⟩, ⟨139, true, (164853/500000)⟩, ⟨138, true, (317761/1000000)⟩, ⟨289, true, (303769/500000)⟩, ⟨125, true, (431823/1000000)⟩, ⟨249, true, (734747/1000000)⟩, ⟨237, true, (6113/15625)⟩, ⟨78, true, (477073/1000000)⟩, ⟨49, true, (707061/1000000)⟩, ⟨47, true, (407833/1000000)⟩, ⟨167, true, (27223/200000)⟩, ⟨137, true, (371311/1000000)⟩, ⟨367, true, (56537/500000)⟩, ⟨247, false, (582337/1000000)⟩, ⟨67, false, (13037/62500)⟩, ⟨27, true, (129409/1000000)⟩, ⟨26, true, (10217/100000)⟩, ⟨67, true, (7329/50000)⟩, ⟨368, true, (131761/1000000)⟩, ⟨16, true, (212681/1000000)⟩, ⟨236, true, (166501/1000000)⟩, ⟨679, true, (21363/200000)⟩, ⟨469, true, (184681/500000)⟩, ⟨267, true, (111657/1000000)⟩, ⟨689, false, (383711/1000000)⟩, ⟨134, false, (354143/500000)⟩, ⟨13, true, (390729/1000000)⟩, ⟨468, true, (103029/500000)⟩, ⟨589, true, (169473/500000)⟩, ⟨259, true, (79947/200000)⟩, ⟨58, true, (5883/10000)⟩, ⟨45, true, (464889/1000000)⟩, ⟨123, true, (58563/200000)⟩, ⟨346, true, (196043/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (45291/250000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨158, false, (817719925987/1000000000000)⟩, ⟨489, false, (41057870749/62500000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨14, false, (749827/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨28, true, (23644559069/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 28, 29, 30, 34, 35, 39, 40, 43, 44, 45, 47, 48, 51, 52, 53, 54, 56, 58, 59, 60, 61, 67, 70, 71, 72, 73, 76, 77, 78, 83, 85, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 31, [86, 51, 85, 26, 23, 89, 67], ⟨169, true, (72633/500000)⟩⟩, ⟨.polynomial 121, [96, 46, 56, 38, 94, 29, 36], ⟨36, true, (163351/1000000)⟩⟩, ⟨.polynomial 143, [95, 7, 46, 39, 32, 47, 37], ⟨69, true, (62559/250000)⟩⟩, ⟨.polynomial 122, [96, 27, 52, 51, 18, 89, 50], ⟨68, true, (23279/125000)⟩⟩, ⟨.polynomial 144, [19, 27, 25, 52, 34, 28, 72], ⟨134, true, (131683/250000)⟩⟩, ⟨.polynomial 145, [14, 29, 54, 59, 18, 91, 52], ⟨268, true, (11219/62500)⟩⟩, ⟨.polynomial 146, [19, 91, 27, 48, 33, 46, 67], ⟨346, true, (208267/1000000)⟩⟩, ⟨.polynomial 101, [105, 51, 96, 37, 45, 90, 70], ⟨56, true, (32197/200000)⟩⟩]
def state61 : List Endpoint := [⟨56, true, (32197/200000)⟩, ⟨346, true, (208267/1000000)⟩, ⟨268, true, (11219/62500)⟩, ⟨134, true, (131683/250000)⟩, ⟨68, true, (23279/125000)⟩, ⟨69, true, (62559/250000)⟩, ⟨36, true, (163351/1000000)⟩, ⟨169, true, (72633/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 35, [106, 89, 100, 35, 45, 91, 81], ⟨257, true, (23139/200000)⟩⟩, ⟨.polynomial 37, [101, 30, 38, 92, 61, 90, 82], ⟨578, true, (81683/500000)⟩⟩, ⟨.polynomial 103, [25, 9, 31, 51, 40, 87, 78], ⟨146, true, (212907/1000000)⟩⟩, ⟨.polynomial 136, [111, 43, 59, 56, 108, 45, 47], ⟨123, true, (80063/250000)⟩⟩, ⟨.polynomial 104, [24, 89, 34, 52, 99, 61, 59], ⟨568, true, (275289/1000000)⟩⟩, ⟨.polynomial 147, [95, 53, 46, 62, 20, 90, 60], ⟨678, true, (161599/1000000)⟩⟩, ⟨.polynomial 148, [102, 15, 27, 99, 104, 58, 60], ⟨234, true, (37847/200000)⟩⟩, ⟨.polynomial 105, [29, 100, 39, 59, 103, 14, 62], ⟨689, true, (227523/1000000)⟩⟩]
def state62 : List Endpoint := [⟨689, true, (227523/1000000)⟩, ⟨234, true, (37847/200000)⟩, ⟨678, true, (161599/1000000)⟩, ⟨568, true, (275289/1000000)⟩, ⟨123, true, (80063/250000)⟩, ⟨146, true, (212907/1000000)⟩, ⟨578, true, (81683/500000)⟩, ⟨257, true, (23139/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 45, [103, 92, 40, 94, 33, 20, 75], ⟨379, true, (33537/250000)⟩⟩, ⟨.polynomial 149, [116, 1, 110, 42, 55, 38, 85], ⟨246, true, (38553/250000)⟩⟩, ⟨.polynomial 137, [71, 2, 10, 39, 111, 68, 86], ⟨456, true, (9267/40000)⟩⟩, ⟨.polynomial 138, [112, 95, 58, 40, 50, 3, 87], ⟨467, true, (36801/200000)⟩⟩, ⟨.polynomial 47, [113, 12, 1], ⟨45, true, (24283/50000)⟩⟩, ⟨.polynomial 48, [114, 62, 10], ⟨14, true, (129647/250000)⟩⟩, ⟨.polynomial 107, [115, 61, 2], ⟨47, true, (84717/200000)⟩⟩, ⟨.polynomial 49, [116, 96, 20], ⟨469, false, (12363/25000)⟩⟩]
def state63 : List Endpoint := [⟨469, false, (12363/25000)⟩, ⟨47, true, (84717/200000)⟩, ⟨14, true, (129647/250000)⟩, ⟨45, true, (24283/50000)⟩, ⟨467, true, (36801/200000)⟩, ⟨456, true, (9267/40000)⟩, ⟨246, true, (38553/250000)⟩, ⟨379, true, (33537/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨469, false, (12363/25000)⟩, ⟨47, true, (84717/200000)⟩, ⟨14, true, (129647/250000)⟩, ⟨45, true, (24283/50000)⟩, ⟨467, true, (36801/200000)⟩, ⟨246, true, (38553/250000)⟩, ⟨379, true, (33537/250000)⟩, ⟨689, true, (227523/1000000)⟩, ⟨234, true, (37847/200000)⟩, ⟨678, true, (161599/1000000)⟩, ⟨568, true, (275289/1000000)⟩, ⟨123, true, (80063/250000)⟩, ⟨146, true, (212907/1000000)⟩, ⟨578, true, (81683/500000)⟩, ⟨257, true, (23139/200000)⟩, ⟨56, true, (32197/200000)⟩, ⟨346, true, (208267/1000000)⟩, ⟨268, true, (11219/62500)⟩, ⟨134, true, (131683/250000)⟩, ⟨68, true, (23279/125000)⟩, ⟨69, true, (62559/250000)⟩, ⟨36, true, (163351/1000000)⟩, ⟨169, true, (72633/500000)⟩, ⟨356, true, (100647/500000)⟩, ⟨269, true, (54507/250000)⟩, ⟨126, true, (202119/1000000)⟩, ⟨129, true, (29599/250000)⟩, ⟨179, true, (51037/500000)⟩, ⟨279, true, (204033/1000000)⟩, ⟨478, true, (122129/500000)⟩, ⟨79, true, (3164/15625)⟩, ⟨17, true, (212383/1000000)⟩, ⟨457, true, (108529/1000000)⟩, ⟨345, true, (35533/250000)⟩, ⟨248, true, (193381/1000000)⟩, ⟨389, true, (262433/1000000)⟩, ⟨38, true, (50649/500000)⟩, ⟨29, true, (53909/500000)⟩, ⟨156, true, (64423/200000)⟩, ⟨138, true, (317761/1000000)⟩, ⟨137, true, (371311/1000000)⟩, ⟨27, true, (129409/1000000)⟩, ⟨26, true, (10217/100000)⟩, ⟨67, true, (7329/50000)⟩, ⟨16, true, (212681/1000000)⟩, ⟨236, true, (166501/1000000)⟩, ⟨679, true, (21363/200000)⟩, ⟨267, true, (111657/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (45291/250000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨489, false, (41057870749/62500000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (371721/500000)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨14, false, (749827/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨28, true, (23644559069/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36, 37, 40, 42, 43, 44, 48, 57, 61, 62, 63, 65, 66, 67, 69, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 150, [64, 30, 72], ⟨47, false, (27113/50000)⟩⟩, ⟨.polynomial 150, [2, 31, 73], ⟨49, true, (719081/1000000)⟩⟩, ⟨.polynomial 50, [85, 33, 73], ⟨15, true, (398383/1000000)⟩⟩, ⟨.polynomial 52, [86, 33, 72], ⟨59, true, (24281/62500)⟩⟩, ⟨.polynomial 139, [47, 23, 13], ⟨78, true, (494411/1000000)⟩⟩, ⟨.polynomial 124, [50, 29, 81], ⟨239, true, (477529/1000000)⟩⟩, ⟨.polynomial 125, [11, 31, 18], ⟨124, true, (284619/500000)⟩⟩, ⟨.polynomial 57, [12, 54, 11], ⟨247, true, (224937/500000)⟩⟩]
def state64 : List Endpoint := [⟨247, true, (224937/500000)⟩, ⟨124, true, (284619/500000)⟩, ⟨239, true, (477529/1000000)⟩, ⟨78, true, (494411/1000000)⟩, ⟨59, true, (24281/62500)⟩, ⟨15, true, (398383/1000000)⟩, ⟨49, true, (719081/1000000)⟩, ⟨47, false, (27113/50000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 151, [0, 36, 80], ⟨249, true, (746907/1000000)⟩⟩, ⟨.polynomial 110, [56, 26, 18], ⟨278, true, (11319/25000)⟩⟩, ⟨.polynomial 59, [27, 34, 17], ⟨289, true, (125011/200000)⟩⟩, ⟨.polynomial 60, [60, 17, 80], ⟨359, true, (51039/125000)⟩⟩, ⟨.polynomial 63, [89, 88, 34], ⟨139, true, (165633/500000)⟩⟩, ⟨.polynomial 112, [45, 86, 84], ⟨145, true, (294529/1000000)⟩⟩, ⟨.polynomial 127, [87, 86, 41], ⟨149, true, (144037/500000)⟩⟩, ⟨.polynomial 64, [19, 87, 61], ⟨469, true, (19191/50000)⟩⟩]
def state65 : List Endpoint := [⟨469, true, (19191/50000)⟩, ⟨149, true, (144037/500000)⟩, ⟨145, true, (294529/1000000)⟩, ⟨139, true, (165633/500000)⟩, ⟨359, true, (51039/125000)⟩, ⟨289, true, (125011/200000)⟩, ⟨278, true, (11319/25000)⟩, ⟨249, true, (746907/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 65, [45, 88, 83], ⟨489, true, (215129/500000)⟩⟩, ⟨.polynomial 71, [0, 17], ⟨468, true, (22227/100000)⟩⟩, ⟨.polynomial 72, [15], ⟨13, true, (398383/1000000)⟩⟩, ⟨.polynomial 73, [5], ⟨134, false, (705471/1000000)⟩⟩, ⟨.polynomial 73, [38], ⟨145, false, (118317/250000)⟩⟩, ⟨.polynomial 74, [54], ⟨135, false, (214467/250000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,9, true⟩, [21, 26, 65, 106, 104, 7, 49], ⟨169, true, (147287/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [87, 7, 43, 107, 87], ⟨69, false, (45117/125000)⟩⟩]
def state66 : List Endpoint := [⟨69, false, (45117/125000)⟩, ⟨169, true, (147287/1000000)⟩, ⟨135, false, (214467/250000)⟩, ⟨145, false, (118317/250000)⟩, ⟨134, false, (705471/1000000)⟩, ⟨13, true, (398383/1000000)⟩, ⟨468, true, (22227/100000)⟩, ⟨489, true, (215129/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [88, 8, 44, 108, 114, 15], ⟨246, true, (157247/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,8, false⟩, [89, 9, 45, 109, 112, 59, 14], ⟨268, true, (182979/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,9, false⟩, [90, 10, 46, 110, 63, 80], ⟨269, false, (65601/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,5, false⟩, [91, 11, 47, 111, 30, 101], ⟨456, true, (23283/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [92, 100, 58, 29, 64, 107, 63], ⟨378, true, (179589/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [92, 100, 60, 112, 32, 15], ⟨457, true, (111549/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [91, 99, 60, 113, 72, 110, 54], ⟨267, true, (112187/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [91, 99, 50, 75, 61, 58, 98], ⟨679, true, (54417/500000)⟩⟩]
def state67 : List Endpoint := [⟨679, true, (54417/500000)⟩, ⟨267, true, (112187/1000000)⟩, ⟨457, true, (111549/1000000)⟩, ⟨378, true, (179589/1000000)⟩, ⟨456, true, (23283/100000)⟩, ⟨269, false, (65601/200000)⟩, ⟨268, true, (182979/1000000)⟩, ⟨246, true, (157247/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [91, 39, 52, 51, 123, 113, 26], ⟨236, true, (174849/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [90, 109, 57, 0, 23, 4, 100], ⟨678, true, (163397/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [90, 6, 114, 9, 122, 36, 31], ⟨16, true, (54989/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [91, 7, 115, 10, 72, 33, 31], ⟨69, true, (25417/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [91, 48, 61, 11, 117, 115, 75], ⟨368, true, (133673/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [91, 21, 61, 12, 91], ⟨246, false, (274127/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [91, 48, 12, 118, 79, 121, 33], ⟨67, true, (150611/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [17, 77, 116, 62, 130, 128, 127], ⟨26, true, (102219/1000000)⟩⟩]
def state68 : List Endpoint := [⟨26, true, (102219/1000000)⟩, ⟨67, true, (150611/1000000)⟩, ⟨246, false, (274127/1000000)⟩, ⟨368, true, (133673/1000000)⟩, ⟨69, true, (25417/100000)⟩, ⟨16, true, (54989/250000)⟩, ⟨678, true, (163397/1000000)⟩, ⟨236, true, (174849/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨26, true, (102219/1000000)⟩, ⟨67, true, (150611/1000000)⟩, ⟨246, false, (274127/1000000)⟩, ⟨368, true, (133673/1000000)⟩, ⟨69, true, (25417/100000)⟩, ⟨16, true, (54989/250000)⟩, ⟨678, true, (163397/1000000)⟩, ⟨236, true, (174849/1000000)⟩, ⟨679, true, (54417/500000)⟩, ⟨267, true, (112187/1000000)⟩, ⟨457, true, (111549/1000000)⟩, ⟨456, true, (23283/100000)⟩, ⟨269, false, (65601/200000)⟩, ⟨246, true, (157247/1000000)⟩, ⟨69, false, (45117/125000)⟩, ⟨169, true, (147287/1000000)⟩, ⟨135, false, (214467/250000)⟩, ⟨145, false, (118317/250000)⟩, ⟨134, false, (705471/1000000)⟩, ⟨13, true, (398383/1000000)⟩, ⟨468, true, (22227/100000)⟩, ⟨489, true, (215129/500000)⟩, ⟨469, true, (19191/50000)⟩, ⟨149, true, (144037/500000)⟩, ⟨139, true, (165633/500000)⟩, ⟨359, true, (51039/125000)⟩, ⟨124, true, (284619/500000)⟩, ⟨15, true, (398383/1000000)⟩, ⟨469, false, (12363/25000)⟩, ⟨467, true, (36801/200000)⟩, ⟨379, true, (33537/250000)⟩, ⟨689, true, (227523/1000000)⟩, ⟨234, true, (37847/200000)⟩, ⟨123, true, (80063/250000)⟩, ⟨146, true, (212907/1000000)⟩, ⟨578, true, (81683/500000)⟩, ⟨257, true, (23139/200000)⟩, ⟨56, true, (32197/200000)⟩, ⟨346, true, (208267/1000000)⟩, ⟨68, true, (23279/125000)⟩, ⟨36, true, (163351/1000000)⟩, ⟨356, true, (100647/500000)⟩, ⟨269, true, (54507/250000)⟩, ⟨126, true, (202119/1000000)⟩, ⟨129, true, (29599/250000)⟩, ⟨478, true, (122129/500000)⟩, ⟨345, true, (35533/250000)⟩, ⟨156, true, (64423/200000)⟩, ⟨138, true, (317761/1000000)⟩, ⟨137, true, (371311/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (45291/250000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨489, false, (41057870749/62500000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨14, false, (749827/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 33, 37, 40, 44, 46, 47, 48, 51, 52, 53, 54, 55, 56, 59, 61, 63, 64, 65, 66, 69, 73, 78, 79, 80, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 47, 78, 41, 50, 17], ⟨456, false, (89789/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 73, 50, 52, 92, 90, 89], ⟨27, true, (129807/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [18, 74, 51, 53, 21, 29], ⟨17, true, (10781/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [19, 75, 52, 54, 53, 21], ⟨347, false, (45609/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,6, true⟩, [32, 12, 77, 33, 89, 18], ⟨67, false, (48289/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, true⟩, [33, 13, 78, 34, 7, 61], ⟨247, false, (570007/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [34, 14, 79, 35, 32, 49, 50], ⟨127, true, (116681/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [60, 75, 80, 52, 45, 10, 84], ⟨367, true, (28769/250000)⟩⟩]
def state69 : List Endpoint := [⟨367, true, (28769/250000)⟩, ⟨127, true, (116681/500000)⟩, ⟨247, false, (570007/1000000)⟩, ⟨67, false, (48289/250000)⟩, ⟨347, false, (45609/100000)⟩, ⟨17, true, (10781/50000)⟩, ⟨27, true, (129807/1000000)⟩, ⟨456, false, (89789/250000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [60, 76, 78, 43, 87, 56, 32], ⟨137, true, (373319/1000000)⟩⟩, ⟨.polynomial 128, [49, 10, 1], ⟨37, true, (214519/500000)⟩⟩, ⟨.polynomial 0, [95, 47, 21], ⟨45, true, (97363/200000)⟩⟩, ⟨.polynomial 1, [96, 16, 45], ⟨14, true, (525863/1000000)⟩⟩, ⟨.polynomial 129, [97, 13, 41], ⟨47, true, (13363/31250)⟩⟩, ⟨.polynomial 2, [98, 17, 35], ⟨49, true, (73099/100000)⟩⟩, ⟨.polynomial 2, [79, 99, 18], ⟨469, false, (245293/500000)⟩⟩, ⟨.polynomial 130, [80, 2, 88], ⟨79, false, (15857/50000)⟩⟩]
def state70 : List Endpoint := [⟨79, false, (15857/50000)⟩, ⟨469, false, (245293/500000)⟩, ⟨49, true, (73099/100000)⟩, ⟨47, true, (13363/31250)⟩, ⟨14, true, (525863/1000000)⟩, ⟨45, true, (97363/200000)⟩, ⟨37, true, (214519/500000)⟩, ⟨137, true, (373319/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 75, [100, 13, 88], ⟨15, true, (20081/50000)⟩⟩, ⟨.polynomial 115, [18, 56, 23], ⟨78, true, (6253/12500)⟩⟩, ⟨.polynomial 76, [25, 27, 10], ⟨237, true, (6283/15625)⟩⟩, ⟨.polynomial 78, [32, 100, 30], ⟨245, true, (483077/1000000)⟩⟩, ⟨.polynomial 79, [33, 29, 49], ⟨247, true, (453439/1000000)⟩⟩, ⟨.polynomial 3, [34, 63, 43], ⟨249, true, (151819/200000)⟩⟩, ⟨.polynomial 81, [58, 15, 94], ⟨125, true, (442057/1000000)⟩⟩, ⟨.polynomial 85, [101, 26, 92], ⟨138, true, (319673/1000000)⟩⟩]
def state71 : List Endpoint := [⟨138, true, (319673/1000000)⟩, ⟨125, true, (442057/1000000)⟩, ⟨249, true, (151819/200000)⟩, ⟨247, true, (453439/1000000)⟩, ⟨245, true, (483077/1000000)⟩, ⟨237, true, (6283/15625)⟩, ⟨78, true, (6253/12500)⟩, ⟨15, true, (20081/50000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 86, [102, 101, 39], ⟨139, true, (333287/1000000)⟩⟩, ⟨.polynomial 116, [35, 99, 97], ⟨145, true, (297549/1000000)⟩⟩, ⟨.polynomial 152, [55, 99, 34], ⟨469, true, (385839/1000000)⟩⟩, ⟨.polynomial 89, [98, 97, 35], ⟨569, true, (147417/500000)⟩⟩, ⟨.polynomial 5, [118, 111, 116, 14, 94], ⟨29, true, (55393/500000)⟩⟩, ⟨.polynomial 7, [75, 5, 109, 108, 47], ⟨358, true, (38973/250000)⟩⟩, ⟨.polynomial 153, [117, 75, 17, 110, 26], ⟨48, true, (49451/200000)⟩⟩, ⟨.polynomial 118, [19, 52, 0, 54, 96], ⟨148, true, (355097/1000000)⟩⟩]
def state72 : List Endpoint := [⟨148, true, (355097/1000000)⟩, ⟨48, true, (49451/200000)⟩, ⟨358, true, (38973/250000)⟩, ⟨29, true, (55393/500000)⟩, ⟨569, true, (147417/500000)⟩, ⟨469, true, (385839/1000000)⟩, ⟨145, true, (297549/1000000)⟩, ⟨139, true, (333287/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨148, true, (355097/1000000)⟩, ⟨48, true, (49451/200000)⟩, ⟨358, true, (38973/250000)⟩, ⟨29, true, (55393/500000)⟩, ⟨569, true, (147417/500000)⟩, ⟨469, true, (385839/1000000)⟩, ⟨145, true, (297549/1000000)⟩, ⟨139, true, (333287/1000000)⟩, ⟨138, true, (319673/1000000)⟩, ⟨125, true, (442057/1000000)⟩, ⟨249, true, (151819/200000)⟩, ⟨247, true, (453439/1000000)⟩, ⟨245, true, (483077/1000000)⟩, ⟨237, true, (6283/15625)⟩, ⟨78, true, (6253/12500)⟩, ⟨15, true, (20081/50000)⟩, ⟨79, false, (15857/50000)⟩, ⟨469, false, (245293/500000)⟩, ⟨49, true, (73099/100000)⟩, ⟨47, true, (13363/31250)⟩, ⟨14, true, (525863/1000000)⟩, ⟨45, true, (97363/200000)⟩, ⟨37, true, (214519/500000)⟩, ⟨137, true, (373319/1000000)⟩, ⟨247, false, (570007/1000000)⟩, ⟨67, false, (48289/250000)⟩, ⟨347, false, (45609/100000)⟩, ⟨27, true, (129807/1000000)⟩, ⟨456, false, (89789/250000)⟩, ⟨26, true, (102219/1000000)⟩, ⟨67, true, (150611/1000000)⟩, ⟨368, true, (133673/1000000)⟩, ⟨16, true, (54989/250000)⟩, ⟨236, true, (174849/1000000)⟩, ⟨679, true, (54417/500000)⟩, ⟨267, true, (112187/1000000)⟩, ⟨269, false, (65601/200000)⟩, ⟨69, false, (45117/125000)⟩, ⟨135, false, (214467/250000)⟩, ⟨134, false, (705471/1000000)⟩, ⟨13, true, (398383/1000000)⟩, ⟨468, true, (22227/100000)⟩, ⟨489, true, (215129/500000)⟩, ⟨149, true, (144037/500000)⟩, ⟨359, true, (51039/125000)⟩, ⟨379, true, (33537/250000)⟩, ⟨689, true, (227523/1000000)⟩, ⟨234, true, (37847/200000)⟩, ⟨123, true, (80063/250000)⟩, ⟨269, true, (54507/250000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (45291/250000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨289, false, (35039/40000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨58, false, (174983067467/200000000000)⟩, ⟨15, false, (650450178209/1000000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (573080321459/1000000000000)⟩, ⟨34, true, (933981749/3125000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 30, 31, 32, 33, 35, 37, 39, 40, 41, 44, 46, 48, 50, 51, 52, 53, 55, 57, 62, 63, 64, 65, 74, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 91, [47, 74, 12, 78, 50], ⟨248, true, (20433/100000)⟩⟩, ⟨.polynomial 119, [85, 75, 22, 3, 63], ⟨345, true, (18457/125000)⟩⟩, ⟨.polynomial 92, [23, 72, 84, 8, 65], ⟨457, true, (56073/500000)⟩⟩, ⟨.polynomial 93, [43, 73, 18, 26, 41], ⟨17, true, (217961/1000000)⟩⟩, ⟨.polynomial 142, [33, 9, 87, 53, 41], ⟨246, true, (165449/1000000)⟩⟩, ⟨.polynomial 15, [0, 9, 84, 10, 33], ⟨269, true, (235727/1000000)⟩⟩, ⟨.polynomial 15, [1, 10, 85, 11, 42], ⟨456, true, (51623/200000)⟩⟩, ⟨.polynomial 133, [29, 78, 26, 52, 33], ⟨79, true, (26657/125000)⟩⟩]
def state73 : List Endpoint := [⟨79, true, (26657/125000)⟩, ⟨456, true, (51623/200000)⟩, ⟨269, true, (235727/1000000)⟩, ⟨246, true, (165449/1000000)⟩, ⟨17, true, (217961/1000000)⟩, ⟨457, true, (56073/500000)⟩, ⟨345, true, (18457/125000)⟩, ⟨248, true, (20433/100000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 133, [30, 79, 27, 53, 24], ⟨347, true, (76673/250000)⟩⟩, ⟨.polynomial 154, [28, 43, 39, 80, 25], ⟨467, true, (2983/15625)⟩⟩, ⟨.polynomial 134, [29, 76, 24, 81, 26], ⟨478, true, (272089/1000000)⟩⟩, ⟨.polynomial 135, [24, 82, 22, 56, 37], ⟨279, true, (215361/1000000)⟩⟩, ⟨.polynomial 120, [35, 83, 57, 84, 38], ⟨179, true, (25869/250000)⟩⟩, ⟨.polynomial 22, [17, 98, 88, 34, 57, 96, 77], ⟨356, true, (25569/125000)⟩⟩, ⟨.polynomial 155, [93, 6, 18, 41, 8, 96, 39], ⟨259, true, (51789/125000)⟩⟩, ⟨.polynomial 31, [91, 0, 90, 24, 22, 94, 73], ⟨169, true, (74409/500000)⟩⟩]
def state74 : List Endpoint := [⟨169, true, (74409/500000)⟩, ⟨259, true, (51789/125000)⟩, ⟨356, true, (25569/125000)⟩, ⟨179, true, (25869/250000)⟩, ⟨279, true, (215361/1000000)⟩, ⟨478, true, (272089/1000000)⟩, ⟨467, true, (2983/15625)⟩, ⟨347, true, (76673/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 156, [22, 45, 31, 11, 36, 95, 81], ⟨126, true, (105629/500000)⟩⟩, ⟨.polynomial 143, [100, 5, 22, 44, 35, 52, 41], ⟨69, true, (427/1600)⟩⟩, ⟨.polynomial 122, [101, 26, 59, 58, 19, 94, 57], ⟨68, true, (200253/1000000)⟩⟩, ⟨.polynomial 144, [20, 26, 61, 59, 37, 27, 58], ⟨89, true, (86377/125000)⟩⟩, ⟨.polynomial 144, [21, 27, 62, 60, 38, 28, 79], ⟨134, true, (557189/1000000)⟩⟩, ⟨.polynomial 145, [16, 29, 62, 69, 20, 97, 60], ⟨268, true, (202807/1000000)⟩⟩, ⟨.polynomial 146, [21, 97, 64, 55, 32, 53, 75], ⟨346, true, (55853/250000)⟩⟩, ⟨.polynomial 101, [110, 28, 102, 41, 52, 96, 78], ⟨56, true, (1043/6250)⟩⟩]
def state75 : List Endpoint := [⟨56, true, (1043/6250)⟩, ⟨346, true, (55853/250000)⟩, ⟨268, true, (202807/1000000)⟩, ⟨134, true, (557189/1000000)⟩, ⟨89, true, (86377/125000)⟩, ⟨68, true, (200253/1000000)⟩, ⟨69, true, (427/1600)⟩, ⟨126, true, (105629/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨56, true, (1043/6250)⟩, ⟨346, true, (55853/250000)⟩, ⟨268, true, (202807/1000000)⟩, ⟨134, true, (557189/1000000)⟩, ⟨89, true, (86377/125000)⟩, ⟨68, true, (200253/1000000)⟩, ⟨69, true, (427/1600)⟩, ⟨126, true, (105629/500000)⟩, ⟨169, true, (74409/500000)⟩, ⟨356, true, (25569/125000)⟩, ⟨179, true, (25869/250000)⟩, ⟨279, true, (215361/1000000)⟩, ⟨478, true, (272089/1000000)⟩, ⟨467, true, (2983/15625)⟩, ⟨347, true, (76673/250000)⟩, ⟨456, true, (51623/200000)⟩, ⟨269, true, (235727/1000000)⟩, ⟨246, true, (165449/1000000)⟩, ⟨17, true, (217961/1000000)⟩, ⟨457, true, (56073/500000)⟩, ⟨345, true, (18457/125000)⟩, ⟨148, true, (355097/1000000)⟩, ⟨48, true, (49451/200000)⟩, ⟨29, true, (55393/500000)⟩, ⟨469, true, (385839/1000000)⟩, ⟨145, true, (297549/1000000)⟩, ⟨138, true, (319673/1000000)⟩, ⟨469, false, (245293/500000)⟩, ⟨49, true, (73099/100000)⟩, ⟨47, true, (13363/31250)⟩, ⟨14, true, (525863/1000000)⟩, ⟨45, true, (97363/200000)⟩, ⟨137, true, (373319/1000000)⟩, ⟨27, true, (129807/1000000)⟩, ⟨456, false, (89789/250000)⟩, ⟨26, true, (102219/1000000)⟩, ⟨67, true, (150611/1000000)⟩, ⟨368, true, (133673/1000000)⟩, ⟨16, true, (54989/250000)⟩, ⟨679, true, (54417/500000)⟩, ⟨267, true, (112187/1000000)⟩, ⟨134, false, (705471/1000000)⟩, ⟨468, true, (22227/100000)⟩, ⟨489, true, (215129/500000)⟩, ⟨149, true, (144037/500000)⟩, ⟨689, true, (227523/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (45291/250000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 27, 29, 30, 32, 41, 42, 43, 44, 45, 47, 51, 52, 53, 54, 55, 56, 58, 59, 63, 65, 66, 67, 70, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 88, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 110, 111, 112, 113] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 157, [42, 60, 45, 19, 43, 61, 27], ⟨578, true, (17571/100000)⟩⟩, ⟨.polynomial 103, [23, 9, 44, 39, 29, 60, 55], ⟨146, true, (113963/500000)⟩⟩, ⟨.polynomial 158, [32, 41, 46, 38, 74, 15, 59], ⟨167, true, (70649/500000)⟩⟩, ⟨.polynomial 104, [23, 62, 28, 40, 71, 45, 44], ⟨568, true, (589/2000)⟩⟩, ⟨.polynomial 147, [68, 41, 36, 46, 18, 63, 45], ⟨678, true, (21959/125000)⟩⟩, ⟨.polynomial 105, [26, 71, 31, 29, 74, 13, 46], ⟨689, true, (120633/500000)⟩⟩, ⟨.polynomial 159, [37, 45, 6, 69, 80, 66, 40], ⟨79, true, (214811/1000000)⟩⟩, ⟨.polynomial 138, [81, 65, 43, 50, 36, 1, 61], ⟨467, true, (201871/1000000)⟩⟩]
def state76 : List Endpoint := [⟨467, true, (201871/1000000)⟩, ⟨79, true, (214811/1000000)⟩, ⟨689, true, (120633/500000)⟩, ⟨678, true, (21959/125000)⟩, ⟨568, true, (589/2000)⟩, ⟨167, true, (70649/500000)⟩, ⟨146, true, (113963/500000)⟩, ⟨578, true, (17571/100000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 47, [82, 8, 23], ⟨45, true, (103599/200000)⟩⟩, ⟨.polynomial 48, [83, 47, 7], ⟨14, true, (270441/500000)⟩⟩, ⟨.polynomial 107, [84, 46, 2], ⟨47, true, (222741/500000)⟩⟩, ⟨.polynomial 150, [68, 4, 74], ⟨47, false, (105989/200000)⟩⟩, ⟨.polynomial 150, [1, 5, 75], ⟨49, true, (753293/1000000)⟩⟩, ⟨.polynomial 160, [70, 17, 56], ⟨48, true, (141759/500000)⟩⟩, ⟨.polynomial 50, [87, 32, 76], ⟨15, true, (403961/1000000)⟩⟩, ⟨.polynomial 139, [51, 20, 10], ⟨78, true, (65817/125000)⟩⟩]
def state77 : List Endpoint := [⟨78, true, (65817/125000)⟩, ⟨15, true, (403961/1000000)⟩, ⟨48, true, (141759/500000)⟩, ⟨49, true, (753293/1000000)⟩, ⟨47, false, (105989/200000)⟩, ⟨47, true, (222741/500000)⟩, ⟨14, true, (270441/500000)⟩, ⟨45, true, (103599/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 57, [33, 56, 8], ⟨247, true, (479507/1000000)⟩⟩, ⟨.polynomial 151, [67, 28, 80], ⟨247, false, (283807/500000)⟩⟩, ⟨.polynomial 151, [1, 29, 81], ⟨249, true, (196967/250000)⟩⟩, ⟨.polynomial 63, [86, 85, 27], ⟨139, true, (167409/500000)⟩⟩, ⟨.polynomial 112, [39, 84, 82], ⟨145, true, (149073/500000)⟩⟩, ⟨.polynomial 127, [85, 84, 31], ⟨149, true, (72369/250000)⟩⟩, ⟨.polynomial 64, [14, 85, 61], ⟨469, true, (80741/200000)⟩⟩, ⟨.polynomial 65, [35, 86, 81], ⟨489, true, (458089/1000000)⟩⟩]
def state78 : List Endpoint := [⟨489, true, (458089/1000000)⟩, ⟨469, true, (80741/200000)⟩, ⟨149, true, (72369/250000)⟩, ⟨145, true, (149073/500000)⟩, ⟨139, true, (167409/500000)⟩, ⟨249, true, (196967/250000)⟩, ⟨247, false, (283807/500000)⟩, ⟨247, true, (479507/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨489, true, (458089/1000000)⟩, ⟨469, true, (80741/200000)⟩, ⟨149, true, (72369/250000)⟩, ⟨145, true, (149073/500000)⟩, ⟨139, true, (167409/500000)⟩, ⟨249, true, (196967/250000)⟩, ⟨247, false, (283807/500000)⟩, ⟨78, true, (65817/125000)⟩, ⟨15, true, (403961/1000000)⟩, ⟨48, true, (141759/500000)⟩, ⟨49, true, (753293/1000000)⟩, ⟨47, false, (105989/200000)⟩, ⟨47, true, (222741/500000)⟩, ⟨14, true, (270441/500000)⟩, ⟨45, true, (103599/200000)⟩, ⟨467, true, (201871/1000000)⟩, ⟨79, true, (214811/1000000)⟩, ⟨689, true, (120633/500000)⟩, ⟨568, true, (589/2000)⟩, ⟨167, true, (70649/500000)⟩, ⟨146, true, (113963/500000)⟩, ⟨578, true, (17571/100000)⟩, ⟨346, true, (55853/250000)⟩, ⟨268, true, (202807/1000000)⟩, ⟨134, true, (557189/1000000)⟩, ⟨68, true, (200253/1000000)⟩, ⟨69, true, (427/1600)⟩, ⟨126, true, (105629/500000)⟩, ⟨356, true, (25569/125000)⟩, ⟨179, true, (25869/250000)⟩, ⟨269, true, (235727/1000000)⟩, ⟨345, true, (18457/125000)⟩, ⟨29, true, (55393/500000)⟩, ⟨138, true, (319673/1000000)⟩, ⟨137, true, (373319/1000000)⟩, ⟨27, true, (129807/1000000)⟩, ⟨26, true, (102219/1000000)⟩, ⟨67, true, (150611/1000000)⟩, ⟨16, true, (54989/250000)⟩, ⟨345, false, (153/500)⟩, ⟨357, true, (45291/250000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨258, false, (51372639237/62500000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨124, false, (868947917/1000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨18, false, (749827/1000000)⟩, ⟨59, false, (325222791831/500000000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (44509982817/250000000000)⟩, ⟨24, true, (324488819/2000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 34, 40, 44, 47, 50, 56, 57, 59, 60, 62, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 66, [55, 54, 19], ⟨156, true, (163649/500000)⟩⟩, ⟨.polynomial 72, [9], ⟨13, true, (403961/1000000)⟩⟩, ⟨.polynomial 73, [5], ⟨134, false, (350927/500000)⟩⟩, ⟨.polynomial 73, [27], ⟨145, false, (442811/1000000)⟩⟩, ⟨.polynomial 74, [35], ⟨135, false, (106543/125000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 1,9, true⟩, [16, 20, 42, 71, 69, 7, 34], ⟨169, true, (150677/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,9, false⟩, [56, 7, 32, 72, 56], ⟨69, false, (341051/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,4, false⟩, [57, 8, 33, 73, 76, 12], ⟨246, true, (33129/200000)⟩⟩]
def state79 : List Endpoint := [⟨246, true, (33129/200000)⟩, ⟨69, false, (341051/1000000)⟩, ⟨169, true, (150677/1000000)⟩, ⟨135, false, (106543/125000)⟩, ⟨145, false, (442811/1000000)⟩, ⟨134, false, (350927/500000)⟩, ⟨13, true, (403961/1000000)⟩, ⟨156, true, (163649/500000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 2,9, false⟩, [58, 9, 34, 74, 40, 51], ⟨269, false, (37903/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 4,5, false⟩, [59, 10, 35, 75, 23, 66], ⟨456, true, (259939/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 4,8, true⟩, [60, 66, 26, 22, 19, 10], ⟨478, true, (55013/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [60, 64, 27, 76, 47, 73, 41], ⟨267, true, (4589/40000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [60, 64, 37, 50, 28, 41, 63], ⟨679, true, (22181/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [58, 3, 75, 5, 80, 26, 21], ⟨16, true, (228017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 34, 41, 6, 77, 75, 47], ⟨368, true, (13621/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [21, 30, 3, 7, 47, 25, 31], ⟨69, true, (54201/200000)⟩⟩]
def state80 : List Endpoint := [⟨69, true, (54201/200000)⟩, ⟨368, true, (13621/100000)⟩, ⟨16, true, (228017/1000000)⟩, ⟨679, true, (22181/200000)⟩, ⟨267, true, (4589/40000)⟩, ⟨478, true, (55013/200000)⟩, ⟨456, true, (259939/1000000)⟩, ⟨269, false, (37903/125000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,4, true⟩, [59, 17, 46, 8, 85, 66], ⟨46, false, (3029/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [60, 18, 47, 9, 60], ⟨246, false, (236543/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [61, 19, 48, 10, 61], ⟨469, false, (474603/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [61, 37, 42, 81, 54, 84, 26], ⟨67, true, (155239/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [17, 40, 79, 42, 59, 16], ⟨456, false, (339707/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [16, 20, 80, 49, 91, 89, 88], ⟨26, true, (51139/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 77, 56, 62, 92, 90, 89], ⟨27, true, (65123/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,4, true⟩, [4, 10, 79, 38, 6, 73], ⟨47, false, (253753/500000)⟩⟩]
def state81 : List Endpoint := [⟨47, false, (253753/500000)⟩, ⟨27, true, (65123/500000)⟩, ⟨26, true, (51139/500000)⟩, ⟨456, false, (339707/1000000)⟩, ⟨67, true, (155239/1000000)⟩, ⟨469, false, (474603/1000000)⟩, ⟨246, false, (236543/1000000)⟩, ⟨46, false, (3029/20000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨47, false, (253753/500000)⟩, ⟨27, true, (65123/500000)⟩, ⟨26, true, (51139/500000)⟩, ⟨456, false, (339707/1000000)⟩, ⟨67, true, (155239/1000000)⟩, ⟨469, false, (474603/1000000)⟩, ⟨246, false, (236543/1000000)⟩, ⟨69, true, (54201/200000)⟩, ⟨368, true, (13621/100000)⟩, ⟨16, true, (228017/1000000)⟩, ⟨679, true, (22181/200000)⟩, ⟨267, true, (4589/40000)⟩, ⟨478, true, (55013/200000)⟩, ⟨269, false, (37903/125000)⟩, ⟨246, true, (33129/200000)⟩, ⟨69, false, (341051/1000000)⟩, ⟨169, true, (150677/1000000)⟩, ⟨135, false, (106543/125000)⟩, ⟨134, false, (350927/500000)⟩, ⟨13, true, (403961/1000000)⟩, ⟨156, true, (163649/500000)⟩, ⟨149, true, (72369/250000)⟩, ⟨139, true, (167409/500000)⟩, ⟨249, true, (196967/250000)⟩, ⟨48, true, (141759/500000)⟩, ⟨49, true, (753293/1000000)⟩, ⟨14, true, (270441/500000)⟩, ⟨467, true, (201871/1000000)⟩, ⟨689, true, (120633/500000)⟩, ⟨146, true, (113963/500000)⟩, ⟨578, true, (17571/100000)⟩, ⟨68, true, (200253/1000000)⟩, ⟨269, true, (235727/1000000)⟩, ⟨138, true, (319673/1000000)⟩, ⟨589, false, (33475085741/50000000000)⟩, ⟨249, false, (35039/40000)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨49, false, (1675511181/2000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 26, 28, 29, 33, 34, 37, 39, 41, 44, 45, 49, 54, 57, 65, 67, 70, 71, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [5, 10, 44, 27, 26, 9, 50], ⟨17, true, (224117/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,6, true⟩, [6, 11, 45, 28, 53, 16], ⟨67, false, (172793/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,9, true⟩, [7, 12, 46, 29, 27, 9], ⟨79, true, (229133/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, true⟩, [8, 13, 47, 30, 9, 38], ⟨247, false, (545979/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [9, 14, 48, 31, 27, 36], ⟨279, true, (2303/10000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [39, 44, 46, 35, 52, 38, 27], ⟨137, true, (75129/200000)⟩⟩, ⟨.polynomial 1, [58, 15, 35], ⟨14, true, (548943/1000000)⟩⟩, ⟨.polynomial 129, [59, 11, 34], ⟨47, true, (45011/100000)⟩⟩]
def state82 : List Endpoint := [⟨47, true, (45011/100000)⟩, ⟨14, true, (548943/1000000)⟩, ⟨137, true, (75129/200000)⟩, ⟨279, true, (2303/10000)⟩, ⟨247, false, (545979/1000000)⟩, ⟨79, true, (229133/1000000)⟩, ⟨67, false, (172793/1000000)⟩, ⟨17, true, (224117/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 129, [8, 60, 12], ⟨467, false, (259267/1000000)⟩⟩, ⟨.polynomial 130, [1, 6, 53], ⟨49, true, (772243/1000000)⟩⟩, ⟨.polynomial 130, [48, 2, 54], ⟨79, false, (147323/500000)⟩⟩, ⟨.polynomial 75, [62, 10, 54], ⟨15, true, (410117/1000000)⟩⟩, ⟨.polynomial 161, [43, 19, 40], ⟨89, true, (178131/250000)⟩⟩, ⟨.polynomial 79, [27, 24, 40], ⟨247, true, (482241/1000000)⟩⟩, ⟨.polynomial 80, [0, 9, 58], ⟨249, true, (805541/1000000)⟩⟩, ⟨.polynomial 85, [61, 23, 55], ⟨138, true, (32221/100000)⟩⟩]
def state83 : List Endpoint := [⟨138, true, (32221/100000)⟩, ⟨249, true, (805541/1000000)⟩, ⟨247, true, (482241/1000000)⟩, ⟨89, true, (178131/250000)⟩, ⟨15, true, (410117/1000000)⟩, ⟨79, false, (147323/500000)⟩, ⟨49, true, (772243/1000000)⟩, ⟨467, false, (259267/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 86, [62, 61, 32], ⟨139, true, (336677/1000000)⟩⟩, ⟨.polynomial 152, [44, 61, 27], ⟨469, true, (25361/62500)⟩⟩, ⟨.polynomial 87, [30, 62, 57], ⟨489, true, (92213/200000)⟩⟩, ⟨.polynomial 89, [61, 60, 29], ⟨569, true, (59381/200000)⟩⟩, ⟨.polynomial 162, [34, 15, 5, 31, 16], ⟨269, true, (7473/31250)⟩⟩, ⟨.polynomial 118, [14, 2, 45, 42, 59], ⟨148, true, (5001/12500)⟩⟩, ⟨.polynomial 93, [41, 65, 10, 16, 39], ⟨17, true, (224823/1000000)⟩⟩, ⟨.polynomial 142, [25, 5, 75, 2, 38], ⟨246, true, (186897/1000000)⟩⟩]
def state84 : List Endpoint := [⟨246, true, (186897/1000000)⟩, ⟨17, true, (224823/1000000)⟩, ⟨148, true, (5001/12500)⟩, ⟨269, true, (7473/31250)⟩, ⟨569, true, (59381/200000)⟩, ⟨489, true, (92213/200000)⟩, ⟨469, true, (25361/62500)⟩, ⟨139, true, (336677/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨246, true, (186897/1000000)⟩, ⟨17, true, (224823/1000000)⟩, ⟨148, true, (5001/12500)⟩, ⟨569, true, (59381/200000)⟩, ⟨469, true, (25361/62500)⟩, ⟨139, true, (336677/1000000)⟩, ⟨138, true, (32221/100000)⟩, ⟨89, true, (178131/250000)⟩, ⟨79, false, (147323/500000)⟩, ⟨49, true, (772243/1000000)⟩, ⟨467, false, (259267/1000000)⟩, ⟨47, true, (45011/100000)⟩, ⟨67, false, (172793/1000000)⟩, ⟨27, true, (65123/500000)⟩, ⟨456, false, (339707/1000000)⟩, ⟨67, true, (155239/1000000)⟩, ⟨679, true, (22181/200000)⟩, ⟨267, true, (4589/40000)⟩, ⟨269, false, (37903/125000)⟩, ⟨134, false, (350927/500000)⟩, ⟨156, true, (163649/500000)⟩, ⟨146, true, (113963/500000)⟩, ⟨249, false, (35039/40000)⟩, ⟨235, false, (371721/500000)⟩, ⟨89, false, (1399861233/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 4, 6, 7, 8, 11, 13, 14, 15, 16, 22, 25, 27, 28, 34, 35, 37, 42, 44, 53, 59, 60, 61, 63, 65, 68, 69, 70, 72, 73, 75, 76] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 163, [0, 20, 31, 21, 14], ⟨126, true, (60617/250000)⟩⟩, ⟨.polynomial 15, [1, 4, 32, 5, 15], ⟨269, true, (54887/200000)⟩⟩, ⟨.polynomial 15, [2, 5, 33, 6, 20], ⟨456, true, (61491/200000)⟩⟩, ⟨.polynomial 154, [14, 19, 18, 30, 13], ⟨79, true, (9929/40000)⟩⟩, ⟨.polynomial 164, [13, 29, 11, 31, 12], ⟨489, true, (468641/1000000)⟩⟩, ⟨.polynomial 165, [2, 18, 36, 16, 5, 37, 17], ⟨245, true, (574597/1000000)⟩⟩, ⟨.polynomial 166, [26, 19, 5, 38, 37, 7, 18], ⟨125, true, (49821/100000)⟩⟩, ⟨.polynomial 155, [38, 3, 10, 20, 5, 39, 19], ⟨259, true, (505101/1000000)⟩⟩]
def state85 : List Endpoint := [⟨259, true, (505101/1000000)⟩, ⟨125, true, (49821/100000)⟩, ⟨245, true, (574597/1000000)⟩, ⟨489, true, (468641/1000000)⟩, ⟨79, true, (9929/40000)⟩, ⟨456, true, (61491/200000)⟩, ⟨269, true, (54887/200000)⟩, ⟨126, true, (60617/250000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 31, [37, 0, 36, 1, 13, 39, 31], ⟨169, true, (20953/125000)⟩⟩, ⟨.polynomial 105, [11, 37, 15, 13, 39, 0, 28], ⟨689, true, (261509/1000000)⟩⟩, ⟨.polynomial 167, [4, 26, 41, 37, 10, 36, 24], ⟨279, true, (33027/125000)⟩⟩, ⟨.polynomial 138, [44, 36, 26, 6, 22, 1, 35], ⟨467, true, (113787/500000)⟩⟩, ⟨.polynomial 57, [12, 29, 0], ⟨247, true, (132299/250000)⟩⟩, ⟨.polynomial 151, [35, 2, 40], ⟨247, false, (518759/1000000)⟩⟩]
def state86 : List Endpoint := [⟨247, false, (518759/1000000)⟩, ⟨247, true, (132299/250000)⟩, ⟨467, true, (113787/500000)⟩, ⟨279, true, (33027/125000)⟩, ⟨689, true, (261509/1000000)⟩, ⟨169, true, (20953/125000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS hHPR hQRS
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
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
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
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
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
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  exact false_of_endpoints (index := areaIndex (2,4,7))
    (l := 1) (u := 0) (low := (132299/250000)) (high := (518759/1000000))
    hstate86 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmmppmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS hHPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS hHPR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmppmmmpm
