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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmpmmpmmmpm

/-! The scalar contradiction of the BC/FS route Rpmmpmmpmmmpmh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmpmmmpmh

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

def splitBox : Box := [((15753/125000),(16357/40000)), ((582613/2000000),(229137/500000)), ((15477/25000),(431103/500000)), ((242609/500000),(400471/500000)), ((15477/25000),(431103/500000)), ((295539/500000),(436981/500000)), ((366253/1000000),(67411/100000)), ((13689/62500),(268569/500000)), ((307849/1000000),(306877/500000)), ((154753/250000),(171191/200000)), ((198689/250000),1), ((63013/500000),(433059/1000000)), ((124339/1000000),(27133/62500)), ((104329/125000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (3,7,9) true, Bracket.fact (6,8,9) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((13963773581/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-51189562457/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((15257500909/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2532928351/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-2377430699/15625000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-180428035277/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-9975073687/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-76105685719/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((111017955237/2000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1101206113/7812500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-3420310467/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-8304738873/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-14162388593/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨349, false, (388589423011/500000000000)⟩, ⟨134, false, (1035945973/1250000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨124, false, (85269079937/100000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨123, false, (498944468819/1000000000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨25, false, (6234518931/10000000000)⟩, ⟨24, false, (294288099329/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (23320230373/62500000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (25305404999/250000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (12865595129/62500000000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨345, true, (68897/500000)⟩, ⟨289, true, (14194083421/50000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (485046204833/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13564127859/25000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (214935125323/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (126537795249/500000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨34, true, (4354922769/12500000000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨27, true, (91203485599/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (13353265833/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((13353265833/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (101236578089/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((101236578089/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (157963269907/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((157963269907/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (1421496219/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((1421496219/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (152294627979/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((152294627979/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (431103/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((431103/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (388589423011/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((388589423011/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (1035945973/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((1035945973/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (312400111433/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((312400111433/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (1491048180461/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((1491048180461/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (212460846881/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((212460846881/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (667385516889/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((667385516889/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (101411902323/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((101411902323/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (168484956677/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((168484956677/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (85269079937/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((85269079937/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (549651897877/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((549651897877/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (1141799/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((1141799/2000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (498944468819/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((498944468819/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (1141799/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((1141799/2000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (436987875661/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((436987875661/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (373969/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((373969/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (80609756149/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((80609756149/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (161219157807/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((161219157807/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (414657088617/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((414657088617/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (50516118633/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((50516118633/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (431103/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((431103/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (373462204751/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((373462204751/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (6234518931/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((6234518931/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (294288099329/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((294288099329/500000000000))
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
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (23320230373/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-23320230373/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (25305404999/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-25305404999/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (12865595129/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-12865595129/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (12495121821/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-12495121821/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (68897/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-68897/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (14194083421/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-14194083421/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (485046204833/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-485046204833/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (13564127859/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-13564127859/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (214935125323/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-214935125323/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (126537795249/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-126537795249/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (15477/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-15477/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (4354922769/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-4354922769/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (349713083541/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-349713083541/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (91203485599/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-91203485599/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (83153456891/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-83153456891/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,2,1,7⟩
def clause : Clause := [[(-1,[25, 157]), (1,[15, 257]), (-1,[57, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [[(-1,[36, 257]), (-1,[367, 25]), (1,[67, 235]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(1,[36, 258]), (-1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [[(1,[16, 258]), (-1,[168, 25]), (-1,[68, 125]), (-1,[18, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 6 0 5 1 7
def clause : Clause := [[(-1,[15, 367]), (-1,[157, 36]), (1,[17, 356]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 8 4 1 7 9
def clause : Clause := [[(-1,[147, 389]), (-1,[179, 348]), (-1,[479, 138]), (1,[149, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 8 3 1 6 9
def clause : Clause := [[(-1,[136, 489]), (-1,[169, 348]), (-1,[369, 148]), (1,[139, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (1,[257, 49]), (-1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 9 0 2 5 1
def clause : Clause := [[(-1,[25, 169]), (1,[125, 69]), (-1,[15, 269]), (-1,[12, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (9,1,0,2,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (5,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := earSupportTerms (4,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 1 0 4 5 8
def clause : Clause := [[(-1,[45, 138]), (-1,[458, 13]), (1,[58, 134]), (-1,[48, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 9 0 2 5 6
def clause : Clause := [[(-1,[25, 369]), (-1,[256, 39]), (1,[56, 239]), (-1,[26, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(-1,[57, 489]), (1,[578, 49]), (-1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(-1,[257, 489]), (1,[578, 249]), (-1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.supportPent (4,8,3,6,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C111

namespace C112
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨5,2,4,1,7⟩
def clause : Clause := [[(-1,[245, 157]), (1,[125, 457]), (-1,[257, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (-1,[468, 123]), (1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 1 7 0 2 4 9
def clause : Clause := [[(-1,[24, 179]), (-1,[249, 17]), (1,[49, 127]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨5,0,2,4,1⟩
def clause : Clause := [[(-1,[25, 145]), (1,[45, 125]), (-1,[15, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(-1,[247, 157]), (-1,[257, 147]), (1,[127, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 3 6 0 5 8 9
def clause : Clause := [[(-1,[58, 369]), (-1,[589, 36]), (1,[89, 356]), (-1,[59, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 8 9 2 4 6 7
def clause : Clause := [[(-1,[246, 789]), (1,[467, 289]), (-1,[267, 489]), (-1,[247, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (-1,[13, 346]), (1,[36, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (1,[167, 35]), (-1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 0 9 3 4 1 8
def clause : Clause := [[(1,[134, 89]), (-1,[148, 39]), (-1,[138, 49]), (-1,[348, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 3 1 0 4 8 9
def clause : Clause := [[(-1,[48, 139]), (-1,[489, 13]), (1,[89, 134]), (-1,[49, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 4 7 0 3 8 9
def clause : Clause := [[(-1,[38, 479]), (-1,[389, 47]), (1,[89, 347]), (-1,[39, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 4 7 3 1 8 9
def clause : Clause := [[(-1,[138, 479]), (1,[189, 347]), (-1,[389, 147]), (-1,[139, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.affine (0,2,3,9)
def clause : Clause := [[(-1,[23]), (-1,[39]), (1,[29]), (1,[239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(1,[468]), (-1,[489]), (1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨4,2,3,7,8⟩
def clause : Clause := [[(-1,[234, 478]), (-1,[247, 348]), (1,[248, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨5,0,4,1,6⟩
def clause : Clause := [[(1,[45, 156]), (-1,[15, 456]), (-1,[56, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨5,4,1,6,7⟩
def clause : Clause := [[(-1,[145, 567]), (-1,[456, 157]), (1,[457, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(-1,[246, 568]), (-1,[256, 468]), (1,[268, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨9,0,3,7,8⟩
def clause : Clause := [[(-1,[39, 789]), (-1,[79, 389]), (1,[89, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 4 6 0 1 8 9
def clause : Clause := [[(-1,[18, 469]), (-1,[189, 46]), (1,[89, 146]), (-1,[19, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 8 9 0 4 1 6
def clause : Clause := [[(-1,[14, 689]), (1,[146, 89]), (-1,[16, 489]), (-1,[46, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 8 9 0 1 6 7
def clause : Clause := [[(-1,[16, 789]), (1,[167, 89]), (-1,[67, 189]), (-1,[17, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C174

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,3) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C60.terms (by simpa [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C61.terms (by
      have h := p.upper_area.1
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have h := p.upper_area.2
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 4 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C64.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C65.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,6,9) false (by decide +kernel) (by decide +kernel),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel false (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 76, 67], ⟨356, false, (3849/10000)⟩⟩, ⟨.polynomial 1, [73, 68, 46], ⟨245, true, (287221/1000000)⟩⟩, ⟨.polynomial 2, [61, 49, 41], ⟨349, true, (391849/1000000)⟩⟩, ⟨.polynomial 3, [98, 86, 95, 91, 30], ⟨13, true, (66983/500000)⟩⟩, ⟨.polynomial 4, [98, 71, 97, 76, 19], ⟨26, true, (103483/1000000)⟩⟩, ⟨.polynomial 5, [80, 74, 79, 75, 13], ⟨234, true, (57931/500000)⟩⟩, ⟨.polynomial 6, [79, 73, 78, 74, 21], ⟨126, true, (173869/1000000)⟩⟩, ⟨.polynomial 7, [79, 73, 76, 74, 22], ⟨269, true, (164629/1000000)⟩⟩]
def state0 : List Endpoint := [⟨269, true, (164629/1000000)⟩, ⟨126, true, (173869/1000000)⟩, ⟨234, true, (57931/500000)⟩, ⟨26, true, (103483/1000000)⟩, ⟨13, true, (66983/500000)⟩, ⟨349, true, (391849/1000000)⟩, ⟨245, true, (287221/1000000)⟩, ⟨356, false, (3849/10000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [103, 64, 96, 83, 26], ⟨38, true, (57999/500000)⟩⟩, ⟨.polynomial 9, [70, 61, 67, 66, 16], ⟨358, true, (62133/500000)⟩⟩, ⟨.polynomial 10, [70, 58, 7, 64, 14], ⟨346, true, (136123/1000000)⟩⟩, ⟨.polynomial 11, [69, 62, 8, 63, 18], ⟨389, true, (163223/1000000)⟩⟩, ⟨.polynomial 12, [69, 60, 67, 66, 16], ⟨356, true, (74271/500000)⟩⟩, ⟨.polynomial 13, [7, 51, 82, 71, 19], ⟨248, true, (124639/1000000)⟩⟩, ⟨.polynomial 14, [87, 52, 0, 54, 27], ⟨148, true, (220969/1000000)⟩⟩, ⟨.polynomial 15, [108, 52, 97, 83, 37], ⟨257, true, (117917/1000000)⟩⟩]
def state1 : List Endpoint := [⟨257, true, (117917/1000000)⟩, ⟨148, true, (220969/1000000)⟩, ⟨248, true, (124639/1000000)⟩, ⟨356, true, (74271/500000)⟩, ⟨389, true, (163223/1000000)⟩, ⟨346, true, (136123/1000000)⟩, ⟨358, true, (62133/500000)⟩, ⟨38, true, (57999/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [104, 53, 98, 73, 38], ⟨357, true, (47341/250000)⟩⟩, ⟨.polynomial 17, [99, 53, 98, 54, 39], ⟨578, true, (57901/500000)⟩⟩, ⟨.polynomial 18, [108, 58, 97, 87, 41], ⟨129, true, (136651/1000000)⟩⟩, ⟨.polynomial 19, [88, 48, 81, 58, 21], ⟨279, true, (14393/100000)⟩⟩, ⟨.polynomial 20, [49, 105, 58, 102, 59, 101, 41], ⟨478, true, (5549/40000)⟩⟩, ⟨.polynomial 21, [108, 5, 71, 114, 107, 88, 39], ⟨67, true, (118841/1000000)⟩⟩, ⟨.polynomial 22, [71, 115, 100, 99, 13, 89, 33], ⟨36, true, (6337/62500)⟩⟩, ⟨.polynomial 23, [55, 116, 101, 91, 103, 90, 34], ⟨16, true, (152819/1000000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (152819/1000000)⟩, ⟨36, true, (6337/62500)⟩, ⟨67, true, (118841/1000000)⟩, ⟨478, true, (5549/40000)⟩, ⟨279, true, (14393/100000)⟩, ⟨129, true, (136651/1000000)⟩, ⟨578, true, (57901/500000)⟩, ⟨357, true, (47341/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [78, 8, 74, 92, 77, 91, 42], ⟨167, true, (17959/125000)⟩⟩, ⟨.polynomial 25, [79, 91, 73, 93, 76, 92, 43], ⟨169, true, (169913/1000000)⟩⟩, ⟨.polynomial 26, [109, 76, 63, 3, 108, 80, 25], ⟨17, true, (114381/1000000)⟩⟩, ⟨.polynomial 27, [68, 15, 58, 85, 66, 79, 30], ⟨378, true, (54713/500000)⟩⟩, ⟨.polynomial 28, [26, 76, 95, 25, 100, 83, 44], ⟨456, true, (15607/100000)⟩⟩, ⟨.polynomial 29, [101, 76, 94, 26, 100, 77, 45], ⟨467, true, (124431/1000000)⟩⟩, ⟨.polynomial 30, [84, 68, 4, 88, 78, 15, 34], ⟨468, true, (102267/1000000)⟩⟩, ⟨.polynomial 31, [124, 70, 113, 100, 122, 73, 54], ⟨257, true, (6779/50000)⟩⟩]
def state3 : List Endpoint := [⟨257, true, (6779/50000)⟩, ⟨468, true, (102267/1000000)⟩, ⟨467, true, (124431/1000000)⟩, ⟨456, true, (15607/100000)⟩, ⟨378, true, (54713/500000)⟩, ⟨17, true, (114381/1000000)⟩, ⟨169, true, (169913/1000000)⟩, ⟨167, true, (17959/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [4, 67, 61, 89, 20, 69, 33], ⟨379, true, (111/1000)⟩⟩, ⟨.polynomial 33, [126, 7, 116, 25, 125, 67, 45], ⟨69, true, (158257/1000000)⟩⟩, ⟨.polynomial 34, [70, 82, 86, 68, 24, 8, 39], ⟨689, true, (19377/125000)⟩⟩, ⟨.polynomial 35, [108, 64, 75, 98, 16, 14, 48], ⟨178, true, (437/2500)⟩⟩, ⟨.polynomial 36, [124, 67, 119, 3, 32, 69, 41], ⟨79, true, (14643/125000)⟩⟩, ⟨.polynomial 37, [94, 66, 89, 70, 27, 68, 38], ⟨379, true, (125999/1000000)⟩⟩, ⟨.polynomial 38, [33, 122, 110], ⟨24, true, (289483/1000000)⟩⟩, ⟨.polynomial 39, [16, 17, 89], ⟨37, true, (313233/1000000)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (313233/1000000)⟩, ⟨24, true, (289483/1000000)⟩, ⟨379, true, (125999/1000000)⟩, ⟨79, true, (14643/125000)⟩, ⟨178, true, (437/2500)⟩, ⟨689, true, (19377/125000)⟩, ⟨69, true, (158257/1000000)⟩, ⟨379, true, (111/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨37, true, (313233/1000000)⟩, ⟨24, true, (289483/1000000)⟩, ⟨379, true, (125999/1000000)⟩, ⟨79, true, (14643/125000)⟩, ⟨178, true, (437/2500)⟩, ⟨689, true, (19377/125000)⟩, ⟨69, true, (158257/1000000)⟩, ⟨257, true, (6779/50000)⟩, ⟨468, true, (102267/1000000)⟩, ⟨467, true, (124431/1000000)⟩, ⟨456, true, (15607/100000)⟩, ⟨17, true, (114381/1000000)⟩, ⟨169, true, (169913/1000000)⟩, ⟨167, true, (17959/125000)⟩, ⟨16, true, (152819/1000000)⟩, ⟨36, true, (6337/62500)⟩, ⟨478, true, (5549/40000)⟩, ⟨279, true, (14393/100000)⟩, ⟨578, true, (57901/500000)⟩, ⟨357, true, (47341/250000)⟩, ⟨148, true, (220969/1000000)⟩, ⟨356, true, (74271/500000)⟩, ⟨346, true, (136123/1000000)⟩, ⟨358, true, (62133/500000)⟩, ⟨38, true, (57999/500000)⟩, ⟨269, true, (164629/1000000)⟩, ⟨126, true, (173869/1000000)⟩, ⟨26, true, (103483/1000000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨349, false, (388589423011/500000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨124, false, (85269079937/100000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨123, false, (498944468819/1000000000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨24, false, (294288099329/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (485046204833/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13564127859/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (214935125323/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨34, true, (4354922769/12500000000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨27, true, (91203485599/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 22, 23, 25, 27, 29, 30, 31, 32, 33, 35, 40, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 77, 79, 80, 81, 82, 83, 84, 86, 88, 90, 92, 94, 97, 98, 100, 103, 104, 107, 108, 109, 112, 113, 115, 116, 118, 119, 121, 122, 124, 128, 129, 130, 131, 132, 133, 135] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [15, 6, 67], ⟨39, true, (352649/1000000)⟩⟩, ⟨.polynomial 41, [88, 84, 9], ⟨48, true, (288267/1000000)⟩⟩, ⟨.polynomial 42, [88, 13, 61], ⟨15, true, (300381/1000000)⟩⟩, ⟨.polynomial 43, [89, 6, 61], ⟨59, true, (37893/125000)⟩⟩, ⟨.polynomial 44, [18, 87, 61], ⟨18, true, (338819/1000000)⟩⟩, ⟨.polynomial 45, [87, 81, 26], ⟨235, true, (167271/500000)⟩⟩, ⟨.polynomial 46, [88, 31, 73], ⟨239, true, (350629/1000000)⟩⟩, ⟨.polynomial 47, [86, 83, 17], ⟨245, true, (34207/100000)⟩⟩]
def state5 : List Endpoint := [⟨245, true, (34207/100000)⟩, ⟨239, true, (350629/1000000)⟩, ⟨235, true, (167271/500000)⟩, ⟨18, true, (338819/1000000)⟩, ⟨59, true, (37893/125000)⟩, ⟨15, true, (300381/1000000)⟩, ⟨48, true, (288267/1000000)⟩, ⟨39, true, (352649/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [15, 25, 66], ⟨259, true, (37251/100000)⟩⟩, ⟨.polynomial 49, [84, 34, 14], ⟨289, true, (82529/200000)⟩⟩, ⟨.polynomial 50, [29, 12, 68], ⟨359, true, (408363/1000000)⟩⟩, ⟨.polynomial 51, [81, 79, 24], ⟨137, true, (41209/125000)⟩⟩, ⟨.polynomial 52, [82, 79, 24], ⟨139, true, (355913/1000000)⟩⟩, ⟨.polynomial 53, [22, 73, 68], ⟨469, true, (310431/1000000)⟩⟩, ⟨.polynomial 54, [30, 74, 68], ⟨489, true, (12989/40000)⟩⟩, ⟨.polynomial 55, [74, 33, 19], ⟨158, true, (191801/500000)⟩⟩]
def state6 : List Endpoint := [⟨158, true, (191801/500000)⟩, ⟨489, true, (12989/40000)⟩, ⟨469, true, (310431/1000000)⟩, ⟨139, true, (355913/1000000)⟩, ⟨137, true, (41209/125000)⟩, ⟨359, true, (408363/1000000)⟩, ⟨289, true, (82529/200000)⟩, ⟨259, true, (37251/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [3, 58], ⟨129, true, (15729/100000)⟩⟩, ⟨.polynomial 57, [3, 48], ⟨146, true, (172397/1000000)⟩⟩, ⟨.polynomial 58, [12, 59], ⟨234, true, (77397/500000)⟩⟩, ⟨.polynomial 59, [11, 63], ⟨345, true, (151173/1000000)⟩⟩, ⟨.polynomial 60, [17], ⟨13, true, (300381/1000000)⟩⟩, ⟨.polynomial 61, [87], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 62, [2], ⟨135, false, (848827/1000000)⟩⟩, ⟨.polynomial 62, [94], ⟨345, false, (153/500)⟩⟩]
def state7 : List Endpoint := [⟨345, false, (153/500)⟩, ⟨135, false, (848827/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (300381/1000000)⟩, ⟨345, true, (151173/1000000)⟩, ⟨234, true, (77397/500000)⟩, ⟨146, true, (172397/1000000)⟩, ⟨129, true, (15729/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [76, 46, 111, 39, 21, 95, 90], ⟨156, true, (41821/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [77, 47, 112, 40, 111, 44, 90], ⟨567, true, (52499/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [74, 85, 37, 112, 53, 102, 52], ⟨267, true, (53087/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [75, 86, 38, 113, 116, 7, 100], ⟨347, true, (57473/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [76, 87, 39, 114, 52, 51, 97], ⟨378, true, (140971/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [77, 88, 40, 115, 114, 13], ⟨578, true, (117313/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [77, 88, 33, 116, 31, 22, 108], ⟨247, true, (89343/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [78, 89, 34, 117, 29, 95, 16], ⟨478, true, (154577/1000000)⟩⟩]
def state8 : List Endpoint := [⟨478, true, (154577/1000000)⟩, ⟨247, true, (89343/250000)⟩, ⟨578, true, (117313/1000000)⟩, ⟨378, true, (140971/1000000)⟩, ⟨347, true, (57473/250000)⟩, ⟨267, true, (53087/500000)⟩, ⟨567, true, (52499/500000)⟩, ⟨156, true, (41821/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [77, 37, 38, 115, 126, 113, 25], ⟨236, true, (60207/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [77, 54, 109, 0, 124, 33, 119], ⟨67, true, (76069/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [78, 55, 110, 1, 124, 33, 30], ⟨69, true, (230877/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [77, 102, 60, 2, 109, 6, 89], ⟨678, true, (34283/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [77, 46, 112, 115, 114, 27], ⟨269, true, (180451/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [78, 47, 113, 116, 76, 100], ⟨469, false, (541617/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [78, 20, 64, 117, 119, 110, 107], ⟨368, true, (56643/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [78, 99, 56, 8, 78], ⟨279, false, (392053/1000000)⟩⟩]
def state9 : List Endpoint := [⟨279, false, (392053/1000000)⟩, ⟨368, true, (56643/500000)⟩, ⟨469, false, (541617/1000000)⟩, ⟨269, true, (180451/1000000)⟩, ⟨678, true, (34283/250000)⟩, ⟨69, true, (230877/1000000)⟩, ⟨67, true, (76069/500000)⟩, ⟨236, true, (60207/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨279, false, (392053/1000000)⟩, ⟨368, true, (56643/500000)⟩, ⟨469, false, (541617/1000000)⟩, ⟨269, true, (180451/1000000)⟩, ⟨678, true, (34283/250000)⟩, ⟨69, true, (230877/1000000)⟩, ⟨67, true, (76069/500000)⟩, ⟨236, true, (60207/500000)⟩, ⟨478, true, (154577/1000000)⟩, ⟨247, true, (89343/250000)⟩, ⟨578, true, (117313/1000000)⟩, ⟨347, true, (57473/250000)⟩, ⟨267, true, (53087/500000)⟩, ⟨567, true, (52499/500000)⟩, ⟨156, true, (41821/125000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (848827/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (300381/1000000)⟩, ⟨345, true, (151173/1000000)⟩, ⟨234, true, (77397/500000)⟩, ⟨129, true, (15729/100000)⟩, ⟨489, true, (12989/40000)⟩, ⟨139, true, (355913/1000000)⟩, ⟨137, true, (41209/125000)⟩, ⟨359, true, (408363/1000000)⟩, ⟨289, true, (82529/200000)⟩, ⟨245, true, (34207/100000)⟩, ⟨18, true, (338819/1000000)⟩, ⟨15, true, (300381/1000000)⟩, ⟨379, true, (125999/1000000)⟩, ⟨689, true, (19377/125000)⟩, ⟨257, true, (6779/50000)⟩, ⟨169, true, (169913/1000000)⟩, ⟨279, true, (14393/100000)⟩, ⟨357, true, (47341/250000)⟩, ⟨148, true, (220969/1000000)⟩, ⟨356, true, (74271/500000)⟩, ⟨358, true, (62133/500000)⟩, ⟨126, true, (173869/1000000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨349, false, (388589423011/500000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨124, false, (85269079937/100000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨123, false, (498944468819/1000000000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨24, false, (294288099329/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (485046204833/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13564127859/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 27, 28, 29, 30, 32, 35, 37, 42, 45, 47, 52, 57, 59, 60, 61, 63, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 123, 124, 126, 127, 128, 130, 132, 133, 134] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [46, 67, 83, 39, 86, 71, 22], ⟨469, true, (42679/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [47, 68, 84, 40, 35, 67, 66], ⟨679, true, (99353/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [18, 16, 81, 39, 100, 99, 98], ⟨26, true, (29813/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [19, 17, 82, 40, 97, 21], ⟨36, true, (120393/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [20, 73, 28, 39, 102, 101, 100], ⟨27, true, (93031/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [48, 38, 82, 84, 85, 30], ⟨356, true, (168291/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [49, 39, 83, 85, 87, 42, 28], ⟨468, true, (18489/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [49, 72, 77, 15, 93, 33], ⟨279, true, (81441/500000)⟩⟩]
def state10 : List Endpoint := [⟨279, true, (81441/500000)⟩, ⟨468, true, (18489/125000)⟩, ⟨356, true, (168291/1000000)⟩, ⟨27, true, (93031/500000)⟩, ⟨36, true, (120393/1000000)⟩, ⟨26, true, (29813/250000)⟩, ⟨679, true, (99353/1000000)⟩, ⟨469, true, (42679/125000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [48, 73, 76, 18, 37, 36, 99], ⟨17, true, (156127/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [49, 74, 77, 19, 89, 87, 32], ⟨137, true, (4379/12500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [50, 75, 78, 20, 4, 11, 87], ⟨367, true, (106313/1000000)⟩⟩, ⟨.polynomial 63, [97, 75], ⟨49, true, (94369/250000)⟩⟩, ⟨.polynomial 64, [24, 10], ⟨249, true, (712377/1000000)⟩⟩, ⟨.polynomial 65, [2, 26], ⟨135, true, (718161/1000000)⟩⟩, ⟨.polynomial 66, [11, 107, 101], ⟨24, true, (76313/250000)⟩⟩, ⟨.polynomial 67, [11, 21, 4], ⟨37, true, (94711/250000)⟩⟩]
def state11 : List Endpoint := [⟨37, true, (94711/250000)⟩, ⟨24, true, (76313/250000)⟩, ⟨135, true, (718161/1000000)⟩, ⟨249, true, (712377/1000000)⟩, ⟨49, true, (94369/250000)⟩, ⟨367, true, (106313/1000000)⟩, ⟨137, true, (4379/12500)⟩, ⟨17, true, (156127/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 68, [12, 21, 93], ⟨39, true, (44427/100000)⟩⟩, ⟨.polynomial 69, [110, 107, 10], ⟨48, true, (41739/125000)⟩⟩, ⟨.polynomial 70, [110, 9, 87], ⟨15, true, (342127/1000000)⟩⟩, ⟨.polynomial 71, [25, 109, 23], ⟨78, true, (38227/100000)⟩⟩, ⟨.polynomial 72, [52, 12, 88], ⟨259, true, (195731/500000)⟩⟩, ⟨.polynomial 73, [33, 104, 25], ⟨278, true, (168153/500000)⟩⟩, ⟨.polynomial 74, [105, 25, 53], ⟨289, true, (428467/1000000)⟩⟩, ⟨.polynomial 2, [34, 53, 93], ⟨349, true, (448891/1000000)⟩⟩]
def state12 : List Endpoint := [⟨349, true, (448891/1000000)⟩, ⟨289, true, (428467/1000000)⟩, ⟨278, true, (168153/500000)⟩, ⟨259, true, (195731/500000)⟩, ⟨78, true, (38227/100000)⟩, ⟨15, true, (342127/1000000)⟩, ⟨48, true, (41739/125000)⟩, ⟨39, true, (44427/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 75, [103, 25, 91], ⟨138, true, (149643/500000)⟩⟩, ⟨.polynomial 76, [33, 95, 90], ⟨489, true, (340577/1000000)⟩⟩, ⟨.polynomial 7, [113, 5, 13, 110, 78], ⟨269, true, (186767/1000000)⟩⟩, ⟨.polynomial 8, [125, 65, 121, 116, 82], ⟨38, true, (121091/1000000)⟩⟩, ⟨.polynomial 77, [122, 107, 46, 22, 44], ⟨36, true, (63691/500000)⟩⟩, ⟨.polynomial 9, [48, 4, 110, 15, 46], ⟨358, true, (31077/200000)⟩⟩, ⟨.polynomial 12, [16, 107, 55, 109, 73], ⟨356, true, (8599/50000)⟩⟩, ⟨.polynomial 13, [51, 5, 18, 112, 75], ⟨248, true, (153079/1000000)⟩⟩]
def state13 : List Endpoint := [⟨248, true, (153079/1000000)⟩, ⟨356, true, (8599/50000)⟩, ⟨358, true, (31077/200000)⟩, ⟨36, true, (63691/500000)⟩, ⟨38, true, (121091/1000000)⟩, ⟨269, true, (186767/1000000)⟩, ⟨489, true, (340577/1000000)⟩, ⟨138, true, (149643/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨248, true, (153079/1000000)⟩, ⟨356, true, (8599/50000)⟩, ⟨358, true, (31077/200000)⟩, ⟨36, true, (63691/500000)⟩, ⟨38, true, (121091/1000000)⟩, ⟨269, true, (186767/1000000)⟩, ⟨489, true, (340577/1000000)⟩, ⟨138, true, (149643/500000)⟩, ⟨349, true, (448891/1000000)⟩, ⟨289, true, (428467/1000000)⟩, ⟨278, true, (168153/500000)⟩, ⟨259, true, (195731/500000)⟩, ⟨78, true, (38227/100000)⟩, ⟨15, true, (342127/1000000)⟩, ⟨48, true, (41739/125000)⟩, ⟨39, true, (44427/100000)⟩, ⟨37, true, (94711/250000)⟩, ⟨24, true, (76313/250000)⟩, ⟨135, true, (718161/1000000)⟩, ⟨249, true, (712377/1000000)⟩, ⟨49, true, (94369/250000)⟩, ⟨367, true, (106313/1000000)⟩, ⟨137, true, (4379/12500)⟩, ⟨468, true, (18489/125000)⟩, ⟨27, true, (93031/500000)⟩, ⟨26, true, (29813/250000)⟩, ⟨469, true, (42679/125000)⟩, ⟨279, false, (392053/1000000)⟩, ⟨368, true, (56643/500000)⟩, ⟨469, false, (541617/1000000)⟩, ⟨678, true, (34283/250000)⟩, ⟨236, true, (60207/500000)⟩, ⟨247, true, (89343/250000)⟩, ⟨267, true, (53087/500000)⟩, ⟨567, true, (52499/500000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (848827/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (300381/1000000)⟩, ⟨345, true, (151173/1000000)⟩, ⟨129, true, (15729/100000)⟩, ⟨139, true, (355913/1000000)⟩, ⟨359, true, (408363/1000000)⟩, ⟨245, true, (34207/100000)⟩, ⟨379, true, (125999/1000000)⟩, ⟨257, true, (6779/50000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨349, false, (388589423011/500000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨124, false, (85269079937/100000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨123, false, (498944468819/1000000000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (485046204833/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13564127859/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 27, 29, 31, 32, 33, 34, 36, 39, 41, 44, 45, 47, 48, 49, 50, 51, 53, 55, 57, 59, 62, 64, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 113, 114, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 14, [88, 6, 0, 75, 55], ⟨148, true, (135023/500000)⟩⟩, ⟨.polynomial 78, [95, 81, 14, 40, 37], ⟨45, true, (8263/31250)⟩⟩, ⟨.polynomial 16, [96, 75, 94, 20, 66], ⟨357, true, (12053/62500)⟩⟩, ⟨.polynomial 79, [41, 76, 16, 25, 39], ⟨17, true, (17411/100000)⟩⟩, ⟨.polynomial 80, [36, 73, 14, 78, 31], ⟨478, true, (164549/1000000)⟩⟩, ⟨.polynomial 19, [24, 74, 14, 79, 53], ⟨279, true, (41979/250000)⟩⟩, ⟨.polynomial 81, [45, 2, 86, 22, 90, 98, 42], ⟨47, true, (21029/100000)⟩⟩, ⟨.polynomial 21, [10, 52, 28, 104, 23, 92, 67], ⟨67, true, (9619/62500)⟩⟩]
def state14 : List Endpoint := [⟨67, true, (9619/62500)⟩, ⟨47, true, (21029/100000)⟩, ⟨279, true, (41979/250000)⟩, ⟨478, true, (164549/1000000)⟩, ⟨17, true, (17411/100000)⟩, ⟨357, true, (12053/62500)⟩, ⟨45, true, (8263/31250)⟩, ⟨148, true, (135023/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 24, [90, 53, 29, 94, 30, 93, 68], ⟨167, true, (84739/500000)⟩⟩, ⟨.polynomial 25, [91, 20, 90, 95, 50, 94, 69], ⟨169, true, (100381/500000)⟩⟩, ⟨.polynomial 82, [28, 35, 23, 41, 48, 95, 77], ⟨126, true, (179509/1000000)⟩⟩, ⟨.polynomial 83, [89, 42, 13, 98, 94, 96, 46], ⟨268, true, (22417/200000)⟩⟩, ⟨.polynomial 84, [10, 19, 90, 50, 26, 30, 49], ⟨58, true, (481101/1000000)⟩⟩, ⟨.polynomial 85, [106, 54, 39, 51, 33, 95, 50], ⟨69, true, (59211/250000)⟩⟩, ⟨.polynomial 86, [14, 95, 20, 45, 33, 42, 64], ⟨346, true, (17407/100000)⟩⟩, ⟨.polynomial 87, [112, 96, 100, 30, 40, 57, 73], ⟨56, true, (42371/200000)⟩⟩]
def state15 : List Endpoint := [⟨56, true, (42371/200000)⟩, ⟨346, true, (17407/100000)⟩, ⟨69, true, (59211/250000)⟩, ⟨58, true, (481101/1000000)⟩, ⟨268, true, (22417/200000)⟩, ⟨126, true, (179509/1000000)⟩, ⟨169, true, (100381/500000)⟩, ⟨167, true, (84739/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 28, [59, 97, 101, 24, 103, 58, 74], ⟨456, true, (19537/100000)⟩⟩, ⟨.polynomial 29, [104, 61, 50, 25, 49, 98, 75], ⟨467, true, (10139/62500)⟩⟩, ⟨.polynomial 88, [36, 111, 31, 3, 56, 1, 85], ⟨146, true, (107299/500000)⟩⟩, ⟨.polynomial 31, [116, 93, 111, 38, 43, 96, 84], ⟨257, true, (138051/1000000)⟩⟩, ⟨.polynomial 89, [112, 26, 32, 97, 7, 94, 85], ⟨578, true, (135011/1000000)⟩⟩, ⟨.polynomial 90, [60, 92, 101, 49, 39, 44, 58], ⟨568, true, (105333/500000)⟩⟩, ⟨.polynomial 91, [21, 103, 29, 48, 105, 12, 59], ⟨689, true, (25307/125000)⟩⟩, ⟨.polynomial 35, [111, 92, 98, 33, 63, 18, 78], ⟨178, true, (101/500)⟩⟩]
def state16 : List Endpoint := [⟨178, true, (101/500)⟩, ⟨689, true, (25307/125000)⟩, ⟨568, true, (105333/500000)⟩, ⟨578, true, (135011/1000000)⟩, ⟨257, true, (138051/1000000)⟩, ⟨146, true, (107299/500000)⟩, ⟨467, true, (10139/62500)⟩, ⟨456, true, (19537/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 36, [118, 94, 37, 68, 62, 96, 60], ⟨79, true, (151523/1000000)⟩⟩, ⟨.polynomial 37, [43, 94, 32, 97, 27, 95, 72], ⟨379, true, (33669/250000)⟩⟩, ⟨.polynomial 92, [29, 119, 11], ⟨34, true, (98613/250000)⟩⟩, ⟨.polynomial 39, [30, 19, 48], ⟨37, true, (387599/1000000)⟩⟩, ⟨.polynomial 93, [21, 3, 102], ⟨49, true, (454813/1000000)⟩⟩, ⟨.polynomial 42, [121, 25, 102], ⟨15, true, (36011/100000)⟩⟩, ⟨.polynomial 94, [14, 120, 8], ⟨58, true, (515521/1000000)⟩⟩, ⟨.polynomial 45, [62, 116, 32], ⟨235, true, (192697/500000)⟩⟩]
def state17 : List Endpoint := [⟨235, true, (192697/500000)⟩, ⟨58, true, (515521/1000000)⟩, ⟨15, true, (36011/100000)⟩, ⟨49, true, (454813/1000000)⟩, ⟨37, true, (387599/1000000)⟩, ⟨34, true, (98613/250000)⟩, ⟨379, true, (33669/250000)⟩, ⟨79, true, (151523/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨235, true, (192697/500000)⟩, ⟨58, true, (515521/1000000)⟩, ⟨15, true, (36011/100000)⟩, ⟨49, true, (454813/1000000)⟩, ⟨37, true, (387599/1000000)⟩, ⟨34, true, (98613/250000)⟩, ⟨379, true, (33669/250000)⟩, ⟨79, true, (151523/1000000)⟩, ⟨178, true, (101/500)⟩, ⟨689, true, (25307/125000)⟩, ⟨568, true, (105333/500000)⟩, ⟨578, true, (135011/1000000)⟩, ⟨257, true, (138051/1000000)⟩, ⟨146, true, (107299/500000)⟩, ⟨467, true, (10139/62500)⟩, ⟨456, true, (19537/100000)⟩, ⟨346, true, (17407/100000)⟩, ⟨69, true, (59211/250000)⟩, ⟨268, true, (22417/200000)⟩, ⟨126, true, (179509/1000000)⟩, ⟨169, true, (100381/500000)⟩, ⟨167, true, (84739/500000)⟩, ⟨279, true, (41979/250000)⟩, ⟨478, true, (164549/1000000)⟩, ⟨17, true, (17411/100000)⟩, ⟨357, true, (12053/62500)⟩, ⟨248, true, (153079/1000000)⟩, ⟨356, true, (8599/50000)⟩, ⟨358, true, (31077/200000)⟩, ⟨36, true, (63691/500000)⟩, ⟨38, true, (121091/1000000)⟩, ⟨269, true, (186767/1000000)⟩, ⟨138, true, (149643/500000)⟩, ⟨24, true, (76313/250000)⟩, ⟨135, true, (718161/1000000)⟩, ⟨249, true, (712377/1000000)⟩, ⟨367, true, (106313/1000000)⟩, ⟨27, true, (93031/500000)⟩, ⟨26, true, (29813/250000)⟩, ⟨469, false, (541617/1000000)⟩, ⟨678, true, (34283/250000)⟩, ⟨236, true, (60207/500000)⟩, ⟨267, true, (53087/500000)⟩, ⟨567, true, (52499/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨349, false, (388589423011/500000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨124, false, (85269079937/100000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨123, false, (498944468819/1000000000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13564127859/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 39, 49, 50, 51, 53, 56, 57, 61, 62, 63, 65, 66, 69, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [41, 31, 80], ⟨239, true, (400181/1000000)⟩⟩, ⟨.polynomial 47, [86, 85, 16], ⟨245, true, (38137/100000)⟩⟩, ⟨.polynomial 95, [86, 20, 12], ⟨258, true, (415751/1000000)⟩⟩, ⟨.polynomial 96, [22, 21, 73], ⟨128, true, (192297/500000)⟩⟩, ⟨.polynomial 97, [46, 22, 44], ⟨278, true, (355391/1000000)⟩⟩, ⟨.polynomial 49, [23, 36, 14], ⟨289, true, (125327/250000)⟩⟩, ⟨.polynomial 50, [31, 12, 77], ⟨359, true, (105131/250000)⟩⟩, ⟨.polynomial 51, [88, 43, 28], ⟨137, true, (368791/1000000)⟩⟩]
def state18 : List Endpoint := [⟨137, true, (368791/1000000)⟩, ⟨359, true, (105131/250000)⟩, ⟨289, true, (125327/250000)⟩, ⟨278, true, (355391/1000000)⟩, ⟨128, true, (192297/500000)⟩, ⟨258, true, (415751/1000000)⟩, ⟨245, true, (38137/100000)⟩, ⟨239, true, (400181/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 52, [89, 88, 28], ⟨139, true, (193381/500000)⟩⟩, ⟨.polynomial 54, [32, 82, 77], ⟨489, true, (350549/1000000)⟩⟩, ⟨.polynomial 98, [82, 53, 31], ⟨156, true, (91869/250000)⟩⟩, ⟨.polynomial 55, [83, 22, 19], ⟨158, true, (430011/1000000)⟩⟩, ⟨.polynomial 99, [23, 83, 80], ⟨589, true, (321011/1000000)⟩⟩, ⟨.polynomial 56, [4, 70], ⟨129, true, (42731/250000)⟩⟩, ⟨.polynomial 58, [14, 70], ⟨234, true, (44581/250000)⟩⟩, ⟨.polynomial 59, [13, 74], ⟨345, true, (168541/1000000)⟩⟩]
def state19 : List Endpoint := [⟨345, true, (168541/1000000)⟩, ⟨234, true, (44581/250000)⟩, ⟨129, true, (42731/250000)⟩, ⟨589, true, (321011/1000000)⟩, ⟨158, true, (430011/1000000)⟩, ⟨156, true, (91869/250000)⟩, ⟨489, true, (350549/1000000)⟩, ⟨139, true, (193381/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 60, [18], ⟨13, true, (36011/100000)⟩⟩, ⟨.polynomial 62, [1], ⟨135, false, (831459/1000000)⟩⟩, ⟨.polynomial 62, [52], ⟨345, false, (281839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [86, 35, 110, 48, 109, 44, 97], ⟨567, true, (13179/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [83, 92, 44, 110, 25, 4, 103], ⟨347, true, (248893/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [84, 93, 45, 111, 4, 3], ⟨137, false, (539711/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [85, 94, 46, 112, 52, 50, 54], ⟨378, true, (9753/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [86, 95, 47, 113, 24, 11], ⟨578, true, (68179/500000)⟩⟩]
def state20 : List Endpoint := [⟨578, true, (68179/500000)⟩, ⟨378, true, (9753/62500)⟩, ⟨137, false, (539711/1000000)⟩, ⟨347, true, (248893/1000000)⟩, ⟨567, true, (13179/125000)⟩, ⟨345, false, (281839/1000000)⟩, ⟨135, false, (831459/1000000)⟩, ⟨13, true, (36011/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [86, 95, 31, 114, 57, 22, 59], ⟨247, true, (381849/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [87, 96, 32, 115, 63, 109, 56], ⟨267, true, (27577/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [86, 35, 43, 114, 122, 113, 25], ⟨236, true, (125687/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [86, 54, 111, 0, 64, 31, 117], ⟨67, true, (2641/15625)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [85, 108, 59, 1, 25, 56, 15], ⟨568, true, (117131/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [86, 109, 60, 2, 24, 6, 97], ⟨678, true, (156369/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [85, 43, 49, 115, 117, 112, 62], ⟨368, true, (57749/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [85, 104, 53, 6, 85], ⟨279, false, (45947/125000)⟩⟩]
def state21 : List Endpoint := [⟨279, false, (45947/125000)⟩, ⟨368, true, (57749/500000)⟩, ⟨678, true, (156369/1000000)⟩, ⟨568, true, (117131/500000)⟩, ⟨67, true, (2641/15625)⟩, ⟨236, true, (125687/1000000)⟩, ⟨267, true, (27577/250000)⟩, ⟨247, true, (381849/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [86, 105, 54, 7, 58, 22], ⟨478, true, (175793/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [83, 103, 51, 52, 55, 102, 101], ⟨679, true, (20469/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [78, 47, 115, 50, 130, 67, 128], ⟨26, true, (120377/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,9, true⟩, [83, 108, 41, 14, 26, 109], ⟨179, true, (23657/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [18, 25, 117, 63, 128, 19], ⟨36, true, (14373/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 109, 29, 62, 133, 132, 131], ⟨27, true, (199279/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [20, 110, 30, 63, 21, 40], ⟨17, true, (50001/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [21, 111, 31, 64, 20, 83], ⟨347, false, (445567/1000000)⟩⟩]
def state22 : List Endpoint := [⟨347, false, (445567/1000000)⟩, ⟨17, true, (50001/250000)⟩, ⟨27, true, (199279/1000000)⟩, ⟨36, true, (14373/100000)⟩, ⟨179, true, (23657/250000)⟩, ⟨26, true, (120377/1000000)⟩, ⟨679, true, (20469/200000)⟩, ⟨478, true, (175793/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨347, false, (445567/1000000)⟩, ⟨17, true, (50001/250000)⟩, ⟨27, true, (199279/1000000)⟩, ⟨36, true, (14373/100000)⟩, ⟨179, true, (23657/250000)⟩, ⟨26, true, (120377/1000000)⟩, ⟨679, true, (20469/200000)⟩, ⟨478, true, (175793/1000000)⟩, ⟨279, false, (45947/125000)⟩, ⟨368, true, (57749/500000)⟩, ⟨678, true, (156369/1000000)⟩, ⟨568, true, (117131/500000)⟩, ⟨67, true, (2641/15625)⟩, ⟨236, true, (125687/1000000)⟩, ⟨267, true, (27577/250000)⟩, ⟨247, true, (381849/1000000)⟩, ⟨578, true, (68179/500000)⟩, ⟨137, false, (539711/1000000)⟩, ⟨347, true, (248893/1000000)⟩, ⟨567, true, (13179/125000)⟩, ⟨345, false, (281839/1000000)⟩, ⟨135, false, (831459/1000000)⟩, ⟨13, true, (36011/100000)⟩, ⟨345, true, (168541/1000000)⟩, ⟨234, true, (44581/250000)⟩, ⟨129, true, (42731/250000)⟩, ⟨139, true, (193381/500000)⟩, ⟨359, true, (105131/250000)⟩, ⟨289, true, (125327/250000)⟩, ⟨128, true, (192297/500000)⟩, ⟨245, true, (38137/100000)⟩, ⟨49, true, (454813/1000000)⟩, ⟨379, true, (33669/250000)⟩, ⟨257, true, (138051/1000000)⟩, ⟨467, true, (10139/62500)⟩, ⟨346, true, (17407/100000)⟩, ⟨268, true, (22417/200000)⟩, ⟨167, true, (84739/500000)⟩, ⟨357, true, (12053/62500)⟩, ⟨358, true, (31077/200000)⟩, ⟨138, true, (149643/500000)⟩, ⟨135, true, (718161/1000000)⟩, ⟨249, true, (712377/1000000)⟩, ⟨367, true, (106313/1000000)⟩, ⟨469, false, (541617/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨124, false, (85269079937/100000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨123, false, (498944468819/1000000000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13564127859/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 31, 33, 34, 36, 38, 43, 46, 52, 54, 56, 58, 61, 65, 68, 72, 74, 75, 76, 79, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [17, 37, 43, 79, 41, 38], ⟨356, true, (87347/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [49, 69, 73, 8, 85, 30, 26], ⟨127, true, (257073/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [50, 70, 74, 9, 44, 30], ⟨279, true, (178637/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [51, 71, 75, 10, 38, 12, 81], ⟨367, true, (108243/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [50, 72, 74, 20, 45, 44, 30], ⟨137, true, (375497/1000000)⟩⟩, ⟨.polynomial 64, [19, 11], ⟨249, true, (719503/1000000)⟩⟩, ⟨.polynomial 65, [2, 25], ⟨135, true, (28821/40000)⟩⟩, ⟨.polynomial 66, [12, 96, 90], ⟨24, true, (306377/1000000)⟩⟩]
def state23 : List Endpoint := [⟨24, true, (306377/1000000)⟩, ⟨135, true, (28821/40000)⟩, ⟨249, true, (719503/1000000)⟩, ⟨137, true, (375497/1000000)⟩, ⟨367, true, (108243/1000000)⟩, ⟨279, true, (178637/1000000)⟩, ⟨127, true, (257073/1000000)⟩, ⟨356, true, (87347/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 67, [11, 20, 4], ⟨37, true, (420997/1000000)⟩⟩, ⟨.polynomial 70, [97, 10, 80], ⟨15, true, (96501/250000)⟩⟩, ⟨.polynomial 100, [23, 24, 6], ⟨237, true, (172119/500000)⟩⟩, ⟨.polynomial 101, [44, 9, 82], ⟨125, true, (122031/250000)⟩⟩, ⟨.polynomial 102, [94, 48, 23], ⟨258, true, (439347/1000000)⟩⟩, ⟨.polynomial 72, [46, 10, 83], ⟨259, true, (51211/125000)⟩⟩, ⟨.polynomial 73, [28, 50, 24], ⟨278, true, (189381/500000)⟩⟩, ⟨.polynomial 2, [33, 47, 87], ⟨349, true, (476569/1000000)⟩⟩]
def state24 : List Endpoint := [⟨349, true, (476569/1000000)⟩, ⟨278, true, (189381/500000)⟩, ⟨259, true, (51211/125000)⟩, ⟨258, true, (439347/1000000)⟩, ⟨125, true, (122031/250000)⟩, ⟨237, true, (172119/500000)⟩, ⟨15, true, (96501/250000)⟩, ⟨37, true, (420997/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 75, [95, 25, 85], ⟨138, true, (150749/500000)⟩⟩, ⟨.polynomial 103, [90, 89, 21], ⟨149, true, (70157/250000)⟩⟩, ⟨.polynomial 104, [52, 90, 24], ⟨469, true, (357569/1000000)⟩⟩, ⟨.polynomial 76, [26, 91, 87], ⟨489, true, (361793/1000000)⟩⟩, ⟨.polynomial 7, [103, 6, 14, 102, 76], ⟨269, true, (11941/62500)⟩⟩, ⟨.polynomial 8, [115, 60, 111, 106, 80], ⟨38, true, (1577/12500)⟩⟩, ⟨.polynomial 77, [112, 101, 44, 21, 43], ⟨36, true, (72453/500000)⟩⟩, ⟨.polynomial 9, [46, 6, 103, 16, 68], ⟨358, true, (20427/125000)⟩⟩]
def state25 : List Endpoint := [⟨358, true, (20427/125000)⟩, ⟨36, true, (72453/500000)⟩, ⟨38, true, (1577/12500)⟩, ⟨269, true, (11941/62500)⟩, ⟨489, true, (361793/1000000)⟩, ⟨469, true, (357569/1000000)⟩, ⟨149, true, (70157/250000)⟩, ⟨138, true, (150749/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 105, [48, 99, 54, 104, 44], ⟨248, true, (36937/200000)⟩⟩, ⟨.polynomial 14, [109, 5, 0, 7, 79], ⟨148, true, (58907/200000)⟩⟩, ⟨.polynomial 16, [116, 97, 114, 19, 89], ⟨357, true, (193189/1000000)⟩⟩, ⟨.polynomial 79, [49, 98, 17, 22, 48], ⟨17, true, (107301/500000)⟩⟩, ⟨.polynomial 106, [17, 100, 43, 60, 28], ⟨279, true, (187267/1000000)⟩⟩, ⟨.polynomial 80, [44, 97, 14, 101, 37], ⟨478, true, (192441/1000000)⟩⟩, ⟨.polynomial 107, [25, 102, 62, 103, 30], ⟨179, true, (26621/250000)⟩⟩, ⟨.polynomial 81, [54, 3, 108, 22, 112, 119, 52], ⟨47, true, (7521/31250)⟩⟩]
def state26 : List Endpoint := [⟨47, true, (7521/31250)⟩, ⟨179, true, (26621/250000)⟩, ⟨478, true, (192441/1000000)⟩, ⟨279, true, (187267/1000000)⟩, ⟨17, true, (107301/500000)⟩, ⟨357, true, (193189/1000000)⟩, ⟨148, true, (58907/200000)⟩, ⟨248, true, (36937/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨47, true, (7521/31250)⟩, ⟨179, true, (26621/250000)⟩, ⟨478, true, (192441/1000000)⟩, ⟨279, true, (187267/1000000)⟩, ⟨17, true, (107301/500000)⟩, ⟨357, true, (193189/1000000)⟩, ⟨148, true, (58907/200000)⟩, ⟨248, true, (36937/200000)⟩, ⟨358, true, (20427/125000)⟩, ⟨36, true, (72453/500000)⟩, ⟨38, true, (1577/12500)⟩, ⟨269, true, (11941/62500)⟩, ⟨489, true, (361793/1000000)⟩, ⟨469, true, (357569/1000000)⟩, ⟨138, true, (150749/500000)⟩, ⟨349, true, (476569/1000000)⟩, ⟨278, true, (189381/500000)⟩, ⟨259, true, (51211/125000)⟩, ⟨258, true, (439347/1000000)⟩, ⟨125, true, (122031/250000)⟩, ⟨15, true, (96501/250000)⟩, ⟨24, true, (306377/1000000)⟩, ⟨135, true, (28821/40000)⟩, ⟨249, true, (719503/1000000)⟩, ⟨137, true, (375497/1000000)⟩, ⟨367, true, (108243/1000000)⟩, ⟨127, true, (257073/1000000)⟩, ⟨27, true, (199279/1000000)⟩, ⟨26, true, (120377/1000000)⟩, ⟨368, true, (57749/500000)⟩, ⟨678, true, (156369/1000000)⟩, ⟨568, true, (117131/500000)⟩, ⟨236, true, (125687/1000000)⟩, ⟨267, true, (27577/250000)⟩, ⟨247, true, (381849/1000000)⟩, ⟨345, false, (281839/1000000)⟩, ⟨135, false, (831459/1000000)⟩, ⟨13, true, (36011/100000)⟩, ⟨139, true, (193381/500000)⟩, ⟨359, true, (105131/250000)⟩, ⟨245, true, (38137/100000)⟩, ⟨49, true, (454813/1000000)⟩, ⟨379, true, (33669/250000)⟩, ⟨257, true, (138051/1000000)⟩, ⟨469, false, (541617/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨124, false, (85269079937/100000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨123, false, (498944468819/1000000000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13564127859/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 30, 34, 37, 41, 42, 43, 45, 46, 47, 52, 53, 54, 58, 59, 62, 63, 64, 65, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 24, [79, 43, 25, 19, 24, 81, 59], ⟨167, true, (88103/500000)⟩⟩, ⟨.polynomial 25, [80, 18, 79, 20, 39, 82, 60], ⟨169, true, (104629/500000)⟩⟩, ⟨.polynomial 82, [24, 30, 22, 34, 39, 83, 68], ⟨126, true, (195707/1000000)⟩⟩, ⟨.polynomial 83, [78, 35, 11, 85, 83, 84, 38], ⟨268, true, (31521/250000)⟩⟩, ⟨.polynomial 85, [92, 42, 17, 41, 45, 83, 49], ⟨69, true, (287143/1000000)⟩⟩, ⟨.polynomial 86, [12, 83, 17, 37, 28, 34, 54], ⟨346, true, (186619/1000000)⟩⟩, ⟨.polynomial 28, [46, 84, 87, 21, 88, 45, 63], ⟨456, true, (104131/500000)⟩⟩, ⟨.polynomial 29, [89, 49, 40, 22, 41, 85, 64], ⟨467, true, (5507/31250)⟩⟩]
def state27 : List Endpoint := [⟨467, true, (5507/31250)⟩, ⟨456, true, (104131/500000)⟩, ⟨346, true, (186619/1000000)⟩, ⟨69, true, (287143/1000000)⟩, ⟨268, true, (31521/250000)⟩, ⟨126, true, (195707/1000000)⟩, ⟨169, true, (104629/500000)⟩, ⟨167, true, (88103/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 88, [30, 96, 28, 2, 45, 1, 74], ⟨146, true, (31031/125000)⟩⟩, ⟨.polynomial 31, [101, 81, 96, 32, 36, 83, 73], ⟨257, true, (35083/250000)⟩⟩, ⟨.polynomial 108, [0, 22, 26, 84, 28, 82, 64], ⟨578, true, (150583/1000000)⟩⟩, ⟨.polynomial 91, [17, 89, 25, 24, 91, 9, 56], ⟨689, true, (107253/500000)⟩⟩, ⟨.polynomial 36, [101, 13, 32, 54, 49, 82, 48], ⟨79, true, (91043/500000)⟩⟩, ⟨.polynomial 37, [35, 81, 27, 83, 21, 14, 60], ⟨379, true, (34711/250000)⟩⟩, ⟨.polynomial 92, [23, 102, 8], ⟨34, true, (16981/40000)⟩⟩, ⟨.polynomial 93, [15, 2, 87], ⟨49, true, (257879/500000)⟩⟩]
def state28 : List Endpoint := [⟨49, true, (257879/500000)⟩, ⟨34, true, (16981/40000)⟩, ⟨379, true, (34711/250000)⟩, ⟨79, true, (91043/500000)⟩, ⟨689, true, (107253/500000)⟩, ⟨578, true, (150583/1000000)⟩, ⟨257, true, (35083/250000)⟩, ⟨146, true, (31031/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 42, [103, 20, 87], ⟨15, true, (200301/500000)⟩⟩, ⟨.polynomial 46, [49, 28, 95], ⟨239, true, (409743/1000000)⟩⟩, ⟨.polynomial 47, [100, 99, 11], ⟨245, true, (197131/500000)⟩⟩, ⟨.polynomial 95, [100, 15, 50], ⟨258, true, (226673/500000)⟩⟩, ⟨.polynomial 48, [10, 23, 90], ⟨259, true, (420599/1000000)⟩⟩, ⟨.polynomial 96, [18, 17, 90], ⟨128, true, (414791/1000000)⟩⟩, ⟨.polynomial 97, [55, 18, 52], ⟨278, true, (392761/1000000)⟩⟩, ⟨.polynomial 109, [17, 102, 14], ⟨134, true, (527867/1000000)⟩⟩]
def state29 : List Endpoint := [⟨134, true, (527867/1000000)⟩, ⟨278, true, (392761/1000000)⟩, ⟨128, true, (414791/1000000)⟩, ⟨259, true, (420599/1000000)⟩, ⟨258, true, (226673/500000)⟩, ⟨245, true, (197131/500000)⟩, ⟨239, true, (409743/1000000)⟩, ⟨15, true, (200301/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 50, [29, 10, 94], ⟨359, true, (425033/1000000)⟩⟩, ⟨.polynomial 51, [104, 50, 24], ⟨137, true, (377449/1000000)⟩⟩, ⟨.polynomial 52, [105, 104, 24], ⟨139, true, (197629/500000)⟩⟩, ⟨.polynomial 110, [100, 99, 28], ⟨149, true, (73121/250000)⟩⟩, ⟨.polynomial 54, [30, 100, 96], ⟨489, true, (378441/1000000)⟩⟩, ⟨.polynomial 99, [18, 99, 97], ⟨589, true, (336583/1000000)⟩⟩, ⟨.polynomial 56, [3, 87], ⟨129, true, (87339/500000)⟩⟩, ⟨.polynomial 59, [12, 90], ⟨345, true, (87119/500000)⟩⟩]
def state30 : List Endpoint := [⟨345, true, (87119/500000)⟩, ⟨129, true, (87339/500000)⟩, ⟨589, true, (336583/1000000)⟩, ⟨489, true, (378441/1000000)⟩, ⟨149, true, (73121/250000)⟩, ⟨139, true, (197629/500000)⟩, ⟨137, true, (377449/1000000)⟩, ⟨359, true, (425033/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 111, [3, 76], ⟨468, true, (178079/1000000)⟩⟩, ⟨.polynomial 60, [16], ⟨13, true, (200301/500000)⟩⟩, ⟨.polynomial 61, [10], ⟨145, false, (472133/1000000)⟩⟩, ⟨.polynomial 62, [3], ⟨135, false, (412881/500000)⟩⟩, ⟨.polynomial 62, [58], ⟨345, false, (11179/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [104, 31, 125, 46, 124, 42, 113], ⟨567, true, (52737/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [101, 109, 42, 125, 66, 119, 35], ⟨267, true, (111759/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [102, 110, 43, 126, 24, 7, 15], ⟨347, true, (26133/100000)⟩⟩]
def state31 : List Endpoint := [⟨347, true, (26133/100000)⟩, ⟨267, true, (111759/1000000)⟩, ⟨567, true, (52737/500000)⟩, ⟨345, false, (11179/40000)⟩, ⟨135, false, (412881/500000)⟩, ⟨145, false, (472133/1000000)⟩, ⟨13, true, (200301/500000)⟩, ⟨468, true, (178079/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨347, true, (26133/100000)⟩, ⟨267, true, (111759/1000000)⟩, ⟨567, true, (52737/500000)⟩, ⟨345, false, (11179/40000)⟩, ⟨135, false, (412881/500000)⟩, ⟨145, false, (472133/1000000)⟩, ⟨13, true, (200301/500000)⟩, ⟨468, true, (178079/1000000)⟩, ⟨345, true, (87119/500000)⟩, ⟨129, true, (87339/500000)⟩, ⟨589, true, (336583/1000000)⟩, ⟨489, true, (378441/1000000)⟩, ⟨149, true, (73121/250000)⟩, ⟨139, true, (197629/500000)⟩, ⟨137, true, (377449/1000000)⟩, ⟨359, true, (425033/1000000)⟩, ⟨134, true, (527867/1000000)⟩, ⟨278, true, (392761/1000000)⟩, ⟨128, true, (414791/1000000)⟩, ⟨259, true, (420599/1000000)⟩, ⟨258, true, (226673/500000)⟩, ⟨245, true, (197131/500000)⟩, ⟨239, true, (409743/1000000)⟩, ⟨15, true, (200301/500000)⟩, ⟨49, true, (257879/500000)⟩, ⟨34, true, (16981/40000)⟩, ⟨379, true, (34711/250000)⟩, ⟨79, true, (91043/500000)⟩, ⟨689, true, (107253/500000)⟩, ⟨578, true, (150583/1000000)⟩, ⟨257, true, (35083/250000)⟩, ⟨146, true, (31031/125000)⟩, ⟨467, true, (5507/31250)⟩, ⟨456, true, (104131/500000)⟩, ⟨346, true, (186619/1000000)⟩, ⟨69, true, (287143/1000000)⟩, ⟨268, true, (31521/250000)⟩, ⟨126, true, (195707/1000000)⟩, ⟨167, true, (88103/500000)⟩, ⟨179, true, (26621/250000)⟩, ⟨279, true, (187267/1000000)⟩, ⟨17, true, (107301/500000)⟩, ⟨357, true, (193189/1000000)⟩, ⟨248, true, (36937/200000)⟩, ⟨358, true, (20427/125000)⟩, ⟨38, true, (1577/12500)⟩, ⟨269, true, (11941/62500)⟩, ⟨138, true, (150749/500000)⟩, ⟨24, true, (306377/1000000)⟩, ⟨135, true, (28821/40000)⟩, ⟨249, true, (719503/1000000)⟩, ⟨367, true, (108243/1000000)⟩, ⟨127, true, (257073/1000000)⟩, ⟨469, false, (541617/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨124, false, (85269079937/100000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨123, false, (498944468819/1000000000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13564127859/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 41, 43, 44, 45, 47, 48, 50, 51, 54, 61, 62, 63, 65, 66, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [72, 80, 41, 95, 6, 4], ⟨137, false, (264909/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [73, 81, 42, 96, 46, 45, 48], ⟨378, true, (40961/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [73, 81, 29, 97, 50, 23, 52], ⟨247, true, (39077/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [72, 31, 38, 96, 104, 95, 25], ⟨236, true, (7919/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [70, 90, 50, 0, 24, 48, 14], ⟨568, true, (124539/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [71, 91, 51, 1, 22, 3, 82], ⟨678, true, (165539/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [71, 39, 95, 96, 56, 25], ⟨269, true, (96451/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 38, 44, 97, 99, 95, 54], ⟨368, true, (5787/50000)⟩⟩]
def state32 : List Endpoint := [⟨368, true, (5787/50000)⟩, ⟨269, true, (96451/500000)⟩, ⟨678, true, (165539/1000000)⟩, ⟨568, true, (124539/500000)⟩, ⟨236, true, (7919/62500)⟩, ⟨247, true, (39077/100000)⟩, ⟨378, true, (40961/250000)⟩, ⟨137, false, (264909/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [71, 89, 48, 5, 71], ⟨279, false, (71731/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [72, 90, 49, 6, 52, 20], ⟨478, true, (195933/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [72, 90, 62, 40, 31, 95], ⟨457, true, (46727/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [70, 89, 47, 48, 51, 50, 88], ⟨679, true, (107039/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [66, 43, 99, 46, 113, 60, 111], ⟨26, true, (60261/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 93, 27, 55, 114, 113, 112], ⟨27, true, (8101/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [18, 94, 28, 56, 20, 37], ⟨17, true, (57057/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [19, 95, 29, 57, 18, 69], ⟨347, false, (218991/500000)⟩⟩]
def state33 : List Endpoint := [⟨347, false, (218991/500000)⟩, ⟨17, true, (57057/250000)⟩, ⟨27, true, (8101/40000)⟩, ⟨26, true, (60261/500000)⟩, ⟨679, true, (107039/1000000)⟩, ⟨457, true, (46727/500000)⟩, ⟨478, true, (195933/1000000)⟩, ⟨279, false, (71731/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [15, 54, 67, 103, 65, 58], ⟨356, true, (36223/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [22, 97, 99, 6, 42, 114, 23], ⟨37, true, (448349/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [75, 95, 99, 8, 109, 36, 27], ⟨127, true, (264167/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [76, 96, 100, 9, 53, 11, 105], ⟨367, true, (55063/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [75, 97, 99, 49, 69, 67, 33], ⟨137, true, (381011/1000000)⟩⟩, ⟨.polynomial 64, [22, 9], ⟨249, true, (45353/62500)⟩⟩, ⟨.polynomial 65, [2, 24], ⟨135, true, (14449/20000)⟩⟩, ⟨.polynomial 66, [10, 119, 113], ⟨24, true, (153261/500000)⟩⟩]
def state34 : List Endpoint := [⟨24, true, (153261/500000)⟩, ⟨135, true, (14449/20000)⟩, ⟨249, true, (45353/62500)⟩, ⟨137, true, (381011/1000000)⟩, ⟨367, true, (55063/500000)⟩, ⟨127, true, (264167/1000000)⟩, ⟨37, true, (448349/1000000)⟩, ⟨356, true, (36223/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨24, true, (153261/500000)⟩, ⟨135, true, (14449/20000)⟩, ⟨249, true, (45353/62500)⟩, ⟨137, true, (381011/1000000)⟩, ⟨367, true, (55063/500000)⟩, ⟨127, true, (264167/1000000)⟩, ⟨37, true, (448349/1000000)⟩, ⟨356, true, (36223/200000)⟩, ⟨347, false, (218991/500000)⟩, ⟨17, true, (57057/250000)⟩, ⟨27, true, (8101/40000)⟩, ⟨26, true, (60261/500000)⟩, ⟨679, true, (107039/1000000)⟩, ⟨457, true, (46727/500000)⟩, ⟨478, true, (195933/1000000)⟩, ⟨279, false, (71731/200000)⟩, ⟨368, true, (5787/50000)⟩, ⟨269, true, (96451/500000)⟩, ⟨678, true, (165539/1000000)⟩, ⟨568, true, (124539/500000)⟩, ⟨236, true, (7919/62500)⟩, ⟨247, true, (39077/100000)⟩, ⟨137, false, (264909/500000)⟩, ⟨347, true, (26133/100000)⟩, ⟨267, true, (111759/1000000)⟩, ⟨567, true, (52737/500000)⟩, ⟨345, false, (11179/40000)⟩, ⟨135, false, (412881/500000)⟩, ⟨13, true, (200301/500000)⟩, ⟨468, true, (178079/1000000)⟩, ⟨345, true, (87119/500000)⟩, ⟨149, true, (73121/250000)⟩, ⟨139, true, (197629/500000)⟩, ⟨359, true, (425033/1000000)⟩, ⟨134, true, (527867/1000000)⟩, ⟨259, true, (420599/1000000)⟩, ⟨245, true, (197131/500000)⟩, ⟨49, true, (257879/500000)⟩, ⟨379, true, (34711/250000)⟩, ⟨257, true, (35083/250000)⟩, ⟨467, true, (5507/31250)⟩, ⟨268, true, (31521/250000)⟩, ⟨357, true, (193189/1000000)⟩, ⟨248, true, (36937/200000)⟩, ⟨469, false, (541617/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨124, false, (85269079937/100000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨123, false, (498944468819/1000000000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13564127859/25000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 31, 32, 36, 37, 39, 40, 43, 45, 48, 50, 54, 56, 60, 66, 67, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 70, [84, 9, 70], ⟨15, true, (103557/250000)⟩⟩, ⟨.polynomial 0, [21, 79, 8], ⟨235, true, (400819/1000000)⟩⟩, ⟨.polynomial 100, [22, 26, 6], ⟨237, true, (348589/1000000)⟩⟩, ⟨.polynomial 112, [23, 20, 78], ⟨239, true, (206303/500000)⟩⟩, ⟨.polynomial 101, [43, 9, 74], ⟨125, true, (497499/1000000)⟩⟩, ⟨.polynomial 102, [83, 46, 24], ⟨258, true, (234081/500000)⟩⟩, ⟨.polynomial 73, [30, 47, 24], ⟨278, true, (201691/500000)⟩⟩, ⟨.polynomial 2, [30, 45, 78], ⟨349, true, (246587/500000)⟩⟩]
def state35 : List Endpoint := [⟨349, true, (246587/500000)⟩, ⟨278, true, (201691/500000)⟩, ⟨258, true, (234081/500000)⟩, ⟨125, true, (497499/1000000)⟩, ⟨239, true, (206303/500000)⟩, ⟨237, true, (348589/1000000)⟩, ⟨235, true, (400819/1000000)⟩, ⟨15, true, (103557/250000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 75, [84, 24, 76], ⟨138, true, (15087/50000)⟩⟩, ⟨.polynomial 113, [22, 81, 79], ⟨145, true, (139727/500000)⟩⟩, ⟨.polynomial 104, [50, 81, 22], ⟨469, true, (376263/1000000)⟩⟩, ⟨.polynomial 76, [25, 82, 78], ⟨489, true, (381933/1000000)⟩⟩, ⟨.polynomial 5, [93, 14, 8, 55, 60], ⟨234, true, (91989/500000)⟩⟩, ⟨.polynomial 7, [92, 48, 15, 91, 68], ⟨269, true, (96971/500000)⟩⟩, ⟨.polynomial 114, [104, 15, 42, 12, 79], ⟨123, true, (52831/200000)⟩⟩, ⟨.polynomial 115, [105, 6, 43, 96, 72], ⟨38, true, (130911/1000000)⟩⟩]
def state36 : List Endpoint := [⟨38, true, (130911/1000000)⟩, ⟨123, true, (52831/200000)⟩, ⟨269, true, (96971/500000)⟩, ⟨234, true, (91989/500000)⟩, ⟨489, true, (381933/1000000)⟩, ⟨469, true, (376263/1000000)⟩, ⟨145, true, (139727/500000)⟩, ⟨138, true, (15087/50000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 116, [44, 20, 22, 92, 38], ⟨36, true, (161967/1000000)⟩⟩, ⟨.polynomial 9, [47, 8, 94, 18, 62], ⟨358, true, (33221/200000)⟩⟩, ⟨.polynomial 11, [95, 50, 10, 9, 63], ⟨389, true, (257377/1000000)⟩⟩, ⟨.polynomial 117, [20, 23, 61, 95, 41], ⟨356, true, (46019/250000)⟩⟩, ⟨.polynomial 105, [7, 94, 56, 97, 46], ⟨248, true, (192419/1000000)⟩⟩, ⟨.polynomial 14, [101, 9, 0, 52, 74], ⟨148, true, (312791/1000000)⟩⟩, ⟨.polynomial 16, [108, 92, 106, 23, 84], ⟨357, true, (96733/500000)⟩⟩, ⟨.polynomial 118, [59, 93, 62, 13, 75], ⟨457, true, (23383/250000)⟩⟩]
def state37 : List Endpoint := [⟨457, true, (23383/250000)⟩, ⟨357, true, (96733/500000)⟩, ⟨148, true, (312791/1000000)⟩, ⟨248, true, (192419/1000000)⟩, ⟨356, true, (46019/250000)⟩, ⟨389, true, (257377/1000000)⟩, ⟨358, true, (33221/200000)⟩, ⟨36, true, (161967/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 79, [52, 94, 23, 27, 51], ⟨17, true, (59061/250000)⟩⟩, ⟨.polynomial 106, [22, 96, 46, 63, 33], ⟨279, true, (39579/200000)⟩⟩, ⟨.polynomial 80, [47, 93, 19, 97, 41], ⟨478, true, (8237/40000)⟩⟩, ⟨.polynomial 107, [30, 98, 65, 99, 35], ⟨179, true, (6899/62500)⟩⟩, ⟨.polynomial 81, [58, 3, 18, 34, 62, 112, 55], ⟨47, true, (65257/250000)⟩⟩, ⟨.polynomial 24, [105, 68, 33, 24, 32, 107, 87], ⟨167, true, (90447/500000)⟩⟩, ⟨.polynomial 25, [106, 65, 105, 25, 62, 108, 88], ⟨169, true, (106973/500000)⟩⟩, ⟨.polynomial 82, [32, 42, 30, 51, 59, 109, 96], ⟨126, true, (51267/250000)⟩⟩]
def state38 : List Endpoint := [⟨126, true, (51267/250000)⟩, ⟨169, true, (106973/500000)⟩, ⟨167, true, (90447/500000)⟩, ⟨47, true, (65257/250000)⟩, ⟨179, true, (6899/62500)⟩, ⟨478, true, (8237/40000)⟩, ⟨279, true, (39579/200000)⟩, ⟨17, true, (59061/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨126, true, (51267/250000)⟩, ⟨169, true, (106973/500000)⟩, ⟨167, true, (90447/500000)⟩, ⟨47, true, (65257/250000)⟩, ⟨179, true, (6899/62500)⟩, ⟨478, true, (8237/40000)⟩, ⟨279, true, (39579/200000)⟩, ⟨17, true, (59061/250000)⟩, ⟨457, true, (23383/250000)⟩, ⟨357, true, (96733/500000)⟩, ⟨148, true, (312791/1000000)⟩, ⟨248, true, (192419/1000000)⟩, ⟨356, true, (46019/250000)⟩, ⟨389, true, (257377/1000000)⟩, ⟨358, true, (33221/200000)⟩, ⟨36, true, (161967/1000000)⟩, ⟨38, true, (130911/1000000)⟩, ⟨123, true, (52831/200000)⟩, ⟨269, true, (96971/500000)⟩, ⟨489, true, (381933/1000000)⟩, ⟨469, true, (376263/1000000)⟩, ⟨138, true, (15087/50000)⟩, ⟨349, true, (246587/500000)⟩, ⟨278, true, (201691/500000)⟩, ⟨258, true, (234081/500000)⟩, ⟨15, true, (103557/250000)⟩, ⟨24, true, (153261/500000)⟩, ⟨135, true, (14449/20000)⟩, ⟨249, true, (45353/62500)⟩, ⟨367, true, (55063/500000)⟩, ⟨27, true, (8101/40000)⟩, ⟨368, true, (5787/50000)⟩, ⟨678, true, (165539/1000000)⟩, ⟨568, true, (124539/500000)⟩, ⟨236, true, (7919/62500)⟩, ⟨247, true, (39077/100000)⟩, ⟨267, true, (111759/1000000)⟩, ⟨567, true, (52737/500000)⟩, ⟨135, false, (412881/500000)⟩, ⟨13, true, (200301/500000)⟩, ⟨468, true, (178079/1000000)⟩, ⟨139, true, (197629/500000)⟩, ⟨359, true, (425033/1000000)⟩, ⟨245, true, (197131/500000)⟩, ⟨49, true, (257879/500000)⟩, ⟨379, true, (34711/250000)⟩, ⟨469, false, (541617/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨124, false, (85269079937/100000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 31, 32, 33, 34, 36, 42, 48, 50, 51, 52, 53, 56, 57, 59, 60, 61, 64, 65, 68, 69, 70, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 119, [26, 77, 80, 39, 85, 17, 47], ⟨26, true, (62641/500000)⟩⟩, ⟨.polynomial 85, [86, 42, 21, 40, 45, 78, 48], ⟨69, true, (40821/125000)⟩⟩, ⟨.polynomial 120, [82, 23, 42, 19, 13, 79, 49], ⟨268, true, (128983/1000000)⟩⟩, ⟨.polynomial 86, [14, 79, 22, 37, 31, 34, 53], ⟨346, true, (48103/250000)⟩⟩, ⟨.polynomial 28, [47, 80, 83, 26, 84, 46, 62], ⟨456, true, (106901/500000)⟩⟩, ⟨.polynomial 29, [85, 50, 41, 27, 40, 81, 63], ⟨467, true, (91409/500000)⟩⟩, ⟨.polynomial 88, [33, 91, 31, 2, 45, 1, 72], ⟨146, true, (269703/1000000)⟩⟩, ⟨.polynomial 31, [96, 79, 91, 35, 37, 81, 71], ⟨257, true, (28277/200000)⟩⟩]
def state39 : List Endpoint := [⟨257, true, (28277/200000)⟩, ⟨146, true, (269703/1000000)⟩, ⟨467, true, (91409/500000)⟩, ⟨456, true, (106901/500000)⟩, ⟨346, true, (48103/250000)⟩, ⟨268, true, (128983/1000000)⟩, ⟨69, true, (40821/125000)⟩, ⟨26, true, (62641/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 108, [0, 27, 31, 82, 32, 80, 63], ⟨578, true, (80157/500000)⟩⟩, ⟨.polynomial 121, [35, 13, 37, 16, 96, 82, 73], ⟨127, true, (3339/12500)⟩⟩, ⟨.polynomial 91, [20, 86, 31, 30, 88, 11, 57], ⟨689, true, (225409/1000000)⟩⟩, ⟨.polynomial 36, [97, 15, 36, 56, 50, 81, 49], ⟨79, true, (197521/1000000)⟩⟩, ⟨.polynomial 37, [39, 80, 33, 82, 26, 16, 60], ⟨379, true, (70123/500000)⟩⟩, ⟨.polynomial 38, [12, 98, 93], ⟨24, true, (155641/500000)⟩⟩, ⟨.polynomial 92, [29, 99, 10], ⟨34, true, (447379/1000000)⟩⟩, ⟨.polynomial 93, [18, 3, 87], ⟨49, true, (551549/1000000)⟩⟩]
def state40 : List Endpoint := [⟨49, true, (551549/1000000)⟩, ⟨34, true, (447379/1000000)⟩, ⟨24, true, (155641/500000)⟩, ⟨379, true, (70123/500000)⟩, ⟨79, true, (197521/1000000)⟩, ⟨689, true, (225409/1000000)⟩, ⟨127, true, (3339/12500)⟩, ⟨578, true, (80157/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 42, [100, 23, 87], ⟨15, true, (105561/250000)⟩⟩, ⟨.polynomial 46, [51, 35, 93], ⟨239, true, (206823/500000)⟩⟩, ⟨.polynomial 47, [98, 97, 13], ⟨245, true, (199901/500000)⟩⟩, ⟨.polynomial 122, [99, 19, 12], ⟨124, true, (567771/1000000)⟩⟩, ⟨.polynomial 95, [99, 17, 53], ⟨258, true, (471061/1000000)⟩⟩, ⟨.polynomial 48, [13, 27, 91], ⟨259, true, (10807/25000)⟩⟩, ⟨.polynomial 96, [22, 19, 91], ⟨128, true, (427051/1000000)⟩⟩, ⟨.polynomial 97, [59, 20, 55], ⟨278, true, (406281/1000000)⟩⟩]
def state41 : List Endpoint := [⟨278, true, (406281/1000000)⟩, ⟨128, true, (427051/1000000)⟩, ⟨259, true, (10807/25000)⟩, ⟨258, true, (471061/1000000)⟩, ⟨124, true, (567771/1000000)⟩, ⟨245, true, (199901/500000)⟩, ⟨239, true, (206823/500000)⟩, ⟨15, true, (105561/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 109, [20, 101, 17], ⟨134, true, (111023/200000)⟩⟩, ⟨.polynomial 50, [34, 12, 95], ⟨359, true, (53339/125000)⟩⟩, ⟨.polynomial 51, [103, 55, 28], ⟨137, true, (19201/50000)⟩⟩, ⟨.polynomial 52, [104, 103, 28], ⟨139, true, (199973/500000)⟩⟩, ⟨.polynomial 123, [36, 101, 99], ⟨145, true, (69883/250000)⟩⟩, ⟨.polynomial 110, [102, 101, 33], ⟨149, true, (4631/15625)⟩⟩, ⟨.polynomial 54, [35, 102, 98], ⟨489, true, (15677/40000)⟩⟩, ⟨.polynomial 98, [102, 68, 33], ⟨156, true, (47421/125000)⟩⟩]
def state42 : List Endpoint := [⟨156, true, (47421/125000)⟩, ⟨489, true, (15677/40000)⟩, ⟨149, true, (4631/15625)⟩, ⟨145, true, (69883/250000)⟩, ⟨139, true, (199973/500000)⟩, ⟨137, true, (19201/50000)⟩, ⟨359, true, (53339/125000)⟩, ⟨134, true, (111023/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 99, [23, 102, 100], ⟨589, true, (173157/500000)⟩⟩, ⟨.polynomial 56, [5, 91], ⟨129, true, (707/4000)⟩⟩, ⟨.polynomial 59, [15, 93], ⟨345, true, (88343/500000)⟩⟩, ⟨.polynomial 111, [4, 81], ⟨468, true, (23053/125000)⟩⟩, ⟨.polynomial 60, [19], ⟨13, true, (105561/250000)⟩⟩, ⟨.polynomial 61, [8], ⟨134, false, (180117/250000)⟩⟩, ⟨.polynomial 61, [13], ⟨145, false, (88977/200000)⟩⟩, ⟨.polynomial 62, [4], ⟨135, false, (411657/500000)⟩⟩]
def state43 : List Endpoint := [⟨135, false, (411657/500000)⟩, ⟨145, false, (88977/200000)⟩, ⟨134, false, (180117/250000)⟩, ⟨13, true, (105561/250000)⟩, ⟨468, true, (23053/125000)⟩, ⟨345, true, (88343/500000)⟩, ⟨129, true, (707/4000)⟩, ⟨589, true, (173157/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 62, [67], ⟨345, false, (5551/20000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [108, 37, 126, 56, 125, 50, 49], ⟨567, true, (13203/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [105, 113, 49, 126, 41, 121, 42], ⟨267, true, (113817/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [106, 114, 50, 127, 28, 8, 18], ⟨347, true, (135149/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [107, 115, 51, 128, 7, 4], ⟨137, false, (104991/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [108, 116, 52, 129, 61, 59, 66], ⟨378, true, (168439/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [108, 116, 34, 130, 32, 27, 74], ⟨247, true, (49769/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [107, 36, 45, 129, 137, 128, 29], ⟨236, true, (1589/12500)⟩⟩]
def state44 : List Endpoint := [⟨236, true, (1589/12500)⟩, ⟨247, true, (49769/125000)⟩, ⟨378, true, (168439/1000000)⟩, ⟨137, false, (104991/200000)⟩, ⟨347, true, (135149/500000)⟩, ⟨267, true, (113817/1000000)⟩, ⟨567, true, (13203/125000)⟩, ⟨345, false, (5551/20000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨236, true, (1589/12500)⟩, ⟨247, true, (49769/125000)⟩, ⟨378, true, (168439/1000000)⟩, ⟨137, false, (104991/200000)⟩, ⟨347, true, (135149/500000)⟩, ⟨267, true, (113817/1000000)⟩, ⟨567, true, (13203/125000)⟩, ⟨345, false, (5551/20000)⟩, ⟨135, false, (411657/500000)⟩, ⟨145, false, (88977/200000)⟩, ⟨134, false, (180117/250000)⟩, ⟨13, true, (105561/250000)⟩, ⟨468, true, (23053/125000)⟩, ⟨345, true, (88343/500000)⟩, ⟨129, true, (707/4000)⟩, ⟨589, true, (173157/500000)⟩, ⟨156, true, (47421/125000)⟩, ⟨489, true, (15677/40000)⟩, ⟨149, true, (4631/15625)⟩, ⟨145, true, (69883/250000)⟩, ⟨139, true, (199973/500000)⟩, ⟨137, true, (19201/50000)⟩, ⟨359, true, (53339/125000)⟩, ⟨134, true, (111023/200000)⟩, ⟨278, true, (406281/1000000)⟩, ⟨128, true, (427051/1000000)⟩, ⟨259, true, (10807/25000)⟩, ⟨258, true, (471061/1000000)⟩, ⟨124, true, (567771/1000000)⟩, ⟨245, true, (199901/500000)⟩, ⟨15, true, (105561/250000)⟩, ⟨49, true, (551549/1000000)⟩, ⟨34, true, (447379/1000000)⟩, ⟨24, true, (155641/500000)⟩, ⟨379, true, (70123/500000)⟩, ⟨127, true, (3339/12500)⟩, ⟨257, true, (28277/200000)⟩, ⟨146, true, (269703/1000000)⟩, ⟨467, true, (91409/500000)⟩, ⟨456, true, (106901/500000)⟩, ⟨346, true, (48103/250000)⟩, ⟨268, true, (128983/1000000)⟩, ⟨69, true, (40821/125000)⟩, ⟨26, true, (62641/500000)⟩, ⟨126, true, (51267/250000)⟩, ⟨167, true, (90447/500000)⟩, ⟨179, true, (6899/62500)⟩, ⟨279, true, (39579/200000)⟩, ⟨357, true, (96733/500000)⟩, ⟨248, true, (192419/1000000)⟩, ⟨356, true, (46019/250000)⟩, ⟨389, true, (257377/1000000)⟩, ⟨358, true, (33221/200000)⟩, ⟨269, true, (96971/500000)⟩, ⟨138, true, (15087/50000)⟩, ⟨135, true, (14449/20000)⟩, ⟨249, true, (45353/62500)⟩, ⟨367, true, (55063/500000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨124, false, (85269079937/100000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 52, 54, 57, 59, 60, 61, 62, 66, 69, 75, 76, 77, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [68, 86, 53, 0, 27, 52, 15], ⟨568, true, (255909/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [69, 87, 54, 1, 25, 3, 79], ⟨678, true, (169661/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [69, 41, 91, 92, 58, 28], ⟨269, true, (195919/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 40, 47, 93, 94, 91, 57], ⟨368, true, (57883/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [69, 86, 51, 5, 69], ⟨279, false, (351273/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [70, 87, 52, 6, 54, 22], ⟨478, true, (51619/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [70, 87, 41, 42, 35, 25], ⟨457, true, (5909/62500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [68, 86, 48, 51, 54, 53, 85], ⟨679, true, (27273/250000)⟩⟩]
def state45 : List Endpoint := [⟨679, true, (27273/250000)⟩, ⟨457, true, (5909/62500)⟩, ⟨478, true, (51619/250000)⟩, ⟨279, false, (351273/1000000)⟩, ⟨368, true, (57883/500000)⟩, ⟨269, true, (195919/1000000)⟩, ⟨678, true, (169661/1000000)⟩, ⟨568, true, (255909/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [18, 45, 95, 48, 40, 19], ⟨36, true, (34103/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [17, 25, 96, 59, 16, 18], ⟨456, false, (317527/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 91, 31, 58, 110, 109, 108], ⟨27, true, (204763/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [19, 92, 32, 59, 22, 41], ⟨17, true, (61161/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [20, 93, 33, 60, 19, 22], ⟨347, false, (86499/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [16, 58, 70, 100, 68, 61], ⟨356, true, (18583/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 95, 97, 7, 46, 110, 25], ⟨37, true, (93729/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [74, 93, 97, 9, 43, 40, 29], ⟨127, true, (271143/1000000)⟩⟩]
def state46 : List Endpoint := [⟨127, true, (271143/1000000)⟩, ⟨37, true, (93729/200000)⟩, ⟨356, true, (18583/100000)⟩, ⟨347, false, (86499/200000)⟩, ⟨17, true, (61161/250000)⟩, ⟨27, true, (204763/1000000)⟩, ⟨456, false, (317527/1000000)⟩, ⟨36, true, (34103/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [75, 94, 98, 10, 56, 12, 102], ⟨367, true, (55491/500000)⟩⟩, ⟨.polynomial 64, [22, 9], ⟨249, true, (729759/1000000)⟩⟩, ⟨.polynomial 65, [1, 24], ⟨135, true, (11304/15625)⟩⟩, ⟨.polynomial 124, [10, 114, 59], ⟨34, true, (455927/1000000)⟩⟩, ⟨.polynomial 68, [11, 62, 106], ⟨39, true, (590083/1000000)⟩⟩, ⟨.polynomial 69, [116, 113, 33], ⟨48, true, (46303/125000)⟩⟩, ⟨.polynomial 70, [116, 10, 103], ⟨15, true, (107661/250000)⟩⟩, ⟨.polynomial 0, [23, 112, 9], ⟨235, true, (8119/20000)⟩⟩]
def state47 : List Endpoint := [⟨235, true, (8119/20000)⟩, ⟨15, true, (107661/250000)⟩, ⟨48, true, (46303/125000)⟩, ⟨39, true, (590083/1000000)⟩, ⟨34, true, (455927/1000000)⟩, ⟨135, true, (11304/15625)⟩, ⟨249, true, (729759/1000000)⟩, ⟨367, true, (55491/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 100, [24, 29, 7], ⟨237, true, (351919/1000000)⟩⟩, ⟨.polynomial 112, [25, 22, 111], ⟨239, true, (416039/1000000)⟩⟩, ⟨.polynomial 101, [62, 10, 107], ⟨125, true, (63191/125000)⟩⟩, ⟨.polynomial 102, [116, 68, 26], ⟨258, true, (119473/250000)⟩⟩, ⟨.polynomial 73, [33, 69, 26], ⟨278, true, (412461/1000000)⟩⟩, ⟨.polynomial 2, [33, 63, 111], ⟨349, true, (62943/125000)⟩⟩, ⟨.polynomial 125, [117, 13, 75], ⟨137, true, (96219/250000)⟩⟩, ⟨.polynomial 75, [118, 27, 110], ⟨138, true, (150883/500000)⟩⟩]
def state48 : List Endpoint := [⟨138, true, (150883/500000)⟩, ⟨137, true, (96219/250000)⟩, ⟨349, true, (62943/125000)⟩, ⟨278, true, (412461/1000000)⟩, ⟨258, true, (119473/250000)⟩, ⟨125, true, (63191/125000)⟩, ⟨239, true, (416039/1000000)⟩, ⟨237, true, (351919/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨138, true, (150883/500000)⟩, ⟨137, true, (96219/250000)⟩, ⟨349, true, (62943/125000)⟩, ⟨278, true, (412461/1000000)⟩, ⟨258, true, (119473/250000)⟩, ⟨125, true, (63191/125000)⟩, ⟨239, true, (416039/1000000)⟩, ⟨237, true, (351919/1000000)⟩, ⟨235, true, (8119/20000)⟩, ⟨15, true, (107661/250000)⟩, ⟨48, true, (46303/125000)⟩, ⟨39, true, (590083/1000000)⟩, ⟨34, true, (455927/1000000)⟩, ⟨135, true, (11304/15625)⟩, ⟨249, true, (729759/1000000)⟩, ⟨367, true, (55491/500000)⟩, ⟨37, true, (93729/200000)⟩, ⟨347, false, (86499/200000)⟩, ⟨27, true, (204763/1000000)⟩, ⟨456, false, (317527/1000000)⟩, ⟨679, true, (27273/250000)⟩, ⟨457, true, (5909/62500)⟩, ⟨478, true, (51619/250000)⟩, ⟨279, false, (351273/1000000)⟩, ⟨368, true, (57883/500000)⟩, ⟨678, true, (169661/1000000)⟩, ⟨568, true, (255909/1000000)⟩, ⟨236, true, (1589/12500)⟩, ⟨247, true, (49769/125000)⟩, ⟨137, false, (104991/200000)⟩, ⟨267, true, (113817/1000000)⟩, ⟨567, true, (13203/125000)⟩, ⟨345, false, (5551/20000)⟩, ⟨135, false, (411657/500000)⟩, ⟨134, false, (180117/250000)⟩, ⟨13, true, (105561/250000)⟩, ⟨468, true, (23053/125000)⟩, ⟨345, true, (88343/500000)⟩, ⟨149, true, (4631/15625)⟩, ⟨139, true, (199973/500000)⟩, ⟨359, true, (53339/125000)⟩, ⟨134, true, (111023/200000)⟩, ⟨259, true, (10807/25000)⟩, ⟨124, true, (567771/1000000)⟩, ⟨245, true, (199901/500000)⟩, ⟨49, true, (551549/1000000)⟩, ⟨24, true, (155641/500000)⟩, ⟨379, true, (70123/500000)⟩, ⟨257, true, (28277/200000)⟩, ⟨467, true, (91409/500000)⟩, ⟨456, true, (106901/500000)⟩, ⟨26, true, (62641/500000)⟩, ⟨357, true, (96733/500000)⟩, ⟨248, true, (192419/1000000)⟩, ⟨389, true, (257377/1000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨124, false, (85269079937/100000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 35, 37, 38, 39, 40, 42, 43, 44, 45, 50, 52, 54, 55, 58, 60, 61, 63, 65, 66, 68, 70, 71, 75, 80, 81, 83, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 113, [21, 80, 78], ⟨145, true, (8767/31250)⟩⟩, ⟨.polynomial 104, [50, 80, 21], ⟨469, true, (38491/100000)⟩⟩, ⟨.polynomial 76, [24, 81, 77], ⟨489, true, (98119/250000)⟩⟩, ⟨.polynomial 126, [34, 80, 23], ⟨569, true, (76929/250000)⟩⟩, ⟨.polynomial 5, [92, 18, 10, 57, 61], ⟨234, true, (189399/1000000)⟩⟩, ⟨.polynomial 114, [102, 18, 40, 13, 78], ⟨123, true, (276837/1000000)⟩⟩, ⟨.polynomial 127, [103, 60, 17, 94, 71], ⟨38, true, (138051/1000000)⟩⟩, ⟨.polynomial 116, [42, 22, 23, 91, 36], ⟨36, true, (172291/1000000)⟩⟩]
def state49 : List Endpoint := [⟨36, true, (172291/1000000)⟩, ⟨38, true, (138051/1000000)⟩, ⟨123, true, (276837/1000000)⟩, ⟨234, true, (189399/1000000)⟩, ⟨569, true, (76929/250000)⟩, ⟨489, true, (98119/250000)⟩, ⟨469, true, (38491/100000)⟩, ⟨145, true, (8767/31250)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 9, [45, 8, 93, 21, 42], ⟨358, true, (16739/100000)⟩⟩, ⟨.polynomial 11, [94, 48, 11, 9, 43], ⟨389, true, (131267/500000)⟩⟩, ⟨.polynomial 117, [23, 25, 62, 94, 39], ⟨356, true, (187221/1000000)⟩⟩, ⟨.polynomial 105, [6, 93, 55, 96, 43], ⟨248, true, (98713/500000)⟩⟩, ⟨.polynomial 14, [55, 9, 0, 50, 74], ⟨148, true, (41747/125000)⟩⟩, ⟨.polynomial 128, [109, 12, 22, 57, 74], ⟨45, true, (81809/250000)⟩⟩, ⟨.polynomial 16, [107, 92, 105, 27, 84], ⟨357, true, (193611/1000000)⟩⟩, ⟨.polynomial 118, [59, 93, 63, 14, 76], ⟨457, true, (296/3125)⟩⟩]
def state50 : List Endpoint := [⟨457, true, (296/3125)⟩, ⟨357, true, (193611/1000000)⟩, ⟨45, true, (81809/250000)⟩, ⟨148, true, (41747/125000)⟩, ⟨248, true, (98713/500000)⟩, ⟨356, true, (187221/1000000)⟩, ⟨389, true, (131267/500000)⟩, ⟨358, true, (16739/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 129, [51, 15, 25, 57, 49], ⟨14, true, (217119/500000)⟩⟩, ⟨.polynomial 79, [52, 95, 26, 18, 50], ⟨17, true, (249009/1000000)⟩⟩, ⟨.polynomial 130, [105, 14, 104, 16, 37], ⟨269, true, (101431/500000)⟩⟩, ⟨.polynomial 106, [26, 98, 47, 66, 36], ⟨279, true, (204783/1000000)⟩⟩, ⟨.polynomial 80, [48, 95, 23, 99, 43], ⟨478, true, (21461/100000)⟩⟩, ⟨.polynomial 107, [22, 100, 68, 101, 38], ⟨179, true, (112917/1000000)⟩⟩, ⟨.polynomial 81, [59, 4, 21, 38, 63, 113, 55], ⟨47, true, (275833/1000000)⟩⟩, ⟨.polynomial 24, [107, 71, 38, 28, 24, 109, 89], ⟨167, true, (92001/500000)⟩⟩]
def state51 : List Endpoint := [⟨167, true, (92001/500000)⟩, ⟨47, true, (275833/1000000)⟩, ⟨179, true, (112917/1000000)⟩, ⟨478, true, (21461/100000)⟩, ⟨279, true, (204783/1000000)⟩, ⟨269, true, (101431/500000)⟩, ⟨17, true, (249009/1000000)⟩, ⟨14, true, (217119/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 25, [108, 66, 107, 29, 63, 110, 90], ⟨169, true, (217921/1000000)⟩⟩, ⟨.polynomial 82, [38, 76, 34, 52, 60, 111, 98], ⟨126, true, (214157/1000000)⟩⟩, ⟨.polynomial 119, [72, 110, 113, 61, 118, 20, 60], ⟨26, true, (6521/50000)⟩⟩, ⟨.polynomial 131, [13, 111, 77, 62, 119, 40, 61], ⟨56, true, (4077/15625)⟩⟩, ⟨.polynomial 132, [120, 29, 77, 63, 5, 112, 62], ⟨67, true, (19243/100000)⟩⟩, ⟨.polynomial 85, [121, 68, 27, 64, 74, 113, 63], ⟨69, true, (69681/200000)⟩⟩, ⟨.polynomial 120, [117, 30, 66, 24, 18, 114, 64], ⟨268, true, (135301/1000000)⟩⟩, ⟨.polynomial 86, [19, 114, 28, 58, 45, 55, 88], ⟨346, true, (195561/1000000)⟩⟩]
def state52 : List Endpoint := [⟨346, true, (195561/1000000)⟩, ⟨268, true, (135301/1000000)⟩, ⟨69, true, (69681/200000)⟩, ⟨67, true, (19243/100000)⟩, ⟨56, true, (4077/15625)⟩, ⟨26, true, (6521/50000)⟩, ⟨126, true, (214157/1000000)⟩, ⟨169, true, (217921/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨346, true, (195561/1000000)⟩, ⟨268, true, (135301/1000000)⟩, ⟨69, true, (69681/200000)⟩, ⟨67, true, (19243/100000)⟩, ⟨56, true, (4077/15625)⟩, ⟨26, true, (6521/50000)⟩, ⟨126, true, (214157/1000000)⟩, ⟨169, true, (217921/1000000)⟩, ⟨167, true, (92001/500000)⟩, ⟨47, true, (275833/1000000)⟩, ⟨179, true, (112917/1000000)⟩, ⟨478, true, (21461/100000)⟩, ⟨279, true, (204783/1000000)⟩, ⟨269, true, (101431/500000)⟩, ⟨17, true, (249009/1000000)⟩, ⟨14, true, (217119/500000)⟩, ⟨457, true, (296/3125)⟩, ⟨357, true, (193611/1000000)⟩, ⟨148, true, (41747/125000)⟩, ⟨248, true, (98713/500000)⟩, ⟨356, true, (187221/1000000)⟩, ⟨389, true, (131267/500000)⟩, ⟨358, true, (16739/100000)⟩, ⟨36, true, (172291/1000000)⟩, ⟨38, true, (138051/1000000)⟩, ⟨489, true, (98119/250000)⟩, ⟨469, true, (38491/100000)⟩, ⟨138, true, (150883/500000)⟩, ⟨349, true, (62943/125000)⟩, ⟨278, true, (412461/1000000)⟩, ⟨258, true, (119473/250000)⟩, ⟨15, true, (107661/250000)⟩, ⟨48, true, (46303/125000)⟩, ⟨34, true, (455927/1000000)⟩, ⟨135, true, (11304/15625)⟩, ⟨249, true, (729759/1000000)⟩, ⟨367, true, (55491/500000)⟩, ⟨27, true, (204763/1000000)⟩, ⟨678, true, (169661/1000000)⟩, ⟨568, true, (255909/1000000)⟩, ⟨236, true, (1589/12500)⟩, ⟨247, true, (49769/125000)⟩, ⟨267, true, (113817/1000000)⟩, ⟨567, true, (13203/125000)⟩, ⟨134, false, (180117/250000)⟩, ⟨13, true, (105561/250000)⟩, ⟨359, true, (53339/125000)⟩, ⟨245, true, (199901/500000)⟩, ⟨24, true, (155641/500000)⟩, ⟨379, true, (70123/500000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨124, false, (85269079937/100000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 29, 30, 32, 34, 35, 36, 41, 42, 44, 45, 46, 47, 50, 57, 58, 59, 60, 62, 63, 66, 67, 72, 76, 78, 79, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 28, [47, 78, 81, 28, 82, 46, 60], ⟨456, true, (216667/1000000)⟩⟩, ⟨.polynomial 29, [83, 50, 43, 29, 42, 79, 61], ⟨467, true, (94047/500000)⟩⟩, ⟨.polynomial 88, [36, 89, 33, 2, 47, 1, 70], ⟨146, true, (281817/1000000)⟩⟩, ⟨.polynomial 31, [93, 77, 89, 38, 40, 79, 69], ⟨257, true, (142097/1000000)⟩⟩, ⟨.polynomial 108, [0, 29, 33, 80, 34, 78, 61], ⟨578, true, (41123/250000)⟩⟩, ⟨.polynomial 121, [53, 15, 40, 19, 93, 80, 71], ⟨127, true, (70277/250000)⟩⟩, ⟨.polynomial 91, [24, 84, 33, 32, 86, 13, 50], ⟨689, true, (116229/500000)⟩⟩, ⟨.polynomial 133, [40, 17, 22, 56, 52, 81, 51], ⟨79, true, (210489/1000000)⟩⟩]
def state53 : List Endpoint := [⟨79, true, (210489/1000000)⟩, ⟨689, true, (116229/500000)⟩, ⟨127, true, (70277/250000)⟩, ⟨578, true, (41123/250000)⟩, ⟨257, true, (142097/1000000)⟩, ⟨146, true, (281817/1000000)⟩, ⟨467, true, (94047/500000)⟩, ⟨456, true, (216667/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 37, [42, 78, 35, 80, 30, 18, 58], ⟨379, true, (17633/125000)⟩⟩, ⟨.polynomial 38, [14, 96, 91], ⟨24, true, (15821/50000)⟩⟩, ⟨.polynomial 92, [33, 97, 10], ⟨34, true, (115213/250000)⟩⟩, ⟨.polynomial 134, [34, 15, 31], ⟨35, true, (15511/25000)⟩⟩, ⟨.polynomial 93, [21, 4, 86], ⟨49, true, (289661/500000)⟩⟩, ⟨.polynomial 42, [99, 27, 86], ⟨15, true, (435009/1000000)⟩⟩, ⟨.polynomial 43, [100, 6, 86], ⟨59, true, (396489/1000000)⟩⟩, ⟨.polynomial 46, [55, 28, 93], ⟨239, true, (211491/500000)⟩⟩]
def state54 : List Endpoint := [⟨239, true, (211491/500000)⟩, ⟨59, true, (396489/1000000)⟩, ⟨15, true, (435009/1000000)⟩, ⟨49, true, (289661/500000)⟩, ⟨35, true, (15511/25000)⟩, ⟨34, true, (115213/250000)⟩, ⟨24, true, (15821/50000)⟩, ⟨379, true, (17633/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 47, [98, 97, 15], ⟨245, true, (402667/1000000)⟩⟩, ⟨.polynomial 122, [99, 23, 14], ⟨124, true, (294487/500000)⟩⟩, ⟨.polynomial 135, [14, 12, 91], ⟨125, true, (103241/200000)⟩⟩, ⟨.polynomial 95, [100, 20, 58], ⟨258, true, (48421/100000)⟩⟩, ⟨.polynomial 48, [16, 32, 92], ⟨259, true, (10997/25000)⟩⟩, ⟨.polynomial 97, [63, 22, 59], ⟨278, true, (418779/1000000)⟩⟩, ⟨.polynomial 109, [22, 101, 19], ⟨134, true, (285189/500000)⟩⟩, ⟨.polynomial 51, [102, 59, 31], ⟨137, true, (24249/62500)⟩⟩]
def state55 : List Endpoint := [⟨137, true, (24249/62500)⟩, ⟨134, true, (285189/500000)⟩, ⟨278, true, (418779/1000000)⟩, ⟨259, true, (10997/25000)⟩, ⟨258, true, (48421/100000)⟩, ⟨125, true, (103241/200000)⟩, ⟨124, true, (294487/500000)⟩, ⟨245, true, (402667/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 52, [103, 102, 31], ⟨139, true, (403921/1000000)⟩⟩, ⟨.polynomial 123, [41, 100, 98], ⟨145, true, (3509/12500)⟩⟩, ⟨.polynomial 110, [101, 100, 36], ⟨149, true, (298917/1000000)⟩⟩, ⟨.polynomial 54, [38, 101, 97], ⟨489, true, (40061/100000)⟩⟩, ⟨.polynomial 98, [101, 71, 36], ⟨156, true, (191313/500000)⟩⟩, ⟨.polynomial 99, [24, 101, 99], ⟨589, true, (87623/250000)⟩⟩, ⟨.polynomial 59, [13, 91], ⟨345, true, (177953/1000000)⟩⟩, ⟨.polynomial 60, [17], ⟨13, true, (435009/1000000)⟩⟩]
def state56 : List Endpoint := [⟨13, true, (435009/1000000)⟩, ⟨345, true, (177953/1000000)⟩, ⟨589, true, (87623/250000)⟩, ⟨156, true, (191313/500000)⟩, ⟨489, true, (40061/100000)⟩, ⟨149, true, (298917/1000000)⟩, ⟨145, true, (3509/12500)⟩, ⟨139, true, (403921/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 61, [6], ⟨134, false, (8991/12500)⟩⟩, ⟨.polynomial 61, [10], ⟨145, false, (214811/500000)⟩⟩, ⟨.polynomial 62, [3], ⟨135, false, (822047/1000000)⟩⟩, ⟨.polynomial 62, [69], ⟨345, false, (4321/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [105, 36, 123, 59, 122, 53, 52], ⟨567, true, (105923/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [104, 115, 39, 60, 69, 117, 9], ⟨468, true, (47623/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [103, 111, 52, 124, 43, 119, 44], ⟨267, true, (28967/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [104, 112, 53, 125, 28, 8, 16], ⟨347, true, (275343/1000000)⟩⟩]
def state57 : List Endpoint := [⟨347, true, (275343/1000000)⟩, ⟨267, true, (28967/250000)⟩, ⟨468, true, (47623/250000)⟩, ⟨567, true, (105923/1000000)⟩, ⟨345, false, (4321/15625)⟩, ⟨135, false, (822047/1000000)⟩, ⟨145, false, (214811/500000)⟩, ⟨134, false, (8991/12500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [105, 113, 54, 126, 28, 74], ⟨357, true, (12113/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [106, 114, 55, 127, 9, 6], ⟨137, false, (522213/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [107, 115, 56, 128, 66, 64, 69], ⟨378, true, (172989/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [107, 115, 35, 129, 33, 26, 78], ⟨247, true, (20209/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [106, 37, 46, 128, 135, 127, 28], ⟨236, true, (128113/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [105, 123, 58, 0, 25, 67, 15], ⟨568, true, (260089/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [106, 124, 59, 1, 24, 3, 116], ⟨678, true, (43623/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [105, 44, 53, 129, 130, 127, 74], ⟨368, true, (115769/1000000)⟩⟩]
def state58 : List Endpoint := [⟨368, true, (115769/1000000)⟩, ⟨678, true, (43623/250000)⟩, ⟨568, true, (260089/1000000)⟩, ⟨236, true, (128113/1000000)⟩, ⟨247, true, (20209/50000)⟩, ⟨378, true, (172989/1000000)⟩, ⟨137, false, (522213/1000000)⟩, ⟨357, true, (12113/62500)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨368, true, (115769/1000000)⟩, ⟨678, true, (43623/250000)⟩, ⟨568, true, (260089/1000000)⟩, ⟨236, true, (128113/1000000)⟩, ⟨247, true, (20209/50000)⟩, ⟨137, false, (522213/1000000)⟩, ⟨357, true, (12113/62500)⟩, ⟨347, true, (275343/1000000)⟩, ⟨267, true, (28967/250000)⟩, ⟨468, true, (47623/250000)⟩, ⟨567, true, (105923/1000000)⟩, ⟨345, false, (4321/15625)⟩, ⟨135, false, (822047/1000000)⟩, ⟨145, false, (214811/500000)⟩, ⟨134, false, (8991/12500)⟩, ⟨13, true, (435009/1000000)⟩, ⟨345, true, (177953/1000000)⟩, ⟨589, true, (87623/250000)⟩, ⟨156, true, (191313/500000)⟩, ⟨489, true, (40061/100000)⟩, ⟨149, true, (298917/1000000)⟩, ⟨145, true, (3509/12500)⟩, ⟨139, true, (403921/1000000)⟩, ⟨137, true, (24249/62500)⟩, ⟨134, true, (285189/500000)⟩, ⟨259, true, (10997/25000)⟩, ⟨125, true, (103241/200000)⟩, ⟨124, true, (294487/500000)⟩, ⟨245, true, (402667/1000000)⟩, ⟨59, true, (396489/1000000)⟩, ⟨15, true, (435009/1000000)⟩, ⟨49, true, (289661/500000)⟩, ⟨34, true, (115213/250000)⟩, ⟨24, true, (15821/50000)⟩, ⟨379, true, (17633/125000)⟩, ⟨127, true, (70277/250000)⟩, ⟨257, true, (142097/1000000)⟩, ⟨146, true, (281817/1000000)⟩, ⟨467, true, (94047/500000)⟩, ⟨456, true, (216667/1000000)⟩, ⟨346, true, (195561/1000000)⟩, ⟨268, true, (135301/1000000)⟩, ⟨69, true, (69681/200000)⟩, ⟨67, true, (19243/100000)⟩, ⟨56, true, (4077/15625)⟩, ⟨26, true, (6521/50000)⟩, ⟨126, true, (214157/1000000)⟩, ⟨167, true, (92001/500000)⟩, ⟨179, true, (112917/1000000)⟩, ⟨478, true, (21461/100000)⟩, ⟨279, true, (204783/1000000)⟩, ⟨269, true, (101431/500000)⟩, ⟨248, true, (98713/500000)⟩, ⟨356, true, (187221/1000000)⟩, ⟨389, true, (131267/500000)⟩, ⟨135, true, (11304/15625)⟩, ⟨367, true, (55491/500000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 33, 34, 35, 37, 38, 39, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 58, 59, 60, 61, 67, 68, 69, 82, 84, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [64, 80, 50, 4, 64], ⟨279, false, (69049/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [64, 80, 36, 37, 29, 22], ⟨457, true, (3813/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [62, 79, 43, 48, 52, 50, 78], ⟨679, true, (55279/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [17, 40, 88, 43, 35, 18], ⟨36, true, (88929/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 22, 89, 57, 15, 17], ⟨456, false, (309767/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 84, 28, 11, 102, 101, 100], ⟨27, true, (206091/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [18, 85, 29, 12, 21, 36], ⟨17, true, (127263/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [19, 86, 30, 13, 18, 21], ⟨347, false, (428947/1000000)⟩⟩]
def state59 : List Endpoint := [⟨347, false, (428947/1000000)⟩, ⟨17, true, (127263/500000)⟩, ⟨27, true, (206091/1000000)⟩, ⟨456, false, (309767/1000000)⟩, ⟨36, true, (88929/500000)⟩, ⟨679, true, (55279/500000)⟩, ⟨457, true, (3813/40000)⟩, ⟨279, false, (69049/200000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 55, 64, 93, 63, 14], ⟨356, true, (37653/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [67, 85, 89, 58, 49, 9, 93], ⟨367, true, (55723/500000)⟩⟩, ⟨.polynomial 64, [18, 7], ⟨249, true, (183319/250000)⟩⟩, ⟨.polynomial 65, [1, 21], ⟨135, true, (724219/1000000)⟩⟩, ⟨.polynomial 124, [8, 105, 52], ⟨34, true, (466419/1000000)⟩⟩, ⟨.polynomial 136, [9, 57, 4], ⟨35, true, (627051/1000000)⟩⟩, ⟨.polynomial 67, [10, 57, 4], ⟨37, true, (240867/500000)⟩⟩, ⟨.polynomial 68, [11, 57, 99], ⟨39, true, (619263/1000000)⟩⟩]
def state60 : List Endpoint := [⟨39, true, (619263/1000000)⟩, ⟨37, true, (240867/500000)⟩, ⟨35, true, (627051/1000000)⟩, ⟨34, true, (466419/1000000)⟩, ⟨135, true, (724219/1000000)⟩, ⟨249, true, (183319/250000)⟩, ⟨367, true, (55723/500000)⟩, ⟨356, true, (37653/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 69, [109, 106, 25], ⟨48, true, (94123/250000)⟩⟩, ⟨.polynomial 70, [109, 10, 96], ⟨15, true, (220263/500000)⟩⟩, ⟨.polynomial 137, [62, 108, 20], ⟨58, true, (614017/1000000)⟩⟩, ⟨.polynomial 0, [22, 106, 10], ⟨235, true, (204689/500000)⟩⟩, ⟨.polynomial 100, [23, 28, 10], ⟨237, true, (355427/1000000)⟩⟩, ⟨.polynomial 112, [24, 72, 105], ⟨239, true, (16959/40000)⟩⟩, ⟨.polynomial 102, [109, 63, 24], ⟨258, true, (48839/100000)⟩⟩, ⟨.polynomial 73, [31, 64, 24], ⟨278, true, (425661/1000000)⟩⟩]
def state61 : List Endpoint := [⟨278, true, (425661/1000000)⟩, ⟨258, true, (48839/100000)⟩, ⟨239, true, (16959/40000)⟩, ⟨237, true, (355427/1000000)⟩, ⟨235, true, (204689/500000)⟩, ⟨58, true, (614017/1000000)⟩, ⟨15, true, (220263/500000)⟩, ⟨48, true, (94123/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 2, [31, 58, 104], ⟨349, true, (509407/1000000)⟩⟩, ⟨.polynomial 138, [31, 59, 103], ⟨359, true, (13371/31250)⟩⟩, ⟨.polynomial 125, [111, 16, 73], ⟨137, true, (12139/31250)⟩⟩, ⟨.polynomial 75, [112, 27, 104], ⟨138, true, (301769/1000000)⟩⟩, ⟨.polynomial 113, [26, 109, 107], ⟨145, true, (11253/40000)⟩⟩, ⟨.polynomial 104, [67, 109, 26], ⟨469, true, (97913/250000)⟩⟩, ⟨.polynomial 126, [40, 108, 27], ⟨569, true, (309481/1000000)⟩⟩, ⟨.polynomial 5, [120, 20, 9, 83, 90], ⟨234, true, (48623/250000)⟩⟩]
def state62 : List Endpoint := [⟨234, true, (48623/250000)⟩, ⟨569, true, (309481/1000000)⟩, ⟨469, true, (97913/250000)⟩, ⟨145, true, (11253/40000)⟩, ⟨138, true, (301769/1000000)⟩, ⟨137, true, (12139/31250)⟩, ⟨359, true, (13371/31250)⟩, ⟨349, true, (509407/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 114, [129, 20, 47, 12, 106], ⟨123, true, (284659/1000000)⟩⟩, ⟨.polynomial 127, [130, 87, 17, 122, 99], ⟨38, true, (28729/200000)⟩⟩, ⟨.polynomial 116, [49, 24, 19, 119, 39], ⟨36, true, (89313/500000)⟩⟩, ⟨.polynomial 9, [51, 7, 121, 23, 49], ⟨358, true, (168297/1000000)⟩⟩, ⟨.polynomial 11, [122, 58, 11, 8, 50], ⟨389, true, (265943/1000000)⟩⟩, ⟨.polynomial 105, [5, 120, 65, 123, 48], ⟨248, true, (10041/50000)⟩⟩, ⟨.polynomial 14, [65, 57, 0, 58, 102], ⟨148, true, (351339/1000000)⟩⟩, ⟨.polynomial 128, [135, 10, 21, 67, 102], ⟨45, true, (333981/1000000)⟩⟩]
def state63 : List Endpoint := [⟨45, true, (333981/1000000)⟩, ⟨148, true, (351339/1000000)⟩, ⟨248, true, (10041/50000)⟩, ⟨389, true, (265943/1000000)⟩, ⟨358, true, (168297/1000000)⟩, ⟨36, true, (89313/500000)⟩, ⟨38, true, (28729/200000)⟩, ⟨123, true, (284659/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨45, true, (333981/1000000)⟩, ⟨148, true, (351339/1000000)⟩, ⟨248, true, (10041/50000)⟩, ⟨389, true, (265943/1000000)⟩, ⟨358, true, (168297/1000000)⟩, ⟨36, true, (89313/500000)⟩, ⟨38, true, (28729/200000)⟩, ⟨123, true, (284659/1000000)⟩, ⟨569, true, (309481/1000000)⟩, ⟨469, true, (97913/250000)⟩, ⟨145, true, (11253/40000)⟩, ⟨138, true, (301769/1000000)⟩, ⟨137, true, (12139/31250)⟩, ⟨359, true, (13371/31250)⟩, ⟨349, true, (509407/1000000)⟩, ⟨278, true, (425661/1000000)⟩, ⟨258, true, (48839/100000)⟩, ⟨237, true, (355427/1000000)⟩, ⟨58, true, (614017/1000000)⟩, ⟨15, true, (220263/500000)⟩, ⟨48, true, (94123/250000)⟩, ⟨37, true, (240867/500000)⟩, ⟨35, true, (627051/1000000)⟩, ⟨34, true, (466419/1000000)⟩, ⟨135, true, (724219/1000000)⟩, ⟨249, true, (183319/250000)⟩, ⟨367, true, (55723/500000)⟩, ⟨347, false, (428947/1000000)⟩, ⟨27, true, (206091/1000000)⟩, ⟨456, false, (309767/1000000)⟩, ⟨279, false, (69049/200000)⟩, ⟨368, true, (115769/1000000)⟩, ⟨678, true, (43623/250000)⟩, ⟨568, true, (260089/1000000)⟩, ⟨236, true, (128113/1000000)⟩, ⟨247, true, (20209/50000)⟩, ⟨267, true, (28967/250000)⟩, ⟨468, true, (47623/250000)⟩, ⟨567, true, (105923/1000000)⟩, ⟨135, false, (822047/1000000)⟩, ⟨134, false, (8991/12500)⟩, ⟨13, true, (435009/1000000)⟩, ⟨345, true, (177953/1000000)⟩, ⟨589, true, (87623/250000)⟩, ⟨489, true, (40061/100000)⟩, ⟨139, true, (403921/1000000)⟩, ⟨134, true, (285189/500000)⟩, ⟨259, true, (10997/25000)⟩, ⟨125, true, (103241/200000)⟩, ⟨245, true, (402667/1000000)⟩, ⟨59, true, (396489/1000000)⟩, ⟨49, true, (289661/500000)⟩, ⟨24, true, (15821/50000)⟩, ⟨379, true, (17633/125000)⟩, ⟨257, true, (142097/1000000)⟩, ⟨467, true, (94047/500000)⟩, ⟨456, true, (216667/1000000)⟩, ⟨26, true, (6521/50000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 34, 35, 39, 40, 41, 42, 43, 44, 48, 49, 50, 52, 54, 55, 56, 57, 59, 62, 64, 65, 66, 68, 69, 71, 73, 74, 76, 78, 79, 85, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 16, [22, 80, 93, 24, 72], ⟨357, true, (194871/1000000)⟩⟩, ⟨.polynomial 129, [42, 11, 20, 47, 40], ⟨14, true, (45453/100000)⟩⟩, ⟨.polynomial 79, [43, 82, 21, 14, 41], ⟨17, true, (128689/500000)⟩⟩, ⟨.polynomial 130, [92, 11, 91, 12, 32], ⟨269, true, (105249/500000)⟩⟩, ⟨.polynomial 106, [21, 85, 39, 57, 31], ⟨279, true, (209979/1000000)⟩⟩, ⟨.polynomial 139, [40, 85, 59, 87, 67], ⟨457, true, (2989/31250)⟩⟩, ⟨.polynomial 80, [41, 83, 21, 87, 36], ⟨478, true, (223537/1000000)⟩⟩, ⟨.polynomial 107, [19, 88, 60, 89, 34], ⟨179, true, (114803/1000000)⟩⟩]
def state64 : List Endpoint := [⟨179, true, (114803/1000000)⟩, ⟨478, true, (223537/1000000)⟩, ⟨457, true, (2989/31250)⟩, ⟨279, true, (209979/1000000)⟩, ⟨269, true, (105249/500000)⟩, ⟨17, true, (128689/500000)⟩, ⟨14, true, (45453/100000)⟩, ⟨357, true, (194871/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 81, [50, 5, 18, 29, 54, 101, 47], ⟨47, true, (57021/200000)⟩⟩, ⟨.polynomial 24, [95, 63, 35, 57, 21, 97, 77], ⟨167, true, (37439/200000)⟩⟩, ⟨.polynomial 25, [96, 57, 95, 58, 55, 98, 78], ⟨169, true, (110773/500000)⟩⟩, ⟨.polynomial 82, [35, 68, 30, 45, 52, 99, 86], ⟨126, true, (8877/40000)⟩⟩, ⟨.polynomial 119, [64, 98, 101, 53, 106, 19, 52], ⟨26, true, (133961/1000000)⟩⟩, ⟨.polynomial 131, [13, 99, 69, 54, 107, 37, 53], ⟨56, true, (267857/1000000)⟩⟩, ⟨.polynomial 132, [108, 26, 69, 55, 5, 100, 54], ⟨67, true, (200843/1000000)⟩⟩, ⟨.polynomial 85, [109, 60, 24, 56, 66, 101, 55], ⟨69, true, (181997/500000)⟩⟩]
def state65 : List Endpoint := [⟨69, true, (181997/500000)⟩, ⟨67, true, (200843/1000000)⟩, ⟨56, true, (267857/1000000)⟩, ⟨26, true, (133961/1000000)⟩, ⟨126, true, (8877/40000)⟩, ⟨169, true, (110773/500000)⟩, ⟨167, true, (37439/200000)⟩, ⟨47, true, (57021/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 120, [105, 27, 53, 23, 18, 102, 56], ⟨268, true, (14037/100000)⟩⟩, ⟨.polynomial 140, [37, 102, 61, 22, 68, 48, 86], ⟨346, true, (198679/1000000)⟩⟩, ⟨.polynomial 141, [36, 103, 61, 23, 68, 49, 87], ⟨356, true, (47373/250000)⟩⟩, ⟨.polynomial 28, [68, 104, 107, 33, 108, 32, 86], ⟨456, true, (109139/500000)⟩⟩, ⟨.polynomial 88, [44, 114, 39, 2, 61, 0, 95], ⟨146, true, (57951/200000)⟩⟩, ⟨.polynomial 31, [118, 102, 114, 46, 49, 104, 94], ⟨257, true, (142641/1000000)⟩⟩, ⟨.polynomial 108, [0, 66, 37, 105, 38, 103, 87], ⟨578, true, (168739/1000000)⟩⟩, ⟨.polynomial 121, [75, 15, 48, 20, 118, 105, 96], ⟨127, true, (290983/1000000)⟩⟩]
def state66 : List Endpoint := [⟨127, true, (290983/1000000)⟩, ⟨578, true, (168739/1000000)⟩, ⟨257, true, (142641/1000000)⟩, ⟨146, true, (57951/200000)⟩, ⟨456, true, (109139/500000)⟩, ⟨356, true, (47373/250000)⟩, ⟨346, true, (198679/1000000)⟩, ⟨268, true, (14037/100000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨127, true, (290983/1000000)⟩, ⟨578, true, (168739/1000000)⟩, ⟨257, true, (142641/1000000)⟩, ⟨146, true, (57951/200000)⟩, ⟨456, true, (109139/500000)⟩, ⟨356, true, (47373/250000)⟩, ⟨346, true, (198679/1000000)⟩, ⟨268, true, (14037/100000)⟩, ⟨69, true, (181997/500000)⟩, ⟨67, true, (200843/1000000)⟩, ⟨56, true, (267857/1000000)⟩, ⟨26, true, (133961/1000000)⟩, ⟨126, true, (8877/40000)⟩, ⟨169, true, (110773/500000)⟩, ⟨167, true, (37439/200000)⟩, ⟨47, true, (57021/200000)⟩, ⟨179, true, (114803/1000000)⟩, ⟨478, true, (223537/1000000)⟩, ⟨457, true, (2989/31250)⟩, ⟨279, true, (209979/1000000)⟩, ⟨269, true, (105249/500000)⟩, ⟨17, true, (128689/500000)⟩, ⟨14, true, (45453/100000)⟩, ⟨357, true, (194871/1000000)⟩, ⟨148, true, (351339/1000000)⟩, ⟨248, true, (10041/50000)⟩, ⟨389, true, (265943/1000000)⟩, ⟨358, true, (168297/1000000)⟩, ⟨36, true, (89313/500000)⟩, ⟨38, true, (28729/200000)⟩, ⟨469, true, (97913/250000)⟩, ⟨138, true, (301769/1000000)⟩, ⟨48, true, (94123/250000)⟩, ⟨34, true, (466419/1000000)⟩, ⟨135, true, (724219/1000000)⟩, ⟨249, true, (183319/250000)⟩, ⟨367, true, (55723/500000)⟩, ⟨368, true, (115769/1000000)⟩, ⟨678, true, (43623/250000)⟩, ⟨568, true, (260089/1000000)⟩, ⟨236, true, (128113/1000000)⟩, ⟨247, true, (20209/50000)⟩, ⟨267, true, (28967/250000)⟩, ⟨567, true, (105923/1000000)⟩, ⟨134, false, (8991/12500)⟩, ⟨13, true, (435009/1000000)⟩, ⟨489, true, (40061/100000)⟩, ⟨379, true, (17633/125000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 33, 35, 44, 47, 48, 49, 50, 55, 56, 57, 58, 59, 60, 62, 64, 65, 68, 77, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 91, [24, 75, 31, 30, 77, 13, 44], ⟨689, true, (119193/500000)⟩⟩, ⟨.polynomial 133, [34, 17, 23, 48, 46, 72, 45], ⟨79, true, (21983/100000)⟩⟩, ⟨.polynomial 37, [36, 69, 33, 71, 29, 18, 50], ⟨379, true, (14167/100000)⟩⟩, ⟨.polynomial 142, [82, 70, 45, 49, 44, 2, 53], ⟨467, true, (48469/250000)⟩⟩, ⟨.polynomial 38, [15, 88, 83], ⟨24, true, (319961/1000000)⟩⟩, ⟨.polynomial 92, [33, 89, 11], ⟨34, true, (94061/200000)⟩⟩, ⟨.polynomial 134, [34, 16, 11], ⟨35, true, (25439/40000)⟩⟩, ⟨.polynomial 93, [22, 5, 78], ⟨49, true, (119587/200000)⟩⟩]
def state67 : List Endpoint := [⟨49, true, (119587/200000)⟩, ⟨35, true, (25439/40000)⟩, ⟨34, true, (94061/200000)⟩, ⟨24, true, (319961/1000000)⟩, ⟨467, true, (48469/250000)⟩, ⟨379, true, (14167/100000)⟩, ⟨79, true, (21983/100000)⟩, ⟨689, true, (119193/500000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 42, [91, 29, 78], ⟨15, true, (221689/500000)⟩⟩, ⟨.polynomial 43, [92, 7, 78], ⟨59, true, (40583/100000)⟩⟩, ⟨.polynomial 46, [50, 30, 85], ⟨239, true, (431611/1000000)⟩⟩, ⟨.polynomial 47, [90, 89, 15], ⟨245, true, (202139/500000)⟩⟩, ⟨.polynomial 122, [91, 24, 15], ⟨124, true, (15117/25000)⟩⟩, ⟨.polynomial 143, [68, 32, 84], ⟨247, false, (269723/500000)⟩⟩, ⟨.polynomial 135, [16, 14, 84], ⟨125, true, (16457/31250)⟩⟩, ⟨.polynomial 95, [93, 22, 54], ⟨258, true, (493459/1000000)⟩⟩]
def state68 : List Endpoint := [⟨258, true, (493459/1000000)⟩, ⟨125, true, (16457/31250)⟩, ⟨247, false, (269723/500000)⟩, ⟨124, true, (15117/25000)⟩, ⟨245, true, (202139/500000)⟩, ⟨239, true, (431611/1000000)⟩, ⟨59, true, (40583/100000)⟩, ⟨15, true, (221689/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 48, [18, 35, 85], ⟨259, true, (22281/50000)⟩⟩, ⟨.polynomial 97, [59, 24, 55], ⟨278, true, (43073/100000)⟩⟩, ⟨.polynomial 109, [24, 94, 21], ⟨134, true, (290717/500000)⟩⟩, ⟨.polynomial 51, [95, 55, 33], ⟨137, true, (391641/1000000)⟩⟩, ⟨.polynomial 52, [96, 95, 33], ⟨139, true, (203773/500000)⟩⟩, ⟨.polynomial 123, [39, 93, 91], ⟨145, true, (17603/62500)⟩⟩, ⟨.polynomial 110, [94, 93, 38], ⟨149, true, (300803/1000000)⟩⟩, ⟨.polynomial 54, [40, 94, 90], ⟨489, true, (409537/1000000)⟩⟩]
def state69 : List Endpoint := [⟨489, true, (409537/1000000)⟩, ⟨149, true, (300803/1000000)⟩, ⟨145, true, (17603/62500)⟩, ⟨139, true, (203773/500000)⟩, ⟨137, true, (391641/1000000)⟩, ⟨134, true, (290717/500000)⟩, ⟨278, true, (43073/100000)⟩, ⟨259, true, (22281/50000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 98, [94, 67, 38], ⟨156, true, (193059/500000)⟩⟩, ⟨.polynomial 99, [26, 94, 92], ⟨589, true, (354739/1000000)⟩⟩, ⟨.polynomial 59, [14, 84], ⟨345, true, (22333/125000)⟩⟩, ⟨.polynomial 60, [18], ⟨13, true, (221689/500000)⟩⟩, ⟨.polynomial 61, [6], ⟨134, false, (44897/62500)⟩⟩, ⟨.polynomial 61, [10], ⟨145, false, (209283/500000)⟩⟩, ⟨.polynomial 62, [3], ⟨135, false, (102667/125000)⟩⟩, ⟨.polynomial 62, [65], ⟨345, false, (275781/1000000)⟩⟩]
def state70 : List Endpoint := [⟨345, false, (275781/1000000)⟩, ⟨135, false, (102667/125000)⟩, ⟨145, false, (209283/500000)⟩, ⟨134, false, (44897/62500)⟩, ⟨13, true, (221689/500000)⟩, ⟨345, true, (22333/125000)⟩, ⟨589, true, (354739/1000000)⟩, ⟨156, true, (193059/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [98, 38, 116, 60, 115, 55, 50], ⟨567, true, (106317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [97, 108, 41, 61, 65, 110, 9], ⟨468, true, (97787/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [96, 104, 55, 117, 45, 112, 46], ⟨267, true, (117499/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [97, 105, 56, 118, 29, 8, 16], ⟨347, true, (278807/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [98, 106, 57, 119, 29, 70], ⟨357, true, (98079/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [99, 107, 58, 120, 9, 6], ⟨137, false, (1041/2000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [100, 108, 59, 121, 67, 65, 69], ⟨378, true, (176287/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [100, 108, 37, 122, 34, 27, 74], ⟨247, true, (408309/1000000)⟩⟩]
def state71 : List Endpoint := [⟨247, true, (408309/1000000)⟩, ⟨378, true, (176287/1000000)⟩, ⟨137, false, (1041/2000)⟩, ⟨357, true, (98079/500000)⟩, ⟨347, true, (278807/1000000)⟩, ⟨267, true, (117499/1000000)⟩, ⟨468, true, (97787/500000)⟩, ⟨567, true, (106317/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [99, 39, 48, 121, 128, 120, 29], ⟨236, true, (129031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [98, 116, 61, 0, 25, 68, 15], ⟨568, true, (65851/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [99, 117, 62, 1, 24, 3, 109], ⟨678, true, (7149/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [29, 39, 8, 122, 93, 19, 110], ⟨689, false, (5797/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [99, 115, 63, 4, 99], ⟨279, false, (85279/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,5, false⟩, [99, 115, 45, 47, 33, 23], ⟨457, true, (47931/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [97, 114, 53, 58, 65, 62, 113], ⟨679, true, (111697/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [18, 50, 123, 53, 41, 19], ⟨36, true, (91757/500000)⟩⟩]
def state72 : List Endpoint := [⟨36, true, (91757/500000)⟩, ⟨679, true, (111697/1000000)⟩, ⟨457, true, (47931/500000)⟩, ⟨279, false, (85279/250000)⟩, ⟨689, false, (5797/15625)⟩, ⟨678, true, (7149/40000)⟩, ⟨568, true, (65851/250000)⟩, ⟨236, true, (129031/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨36, true, (91757/500000)⟩, ⟨679, true, (111697/1000000)⟩, ⟨457, true, (47931/500000)⟩, ⟨279, false, (85279/250000)⟩, ⟨689, false, (5797/15625)⟩, ⟨678, true, (7149/40000)⟩, ⟨568, true, (65851/250000)⟩, ⟨236, true, (129031/1000000)⟩, ⟨247, true, (408309/1000000)⟩, ⟨137, false, (1041/2000)⟩, ⟨357, true, (98079/500000)⟩, ⟨347, true, (278807/1000000)⟩, ⟨267, true, (117499/1000000)⟩, ⟨468, true, (97787/500000)⟩, ⟨567, true, (106317/1000000)⟩, ⟨345, false, (275781/1000000)⟩, ⟨135, false, (102667/125000)⟩, ⟨145, false, (209283/500000)⟩, ⟨134, false, (44897/62500)⟩, ⟨13, true, (221689/500000)⟩, ⟨345, true, (22333/125000)⟩, ⟨589, true, (354739/1000000)⟩, ⟨156, true, (193059/500000)⟩, ⟨489, true, (409537/1000000)⟩, ⟨149, true, (300803/1000000)⟩, ⟨139, true, (203773/500000)⟩, ⟨137, true, (391641/1000000)⟩, ⟨134, true, (290717/500000)⟩, ⟨259, true, (22281/50000)⟩, ⟨125, true, (16457/31250)⟩, ⟨124, true, (15117/25000)⟩, ⟨245, true, (202139/500000)⟩, ⟨59, true, (40583/100000)⟩, ⟨15, true, (221689/500000)⟩, ⟨49, true, (119587/200000)⟩, ⟨24, true, (319961/1000000)⟩, ⟨467, true, (48469/250000)⟩, ⟨379, true, (14167/100000)⟩, ⟨257, true, (142641/1000000)⟩, ⟨456, true, (109139/500000)⟩, ⟨356, true, (47373/250000)⟩, ⟨346, true, (198679/1000000)⟩, ⟨268, true, (14037/100000)⟩, ⟨69, true, (181997/500000)⟩, ⟨67, true, (200843/1000000)⟩, ⟨56, true, (267857/1000000)⟩, ⟨26, true, (133961/1000000)⟩, ⟨167, true, (37439/200000)⟩, ⟨478, true, (223537/1000000)⟩, ⟨269, true, (105249/500000)⟩, ⟨248, true, (10041/50000)⟩, ⟨389, true, (265943/1000000)⟩, ⟨138, true, (301769/1000000)⟩, ⟨135, true, (724219/1000000)⟩, ⟨367, true, (55723/500000)⟩, ⟨368, true, (115769/1000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 33, 35, 36, 38, 39, 40, 43, 44, 45, 50, 52, 53, 54, 55, 56, 57, 58, 59, 62, 65, 68, 73, 74, 79, 82, 84, 85, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 22, 82, 40, 15, 17], ⟨456, false, (19003/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 77, 27, 11, 95, 94, 93], ⟨27, true, (25907/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [18, 78, 28, 12, 21, 35], ⟨17, true, (261621/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [19, 79, 29, 13, 18, 21], ⟨347, false, (21299/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 51, 58, 86, 57, 14], ⟨356, true, (190113/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [62, 78, 82, 53, 46, 60, 86], ⟨367, true, (22381/200000)⟩⟩, ⟨.polynomial 64, [18, 7], ⟨249, true, (368023/500000)⟩⟩, ⟨.polynomial 65, [1, 21], ⟨135, true, (45317/62500)⟩⟩]
def state73 : List Endpoint := [⟨135, true, (45317/62500)⟩, ⟨249, true, (368023/500000)⟩, ⟨367, true, (22381/200000)⟩, ⟨356, true, (190113/1000000)⟩, ⟨347, false, (21299/50000)⟩, ⟨17, true, (261621/1000000)⟩, ⟨27, true, (25907/125000)⟩, ⟨456, false, (19003/62500)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 124, [8, 98, 49], ⟨34, true, (475193/1000000)⟩⟩, ⟨.polynomial 136, [9, 54, 4], ⟨35, true, (160371/250000)⟩⟩, ⟨.polynomial 67, [10, 54, 4], ⟨37, true, (248131/500000)⟩⟩, ⟨.polynomial 68, [11, 54, 92], ⟨39, true, (160127/250000)⟩⟩, ⟨.polynomial 69, [102, 99, 25], ⟨48, true, (190787/500000)⟩⟩, ⟨.polynomial 70, [102, 10, 89], ⟨15, true, (447621/1000000)⟩⟩, ⟨.polynomial 137, [59, 101, 20], ⟨58, true, (624261/1000000)⟩⟩, ⟨.polynomial 0, [22, 99, 10], ⟨235, true, (25759/62500)⟩⟩]
def state74 : List Endpoint := [⟨235, true, (25759/62500)⟩, ⟨58, true, (624261/1000000)⟩, ⟨15, true, (447621/1000000)⟩, ⟨48, true, (190787/500000)⟩, ⟨39, true, (160127/250000)⟩, ⟨37, true, (248131/500000)⟩, ⟨35, true, (160371/250000)⟩, ⟨34, true, (475193/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 100, [23, 28, 10], ⟨237, true, (71687/200000)⟩⟩, ⟨.polynomial 112, [24, 66, 98], ⟨239, true, (432529/1000000)⟩⟩, ⟨.polynomial 102, [102, 60, 24], ⟨258, true, (248387/500000)⟩⟩, ⟨.polynomial 73, [31, 61, 24], ⟨278, true, (218297/500000)⟩⟩, ⟨.polynomial 2, [31, 57, 97], ⟨349, true, (513477/1000000)⟩⟩, ⟨.polynomial 138, [31, 58, 96], ⟨359, true, (107707/250000)⟩⟩, ⟨.polynomial 125, [104, 16, 69], ⟨137, true, (3921/10000)⟩⟩, ⟨.polynomial 113, [25, 101, 99], ⟨145, true, (140931/500000)⟩⟩]
def state75 : List Endpoint := [⟨145, true, (140931/500000)⟩, ⟨137, true, (3921/10000)⟩, ⟨359, true, (107707/250000)⟩, ⟨349, true, (513477/1000000)⟩, ⟨278, true, (218297/500000)⟩, ⟨258, true, (248387/500000)⟩, ⟨239, true, (432529/1000000)⟩, ⟨237, true, (71687/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 104, [60, 101, 25], ⟨469, true, (398573/1000000)⟩⟩, ⟨.polynomial 126, [39, 100, 26], ⟨569, true, (155507/500000)⟩⟩, ⟨.polynomial 5, [112, 19, 8, 76, 84], ⟨234, true, (198863/1000000)⟩⟩, ⟨.polynomial 114, [121, 19, 46, 11, 99], ⟨123, true, (290147/1000000)⟩⟩, ⟨.polynomial 127, [122, 79, 16, 114, 93], ⟨38, true, (147661/1000000)⟩⟩, ⟨.polynomial 144, [101, 47, 48, 49, 21], ⟨34, false, (744963/1000000)⟩⟩, ⟨.polynomial 145, [21, 112, 49, 71, 48], ⟨36, true, (184147/1000000)⟩⟩, ⟨.polynomial 9, [51, 83, 114, 23, 49], ⟨358, true, (42231/250000)⟩⟩]
def state76 : List Endpoint := [⟨358, true, (42231/250000)⟩, ⟨36, true, (184147/1000000)⟩, ⟨34, false, (744963/1000000)⟩, ⟨38, true, (147661/1000000)⟩, ⟨123, true, (290147/1000000)⟩, ⟨234, true, (198863/1000000)⟩, ⟨569, true, (155507/500000)⟩, ⟨469, true, (398573/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 11, [115, 57, 11, 84, 50], ⟨389, true, (134233/500000)⟩⟩, ⟨.polynomial 105, [6, 113, 64, 116, 48], ⟨248, true, (203393/1000000)⟩⟩, ⟨.polynomial 14, [64, 57, 0, 58, 97], ⟨148, true, (45823/125000)⟩⟩, ⟨.polynomial 128, [128, 11, 21, 66, 97], ⟨45, true, (84653/250000)⟩⟩, ⟨.polynomial 16, [26, 112, 125, 28, 105], ⟨357, true, (49269/250000)⟩⟩, ⟨.polynomial 146, [52, 93, 5, 13, 29], ⟨458, false, (30297/125000)⟩⟩, ⟨.polynomial 129, [57, 14, 24, 65, 54], ⟨14, true, (58629/125000)⟩⟩, ⟨.polynomial 79, [58, 115, 25, 16, 55], ⟨17, true, (131947/500000)⟩⟩]
def state77 : List Endpoint := [⟨17, true, (131947/500000)⟩, ⟨14, true, (58629/125000)⟩, ⟨458, false, (30297/125000)⟩, ⟨357, true, (49269/250000)⟩, ⟨45, true, (84653/250000)⟩, ⟨148, true, (45823/125000)⟩, ⟨248, true, (203393/1000000)⟩, ⟨389, true, (134233/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨17, true, (131947/500000)⟩, ⟨14, true, (58629/125000)⟩, ⟨458, false, (30297/125000)⟩, ⟨357, true, (49269/250000)⟩, ⟨45, true, (84653/250000)⟩, ⟨148, true, (45823/125000)⟩, ⟨248, true, (203393/1000000)⟩, ⟨389, true, (134233/500000)⟩, ⟨358, true, (42231/250000)⟩, ⟨36, true, (184147/1000000)⟩, ⟨34, false, (744963/1000000)⟩, ⟨38, true, (147661/1000000)⟩, ⟨123, true, (290147/1000000)⟩, ⟨569, true, (155507/500000)⟩, ⟨469, true, (398573/1000000)⟩, ⟨145, true, (140931/500000)⟩, ⟨137, true, (3921/10000)⟩, ⟨359, true, (107707/250000)⟩, ⟨349, true, (513477/1000000)⟩, ⟨278, true, (218297/500000)⟩, ⟨258, true, (248387/500000)⟩, ⟨237, true, (71687/200000)⟩, ⟨58, true, (624261/1000000)⟩, ⟨15, true, (447621/1000000)⟩, ⟨48, true, (190787/500000)⟩, ⟨37, true, (248131/500000)⟩, ⟨34, true, (475193/1000000)⟩, ⟨135, true, (45317/62500)⟩, ⟨249, true, (368023/500000)⟩, ⟨367, true, (22381/200000)⟩, ⟨347, false, (21299/50000)⟩, ⟨27, true, (25907/125000)⟩, ⟨456, false, (19003/62500)⟩, ⟨279, false, (85279/250000)⟩, ⟨689, false, (5797/15625)⟩, ⟨678, true, (7149/40000)⟩, ⟨236, true, (129031/1000000)⟩, ⟨247, true, (408309/1000000)⟩, ⟨267, true, (117499/1000000)⟩, ⟨468, true, (97787/500000)⟩, ⟨567, true, (106317/1000000)⟩, ⟨135, false, (102667/125000)⟩, ⟨134, false, (44897/62500)⟩, ⟨13, true, (221689/500000)⟩, ⟨345, true, (22333/125000)⟩, ⟨589, true, (354739/1000000)⟩, ⟨489, true, (409537/1000000)⟩, ⟨139, true, (203773/500000)⟩, ⟨134, true, (290717/500000)⟩, ⟨259, true, (22281/50000)⟩, ⟨125, true, (16457/31250)⟩, ⟨245, true, (202139/500000)⟩, ⟨59, true, (40583/100000)⟩, ⟨49, true, (119587/200000)⟩, ⟨24, true, (319961/1000000)⟩, ⟨467, true, (48469/250000)⟩, ⟨379, true, (14167/100000)⟩, ⟨257, true, (142641/1000000)⟩, ⟨456, true, (109139/500000)⟩, ⟨26, true, (133961/1000000)⟩, ⟨138, true, (301769/1000000)⟩, ⟨368, true, (115769/1000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 29, 31, 32, 33, 34, 36, 38, 39, 43, 44, 45, 47, 48, 52, 53, 54, 56, 58, 59, 60, 61, 63, 65, 67, 68, 69, 71, 72, 74, 75, 76, 77, 78, 79, 86, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 130, [91, 13, 90, 14, 32], ⟨269, true, (217043/1000000)⟩⟩, ⟨.polynomial 106, [22, 84, 38, 57, 31], ⟨279, true, (107023/500000)⟩⟩, ⟨.polynomial 139, [39, 84, 59, 86, 68], ⟨457, true, (48233/500000)⟩⟩, ⟨.polynomial 80, [40, 82, 22, 86, 36], ⟨478, true, (230349/1000000)⟩⟩, ⟨.polynomial 107, [20, 87, 60, 88, 34], ⟨179, true, (29133/250000)⟩⟩, ⟨.polynomial 81, [49, 5, 20, 30, 53, 100, 46], ⟨47, true, (58709/200000)⟩⟩, ⟨.polynomial 24, [94, 63, 35, 56, 22, 96, 78], ⟨167, true, (2974/15625)⟩⟩, ⟨.polynomial 25, [95, 56, 94, 57, 54, 97, 79], ⟨169, true, (3512/15625)⟩⟩]
def state78 : List Endpoint := [⟨169, true, (3512/15625)⟩, ⟨167, true, (2974/15625)⟩, ⟨47, true, (58709/200000)⟩, ⟨179, true, (29133/250000)⟩, ⟨478, true, (230349/1000000)⟩, ⟨457, true, (48233/500000)⟩, ⟨279, true, (107023/500000)⟩, ⟨269, true, (217043/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 82, [35, 67, 31, 44, 51, 98, 86], ⟨126, true, (45493/200000)⟩⟩, ⟨.polynomial 119, [63, 97, 100, 52, 105, 21, 51], ⟨26, true, (136387/1000000)⟩⟩, ⟨.polynomial 131, [14, 98, 68, 53, 106, 37, 52], ⟨56, true, (17027/62500)⟩⟩, ⟨.polynomial 132, [107, 27, 66, 54, 5, 99, 53], ⟨67, true, (52107/250000)⟩⟩, ⟨.polynomial 85, [108, 59, 26, 55, 65, 100, 54], ⟨69, true, (188089/500000)⟩⟩, ⟨.polynomial 147, [80, 55, 64, 73, 99, 25, 40], ⟨248, false, (28483/62500)⟩⟩, ⟨.polynomial 120, [105, 74, 53, 26, 20, 102, 56], ⟨268, true, (144393/1000000)⟩⟩, ⟨.polynomial 140, [39, 102, 61, 24, 68, 76, 88], ⟨346, true, (12881/62500)⟩⟩]
def state79 : List Endpoint := [⟨346, true, (12881/62500)⟩, ⟨268, true, (144393/1000000)⟩, ⟨248, false, (28483/62500)⟩, ⟨69, true, (188089/500000)⟩, ⟨67, true, (52107/250000)⟩, ⟨56, true, (17027/62500)⟩, ⟨26, true, (136387/1000000)⟩, ⟨126, true, (45493/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 141, [38, 103, 61, 25, 68, 77, 89], ⟨356, true, (12183/62500)⟩⟩, ⟨.polynomial 28, [68, 104, 107, 35, 108, 34, 88], ⟨456, true, (43937/200000)⟩⟩, ⟨.polynomial 88, [45, 114, 41, 2, 61, 0, 96], ⟨146, true, (149087/500000)⟩⟩, ⟨.polynomial 31, [118, 102, 114, 47, 50, 104, 95], ⟨257, true, (71541/500000)⟩⟩, ⟨.polynomial 108, [0, 66, 39, 105, 40, 103, 89], ⟨578, true, (172597/1000000)⟩⟩, ⟨.polynomial 121, [75, 16, 49, 21, 118, 105, 97], ⟨127, true, (298783/1000000)⟩⟩, ⟨.polynomial 90, [66, 102, 37, 83, 49, 61, 64], ⟨568, true, (132979/500000)⟩⟩, ⟨.polynomial 148, [112, 22, 29, 110, 115, 37, 57], ⟨234, true, (205299/1000000)⟩⟩]
def state80 : List Endpoint := [⟨234, true, (205299/1000000)⟩, ⟨568, true, (132979/500000)⟩, ⟨127, true, (298783/1000000)⟩, ⟨578, true, (172597/1000000)⟩, ⟨257, true, (71541/500000)⟩, ⟨146, true, (149087/500000)⟩, ⟨456, true, (43937/200000)⟩, ⟨356, true, (12183/62500)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨234, true, (205299/1000000)⟩, ⟨568, true, (132979/500000)⟩, ⟨127, true, (298783/1000000)⟩, ⟨578, true, (172597/1000000)⟩, ⟨257, true, (71541/500000)⟩, ⟨146, true, (149087/500000)⟩, ⟨456, true, (43937/200000)⟩, ⟨356, true, (12183/62500)⟩, ⟨346, true, (12881/62500)⟩, ⟨268, true, (144393/1000000)⟩, ⟨248, false, (28483/62500)⟩, ⟨69, true, (188089/500000)⟩, ⟨67, true, (52107/250000)⟩, ⟨56, true, (17027/62500)⟩, ⟨26, true, (136387/1000000)⟩, ⟨126, true, (45493/200000)⟩, ⟨169, true, (3512/15625)⟩, ⟨167, true, (2974/15625)⟩, ⟨47, true, (58709/200000)⟩, ⟨179, true, (29133/250000)⟩, ⟨478, true, (230349/1000000)⟩, ⟨457, true, (48233/500000)⟩, ⟨279, true, (107023/500000)⟩, ⟨269, true, (217043/1000000)⟩, ⟨17, true, (131947/500000)⟩, ⟨14, true, (58629/125000)⟩, ⟨458, false, (30297/125000)⟩, ⟨357, true, (49269/250000)⟩, ⟨148, true, (45823/125000)⟩, ⟨389, true, (134233/500000)⟩, ⟨358, true, (42231/250000)⟩, ⟨36, true, (184147/1000000)⟩, ⟨34, false, (744963/1000000)⟩, ⟨38, true, (147661/1000000)⟩, ⟨469, true, (398573/1000000)⟩, ⟨48, true, (190787/500000)⟩, ⟨34, true, (475193/1000000)⟩, ⟨135, true, (45317/62500)⟩, ⟨367, true, (22381/200000)⟩, ⟨678, true, (7149/40000)⟩, ⟨236, true, (129031/1000000)⟩, ⟨247, true, (408309/1000000)⟩, ⟨267, true, (117499/1000000)⟩, ⟨567, true, (106317/1000000)⟩, ⟨134, false, (44897/62500)⟩, ⟨13, true, (221689/500000)⟩, ⟨489, true, (409537/1000000)⟩, ⟨379, true, (14167/100000)⟩, ⟨138, true, (301769/1000000)⟩, ⟨368, true, (115769/1000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 38, 48, 50, 51, 53, 59, 60, 61, 62, 64, 66, 67, 70, 80, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 91, [28, 75, 48, 34, 77, 16, 44], ⟨689, true, (30499/125000)⟩⟩, ⟨.polynomial 133, [37, 20, 26, 48, 46, 72, 45], ⟨79, true, (226987/1000000)⟩⟩, ⟨.polynomial 37, [39, 69, 50, 71, 32, 21, 52], ⟨379, true, (142217/1000000)⟩⟩, ⟨.polynomial 142, [82, 70, 45, 49, 44, 2, 55], ⟨467, true, (200247/1000000)⟩⟩, ⟨.polynomial 38, [18, 88, 83], ⟨24, true, (322387/1000000)⟩⟩, ⟨.polynomial 92, [36, 89, 13], ⟨34, true, (483243/1000000)⟩⟩, ⟨.polynomial 134, [37, 19, 13], ⟨35, true, (651507/1000000)⟩⟩, ⟨.polynomial 93, [25, 5, 78], ⟨49, true, (153383/250000)⟩⟩]
def state81 : List Endpoint := [⟨49, true, (153383/250000)⟩, ⟨35, true, (651507/1000000)⟩, ⟨34, true, (483243/1000000)⟩, ⟨24, true, (322387/1000000)⟩, ⟨467, true, (200247/1000000)⟩, ⟨379, true, (142217/1000000)⟩, ⟨79, true, (226987/1000000)⟩, ⟨689, true, (30499/125000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 42, [91, 32, 78], ⟨15, true, (224947/500000)⟩⟩, ⟨.polynomial 43, [92, 7, 78], ⟨59, true, (412987/1000000)⟩⟩, ⟨.polynomial 46, [50, 33, 85], ⟨239, true, (219537/500000)⟩⟩, ⟨.polynomial 47, [90, 89, 17], ⟨245, true, (81137/200000)⟩⟩, ⟨.polynomial 122, [91, 27, 17], ⟨124, true, (618639/1000000)⟩⟩, ⟨.polynomial 143, [70, 35, 84], ⟨247, false, (535379/1000000)⟩⟩, ⟨.polynomial 135, [18, 16, 84], ⟨125, true, (106973/200000)⟩⟩, ⟨.polynomial 95, [93, 24, 16], ⟨258, true, (503351/1000000)⟩⟩]
def state82 : List Endpoint := [⟨258, true, (503351/1000000)⟩, ⟨125, true, (106973/200000)⟩, ⟨247, false, (535379/1000000)⟩, ⟨124, true, (618639/1000000)⟩, ⟨245, true, (81137/200000)⟩, ⟨239, true, (219537/500000)⟩, ⟨59, true, (412987/1000000)⟩, ⟨15, true, (224947/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 48, [20, 38, 85], ⟨259, true, (28133/62500)⟩⟩, ⟨.polynomial 97, [59, 26, 56], ⟨278, true, (440617/1000000)⟩⟩, ⟨.polynomial 109, [26, 94, 23], ⟨134, true, (59727/100000)⟩⟩, ⟨.polynomial 51, [95, 57, 36], ⟨137, true, (395241/1000000)⟩⟩, ⟨.polynomial 52, [96, 95, 36], ⟨139, true, (25673/62500)⟩⟩, ⟨.polynomial 123, [42, 93, 91], ⟨145, true, (141233/500000)⟩⟩, ⟨.polynomial 110, [94, 93, 41], ⟨149, true, (75633/250000)⟩⟩, ⟨.polynomial 54, [43, 94, 90], ⟨489, true, (416349/1000000)⟩⟩]
def state83 : List Endpoint := [⟨489, true, (416349/1000000)⟩, ⟨149, true, (75633/250000)⟩, ⟨145, true, (141233/500000)⟩, ⟨139, true, (25673/62500)⟩, ⟨137, true, (395241/1000000)⟩, ⟨134, true, (59727/100000)⟩, ⟨278, true, (440617/1000000)⟩, ⟨259, true, (28133/62500)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 98, [94, 67, 41], ⟨156, true, (389653/1000000)⟩⟩, ⟨.polynomial 99, [28, 94, 92], ⟨589, true, (358597/1000000)⟩⟩, ⟨.polynomial 59, [14, 86], ⟨345, true, (89643/500000)⟩⟩, ⟨.polynomial 60, [18], ⟨13, true, (224947/500000)⟩⟩, ⟨.polynomial 61, [6], ⟨134, false, (358767/500000)⟩⟩, ⟨.polynomial 61, [10], ⟨145, false, (40273/100000)⟩⟩, ⟨.polynomial 62, [3], ⟨135, false, (410357/500000)⟩⟩, ⟨.polynomial 62, [68], ⟨345, false, (17183/62500)⟩⟩]
def state84 : List Endpoint := [⟨345, false, (17183/62500)⟩, ⟨135, false, (410357/500000)⟩, ⟨145, false, (40273/100000)⟩, ⟨134, false, (358767/500000)⟩, ⟨13, true, (224947/500000)⟩, ⟨345, true, (89643/500000)⟩, ⟨589, true, (358597/1000000)⟩, ⟨156, true, (389653/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [64, 40, 116, 63, 115, 59, 53], ⟨567, true, (106849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [98, 108, 44, 64, 68, 110, 9], ⟨468, true, (199873/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [97, 104, 58, 117, 48, 112, 49], ⟨267, true, (14831/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [98, 105, 59, 118, 29, 8, 16], ⟨347, true, (283399/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [99, 106, 60, 119, 29, 73], ⟨357, true, (198521/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [100, 107, 61, 120, 70, 67, 85], ⟨378, true, (89293/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [99, 37, 49, 119, 126, 118, 27], ⟨236, true, (5193/40000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [98, 114, 62, 0, 23, 69, 13], ⟨568, true, (133267/500000)⟩⟩]
def state85 : List Endpoint := [⟨568, true, (133267/500000)⟩, ⟨236, true, (5193/40000)⟩, ⟨378, true, (89293/500000)⟩, ⟨357, true, (198521/1000000)⟩, ⟨347, true, (283399/1000000)⟩, ⟨267, true, (14831/125000)⟩, ⟨468, true, (199873/1000000)⟩, ⟨567, true, (106849/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨568, true, (133267/500000)⟩, ⟨236, true, (5193/40000)⟩, ⟨378, true, (89293/500000)⟩, ⟨357, true, (198521/1000000)⟩, ⟨347, true, (283399/1000000)⟩, ⟨267, true, (14831/125000)⟩, ⟨468, true, (199873/1000000)⟩, ⟨567, true, (106849/1000000)⟩, ⟨345, false, (17183/62500)⟩, ⟨135, false, (410357/500000)⟩, ⟨145, false, (40273/100000)⟩, ⟨134, false, (358767/500000)⟩, ⟨13, true, (224947/500000)⟩, ⟨345, true, (89643/500000)⟩, ⟨589, true, (358597/1000000)⟩, ⟨156, true, (389653/1000000)⟩, ⟨489, true, (416349/1000000)⟩, ⟨149, true, (75633/250000)⟩, ⟨145, true, (141233/500000)⟩, ⟨139, true, (25673/62500)⟩, ⟨137, true, (395241/1000000)⟩, ⟨134, true, (59727/100000)⟩, ⟨278, true, (440617/1000000)⟩, ⟨259, true, (28133/62500)⟩, ⟨125, true, (106973/200000)⟩, ⟨247, false, (535379/1000000)⟩, ⟨124, true, (618639/1000000)⟩, ⟨245, true, (81137/200000)⟩, ⟨59, true, (412987/1000000)⟩, ⟨15, true, (224947/500000)⟩, ⟨49, true, (153383/250000)⟩, ⟨34, true, (483243/1000000)⟩, ⟨24, true, (322387/1000000)⟩, ⟨467, true, (200247/1000000)⟩, ⟨379, true, (142217/1000000)⟩, ⟨234, true, (205299/1000000)⟩, ⟨257, true, (71541/500000)⟩, ⟨146, true, (149087/500000)⟩, ⟨456, true, (43937/200000)⟩, ⟨356, true, (12183/62500)⟩, ⟨346, true, (12881/62500)⟩, ⟨268, true, (144393/1000000)⟩, ⟨248, false, (28483/62500)⟩, ⟨69, true, (188089/500000)⟩, ⟨67, true, (52107/250000)⟩, ⟨56, true, (17027/62500)⟩, ⟨26, true, (136387/1000000)⟩, ⟨126, true, (45493/200000)⟩, ⟨167, true, (2974/15625)⟩, ⟨179, true, (29133/250000)⟩, ⟨478, true, (230349/1000000)⟩, ⟨279, true, (107023/500000)⟩, ⟨269, true, (217043/1000000)⟩, ⟨458, false, (30297/125000)⟩, ⟨389, true, (134233/500000)⟩, ⟨138, true, (301769/1000000)⟩, ⟨368, true, (115769/1000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨128, false, (1491048180461/2000000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 34, 35, 36, 37, 40, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 62, 63, 66, 69, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [66, 81, 52, 1, 22, 2, 73], ⟨678, true, (45541/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,8, false⟩, [66, 39, 85, 86, 43, 54], ⟨468, false, (171261/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [27, 35, 7, 87, 61, 18, 75], ⟨689, false, (363829/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [63, 77, 44, 50, 54, 52, 76], ⟨679, true, (112657/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [15, 41, 86, 44, 35, 16], ⟨36, true, (38371/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 20, 87, 44, 13, 15], ⟨456, false, (148209/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 82, 26, 9, 100, 99, 98], ⟨27, true, (208393/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [16, 83, 27, 10, 19, 36], ⟨17, true, (6691/25000)⟩⟩]
def state86 : List Endpoint := [⟨17, true, (6691/25000)⟩, ⟨27, true, (208393/1000000)⟩, ⟨456, false, (148209/500000)⟩, ⟨36, true, (38371/200000)⟩, ⟨679, true, (112657/1000000)⟩, ⟨689, false, (363829/1000000)⟩, ⟨468, false, (171261/500000)⟩, ⟨678, true, (45541/250000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [17, 84, 28, 11, 16, 19], ⟨347, false, (16923/40000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [67, 82, 86, 59, 49, 65, 90], ⟨367, true, (112997/1000000)⟩⟩, ⟨.polynomial 64, [15, 6], ⟨249, true, (147631/200000)⟩⟩, ⟨.polynomial 65, [1, 18], ⟨135, true, (90837/125000)⟩⟩, ⟨.polynomial 124, [7, 102, 52], ⟨34, true, (490951/1000000)⟩⟩, ⟨.polynomial 136, [8, 58, 52], ⟨35, true, (131843/200000)⟩⟩, ⟨.polynomial 67, [9, 58, 4], ⟨37, true, (1604/3125)⟩⟩, ⟨.polynomial 68, [10, 58, 96], ⟨39, true, (661033/1000000)⟩⟩]
def state87 : List Endpoint := [⟨39, true, (661033/1000000)⟩, ⟨37, true, (1604/3125)⟩, ⟨35, true, (131843/200000)⟩, ⟨34, true, (490951/1000000)⟩, ⟨135, true, (90837/125000)⟩, ⟨249, true, (147631/200000)⟩, ⟨367, true, (112997/1000000)⟩, ⟨347, false, (16923/40000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 69, [106, 103, 22], ⟨48, true, (385873/1000000)⟩⟩, ⟨.polynomial 70, [106, 9, 93], ⟨15, true, (11341/25000)⟩⟩, ⟨.polynomial 137, [63, 105, 18], ⟨58, true, (315983/500000)⟩⟩, ⟨.polynomial 0, [20, 103, 58], ⟨235, true, (417753/1000000)⟩⟩, ⟨.polynomial 100, [21, 25, 10], ⟨237, true, (36147/100000)⟩⟩, ⟨.polynomial 149, [106, 26, 54], ⟨247, true, (82379/200000)⟩⟩, ⟨.polynomial 150, [86, 0, 99], ⟨279, false, (33753/100000)⟩⟩, ⟨.polynomial 73, [28, 64, 22], ⟨278, true, (89041/200000)⟩⟩]
def state88 : List Endpoint := [⟨278, true, (89041/200000)⟩, ⟨279, false, (33753/100000)⟩, ⟨247, true, (82379/200000)⟩, ⟨237, true, (36147/100000)⟩, ⟨235, true, (417753/1000000)⟩, ⟨58, true, (315983/500000)⟩, ⟨15, true, (11341/25000)⟩, ⟨48, true, (385873/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 2, [28, 58, 101], ⟨349, true, (64827/125000)⟩⟩, ⟨.polynomial 138, [28, 59, 100], ⟨359, true, (216869/500000)⟩⟩, ⟨.polynomial 125, [108, 16, 74], ⟨137, true, (396333/1000000)⟩⟩, ⟨.polynomial 104, [60, 104, 23], ⟨469, true, (25369/62500)⟩⟩, ⟨.polynomial 151, [104, 35, 76], ⟨156, true, (78037/200000)⟩⟩, ⟨.polynomial 126, [36, 104, 25], ⟨569, true, (156253/500000)⟩⟩, ⟨.polynomial 114, [124, 18, 42, 10, 102], ⟨123, true, (74091/250000)⟩⟩, ⟨.polynomial 127, [125, 85, 15, 117, 97], ⟨38, true, (18927/125000)⟩⟩]
def state89 : List Endpoint := [⟨38, true, (18927/125000)⟩, ⟨123, true, (74091/250000)⟩, ⟨569, true, (156253/500000)⟩, ⟨156, true, (78037/200000)⟩, ⟨469, true, (25369/62500)⟩, ⟨137, true, (396333/1000000)⟩, ⟨359, true, (216869/500000)⟩, ⟨349, true, (64827/125000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨38, true, (18927/125000)⟩, ⟨123, true, (74091/250000)⟩, ⟨569, true, (156253/500000)⟩, ⟨156, true, (78037/200000)⟩, ⟨469, true, (25369/62500)⟩, ⟨137, true, (396333/1000000)⟩, ⟨359, true, (216869/500000)⟩, ⟨349, true, (64827/125000)⟩, ⟨278, true, (89041/200000)⟩, ⟨279, false, (33753/100000)⟩, ⟨247, true, (82379/200000)⟩, ⟨237, true, (36147/100000)⟩, ⟨58, true, (315983/500000)⟩, ⟨15, true, (11341/25000)⟩, ⟨48, true, (385873/1000000)⟩, ⟨39, true, (661033/1000000)⟩, ⟨37, true, (1604/3125)⟩, ⟨35, true, (131843/200000)⟩, ⟨34, true, (490951/1000000)⟩, ⟨135, true, (90837/125000)⟩, ⟨249, true, (147631/200000)⟩, ⟨367, true, (112997/1000000)⟩, ⟨347, false, (16923/40000)⟩, ⟨27, true, (208393/1000000)⟩, ⟨456, false, (148209/500000)⟩, ⟨689, false, (363829/1000000)⟩, ⟨468, false, (171261/500000)⟩, ⟨678, true, (45541/250000)⟩, ⟨236, true, (5193/40000)⟩, ⟨267, true, (14831/125000)⟩, ⟨468, true, (199873/1000000)⟩, ⟨345, false, (17183/62500)⟩, ⟨135, false, (410357/500000)⟩, ⟨134, false, (358767/500000)⟩, ⟨13, true, (224947/500000)⟩, ⟨345, true, (89643/500000)⟩, ⟨589, true, (358597/1000000)⟩, ⟨489, true, (416349/1000000)⟩, ⟨149, true, (75633/250000)⟩, ⟨145, true, (141233/500000)⟩, ⟨139, true, (25673/62500)⟩, ⟨134, true, (59727/100000)⟩, ⟨259, true, (28133/62500)⟩, ⟨125, true, (106973/200000)⟩, ⟨124, true, (618639/1000000)⟩, ⟨245, true, (81137/200000)⟩, ⟨59, true, (412987/1000000)⟩, ⟨49, true, (153383/250000)⟩, ⟨24, true, (322387/1000000)⟩, ⟨467, true, (200247/1000000)⟩, ⟨379, true, (142217/1000000)⟩, ⟨234, true, (205299/1000000)⟩, ⟨257, true, (71541/500000)⟩, ⟨456, true, (43937/200000)⟩, ⟨346, true, (12881/62500)⟩, ⟨56, true, (17027/62500)⟩, ⟨26, true, (136387/1000000)⟩, ⟨138, true, (301769/1000000)⟩, ⟨368, true, (115769/1000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨127, false, (212460846881/400000000000)⟩, ⟨258, false, (667385516889/1000000000000)⟩, ⟨125, false, (101411902323/125000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 29, 30, 31, 33, 37, 38, 40, 41, 43, 44, 45, 46, 48, 49, 50, 51, 53, 55, 56, 58, 59, 60, 62, 64, 65, 66, 67, 68, 70, 72, 77, 78, 87, 88, 89, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 144, [72, 33, 34, 35, 19], ⟨34, false, (740341/1000000)⟩⟩, ⟨.polynomial 145, [19, 83, 35, 55, 34], ⟨36, true, (96427/500000)⟩⟩, ⟨.polynomial 9, [37, 59, 85, 21, 35], ⟨358, true, (42397/250000)⟩⟩, ⟨.polynomial 11, [86, 43, 10, 60, 36], ⟨389, true, (271351/1000000)⟩⟩, ⟨.polynomial 105, [55, 84, 49, 87, 35], ⟨248, true, (206677/1000000)⟩⟩, ⟨.polynomial 14, [49, 42, 0, 43, 69], ⟨148, true, (379969/1000000)⟩⟩, ⟨.polynomial 128, [99, 45, 19, 51, 69], ⟨45, true, (68529/200000)⟩⟩, ⟨.polynomial 16, [24, 83, 96, 26, 77], ⟨357, true, (199867/1000000)⟩⟩]
def state90 : List Endpoint := [⟨357, true, (199867/1000000)⟩, ⟨45, true, (68529/200000)⟩, ⟨148, true, (379969/1000000)⟩, ⟨248, true, (206677/1000000)⟩, ⟨389, true, (271351/1000000)⟩, ⟨358, true, (42397/250000)⟩, ⟨36, true, (96427/500000)⟩, ⟨34, false, (740341/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 146, [39, 67, 5, 47, 27], ⟨458, false, (48097/200000)⟩⟩, ⟨.polynomial 129, [43, 48, 22, 50, 41], ⟨14, true, (242487/500000)⟩⟩, ⟨.polynomial 152, [44, 13, 23, 92, 42], ⟨16, true, (265293/1000000)⟩⟩, ⟨.polynomial 79, [45, 87, 24, 16, 43], ⟨17, true, (8439/31250)⟩⟩, ⟨.polynomial 130, [97, 14, 96, 16, 36], ⟨269, true, (112699/500000)⟩⟩, ⟨.polynomial 106, [24, 90, 23, 63, 35], ⟨279, true, (54479/250000)⟩⟩, ⟨.polynomial 139, [24, 90, 66, 92, 75], ⟨457, true, (97171/1000000)⟩⟩, ⟨.polynomial 80, [25, 88, 23, 92, 24], ⟨478, true, (236157/1000000)⟩⟩]
def state91 : List Endpoint := [⟨478, true, (236157/1000000)⟩, ⟨457, true, (97171/1000000)⟩, ⟨279, true, (54479/250000)⟩, ⟨269, true, (112699/500000)⟩, ⟨17, true, (8439/31250)⟩, ⟨16, true, (265293/1000000)⟩, ⟨14, true, (242487/500000)⟩, ⟨458, false, (48097/200000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 107, [21, 93, 66, 94, 38], ⟨179, true, (118383/1000000)⟩⟩, ⟨.polynomial 153, [99, 106, 38, 30, 22, 72, 89], ⟨167, true, (194713/1000000)⟩⟩, ⟨.polynomial 81, [53, 6, 57, 34, 59, 107, 50], ⟨47, true, (9479/31250)⟩⟩, ⟨.polynomial 154, [52, 87, 76, 66, 102, 107, 34], ⟨148, false, (65551/100000)⟩⟩, ⟨.polynomial 25, [102, 62, 101, 63, 60, 104, 87], ⟨169, true, (22737/100000)⟩⟩, ⟨.polynomial 82, [40, 77, 34, 49, 55, 105, 93], ⟨126, true, (28973/125000)⟩⟩, ⟨.polynomial 119, [70, 104, 107, 56, 112, 23, 55], ⟨26, true, (138507/1000000)⟩⟩, ⟨.polynomial 131, [16, 105, 76, 57, 113, 42, 56], ⟨56, true, (13817/50000)⟩⟩]
def state92 : List Endpoint := [⟨56, true, (13817/50000)⟩, ⟨26, true, (138507/1000000)⟩, ⟨126, true, (28973/125000)⟩, ⟨169, true, (22737/100000)⟩, ⟨148, false, (65551/100000)⟩, ⟨47, true, (9479/31250)⟩, ⟨167, true, (194713/1000000)⟩, ⟨179, true, (118383/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 132, [114, 29, 73, 58, 5, 106, 57], ⟨67, true, (108119/500000)⟩⟩, ⟨.polynomial 85, [115, 65, 29, 59, 72, 107, 58], ⟨69, true, (193631/500000)⟩⟩, ⟨.polynomial 155, [40, 66, 63, 60, 73, 83, 59], ⟨89, true, (739981/1000000)⟩⟩, ⟨.polynomial 155, [41, 67, 64, 61, 74, 84, 95], ⟨134, true, (24301/40000)⟩⟩, ⟨.polynomial 147, [90, 61, 73, 85, 108, 29, 47], ⟨248, false, (452579/1000000)⟩⟩, ⟨.polynomial 120, [114, 86, 59, 30, 24, 111, 62], ⟨268, true, (148453/1000000)⟩⟩, ⟨.polynomial 140, [44, 111, 67, 28, 77, 88, 98], ⟨346, true, (214203/1000000)⟩⟩, ⟨.polynomial 141, [43, 112, 67, 29, 77, 89, 99], ⟨356, true, (100541/500000)⟩⟩]
def state93 : List Endpoint := [⟨356, true, (100541/500000)⟩, ⟨346, true, (214203/1000000)⟩, ⟨268, true, (148453/1000000)⟩, ⟨248, false, (452579/1000000)⟩, ⟨134, true, (24301/40000)⟩, ⟨89, true, (739981/1000000)⟩, ⟨69, true, (193631/500000)⟩, ⟨67, true, (108119/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨356, true, (100541/500000)⟩, ⟨346, true, (214203/1000000)⟩, ⟨268, true, (148453/1000000)⟩, ⟨248, false, (452579/1000000)⟩, ⟨134, true, (24301/40000)⟩, ⟨89, true, (739981/1000000)⟩, ⟨69, true, (193631/500000)⟩, ⟨67, true, (108119/500000)⟩, ⟨56, true, (13817/50000)⟩, ⟨26, true, (138507/1000000)⟩, ⟨126, true, (28973/125000)⟩, ⟨169, true, (22737/100000)⟩, ⟨148, false, (65551/100000)⟩, ⟨47, true, (9479/31250)⟩, ⟨167, true, (194713/1000000)⟩, ⟨179, true, (118383/1000000)⟩, ⟨478, true, (236157/1000000)⟩, ⟨457, true, (97171/1000000)⟩, ⟨279, true, (54479/250000)⟩, ⟨269, true, (112699/500000)⟩, ⟨17, true, (8439/31250)⟩, ⟨16, true, (265293/1000000)⟩, ⟨14, true, (242487/500000)⟩, ⟨458, false, (48097/200000)⟩, ⟨357, true, (199867/1000000)⟩, ⟨148, true, (379969/1000000)⟩, ⟨248, true, (206677/1000000)⟩, ⟨389, true, (271351/1000000)⟩, ⟨358, true, (42397/250000)⟩, ⟨36, true, (96427/500000)⟩, ⟨34, false, (740341/1000000)⟩, ⟨38, true, (18927/125000)⟩, ⟨469, true, (25369/62500)⟩, ⟨359, true, (216869/500000)⟩, ⟨349, true, (64827/125000)⟩, ⟨247, true, (82379/200000)⟩, ⟨15, true, (11341/25000)⟩, ⟨48, true, (385873/1000000)⟩, ⟨39, true, (661033/1000000)⟩, ⟨34, true, (490951/1000000)⟩, ⟨135, true, (90837/125000)⟩, ⟨249, true, (147631/200000)⟩, ⟨367, true, (112997/1000000)⟩, ⟨347, false, (16923/40000)⟩, ⟨27, true, (208393/1000000)⟩, ⟨689, false, (363829/1000000)⟩, ⟨468, false, (171261/500000)⟩, ⟨678, true, (45541/250000)⟩, ⟨236, true, (5193/40000)⟩, ⟨267, true, (14831/125000)⟩, ⟨468, true, (199873/1000000)⟩, ⟨134, false, (358767/500000)⟩, ⟨13, true, (224947/500000)⟩, ⟨345, true, (89643/500000)⟩, ⟨589, true, (358597/1000000)⟩, ⟨489, true, (416349/1000000)⟩, ⟨145, true, (141233/500000)⟩, ⟨139, true, (25673/62500)⟩, ⟨245, true, (81137/200000)⟩, ⟨24, true, (322387/1000000)⟩, ⟨379, true, (142217/1000000)⟩, ⟨138, true, (301769/1000000)⟩, ⟨368, true, (115769/1000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (349713083541/2000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 36, 38, 39, 42, 45, 46, 47, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69, 71, 72, 77, 80, 82, 89, 90, 92, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 28, [58, 80, 83, 34, 84, 33, 66], ⟨456, true, (8849/40000)⟩⟩, ⟨.polynomial 88, [41, 90, 37, 2, 53, 0, 73], ⟨146, true, (306517/1000000)⟩⟩, ⟨.polynomial 156, [33, 79, 29, 15, 40, 18, 70], ⟨347, true, (144453/500000)⟩⟩, ⟨.polynomial 157, [64, 80, 30, 81, 60, 19, 46], ⟨189, true, (35527/100000)⟩⟩, ⟨.polynomial 31, [96, 81, 92, 45, 48, 83, 75], ⟨257, true, (71723/500000)⟩⟩, ⟨.polynomial 158, [42, 80, 60, 93, 10, 22, 76], ⟨578, true, (35333/200000)⟩⟩, ⟨.polynomial 121, [65, 21, 47, 26, 96, 84, 77], ⟨127, true, (38249/125000)⟩⟩, ⟨.polynomial 90, [60, 81, 63, 69, 47, 57, 58], ⟨568, true, (67809/250000)⟩⟩]
def state94 : List Endpoint := [⟨568, true, (67809/250000)⟩, ⟨127, true, (38249/125000)⟩, ⟨578, true, (35333/200000)⟩, ⟨257, true, (71723/500000)⟩, ⟨189, true, (35527/100000)⟩, ⟨347, true, (144453/500000)⟩, ⟨146, true, (306517/1000000)⟩, ⟨456, true, (8849/40000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 148, [90, 27, 34, 88, 93, 40, 53], ⟨234, true, (214199/1000000)⟩⟩, ⟨.polynomial 91, [34, 89, 70, 41, 91, 20, 60], ⟨689, true, (124713/500000)⟩⟩, ⟨.polynomial 133, [49, 25, 32, 70, 62, 87, 61], ⟨79, true, (117717/500000)⟩⟩, ⟨.polynomial 159, [15, 84, 72, 88, 93, 26, 23], ⟨379, true, (729/5000)⟩⟩, ⟨.polynomial 160, [70, 2, 95, 67, 96, 66, 75], ⟨456, true, (221841/1000000)⟩⟩, ⟨.polynomial 142, [97, 86, 62, 68, 48, 3, 76], ⟨467, true, (20587/100000)⟩⟩, ⟨.polynomial 161, [107, 52, 80], ⟨29, true, (183133/1000000)⟩⟩, ⟨.polynomial 38, [24, 104, 99], ⟨24, true, (324507/1000000)⟩⟩]
def state95 : List Endpoint := [⟨24, true, (324507/1000000)⟩, ⟨29, true, (183133/1000000)⟩, ⟨467, true, (20587/100000)⟩, ⟨456, true, (221841/1000000)⟩, ⟨379, true, (729/5000)⟩, ⟨79, true, (117717/500000)⟩, ⟨689, true, (124713/500000)⟩, ⟨234, true, (214199/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 92, [45, 105, 17], ⟨34, true, (500057/1000000)⟩⟩, ⟨.polynomial 134, [46, 25, 17], ⟨35, true, (167569/250000)⟩⟩, ⟨.polynomial 93, [31, 7, 95], ⟨49, true, (315881/500000)⟩⟩, ⟨.polynomial 42, [107, 39, 95], ⟨15, true, (28503/62500)⟩⟩, ⟨.polynomial 94, [28, 106, 12], ⟨58, true, (10009/15625)⟩⟩, ⟨.polynomial 43, [109, 10, 96], ⟨59, true, (210717/500000)⟩⟩, ⟨.polynomial 46, [70, 41, 102], ⟨239, true, (448223/1000000)⟩⟩, ⟨.polynomial 47, [107, 106, 10], ⟨245, true, (407841/1000000)⟩⟩]
def state96 : List Endpoint := [⟨245, true, (407841/1000000)⟩, ⟨239, true, (448223/1000000)⟩, ⟨59, true, (210717/500000)⟩, ⟨58, true, (10009/15625)⟩, ⟨15, true, (28503/62500)⟩, ⟨49, true, (315881/500000)⟩, ⟨35, true, (167569/250000)⟩, ⟨34, true, (500057/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨245, true, (407841/1000000)⟩, ⟨239, true, (448223/1000000)⟩, ⟨59, true, (210717/500000)⟩, ⟨58, true, (10009/15625)⟩, ⟨15, true, (28503/62500)⟩, ⟨49, true, (315881/500000)⟩, ⟨35, true, (167569/250000)⟩, ⟨34, true, (500057/1000000)⟩, ⟨24, true, (324507/1000000)⟩, ⟨29, true, (183133/1000000)⟩, ⟨467, true, (20587/100000)⟩, ⟨456, true, (221841/1000000)⟩, ⟨379, true, (729/5000)⟩, ⟨79, true, (117717/500000)⟩, ⟨689, true, (124713/500000)⟩, ⟨234, true, (214199/1000000)⟩, ⟨568, true, (67809/250000)⟩, ⟨127, true, (38249/125000)⟩, ⟨578, true, (35333/200000)⟩, ⟨257, true, (71723/500000)⟩, ⟨189, true, (35527/100000)⟩, ⟨347, true, (144453/500000)⟩, ⟨146, true, (306517/1000000)⟩, ⟨356, true, (100541/500000)⟩, ⟨346, true, (214203/1000000)⟩, ⟨268, true, (148453/1000000)⟩, ⟨248, false, (452579/1000000)⟩, ⟨69, true, (193631/500000)⟩, ⟨67, true, (108119/500000)⟩, ⟨56, true, (13817/50000)⟩, ⟨26, true, (138507/1000000)⟩, ⟨126, true, (28973/125000)⟩, ⟨169, true, (22737/100000)⟩, ⟨167, true, (194713/1000000)⟩, ⟨179, true, (118383/1000000)⟩, ⟨478, true, (236157/1000000)⟩, ⟨457, true, (97171/1000000)⟩, ⟨279, true, (54479/250000)⟩, ⟨269, true, (112699/500000)⟩, ⟨17, true, (8439/31250)⟩, ⟨16, true, (265293/1000000)⟩, ⟨458, false, (48097/200000)⟩, ⟨357, true, (199867/1000000)⟩, ⟨389, true, (271351/1000000)⟩, ⟨358, true, (42397/250000)⟩, ⟨36, true, (96427/500000)⟩, ⟨34, false, (740341/1000000)⟩, ⟨38, true, (18927/125000)⟩, ⟨135, true, (90837/125000)⟩, ⟨367, true, (112997/1000000)⟩, ⟨468, false, (171261/500000)⟩, ⟨678, true, (45541/250000)⟩, ⟨267, true, (14831/125000)⟩, ⟨138, true, (301769/1000000)⟩, ⟨368, true, (115769/1000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨245, false, (549651897877/1000000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 51, 52, 53, 54, 55, 64, 66, 70, 71, 73, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 122, [76, 31, 22], ⟨124, true, (631301/1000000)⟩⟩, ⟨.polynomial 162, [77, 57, 39], ⟨469, false, (524027/1000000)⟩⟩, ⟨.polynomial 143, [58, 39, 71], ⟨247, false, (531509/1000000)⟩⟩, ⟨.polynomial 135, [22, 20, 71], ⟨125, true, (271219/500000)⟩⟩, ⟨.polynomial 48, [23, 41, 71], ⟨259, true, (227181/500000)⟩⟩, ⟨.polynomial 97, [57, 30, 56], ⟨278, true, (89853/200000)⟩⟩, ⟨.polynomial 109, [30, 79, 28], ⟨134, true, (15343/25000)⟩⟩, ⟨.polynomial 163, [28, 19, 76], ⟨349, true, (263853/500000)⟩⟩]
def state97 : List Endpoint := [⟨349, true, (263853/500000)⟩, ⟨134, true, (15343/25000)⟩, ⟨278, true, (89853/200000)⟩, ⟨259, true, (227181/500000)⟩, ⟨125, true, (271219/500000)⟩, ⟨247, false, (531509/1000000)⟩, ⟨469, false, (524027/1000000)⟩, ⟨124, true, (631301/1000000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 51, [81, 57, 41], ⟨137, true, (40071/100000)⟩⟩, ⟨.polynomial 52, [82, 81, 41], ⟨139, true, (41337/100000)⟩⟩, ⟨.polynomial 123, [46, 80, 78], ⟨145, true, (283171/1000000)⟩⟩, ⟨.polynomial 110, [81, 80, 45], ⟨149, true, (304383/1000000)⟩⟩, ⟨.polynomial 164, [62, 10, 26], ⟨489, false, (617123/1000000)⟩⟩, ⟨.polynomial 54, [48, 82, 78], ⟨489, true, (422157/1000000)⟩⟩, ⟨.polynomial 99, [32, 81, 79], ⟨589, true, (72533/200000)⟩⟩, ⟨.polynomial 59, [15, 74], ⟨345, true, (180239/1000000)⟩⟩]
def state98 : List Endpoint := [⟨345, true, (180239/1000000)⟩, ⟨589, true, (72533/200000)⟩, ⟨489, true, (422157/1000000)⟩, ⟨489, false, (617123/1000000)⟩, ⟨149, true, (304383/1000000)⟩, ⟨145, true, (283171/1000000)⟩, ⟨139, true, (41337/100000)⟩, ⟨137, true, (40071/100000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 111, [2, 14], ⟨468, true, (205909/1000000)⟩⟩, ⟨.polynomial 60, [21], ⟨13, true, (28503/62500)⟩⟩, ⟨.polynomial 61, [7], ⟨134, false, (716829/1000000)⟩⟩, ⟨.polynomial 61, [12], ⟨145, false, (9657/25000)⟩⟩, ⟨.polynomial 62, [4], ⟨135, false, (819761/1000000)⟩⟩, ⟨.polynomial 62, [69], ⟨345, false, (34163/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [68, 46, 103, 67, 102, 64, 58], ⟨567, true, (10751/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [85, 91, 62, 103, 53, 98, 54], ⟨267, true, (119577/1000000)⟩⟩]
def state99 : List Endpoint := [⟨267, true, (119577/1000000)⟩, ⟨567, true, (10751/100000)⟩, ⟨345, false, (34163/125000)⟩, ⟨135, false, (819761/1000000)⟩, ⟨145, false, (9657/25000)⟩, ⟨134, false, (716829/1000000)⟩, ⟨13, true, (28503/62500)⟩, ⟨468, true, (205909/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [86, 92, 63, 104, 30, 72], ⟨357, true, (100731/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [87, 93, 64, 105, 72, 69, 78], ⟨378, true, (45177/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [87, 92, 104, 66, 39, 60, 91], ⟨679, true, (56933/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [87, 41, 54, 105, 111, 104, 28], ⟨236, true, (130799/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [86, 100, 66, 0, 22, 2, 93], ⟨678, true, (2901/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,8, false⟩, [86, 40, 104, 105, 55, 70], ⟨468, false, (170059/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [27, 40, 6, 106, 85, 16, 95], ⟨689, false, (22337/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [12, 53, 104, 55, 38, 13], ⟨36, true, (3143/15625)⟩⟩]
def state100 : List Endpoint := [⟨36, true, (3143/15625)⟩, ⟨689, false, (22337/62500)⟩, ⟨468, false, (170059/500000)⟩, ⟨678, true, (2901/15625)⟩, ⟨236, true, (130799/1000000)⟩, ⟨679, true, (56933/500000)⟩, ⟨378, true, (45177/250000)⟩, ⟨357, true, (100731/500000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨36, true, (3143/15625)⟩, ⟨689, false, (22337/62500)⟩, ⟨468, false, (170059/500000)⟩, ⟨678, true, (2901/15625)⟩, ⟨236, true, (130799/1000000)⟩, ⟨679, true, (56933/500000)⟩, ⟨357, true, (100731/500000)⟩, ⟨267, true, (119577/1000000)⟩, ⟨567, true, (10751/100000)⟩, ⟨345, false, (34163/125000)⟩, ⟨135, false, (819761/1000000)⟩, ⟨145, false, (9657/25000)⟩, ⟨134, false, (716829/1000000)⟩, ⟨13, true, (28503/62500)⟩, ⟨468, true, (205909/1000000)⟩, ⟨345, true, (180239/1000000)⟩, ⟨589, true, (72533/200000)⟩, ⟨489, true, (422157/1000000)⟩, ⟨489, false, (617123/1000000)⟩, ⟨149, true, (304383/1000000)⟩, ⟨145, true, (283171/1000000)⟩, ⟨139, true, (41337/100000)⟩, ⟨137, true, (40071/100000)⟩, ⟨349, true, (263853/500000)⟩, ⟨134, true, (15343/25000)⟩, ⟨259, true, (227181/500000)⟩, ⟨125, true, (271219/500000)⟩, ⟨124, true, (631301/1000000)⟩, ⟨245, true, (407841/1000000)⟩, ⟨59, true, (210717/500000)⟩, ⟨58, true, (10009/15625)⟩, ⟨15, true, (28503/62500)⟩, ⟨49, true, (315881/500000)⟩, ⟨24, true, (324507/1000000)⟩, ⟨29, true, (183133/1000000)⟩, ⟨467, true, (20587/100000)⟩, ⟨456, true, (221841/1000000)⟩, ⟨379, true, (729/5000)⟩, ⟨79, true, (117717/500000)⟩, ⟨234, true, (214199/1000000)⟩, ⟨568, true, (67809/250000)⟩, ⟨189, true, (35527/100000)⟩, ⟨146, true, (306517/1000000)⟩, ⟨356, true, (100541/500000)⟩, ⟨346, true, (214203/1000000)⟩, ⟨268, true, (148453/1000000)⟩, ⟨69, true, (193631/500000)⟩, ⟨67, true, (108119/500000)⟩, ⟨56, true, (13817/50000)⟩, ⟨26, true, (138507/1000000)⟩, ⟨167, true, (194713/1000000)⟩, ⟨478, true, (236157/1000000)⟩, ⟨389, true, (271351/1000000)⟩, ⟨138, true, (301769/1000000)⟩, ⟨368, true, (115769/1000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 31, 32, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 47, 48, 52, 54, 55, 56, 57, 59, 60, 61, 62, 65, 67, 75, 85, 86, 87, 88, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 42, 71, 44, 9, 11], ⟨456, false, (287857/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [13, 43, 72, 45, 13], ⟨146, false, (204813/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [14, 44, 73, 46, 12, 13], ⟨156, false, (518561/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 69, 25, 9, 85, 84, 83], ⟨27, true, (105063/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [14, 70, 26, 10, 17, 35], ⟨17, true, (274659/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [15, 71, 27, 11, 14, 17], ⟨347, false, (209353/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [24, 69, 73, 57, 50, 60, 76], ⟨367, true, (14337/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [4, 57, 15, 73, 27, 43], ⟨457, true, (98493/1000000)⟩⟩]
def state101 : List Endpoint := [⟨457, true, (98493/1000000)⟩, ⟨367, true, (14337/125000)⟩, ⟨347, false, (209353/500000)⟩, ⟨17, true, (274659/1000000)⟩, ⟨27, true, (105063/500000)⟩, ⟨156, false, (518561/1000000)⟩, ⟨146, false, (204813/500000)⟩, ⟨456, false, (287857/1000000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 64, [15, 13], ⟨249, true, (740293/1000000)⟩⟩, ⟨.polynomial 65, [2, 17], ⟨135, true, (22783/31250)⟩⟩, ⟨.polynomial 124, [10, 89, 54], ⟨34, true, (101671/200000)⟩⟩, ⟨.polynomial 136, [11, 59, 54], ⟨35, true, (339287/500000)⟩⟩, ⟨.polynomial 67, [12, 59, 5], ⟨37, true, (266043/500000)⟩⟩, ⟨.polynomial 68, [13, 59, 83], ⟨39, true, (340707/500000)⟩⟩, ⟨.polynomial 69, [93, 90, 28], ⟨48, true, (391909/1000000)⟩⟩, ⟨.polynomial 70, [93, 10, 81], ⟨15, true, (460659/1000000)⟩⟩]
def state102 : List Endpoint := [⟨15, true, (460659/1000000)⟩, ⟨48, true, (391909/1000000)⟩, ⟨39, true, (340707/500000)⟩, ⟨37, true, (266043/500000)⟩, ⟨35, true, (339287/500000)⟩, ⟨34, true, (101671/200000)⟩, ⟨135, true, (22783/31250)⟩, ⟨249, true, (740293/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 0, [20, 89, 59], ⟨235, true, (424881/1000000)⟩⟩, ⟨.polynomial 100, [21, 24, 10], ⟨237, true, (22817/62500)⟩⟩, ⟨.polynomial 149, [92, 25, 53], ⟨247, true, (418447/1000000)⟩⟩, ⟨.polynomial 150, [75, 0, 86], ⟨279, false, (165489/500000)⟩⟩, ⟨.polynomial 73, [27, 65, 23], ⟨278, true, (226847/500000)⟩⟩, ⟨.polynomial 125, [92, 14, 71], ⟨137, true, (402409/1000000)⟩⟩, ⟨.polynomial 113, [14, 90, 88], ⟨145, true, (284493/1000000)⟩⟩, ⟨.polynomial 104, [58, 90, 28], ⟨469, true, (6449/15625)⟩⟩]
def state103 : List Endpoint := [⟨469, true, (6449/15625)⟩, ⟨145, true, (284493/1000000)⟩, ⟨137, true, (402409/1000000)⟩, ⟨278, true, (226847/500000)⟩, ⟨279, false, (165489/500000)⟩, ⟨247, true, (418447/1000000)⟩, ⟨237, true, (22817/62500)⟩, ⟨235, true, (424881/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 151, [90, 32, 74], ⟨156, true, (395223/1000000)⟩⟩, ⟨.polynomial 126, [33, 90, 30], ⟨569, true, (39297/125000)⟩⟩, ⟨.polynomial 114, [108, 16, 39, 9, 88], ⟨123, true, (303371/1000000)⟩⟩, ⟨.polynomial 127, [109, 79, 13, 102, 84], ⟨38, true, (77603/500000)⟩⟩, ⟨.polynomial 144, [90, 40, 41, 43, 18], ⟨34, false, (735001/1000000)⟩⟩, ⟨.polynomial 145, [18, 100, 42, 73, 41], ⟨36, true, (202229/1000000)⟩⟩, ⟨.polynomial 9, [45, 83, 102, 20, 42], ⟨358, true, (85231/500000)⟩⟩, ⟨.polynomial 11, [103, 52, 54, 84, 43], ⟨389, true, (137891/500000)⟩⟩]
def state104 : List Endpoint := [⟨389, true, (137891/500000)⟩, ⟨358, true, (85231/500000)⟩, ⟨36, true, (202229/1000000)⟩, ⟨34, false, (735001/1000000)⟩, ⟨38, true, (77603/500000)⟩, ⟨123, true, (303371/1000000)⟩, ⟨569, true, (39297/125000)⟩, ⟨156, true, (395223/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 165, [71, 83, 13, 104, 26], ⟨248, true, (106877/500000)⟩⟩, ⟨.polynomial 14, [60, 50, 0, 52, 89], ⟨148, true, (393591/1000000)⟩⟩, ⟨.polynomial 16, [22, 100, 112, 24, 94], ⟨357, true, (202999/1000000)⟩⟩, ⟨.polynomial 166, [19, 71, 83, 12, 32], ⟨45, true, (87169/250000)⟩⟩, ⟨.polynomial 167, [13, 44, 72, 102, 33], ⟨457, true, (98767/1000000)⟩⟩, ⟨.polynomial 129, [50, 14, 21, 61, 47], ⟨14, true, (62893/125000)⟩⟩, ⟨.polynomial 152, [51, 13, 22, 109, 48], ⟨16, true, (27213/100000)⟩⟩, ⟨.polynomial 79, [52, 105, 23, 17, 49], ⟨17, true, (69467/250000)⟩⟩]
def state105 : List Endpoint := [⟨17, true, (69467/250000)⟩, ⟨16, true, (27213/100000)⟩, ⟨14, true, (62893/125000)⟩, ⟨457, true, (98767/1000000)⟩, ⟨45, true, (87169/250000)⟩, ⟨357, true, (202999/1000000)⟩, ⟨148, true, (393591/1000000)⟩, ⟨248, true, (106877/500000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 168, [114, 83, 113, 84, 39], ⟨236, true, (134169/1000000)⟩⟩, ⟨.polynomial 169, [115, 81, 114, 55, 40], ⟨268, true, (77077/500000)⟩⟩, ⟨.polynomial 130, [116, 16, 115, 18, 41], ⟨269, true, (234913/1000000)⟩⟩, ⟨.polynomial 106, [25, 110, 24, 80, 37], ⟨279, true, (226797/1000000)⟩⟩, ⟨.polynomial 80, [25, 107, 23, 111, 24], ⟨478, true, (122529/500000)⟩⟩, ⟨.polynomial 107, [23, 112, 82, 113, 39], ⟨179, true, (30441/250000)⟩⟩, ⟨.polynomial 170, [32, 109, 84, 14, 105], ⟨379, true, (367/2500)⟩⟩, ⟨.polynomial 81, [62, 7, 24, 34, 71, 125, 57], ⟨47, true, (19711/62500)⟩⟩]
def state106 : List Endpoint := [⟨47, true, (19711/62500)⟩, ⟨379, true, (367/2500)⟩, ⟨179, true, (30441/250000)⟩, ⟨478, true, (122529/500000)⟩, ⟨279, true, (226797/1000000)⟩, ⟨269, true, (234913/1000000)⟩, ⟨268, true, (77077/500000)⟩, ⟨236, true, (134169/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def kept107 : List Endpoint := [⟨47, true, (19711/62500)⟩, ⟨379, true, (367/2500)⟩, ⟨179, true, (30441/250000)⟩, ⟨478, true, (122529/500000)⟩, ⟨279, true, (226797/1000000)⟩, ⟨269, true, (234913/1000000)⟩, ⟨268, true, (77077/500000)⟩, ⟨236, true, (134169/1000000)⟩, ⟨17, true, (69467/250000)⟩, ⟨16, true, (27213/100000)⟩, ⟨14, true, (62893/125000)⟩, ⟨457, true, (98767/1000000)⟩, ⟨45, true, (87169/250000)⟩, ⟨357, true, (202999/1000000)⟩, ⟨148, true, (393591/1000000)⟩, ⟨248, true, (106877/500000)⟩, ⟨389, true, (137891/500000)⟩, ⟨358, true, (85231/500000)⟩, ⟨36, true, (202229/1000000)⟩, ⟨34, false, (735001/1000000)⟩, ⟨38, true, (77603/500000)⟩, ⟨123, true, (303371/1000000)⟩, ⟨469, true, (6449/15625)⟩, ⟨145, true, (284493/1000000)⟩, ⟨137, true, (402409/1000000)⟩, ⟨247, true, (418447/1000000)⟩, ⟨15, true, (460659/1000000)⟩, ⟨48, true, (391909/1000000)⟩, ⟨39, true, (340707/500000)⟩, ⟨34, true, (101671/200000)⟩, ⟨135, true, (22783/31250)⟩, ⟨249, true, (740293/1000000)⟩, ⟨367, true, (14337/125000)⟩, ⟨347, false, (209353/500000)⟩, ⟨27, true, (105063/500000)⟩, ⟨146, false, (204813/500000)⟩, ⟨689, false, (22337/62500)⟩, ⟨468, false, (170059/500000)⟩, ⟨678, true, (2901/15625)⟩, ⟨267, true, (119577/1000000)⟩, ⟨134, false, (716829/1000000)⟩, ⟨13, true, (28503/62500)⟩, ⟨468, true, (205909/1000000)⟩, ⟨345, true, (180239/1000000)⟩, ⟨589, true, (72533/200000)⟩, ⟨489, true, (422157/1000000)⟩, ⟨139, true, (41337/100000)⟩, ⟨259, true, (227181/500000)⟩, ⟨125, true, (271219/500000)⟩, ⟨245, true, (407841/1000000)⟩, ⟨59, true, (210717/500000)⟩, ⟨58, true, (10009/15625)⟩, ⟨49, true, (315881/500000)⟩, ⟨24, true, (324507/1000000)⟩, ⟨29, true, (183133/1000000)⟩, ⟨467, true, (20587/100000)⟩, ⟨456, true, (221841/1000000)⟩, ⟨189, true, (35527/100000)⟩, ⟨26, true, (138507/1000000)⟩, ⟨138, true, (301769/1000000)⟩, ⟨368, true, (115769/1000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨25, true, (83153456891/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked107 : references state106 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 29, 32, 33, 34, 37, 38, 39, 41, 42, 44, 46, 49, 50, 51, 55, 60, 61, 62, 63, 64, 65, 69, 73, 74, 76, 77, 78, 80, 81, 82, 83, 84, 89, 97, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130] = some kept107 := by decide +kernel

def steps107 : List Step := [⟨.polynomial 154, [40, 65, 59, 52, 78, 83, 28], ⟨148, false, (313463/500000)⟩⟩, ⟨.polynomial 25, [78, 48, 77, 49, 47, 80, 65], ⟨169, true, (229717/1000000)⟩⟩, ⟨.polynomial 82, [32, 60, 28, 9, 43, 81, 70], ⟨126, true, (237991/1000000)⟩⟩, ⟨.polynomial 119, [56, 80, 83, 44, 88, 24, 43], ⟨26, true, (70313/500000)⟩⟩, ⟨.polynomial 131, [16, 81, 60, 45, 89, 34, 44], ⟨56, true, (140479/500000)⟩⟩, ⟨.polynomial 132, [90, 29, 60, 46, 5, 82, 45], ⟨67, true, (112049/500000)⟩⟩, ⟨.polynomial 85, [91, 52, 28, 47, 58, 83, 46], ⟨69, true, (12443/31250)⟩⟩, ⟨.polynomial 155, [34, 53, 52, 48, 59, 66, 47], ⟨89, true, (380267/500000)⟩⟩]
def state107 : List Endpoint := [⟨89, true, (380267/500000)⟩, ⟨69, true, (12443/31250)⟩, ⟨67, true, (112049/500000)⟩, ⟨56, true, (140479/500000)⟩, ⟨26, true, (70313/500000)⟩, ⟨126, true, (237991/1000000)⟩, ⟨169, true, (229717/1000000)⟩, ⟨148, false, (313463/500000)⟩] ++ kept107
theorem checked107 : replayWithCorners facts clauses kept107 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 155, [35, 54, 53, 49, 60, 67, 73], ⟨134, true, (124757/200000)⟩⟩, ⟨.polynomial 140, [36, 85, 54, 27, 61, 69, 74], ⟨346, true, (22307/100000)⟩⟩, ⟨.polynomial 141, [61, 86, 54, 28, 60, 70, 75], ⟨356, true, (41581/200000)⟩⟩, ⟨.polynomial 171, [76, 46, 68, 96, 94, 53, 33], ⟨18, false, (740943/1000000)⟩⟩, ⟨.polynomial 156, [32, 85, 28, 12, 40, 15, 77], ⟨347, true, (38387/125000)⟩⟩, ⟨.polynomial 157, [72, 86, 29, 87, 59, 16, 46], ⟨189, true, (46277/125000)⟩⟩, ⟨.polynomial 31, [100, 87, 98, 45, 48, 89, 81], ⟨257, true, (3597/25000)⟩⟩, ⟨.polynomial 158, [42, 86, 60, 99, 7, 26, 82], ⟨578, true, (36373/200000)⟩⟩]
def state108 : List Endpoint := [⟨578, true, (36373/200000)⟩, ⟨257, true, (3597/25000)⟩, ⟨189, true, (46277/125000)⟩, ⟨347, true, (38387/125000)⟩, ⟨18, false, (740943/1000000)⟩, ⟨356, true, (41581/200000)⟩, ⟨346, true, (22307/100000)⟩, ⟨134, true, (124757/200000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 121, [69, 18, 47, 24, 70, 90, 83], ⟨127, true, (316223/1000000)⟩⟩, ⟨.polynomial 90, [60, 87, 40, 77, 47, 59, 57], ⟨568, true, (278751/1000000)⟩⟩, ⟨.polynomial 148, [96, 23, 33, 94, 99, 40, 54], ⟨234, true, (28019/125000)⟩⟩, ⟨.polynomial 91, [33, 95, 78, 41, 97, 17, 59], ⟨689, true, (254619/1000000)⟩⟩, ⟨.polynomial 133, [49, 22, 30, 21, 61, 93, 60], ⟨79, true, (248557/1000000)⟩⟩, ⟨.polynomial 159, [12, 90, 80, 94, 99, 23, 20], ⟨379, true, (77681/500000)⟩⟩, ⟨.polynomial 172, [32, 2, 31, 67, 107, 8, 87], ⟨146, true, (19839/62500)⟩⟩, ⟨.polynomial 173, [32, 92, 17, 9, 31, 3, 88], ⟨167, true, (204837/1000000)⟩⟩]
def state109 : List Endpoint := [⟨167, true, (204837/1000000)⟩, ⟨146, true, (19839/62500)⟩, ⟨379, true, (77681/500000)⟩, ⟨79, true, (248557/1000000)⟩, ⟨689, true, (254619/1000000)⟩, ⟨234, true, (28019/125000)⟩, ⟨568, true, (278751/1000000)⟩, ⟨127, true, (316223/1000000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def kept110 : List Endpoint := [⟨167, true, (204837/1000000)⟩, ⟨146, true, (19839/62500)⟩, ⟨379, true, (77681/500000)⟩, ⟨79, true, (248557/1000000)⟩, ⟨689, true, (254619/1000000)⟩, ⟨234, true, (28019/125000)⟩, ⟨568, true, (278751/1000000)⟩, ⟨127, true, (316223/1000000)⟩, ⟨578, true, (36373/200000)⟩, ⟨257, true, (3597/25000)⟩, ⟨347, true, (38387/125000)⟩, ⟨18, false, (740943/1000000)⟩, ⟨356, true, (41581/200000)⟩, ⟨346, true, (22307/100000)⟩, ⟨69, true, (12443/31250)⟩, ⟨67, true, (112049/500000)⟩, ⟨56, true, (140479/500000)⟩, ⟨26, true, (70313/500000)⟩, ⟨126, true, (237991/1000000)⟩, ⟨169, true, (229717/1000000)⟩, ⟨47, true, (19711/62500)⟩, ⟨179, true, (30441/250000)⟩, ⟨478, true, (122529/500000)⟩, ⟨279, true, (226797/1000000)⟩, ⟨269, true, (234913/1000000)⟩, ⟨268, true, (77077/500000)⟩, ⟨236, true, (134169/1000000)⟩, ⟨17, true, (69467/250000)⟩, ⟨16, true, (27213/100000)⟩, ⟨457, true, (98767/1000000)⟩, ⟨357, true, (202999/1000000)⟩, ⟨358, true, (85231/500000)⟩, ⟨36, true, (202229/1000000)⟩, ⟨34, false, (735001/1000000)⟩, ⟨38, true, (77603/500000)⟩, ⟨247, true, (418447/1000000)⟩, ⟨135, true, (22783/31250)⟩, ⟨367, true, (14337/125000)⟩, ⟨468, false, (170059/500000)⟩, ⟨678, true, (2901/15625)⟩, ⟨267, true, (119577/1000000)⟩, ⟨589, true, (72533/200000)⟩, ⟨489, true, (422157/1000000)⟩, ⟨245, true, (407841/1000000)⟩, ⟨138, true, (301769/1000000)⟩, ⟨368, true, (115769/1000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨239, false, (1141799/2000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked110 : references state109 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 41, 42, 43, 44, 49, 54, 56, 61, 62, 63, 68, 69, 73, 83, 84, 85, 86, 87, 88, 89, 90, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111] = some kept110 := by decide +kernel

def steps110 : List Step := [⟨.polynomial 160, [43, 4, 61, 42, 62, 41, 46], ⟨456, true, (226417/1000000)⟩⟩, ⟨.polynomial 142, [63, 53, 41, 43, 36, 5, 47], ⟨467, true, (21213/100000)⟩⟩, ⟨.polynomial 92, [34, 69, 15], ⟨34, true, (518299/1000000)⟩⟩, ⟨.polynomial 134, [35, 19, 15], ⟨35, true, (172773/250000)⟩⟩, ⟨.polynomial 93, [24, 7, 60], ⟨49, true, (656933/1000000)⟩⟩, ⟨.polynomial 42, [71, 32, 60], ⟨15, true, (115967/250000)⟩⟩, ⟨.polynomial 94, [22, 70, 12], ⟨58, true, (652709/1000000)⟩⟩, ⟨.polynomial 43, [73, 10, 61], ⟨59, true, (434557/1000000)⟩⟩]
def state110 : List Endpoint := [⟨59, true, (434557/1000000)⟩, ⟨58, true, (652709/1000000)⟩, ⟨15, true, (115967/250000)⟩, ⟨49, true, (656933/1000000)⟩, ⟨35, true, (172773/250000)⟩, ⟨34, true, (518299/1000000)⟩, ⟨467, true, (21213/100000)⟩, ⟨456, true, (226417/1000000)⟩] ++ kept110
theorem checked110 : replayWithCorners facts clauses kept110 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 47, [70, 69, 7], ⟨245, true, (412417/1000000)⟩⟩, ⟨.polynomial 122, [71, 27, 10], ⟨124, true, (129683/200000)⟩⟩, ⟨.polynomial 162, [72, 57, 34], ⟨469, false, (32157/62500)⟩⟩, ⟨.polynomial 135, [20, 18, 66], ⟨125, true, (553103/1000000)⟩⟩, ⟨.polynomial 48, [21, 35, 66], ⟨259, true, (463677/1000000)⟩⟩, ⟨.polynomial 97, [53, 38, 52], ⟨278, true, (91879/200000)⟩⟩, ⟨.polynomial 109, [27, 73, 15], ⟨134, true, (316747/500000)⟩⟩, ⟨.polynomial 163, [25, 17, 71], ⟨349, true, (277729/500000)⟩⟩]
def state111 : List Endpoint := [⟨349, true, (277729/500000)⟩, ⟨134, true, (316747/500000)⟩, ⟨278, true, (91879/200000)⟩, ⟨259, true, (463677/1000000)⟩, ⟨125, true, (553103/1000000)⟩, ⟨469, false, (32157/62500)⟩, ⟨124, true, (129683/200000)⟩, ⟨245, true, (412417/1000000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 51, [75, 53, 16], ⟨137, true, (412533/1000000)⟩⟩, ⟨.polynomial 52, [76, 75, 36], ⟨139, true, (415717/1000000)⟩⟩, ⟨.polynomial 123, [47, 75, 73], ⟨145, true, (284767/1000000)⟩⟩, ⟨.polynomial 110, [76, 75, 40], ⟨149, true, (76941/250000)⟩⟩, ⟨.polynomial 164, [58, 9, 24], ⟨489, false, (600011/1000000)⟩⟩, ⟨.polynomial 54, [43, 77, 73], ⟨489, true, (215529/500000)⟩⟩, ⟨.polynomial 99, [30, 76, 74], ⟨589, true, (73573/200000)⟩⟩, ⟨.polynomial 59, [14, 72], ⟨345, true, (182261/1000000)⟩⟩]
def state112 : List Endpoint := [⟨345, true, (182261/1000000)⟩, ⟨589, true, (73573/200000)⟩, ⟨489, true, (215529/500000)⟩, ⟨489, false, (600011/1000000)⟩, ⟨149, true, (76941/250000)⟩, ⟨145, true, (284767/1000000)⟩, ⟨139, true, (415717/1000000)⟩, ⟨137, true, (412533/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 111, [2, 13], ⟨468, true, (214259/1000000)⟩⟩, ⟨.polynomial 60, [19], ⟨13, true, (115967/250000)⟩⟩, ⟨.polynomial 61, [7], ⟨134, false, (715233/1000000)⟩⟩, ⟨.polynomial 61, [12], ⟨145, false, (183253/500000)⟩⟩, ⟨.polynomial 62, [4], ⟨135, false, (817739/1000000)⟩⟩, ⟨.polynomial 62, [65], ⟨345, false, (8467/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [63, 43, 97, 62, 96, 60, 59], ⟨567, true, (13563/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [82, 86, 58, 97, 48, 92, 49], ⟨267, true, (120777/1000000)⟩⟩]
def state113 : List Endpoint := [⟨267, true, (120777/1000000)⟩, ⟨567, true, (13563/125000)⟩, ⟨345, false, (8467/31250)⟩, ⟨135, false, (817739/1000000)⟩, ⟨145, false, (183253/500000)⟩, ⟨134, false, (715233/1000000)⟩, ⟨13, true, (115967/250000)⟩, ⟨468, true, (214259/1000000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [83, 87, 59, 98, 28, 68], ⟨357, true, (51201/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [84, 88, 60, 99, 67, 64, 77], ⟨378, true, (36583/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [45, 87, 98, 62, 37, 55, 86], ⟨679, true, (23227/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [83, 93, 59, 61, 21, 1, 87], ⟨678, true, (47421/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [9, 37, 95, 49, 33, 10], ⟨36, true, (106033/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [10, 38, 96, 50, 7, 9], ⟨456, false, (6911/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [11, 39, 97, 51, 9, 10], ⟨156, false, (504027/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [10, 94, 22, 6, 13, 33], ⟨17, true, (286767/1000000)⟩⟩]
def state114 : List Endpoint := [⟨17, true, (286767/1000000)⟩, ⟨156, false, (504027/1000000)⟩, ⟨456, false, (6911/25000)⟩, ⟨36, true, (106033/500000)⟩, ⟨678, true, (47421/250000)⟩, ⟨679, true, (23227/200000)⟩, ⟨378, true, (36583/200000)⟩, ⟨357, true, (51201/250000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def kept115 : List Endpoint := [⟨17, true, (286767/1000000)⟩, ⟨156, false, (504027/1000000)⟩, ⟨456, false, (6911/25000)⟩, ⟨36, true, (106033/500000)⟩, ⟨678, true, (47421/250000)⟩, ⟨679, true, (23227/200000)⟩, ⟨357, true, (51201/250000)⟩, ⟨267, true, (120777/1000000)⟩, ⟨567, true, (13563/125000)⟩, ⟨345, false, (8467/31250)⟩, ⟨135, false, (817739/1000000)⟩, ⟨134, false, (715233/1000000)⟩, ⟨13, true, (115967/250000)⟩, ⟨468, true, (214259/1000000)⟩, ⟨345, true, (182261/1000000)⟩, ⟨589, true, (73573/200000)⟩, ⟨489, true, (215529/500000)⟩, ⟨489, false, (600011/1000000)⟩, ⟨149, true, (76941/250000)⟩, ⟨145, true, (284767/1000000)⟩, ⟨139, true, (415717/1000000)⟩, ⟨137, true, (412533/1000000)⟩, ⟨349, true, (277729/500000)⟩, ⟨134, true, (316747/500000)⟩, ⟨259, true, (463677/1000000)⟩, ⟨125, true, (553103/1000000)⟩, ⟨124, true, (129683/200000)⟩, ⟨245, true, (412417/1000000)⟩, ⟨59, true, (434557/1000000)⟩, ⟨58, true, (652709/1000000)⟩, ⟨49, true, (656933/1000000)⟩, ⟨467, true, (21213/100000)⟩, ⟨456, true, (226417/1000000)⟩, ⟨167, true, (204837/1000000)⟩, ⟨379, true, (77681/500000)⟩, ⟨79, true, (248557/1000000)⟩, ⟨234, true, (28019/125000)⟩, ⟨356, true, (41581/200000)⟩, ⟨346, true, (22307/100000)⟩, ⟨69, true, (12443/31250)⟩, ⟨67, true, (112049/500000)⟩, ⟨56, true, (140479/500000)⟩, ⟨478, true, (122529/500000)⟩, ⟨268, true, (77077/500000)⟩, ⟨236, true, (134169/1000000)⟩, ⟨138, true, (301769/1000000)⟩, ⟨368, true, (115769/1000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨249, false, (168484956677/200000000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked115 : references state114 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 33, 35, 38, 39, 40, 42, 43, 45, 52, 53, 54, 55, 56, 62, 65, 66, 84, 85, 86, 87, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept115 := by decide +kernel

def steps115 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [10, 53, 21, 6, 9, 11], ⟨347, false, (102439/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [18, 52, 55, 43, 39, 47, 57], ⟨367, true, (116689/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [3, 35, 10, 55, 21, 34], ⟨457, true, (2577/25000)⟩⟩, ⟨.polynomial 65, [1, 11], ⟨135, true, (732043/1000000)⟩⟩, ⟨.polynomial 124, [7, 69, 42], ⟨34, true, (66017/125000)⟩⟩, ⟨.polynomial 67, [8, 45, 3], ⟨37, true, (552853/1000000)⟩⟩, ⟨.polynomial 68, [9, 45, 62], ⟨39, true, (351621/500000)⟩⟩, ⟨.polynomial 69, [72, 69, 20], ⟨48, true, (400259/1000000)⟩⟩]
def state115 : List Endpoint := [⟨48, true, (400259/1000000)⟩, ⟨39, true, (351621/500000)⟩, ⟨37, true, (552853/1000000)⟩, ⟨34, true, (66017/125000)⟩, ⟨135, true, (732043/1000000)⟩, ⟨457, true, (2577/25000)⟩, ⟨367, true, (116689/1000000)⟩, ⟨347, false, (102439/250000)⟩] ++ kept115
theorem checked115 : replayWithCorners facts clauses kept115 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 70, [72, 8, 61], ⟨15, true, (472767/1000000)⟩⟩, ⟨.polynomial 100, [53, 16, 7], ⟨237, true, (74327/200000)⟩⟩, ⟨.polynomial 149, [70, 17, 41], ⟨247, true, (425907/1000000)⟩⟩, ⟨.polynomial 150, [59, 0, 65], ⟨279, false, (161759/500000)⟩⟩, ⟨.polynomial 73, [19, 55, 16], ⟨278, true, (92923/200000)⟩⟩, ⟨.polynomial 125, [70, 11, 46], ⟨137, true, (207263/500000)⟩⟩, ⟨.polynomial 113, [11, 69, 67], ⟨145, true, (7227/25000)⟩⟩, ⟨.polynomial 104, [46, 69, 20], ⟨469, true, (84253/200000)⟩⟩]
def state116 : List Endpoint := [⟨469, true, (84253/200000)⟩, ⟨145, true, (7227/25000)⟩, ⟨137, true, (207263/500000)⟩, ⟨278, true, (92923/200000)⟩, ⟨279, false, (161759/500000)⟩, ⟨247, true, (425907/1000000)⟩, ⟨237, true, (74327/200000)⟩, ⟨15, true, (472767/1000000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.polynomial 151, [69, 24, 49], ⟨156, true, (406341/1000000)⟩⟩, ⟨.polynomial 126, [25, 69, 22], ⟨569, true, (317639/1000000)⟩⟩, ⟨.polynomial 145, [13, 75, 30, 56, 29], ⟨36, true, (42669/200000)⟩⟩, ⟨.polynomial 11, [77, 39, 41, 64, 30], ⟨389, true, (288411/1000000)⟩⟩, ⟨.polynomial 165, [56, 62, 9, 78, 19], ⟨248, true, (230721/1000000)⟩⟩, ⟨.polynomial 14, [47, 37, 0, 39, 69], ⟨148, true, (16643/40000)⟩⟩, ⟨.polynomial 166, [13, 54, 63, 7, 23], ⟨45, true, (74703/200000)⟩⟩, ⟨.polynomial 167, [8, 31, 55, 76, 24], ⟨457, true, (13001/125000)⟩⟩]
def state117 : List Endpoint := [⟨457, true, (13001/125000)⟩, ⟨45, true, (74703/200000)⟩, ⟨148, true, (16643/40000)⟩, ⟨248, true, (230721/1000000)⟩, ⟨389, true, (288411/1000000)⟩, ⟨36, true, (42669/200000)⟩, ⟨569, true, (317639/1000000)⟩, ⟨156, true, (406341/1000000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 129, [36, 9, 15, 47, 34], ⟨14, true, (53023/100000)⟩⟩, ⟨.polynomial 152, [37, 8, 16, 82, 35], ⟨16, true, (142133/500000)⟩⟩, ⟨.polynomial 79, [38, 79, 17, 12, 36], ⟨17, true, (36551/125000)⟩⟩, ⟨.polynomial 168, [87, 64, 86, 65, 29], ⟨236, true, (36247/250000)⟩⟩, ⟨.polynomial 130, [88, 10, 87, 12, 30], ⟨269, true, (124291/500000)⟩⟩, ⟨.polynomial 106, [19, 83, 18, 63, 28], ⟨279, true, (245833/1000000)⟩⟩, ⟨.polynomial 80, [19, 81, 17, 84, 18], ⟨478, true, (255993/1000000)⟩⟩, ⟨.polynomial 107, [17, 85, 65, 86, 30], ⟨179, true, (2021/15625)⟩⟩]
def state118 : List Endpoint := [⟨179, true, (2021/15625)⟩, ⟨478, true, (255993/1000000)⟩, ⟨279, true, (245833/1000000)⟩, ⟨269, true, (124291/500000)⟩, ⟨236, true, (36247/250000)⟩, ⟨17, true, (36551/125000)⟩, ⟨16, true, (142133/500000)⟩, ⟨14, true, (53023/100000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def kept119 : List Endpoint := [⟨179, true, (2021/15625)⟩, ⟨478, true, (255993/1000000)⟩, ⟨279, true, (245833/1000000)⟩, ⟨269, true, (124291/500000)⟩, ⟨236, true, (36247/250000)⟩, ⟨17, true, (36551/125000)⟩, ⟨16, true, (142133/500000)⟩, ⟨14, true, (53023/100000)⟩, ⟨457, true, (13001/125000)⟩, ⟨45, true, (74703/200000)⟩, ⟨148, true, (16643/40000)⟩, ⟨389, true, (288411/1000000)⟩, ⟨36, true, (42669/200000)⟩, ⟨469, true, (84253/200000)⟩, ⟨145, true, (7227/25000)⟩, ⟨247, true, (425907/1000000)⟩, ⟨48, true, (400259/1000000)⟩, ⟨39, true, (351621/500000)⟩, ⟨37, true, (552853/1000000)⟩, ⟨34, true, (66017/125000)⟩, ⟨135, true, (732043/1000000)⟩, ⟨347, false, (102439/250000)⟩, ⟨267, true, (120777/1000000)⟩, ⟨135, false, (817739/1000000)⟩, ⟨134, false, (715233/1000000)⟩, ⟨13, true, (115967/250000)⟩, ⟨345, true, (182261/1000000)⟩, ⟨589, true, (73573/200000)⟩, ⟨489, true, (215529/500000)⟩, ⟨139, true, (415717/1000000)⟩, ⟨134, true, (316747/500000)⟩, ⟨259, true, (463677/1000000)⟩, ⟨125, true, (553103/1000000)⟩, ⟨245, true, (412417/1000000)⟩, ⟨59, true, (434557/1000000)⟩, ⟨58, true, (652709/1000000)⟩, ⟨49, true, (656933/1000000)⟩, ⟨456, true, (226417/1000000)⟩, ⟨79, true, (248557/1000000)⟩, ⟨138, true, (301769/1000000)⟩, ⟨368, true, (115769/1000000)⟩, ⟨289, false, (312400111433/400000000000)⟩, ⟨235, false, (1141799/2000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked119 : references state118 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 21, 24, 25, 26, 27, 28, 31, 39, 42, 43, 44, 46, 47, 48, 52, 55, 56, 57, 59, 60, 61, 62, 64, 67, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98] = some kept119 := by decide +kernel

def steps119 : List Step := [⟨.polynomial 170, [17, 44, 38, 11, 43], ⟨379, true, (31371/200000)⟩⟩, ⟨.polynomial 81, [27, 6, 15, 19, 31, 57, 24], ⟨47, true, (332659/1000000)⟩⟩, ⟨.polynomial 25, [52, 33, 51, 34, 31, 54, 44], ⟨169, true, (116677/500000)⟩⟩, ⟨.polynomial 131, [12, 53, 40, 28, 60, 23, 27], ⟨56, true, (72649/250000)⟩⟩, ⟨.polynomial 85, [61, 33, 17, 29, 40, 54, 28], ⟨69, true, (412687/1000000)⟩⟩, ⟨.polynomial 155, [21, 34, 33, 30, 41, 44, 29], ⟨89, true, (789379/1000000)⟩⟩, ⟨.polynomial 140, [22, 55, 34, 18, 42, 46, 49], ⟨346, true, (46967/200000)⟩⟩, ⟨.polynomial 141, [42, 56, 34, 19, 41, 47, 50], ⟨356, true, (13551/62500)⟩⟩]
def state119 : List Endpoint := [⟨356, true, (13551/62500)⟩, ⟨346, true, (46967/200000)⟩, ⟨89, true, (789379/1000000)⟩, ⟨69, true, (412687/1000000)⟩, ⟨56, true, (72649/250000)⟩, ⟨169, true, (116677/500000)⟩, ⟨47, true, (332659/1000000)⟩, ⟨379, true, (31371/200000)⟩] ++ kept119
theorem checked119 : replayWithCorners facts clauses kept119 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 157, [47, 55, 19, 56, 37, 9, 29], ⟨189, true, (196833/500000)⟩⟩, ⟨.polynomial 91, [19, 58, 48, 22, 60, 6, 33], ⟨689, true, (131091/500000)⟩⟩, ⟨.polynomial 133, [29, 10, 17, 9, 35, 57, 34], ⟨79, true, (272107/1000000)⟩⟩, ⟨.polynomial 172, [18, 1, 17, 39, 68, 2, 54], ⟨146, true, (85289/250000)⟩⟩, ⟨.polynomial 160, [45, 2, 64, 40, 65, 39, 53], ⟨456, true, (116791/500000)⟩⟩, ⟨.polynomial 142, [66, 57, 35, 41, 28, 3, 54], ⟨467, true, (220711/1000000)⟩⟩, ⟨.polynomial 92, [26, 71, 7], ⟨34, true, (27059/50000)⟩⟩, ⟨.polynomial 134, [27, 11, 7], ⟨35, true, (720757/1000000)⟩⟩]
def state120 : List Endpoint := [⟨35, true, (720757/1000000)⟩, ⟨34, true, (27059/50000)⟩, ⟨467, true, (220711/1000000)⟩, ⟨456, true, (116791/500000)⟩, ⟨146, true, (85289/250000)⟩, ⟨79, true, (272107/1000000)⟩, ⟨689, true, (131091/500000)⟩, ⟨189, true, (196833/500000)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def kept121 : List Endpoint := [⟨35, true, (720757/1000000)⟩, ⟨34, true, (27059/50000)⟩, ⟨467, true, (220711/1000000)⟩, ⟨456, true, (116791/500000)⟩, ⟨146, true, (85289/250000)⟩, ⟨79, true, (272107/1000000)⟩, ⟨356, true, (13551/62500)⟩, ⟨346, true, (46967/200000)⟩, ⟨89, true, (789379/1000000)⟩, ⟨69, true, (412687/1000000)⟩, ⟨169, true, (116677/500000)⟩, ⟨47, true, (332659/1000000)⟩, ⟨279, true, (245833/1000000)⟩, ⟨269, true, (124291/500000)⟩, ⟨236, true, (36247/250000)⟩, ⟨17, true, (36551/125000)⟩, ⟨457, true, (13001/125000)⟩, ⟨36, true, (42669/200000)⟩, ⟨48, true, (400259/1000000)⟩, ⟨135, true, (732043/1000000)⟩, ⟨267, true, (120777/1000000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked121 : references state120 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 13, 14, 18, 19, 20, 21, 24, 28, 32, 36, 38, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74] = some kept121 := by decide +kernel

def steps121 : List Step := [⟨.polynomial 40, [17, 9, 25], ⟨39, true, (89879/125000)⟩⟩, ⟨.polynomial 93, [12, 6, 24], ⟨49, true, (348883/500000)⟩⟩, ⟨.polynomial 42, [34, 17, 24], ⟨15, true, (59801/125000)⟩⟩, ⟨.polynomial 43, [35, 8, 24], ⟨59, true, (458107/1000000)⟩⟩, ⟨.polynomial 45, [18, 32, 10], ⟨235, true, (113701/250000)⟩⟩, ⟨.polynomial 46, [19, 18, 30], ⟨239, true, (48657/100000)⟩⟩, ⟨.polynomial 47, [35, 34, 9], ⟨245, true, (209791/500000)⟩⟩, ⟨.polynomial 174, [36, 27, 9], ⟨247, true, (54311/125000)⟩⟩]
def state121 : List Endpoint := [⟨247, true, (54311/125000)⟩, ⟨245, true, (209791/500000)⟩, ⟨239, true, (48657/100000)⟩, ⟨235, true, (113701/250000)⟩, ⟨59, true, (458107/1000000)⟩, ⟨15, true, (59801/125000)⟩, ⟨49, true, (348883/500000)⟩, ⟨39, true, (89879/125000)⟩] ++ kept121
theorem checked121 : replayWithCorners facts clauses kept121 steps121 = some state121 := by
  decide +kernel

def steps122 : List Step := [⟨.polynomial 143, [0, 20, 31], ⟨249, true, (773321/1000000)⟩⟩, ⟨.polynomial 109, [16, 35, 13], ⟨134, true, (668991/1000000)⟩⟩, ⟨.polynomial 52, [36, 35, 20], ⟨139, true, (209677/500000)⟩⟩, ⟨.polynomial 123, [27, 35, 33], ⟨145, true, (36251/125000)⟩⟩, ⟨.polynomial 60, [9], ⟨13, true, (59801/125000)⟩⟩, ⟨.polynomial 61, [1], ⟨134, false, (88749/125000)⟩⟩]
def state122 : List Endpoint := [⟨134, false, (88749/125000)⟩, ⟨13, true, (59801/125000)⟩, ⟨145, true, (36251/125000)⟩, ⟨139, true, (209677/500000)⟩, ⟨134, true, (668991/1000000)⟩, ⟨249, true, (773321/1000000)⟩] ++ state121
theorem checked122 : replayWithCorners facts clauses state121 steps122 = some state122 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-27059/50000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-720757/1000000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-89879/125000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-59801/125000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-400259/1000000),[])]
def factor6 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-789379/1000000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-348883/500000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-458107/1000000),[])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-59801/125000),[])]
def factor10 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2]), (-1,[1]), ((-113701/250000),[])]
def factor13 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-48657/100000),[])]
def factor14 : Polynomial := [((290209/500000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor15 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-773321/1000000),[])]
def factor16 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-668991/1000000),[])]
def factor18 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((88749/125000),[])]
def factor19 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-732043/1000000),[])]
def factor20 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-209677/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state122, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (27059/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((27059/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (720757/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((720757/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (89879/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((89879/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (59801/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((59801/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (400259/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((400259/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (789379/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((789379/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (348883/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((348883/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (458107/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((458107/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (59801/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((59801/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (113701/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((113701/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (48657/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((48657/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (209791/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((209791/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (773321/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((773321/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (668991/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((668991/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (88749/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((88749/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (732043/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((732043/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (209677/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((209677/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((1629/10000),(33163/125000)), ((582613/2000000),(93909/250000)), ((194469/250000),(843679/1000000)), ((610461/1000000),(88569/125000)), ((344073/500000),(805451/1000000)), ((143553/200000),(436981/500000)), ((366253/1000000),(67411/100000)), ((13689/62500),(268569/500000)), ((307849/1000000),(306877/500000)), ((154753/250000),(171191/200000)), ((474171/500000),1), ((1629/10000),(339143/1000000)), ((13079/100000),(206027/1000000)), ((93627/100000),1)]

def box0 : Box := [((1629/10000),(319097/1000000)), ((582613/2000000),(229137/500000)), ((387237/500000),(431103/500000)), ((140579/250000),(400471/500000)), ((15477/25000),(431103/500000)), ((143553/200000),(436981/500000)), ((366253/1000000),(67411/100000)), ((13689/62500),(268569/500000)), ((307849/1000000),(306877/500000)), ((154753/250000),(171191/200000)), ((198689/250000),1), ((63013/500000),(433059/1000000)), ((124339/1000000),(27133/62500)), ((914823/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(1629/10000)⟩, ⟨1,3,true,(140579/250000)⟩, ⟨2,2,true,(622897/1000000)⟩, ⟨3,0,false,(167229/500000)⟩, ⟨3,2,true,(387237/500000)⟩, ⟨3,13,true,(914823/1000000)⟩, ⟨4,0,false,(319097/1000000)⟩, ⟨4,5,true,(143553/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((1629/10000),(33163/125000)), ((582613/2000000),(229137/500000)), ((387237/500000),(431103/500000)), ((140579/250000),(400471/500000)), ((671593/1000000),(431103/500000)), ((143553/200000),(436981/500000)), ((366253/1000000),(67411/100000)), ((13689/62500),(268569/500000)), ((307849/1000000),(306877/500000)), ((154753/250000),(171191/200000)), ((923869/1000000),1), ((63013/500000),(400683/1000000)), ((124339/1000000),(39369/125000)), ((93627/100000),1)]
def cutGroup1 : List Cut := [⟨5,11,false,(400683/1000000)⟩, ⟨6,0,false,(275521/1000000)⟩, ⟨6,10,true,(923869/1000000)⟩, ⟨6,13,true,(93627/100000)⟩, ⟨7,0,false,(33163/125000)⟩, ⟨7,12,false,(69769/200000)⟩, ⟨8,4,true,(671593/1000000)⟩, ⟨8,12,false,(39369/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((1629/10000),(33163/125000)), ((582613/2000000),(93909/250000)), ((194469/250000),(431103/500000)), ((140579/250000),(189457/250000)), ((672807/1000000),(805451/1000000)), ((143553/200000),(436981/500000)), ((366253/1000000),(67411/100000)), ((13689/62500),(268569/500000)), ((307849/1000000),(306877/500000)), ((154753/250000),(171191/200000)), ((923869/1000000),1), ((1629/10000),(400683/1000000)), ((13079/100000),(39369/125000)), ((93627/100000),1)]
def cutGroup2 : List Cut := [⟨9,4,true,(672807/1000000)⟩, ⟨10,12,true,(13079/100000)⟩, ⟨11,11,true,(1629/10000)⟩, ⟨12,1,false,(203701/500000)⟩, ⟨13,1,false,(93909/250000)⟩, ⟨13,2,true,(194469/250000)⟩, ⟨14,3,false,(189457/250000)⟩, ⟨14,4,false,(805451/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨15,12,false,(206027/1000000)⟩, ⟨16,2,false,(843679/1000000)⟩, ⟨16,3,true,(116317/200000)⟩, ⟨16,10,true,(474171/500000)⟩, ⟨16,11,false,(339143/1000000)⟩, ⟨17,3,true,(610461/1000000)⟩, ⟨18,3,false,(88569/125000)⟩, ⟨19,4,true,(344073/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state122, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state122, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor20.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor20 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS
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
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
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
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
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
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hkept107 := retain_endpoints hstate106 retainChecked107
  have hstate107 := replayWithCorners_sound hs hx hr hkept107 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hkept110 := retain_endpoints hstate109 retainChecked110
  have hstate110 := replayWithCorners_sound hs hx hr hkept110 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hkept115 := retain_endpoints hstate114 retainChecked115
  have hstate115 := replayWithCorners_sound hs hx hr hkept115 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hstate117 := replayWithCorners_sound hs hx hr hstate116 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hkept119 := retain_endpoints hstate118 retainChecked119
  have hstate119 := replayWithCorners_sound hs hx hr hkept119 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hkept121 := retain_endpoints hstate120 retainChecked121
  have hstate121 := replayWithCorners_sound hs hx hr hkept121 checked121
  have hstate122 := replayWithCorners_sound hs hx hr hstate121 checked122
  exact coordinate_false p hbox hs hstate122


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨1,(582613/2000000),false⟩)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmmpmmpmmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmpmmmpmh
