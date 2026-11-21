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

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmmpmmmpml. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmpmmpmmmpml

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

def splitBox : Box := [((15753/125000),(16357/40000)), ((124339/1000000),(582613/2000000)), ((15477/25000),(431103/500000)), ((242609/500000),(400471/500000)), ((15477/25000),(431103/500000)), ((295539/500000),(436981/500000)), ((366253/1000000),(67411/100000)), ((13689/62500),(268569/500000)), ((307849/1000000),(306877/500000)), ((154753/250000),(171191/200000)), ((198689/250000),1), ((63013/500000),(433059/1000000)), ((124339/1000000),(27133/62500)), ((104329/125000),1)]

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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-75025819001/500000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-108102342183/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-11589753553/62500000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((91245866481/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-344004979983/2000000000000))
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

def seeds : List Endpoint := [⟨589, false, (13353265833/20000000000)⟩, ⟨569, false, (36016026137/62500000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨145, false, (12504878179/25000000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨359, false, (737867/1000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨349, false, (388589423011/500000000000)⟩, ⟨134, false, (1035945973/1250000000)⟩, ⟨289, false, (875661/1000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨124, false, (43244138311/50000000000)⟩, ⟨245, false, (317801880731/500000000000)⟩, ⟨239, false, (737867/1000000)⟩, ⟨235, false, (737867/1000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨58, false, (10924684523/12500000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨48, false, (168729/250000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨12, false, (217879200997/1000000000000)⟩, ⟨25, false, (41980926243/80000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (23320230373/62500000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (25305404999/250000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (12865595129/62500000000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨345, true, (68897/500000)⟩, ⟨289, true, (716689854231/2000000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (97210476473/1000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (208384760399/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56024029391/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (159041602123/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (214935125323/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (126537795249/500000000000)⟩, ⟨39, true, (62878403027/200000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨34, true, (4354922769/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (5,6,9) false (36016026137/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((36016026137/62500000000))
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
    cap_seed hs (4,5,1) true (12504878179/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((12504878179/25000000000))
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
    cap_seed hs (3,5,9) true (737867/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((737867/1000000))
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
    cap_seed hs (2,8,9) true (875661/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((875661/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (819140561883/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((819140561883/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (875661/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((875661/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (43244138311/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((43244138311/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (317801880731/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((317801880731/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (737867/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((737867/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (737867/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((737867/1000000))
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
    cap_seed hs (0,5,8) false (10924684523/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((10924684523/12500000000))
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
    cap_seed hs (0,4,8) false (168729/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((168729/250000))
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
    cap_seed hs (0,2,1) true (217879200997/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((217879200997/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (41980926243/80000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((41980926243/80000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (1046244200421/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((1046244200421/2000000000000))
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
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,8,9) true (716689854231/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-716689854231/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (97210476473/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-97210476473/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (208384760399/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-208384760399/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (56024029391/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-56024029391/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (159041602123/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-159041602123/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (214935125323/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-214935125323/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (126537795249/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-126537795249/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (62878403027/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-62878403027/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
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
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 8 4 1 7 9
def clause : Clause := [[(-1,[147, 389]), (-1,[179, 348]), (-1,[479, 138]), (1,[149, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(-1,[46, 389]), (1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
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
def terms : SignedPoly := earSupportTerms (4,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 1 0 4 5 8
def clause : Clause := [[(-1,[45, 138]), (-1,[458, 13]), (1,[58, 134]), (-1,[48, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 1 2 4 8 9
def clause : Clause := [[(-1,[248, 139]), (-1,[489, 123]), (1,[289, 134]), (-1,[249, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(-1,[57, 489]), (1,[578, 49]), (-1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(-1,[247, 489]), (-1,[248, 479]), (1,[249, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (1,[169, 35]), (-1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(-1,[23]), (-1,[13]), (1,[12]), (1,[123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (-1,[468, 123]), (1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.1
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have h := p.upper_area.2
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 4 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [73, 69, 48], ⟨245, true, (287221/1000000)⟩⟩, ⟨.polynomial 1, [61, 51, 43], ⟨349, true, (391849/1000000)⟩⟩, ⟨.polynomial 2, [97, 84, 95, 92, 31], ⟨13, true, (3979/25000)⟩⟩, ⟨.polynomial 3, [97, 70, 96, 74, 17], ⟨29, true, (105983/1000000)⟩⟩, ⟨.polynomial 4, [78, 73, 77, 74, 19], ⟨126, true, (142953/1000000)⟩⟩, ⟨.polynomial 5, [78, 73, 76, 74, 20], ⟨269, true, (71183/500000)⟩⟩, ⟨.polynomial 6, [68, 60, 65, 64, 16], ⟨358, true, (62133/500000)⟩⟩, ⟨.polynomial 7, [68, 58, 5, 63, 13], ⟨346, true, (136123/1000000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (136123/1000000)⟩, ⟨358, true, (62133/500000)⟩, ⟨269, true, (71183/500000)⟩, ⟨126, true, (142953/1000000)⟩, ⟨29, true, (105983/1000000)⟩, ⟨13, true, (3979/25000)⟩, ⟨349, true, (391849/1000000)⟩, ⟨245, true, (287221/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [67, 61, 6, 62, 18], ⟨389, true, (163223/1000000)⟩⟩, ⟨.polynomial 9, [67, 60, 66, 65, 15], ⟨356, true, (74271/500000)⟩⟩, ⟨.polynomial 10, [87, 51, 81, 69, 19], ⟨248, true, (7007/50000)⟩⟩, ⟨.polynomial 11, [85, 52, 0, 54, 24], ⟨148, true, (13947/62500)⟩⟩, ⟨.polynomial 12, [102, 52, 93, 70, 34], ⟨357, true, (47341/250000)⟩⟩, ⟨.polynomial 13, [94, 52, 93, 53, 35], ⟨578, true, (57901/500000)⟩⟩, ⟨.polynomial 14, [11, 54, 96, 69, 22], ⟨17, true, (13431/125000)⟩⟩, ⟨.polynomial 15, [11, 58, 94, 86, 38], ⟨129, true, (2837/25000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (2837/25000)⟩, ⟨17, true, (13431/125000)⟩, ⟨578, true, (57901/500000)⟩, ⟨357, true, (47341/250000)⟩, ⟨148, true, (13947/62500)⟩, ⟨248, true, (7007/50000)⟩, ⟨356, true, (74271/500000)⟩, ⟨389, true, (163223/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [87, 47, 79, 58, 19], ⟨279, true, (15489/100000)⟩⟩, ⟨.polynomial 17, [48, 102, 58, 98, 59, 97, 37], ⟨478, true, (5549/40000)⟩⟩, ⟨.polynomial 18, [80, 3, 67, 106, 79, 99, 26], ⟨47, true, (161363/1000000)⟩⟩, ⟨.polynomial 19, [75, 87, 70, 89, 72, 88, 36], ⟨169, true, (61429/500000)⟩⟩, ⟨.polynomial 20, [64, 11, 53, 79, 62, 74, 24], ⟨378, true, (54713/500000)⟩⟩, ⟨.polynomial 21, [105, 12, 99, 19, 104, 72, 46], ⟨468, true, (9597/100000)⟩⟩, ⟨.polynomial 22, [104, 72, 62, 108, 103, 75, 29], ⟨17, true, (21991/200000)⟩⟩, ⟨.polynomial 23, [22, 74, 92, 21, 96, 80, 39], ⟨456, true, (60377/500000)⟩⟩]
def state2 : List Endpoint := [⟨456, true, (60377/500000)⟩, ⟨17, true, (21991/200000)⟩, ⟨468, true, (9597/100000)⟩, ⟨378, true, (54713/500000)⟩, ⟨169, true, (61429/500000)⟩, ⟨47, true, (161363/1000000)⟩, ⟨478, true, (5549/40000)⟩, ⟨279, true, (15489/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [97, 74, 90, 22, 96, 75, 40], ⟨467, true, (48137/500000)⟩⟩, ⟨.polynomial 25, [115, 68, 107, 23, 22, 70, 33], ⟨49, true, (86073/250000)⟩⟩, ⟨.polynomial 26, [5, 64, 57, 84, 17, 66, 28], ⟨379, true, (111/1000)⟩⟩, ⟨.polynomial 27, [121, 63, 1, 96, 23, 3, 40], ⟨56, true, (70037/500000)⟩⟩, ⟨.polynomial 28, [122, 63, 99, 109, 24, 75, 51], ⟨257, true, (60499/500000)⟩⟩, ⟨.polynomial 29, [103, 61, 72, 95, 13, 4, 42], ⟨167, true, (12701/125000)⟩⟩, ⟨.polynomial 30, [92, 0, 79, 82, 91, 67, 38], ⟨467, true, (50121/500000)⟩⟩, ⟨.polynomial 31, [70, 82, 85, 67, 24, 11, 39], ⟨689, true, (74117/500000)⟩⟩]
def state3 : List Endpoint := [⟨689, true, (74117/500000)⟩, ⟨467, true, (50121/500000)⟩, ⟨167, true, (12701/125000)⟩, ⟨257, true, (60499/500000)⟩, ⟨56, true, (70037/500000)⟩, ⟨379, true, (111/1000)⟩, ⟨49, true, (86073/250000)⟩, ⟨467, true, (48137/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [106, 63, 75, 96, 16, 14, 45], ⟨178, true, (41593/250000)⟩⟩, ⟨.polynomial 33, [123, 66, 115, 6, 30, 68, 41], ⟨79, true, (119861/1000000)⟩⟩, ⟨.polynomial 34, [92, 65, 88, 69, 27, 67, 36], ⟨379, true, (125999/1000000)⟩⟩, ⟨.polynomial 35, [119, 113, 13], ⟨48, true, (28197/100000)⟩⟩, ⟨.polynomial 36, [17, 2, 78], ⟨49, true, (23389/62500)⟩⟩, ⟨.polynomial 37, [118, 14, 77], ⟨15, true, (59191/200000)⟩⟩, ⟨.polynomial 38, [119, 4, 73], ⟨59, true, (305861/1000000)⟩⟩, ⟨.polynomial 39, [115, 108, 29], ⟨235, true, (167271/500000)⟩⟩]
def state4 : List Endpoint := [⟨235, true, (167271/500000)⟩, ⟨59, true, (305861/1000000)⟩, ⟨15, true, (59191/200000)⟩, ⟨49, true, (23389/62500)⟩, ⟨48, true, (28197/100000)⟩, ⟨379, true, (125999/1000000)⟩, ⟨79, true, (119861/1000000)⟩, ⟨178, true, (41593/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨235, true, (167271/500000)⟩, ⟨59, true, (305861/1000000)⟩, ⟨15, true, (59191/200000)⟩, ⟨49, true, (23389/62500)⟩, ⟨48, true, (28197/100000)⟩, ⟨379, true, (125999/1000000)⟩, ⟨79, true, (119861/1000000)⟩, ⟨178, true, (41593/250000)⟩, ⟨689, true, (74117/500000)⟩, ⟨467, true, (50121/500000)⟩, ⟨257, true, (60499/500000)⟩, ⟨56, true, (70037/500000)⟩, ⟨456, true, (60377/500000)⟩, ⟨17, true, (21991/200000)⟩, ⟨169, true, (61429/500000)⟩, ⟨478, true, (5549/40000)⟩, ⟨279, true, (15489/100000)⟩, ⟨578, true, (57901/500000)⟩, ⟨357, true, (47341/250000)⟩, ⟨148, true, (13947/62500)⟩, ⟨356, true, (74271/500000)⟩, ⟨389, true, (163223/1000000)⟩, ⟨346, true, (136123/1000000)⟩, ⟨358, true, (62133/500000)⟩, ⟨269, true, (71183/500000)⟩, ⟨126, true, (142953/1000000)⟩, ⟨29, true, (105983/1000000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨569, false, (36016026137/62500000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨145, false, (12504878179/25000000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨359, false, (737867/1000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨349, false, (388589423011/500000000000)⟩, ⟨289, false, (875661/1000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨124, false, (43244138311/50000000000)⟩, ⟨245, false, (317801880731/500000000000)⟩, ⟨239, false, (737867/1000000)⟩, ⟨235, false, (737867/1000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨58, false, (10924684523/12500000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨48, false, (168729/250000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨12, false, (217879200997/1000000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨345, true, (68897/500000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56024029391/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (159041602123/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (214935125323/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (126537795249/500000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨34, true, (4354922769/12500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 16, 17, 20, 22, 23, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 80, 82, 83, 84, 85, 86, 87, 89, 91, 94, 96, 98, 99, 101, 102, 104, 105, 109, 111, 113, 114, 115, 117, 118, 119, 120, 121, 124, 125, 127, 129, 130, 131, 132, 133, 134, 135] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [80, 78, 12], ⟨245, true, (153377/500000)⟩⟩, ⟨.polynomial 41, [11, 17, 61], ⟨259, true, (46111/125000)⟩⟩, ⟨.polynomial 42, [37, 22, 73], ⟨156, false, (77583/125000)⟩⟩, ⟨.polynomial 43, [21, 8, 63], ⟨359, true, (408363/1000000)⟩⟩, ⟨.polynomial 44, [75, 73, 18], ⟨139, true, (154429/500000)⟩⟩, ⟨.polynomial 45, [14, 67, 62], ⟨469, true, (143121/500000)⟩⟩, ⟨.polynomial 46, [21, 68, 62], ⟨489, true, (12989/40000)⟩⟩, ⟨.polynomial 47, [68, 24, 14], ⟨158, true, (187587/500000)⟩⟩]
def state5 : List Endpoint := [⟨158, true, (187587/500000)⟩, ⟨489, true, (12989/40000)⟩, ⟨469, true, (143121/500000)⟩, ⟨139, true, (154429/500000)⟩, ⟨359, true, (408363/1000000)⟩, ⟨156, false, (77583/125000)⟩, ⟨259, true, (46111/125000)⟩, ⟨245, true, (153377/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [25, 68, 64], ⟨589, true, (150901/500000)⟩⟩, ⟨.polynomial 49, [11, 6], ⟨16, true, (29099/250000)⟩⟩, ⟨.polynomial 50, [11, 38], ⟨69, true, (133569/1000000)⟩⟩, ⟨.polynomial 51, [5, 42], ⟨146, true, (158963/1000000)⟩⟩, ⟨.polynomial 52, [14], ⟨13, true, (59191/200000)⟩⟩, ⟨.polynomial 53, [81], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 54, [86], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [68, 37, 103, 106, 102, 33, 82], ⟨567, true, (52499/500000)⟩⟩]
def state6 : List Endpoint := [⟨567, true, (52499/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (59191/200000)⟩, ⟨146, true, (158963/1000000)⟩, ⟨69, true, (133569/1000000)⟩, ⟨16, true, (29099/250000)⟩, ⟨589, true, (150901/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [69, 38, 104, 107, 101, 11, 79], ⟨169, true, (28607/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [68, 86, 6, 108, 103, 40, 8], ⟨568, true, (179857/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [66, 79, 31, 105, 112, 96, 43], ⟨267, true, (100203/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [67, 80, 32, 106, 112, 94, 93], ⟨347, true, (55093/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [68, 81, 33, 107, 110, 43, 90], ⟨378, true, (62577/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [69, 82, 34, 108, 107, 13], ⟨578, true, (58049/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [69, 4, 106, 33, 119, 22, 104], ⟨236, true, (59351/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [69, 83, 29, 110, 119, 22, 102], ⟨247, true, (344007/1000000)⟩⟩]
def state7 : List Endpoint := [⟨247, true, (344007/1000000)⟩, ⟨236, true, (59351/500000)⟩, ⟨578, true, (58049/500000)⟩, ⟨378, true, (62577/500000)⟩, ⟨347, true, (55093/250000)⟩, ⟨267, true, (100203/1000000)⟩, ⟨568, true, (179857/1000000)⟩, ⟨169, true, (28607/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [70, 84, 30, 111, 28, 90, 17], ⟨478, true, (153669/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [70, 84, 109, 15, 114, 93, 91], ⟨456, true, (136031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [69, 46, 104, 3, 121, 13, 28], ⟨16, true, (151229/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [69, 96, 51, 4, 103, 6, 83], ⟨678, true, (122647/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [69, 2, 106, 108, 54, 31, 29], ⟨69, true, (174477/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [70, 3, 107, 109, 108, 27], ⟨269, true, (155519/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 18, 55, 110, 112, 103, 100], ⟨368, true, (113/1000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [69, 90, 108, 56, 30, 99, 97], ⟨456, true, (27677/200000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (27677/200000)⟩, ⟨368, true, (113/1000)⟩, ⟨269, true, (155519/1000000)⟩, ⟨69, true, (174477/1000000)⟩, ⟨678, true, (122647/1000000)⟩, ⟨16, true, (151229/1000000)⟩, ⟨456, true, (136031/1000000)⟩, ⟨478, true, (153669/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨456, true, (27677/200000)⟩, ⟨368, true, (113/1000)⟩, ⟨269, true, (155519/1000000)⟩, ⟨69, true, (174477/1000000)⟩, ⟨678, true, (122647/1000000)⟩, ⟨16, true, (151229/1000000)⟩, ⟨478, true, (153669/1000000)⟩, ⟨247, true, (344007/1000000)⟩, ⟨236, true, (59351/500000)⟩, ⟨578, true, (58049/500000)⟩, ⟨347, true, (55093/250000)⟩, ⟨267, true, (100203/1000000)⟩, ⟨169, true, (28607/200000)⟩, ⟨567, true, (52499/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (59191/200000)⟩, ⟨146, true, (158963/1000000)⟩, ⟨489, true, (12989/40000)⟩, ⟨139, true, (154429/500000)⟩, ⟨359, true, (408363/1000000)⟩, ⟨15, true, (59191/200000)⟩, ⟨379, true, (125999/1000000)⟩, ⟨689, true, (74117/500000)⟩, ⟨279, true, (15489/100000)⟩, ⟨357, true, (47341/250000)⟩, ⟨148, true, (13947/62500)⟩, ⟨389, true, (163223/1000000)⟩, ⟨346, true, (136123/1000000)⟩, ⟨126, true, (142953/1000000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨145, false, (12504878179/25000000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨359, false, (737867/1000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨349, false, (388589423011/500000000000)⟩, ⟨289, false, (875661/1000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨124, false, (43244138311/50000000000)⟩, ⟨239, false, (737867/1000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨58, false, (10924684523/12500000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨48, false, (168729/250000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨12, false, (217879200997/1000000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨345, true, (68897/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56024029391/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (159041602123/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨34, true, (4354922769/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 25, 27, 28, 34, 37, 40, 48, 50, 51, 53, 54, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 124, 125, 127, 128, 129] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [40, 58, 75, 29, 7, 63, 6], ⟨467, true, (26417/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [41, 59, 76, 30, 78, 63, 19], ⟨469, true, (20881/62500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [42, 60, 77, 31, 26, 59, 58], ⟨679, true, (50013/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [18, 20, 73, 31, 93, 92, 91], ⟨26, true, (116991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [40, 63, 26, 29, 20, 25, 87], ⟨17, true, (153237/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [40, 17, 73, 75, 76, 25], ⟨356, true, (168291/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [41, 18, 74, 76, 78, 32, 24], ⟨468, true, (29649/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [41, 67, 70, 73, 94, 93, 23], ⟨37, true, (182891/500000)⟩⟩]
def state9 : List Endpoint := [⟨37, true, (182891/500000)⟩, ⟨468, true, (29649/200000)⟩, ⟨356, true, (168291/1000000)⟩, ⟨17, true, (153237/1000000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨679, true, (50013/500000)⟩, ⟨469, true, (20881/62500)⟩, ⟨467, true, (26417/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [41, 65, 69, 71, 93, 13, 11], ⟨67, true, (60781/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [42, 66, 70, 72, 24, 44], ⟨137, false, (55073/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [43, 67, 71, 73, 82, 79, 37], ⟨378, true, (18173/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,8, true⟩, [43, 67, 72, 17, 61, 55], ⟨78, false, (17901/25000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [42, 68, 71, 21, 83, 81, 31], ⟨137, true, (170999/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [43, 69, 72, 22, 7, 14, 81], ⟨367, true, (106273/1000000)⟩⟩, ⟨.polynomial 55, [91, 69], ⟨49, true, (103169/250000)⟩⟩, ⟨.polynomial 56, [26, 12], ⟨249, true, (707079/1000000)⟩⟩]
def state10 : List Endpoint := [⟨249, true, (707079/1000000)⟩, ⟨49, true, (103169/250000)⟩, ⟨367, true, (106273/1000000)⟩, ⟨137, true, (170999/500000)⟩, ⟨78, false, (17901/25000)⟩, ⟨378, true, (18173/125000)⟩, ⟨137, false, (55073/100000)⟩, ⟨67, true, (60781/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [2, 29], ⟨135, true, (718121/1000000)⟩⟩, ⟨.polynomial 58, [13, 102, 95], ⟨24, true, (302991/1000000)⟩⟩, ⟨.polynomial 59, [103, 100, 11], ⟨48, true, (66849/200000)⟩⟩, ⟨.polynomial 60, [103, 14, 79], ⟨15, true, (339237/1000000)⟩⟩, ⟨.polynomial 61, [25, 102, 78], ⟨18, true, (337229/1000000)⟩⟩, ⟨.polynomial 62, [12, 103, 25], ⟨78, true, (337209/1000000)⟩⟩, ⟨.polynomial 63, [30, 98, 16], ⟨235, true, (379993/1000000)⟩⟩, ⟨.polynomial 0, [101, 99, 23], ⟨245, true, (64877/200000)⟩⟩]
def state11 : List Endpoint := [⟨245, true, (64877/200000)⟩, ⟨235, true, (379993/1000000)⟩, ⟨78, true, (337209/1000000)⟩, ⟨18, true, (337229/1000000)⟩, ⟨15, true, (339237/1000000)⟩, ⟨48, true, (66849/200000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (718121/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [99, 26, 47], ⟨289, true, (396753/1000000)⟩⟩, ⟨.polynomial 1, [35, 47, 86], ⟨349, true, (439371/1000000)⟩⟩, ⟨.polynomial 65, [96, 27, 84], ⟨138, true, (299/1000)⟩⟩, ⟨.polynomial 66, [97, 95, 39], ⟨139, true, (65807/200000)⟩⟩, ⟨.polynomial 67, [34, 89, 84], ⟨489, true, (339669/1000000)⟩⟩, ⟨.polynomial 68, [119, 12, 45, 6, 81], ⟨123, true, (51973/250000)⟩⟩, ⟨.polynomial 69, [116, 100, 46, 24, 67], ⟨36, true, (62271/500000)⟩⟩, ⟨.polynomial 6, [105, 4, 103, 14, 46], ⟨358, true, (37443/250000)⟩⟩]
def state12 : List Endpoint := [⟨358, true, (37443/250000)⟩, ⟨36, true, (62271/500000)⟩, ⟨123, true, (51973/250000)⟩, ⟨489, true, (339669/1000000)⟩, ⟨139, true, (65807/200000)⟩, ⟨138, true, (299/1000)⟩, ⟨349, true, (439371/1000000)⟩, ⟨289, true, (396753/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨358, true, (37443/250000)⟩, ⟨36, true, (62271/500000)⟩, ⟨123, true, (51973/250000)⟩, ⟨489, true, (339669/1000000)⟩, ⟨139, true, (65807/200000)⟩, ⟨138, true, (299/1000)⟩, ⟨349, true, (439371/1000000)⟩, ⟨289, true, (396753/1000000)⟩, ⟨245, true, (64877/200000)⟩, ⟨78, true, (337209/1000000)⟩, ⟨18, true, (337229/1000000)⟩, ⟨15, true, (339237/1000000)⟩, ⟨48, true, (66849/200000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (718121/1000000)⟩, ⟨249, true, (707079/1000000)⟩, ⟨49, true, (103169/250000)⟩, ⟨137, true, (170999/500000)⟩, ⟨78, false, (17901/25000)⟩, ⟨378, true, (18173/125000)⟩, ⟨137, false, (55073/100000)⟩, ⟨37, true, (182891/500000)⟩, ⟨468, true, (29649/200000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨469, true, (20881/62500)⟩, ⟨467, true, (26417/200000)⟩, ⟨456, true, (27677/200000)⟩, ⟨368, true, (113/1000)⟩, ⟨678, true, (122647/1000000)⟩, ⟨236, true, (59351/500000)⟩, ⟨169, true, (28607/200000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (59191/200000)⟩, ⟨359, true, (408363/1000000)⟩, ⟨379, true, (125999/1000000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨145, false, (12504878179/25000000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨349, false, (388589423011/500000000000)⟩, ⟨289, false, (875661/1000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨124, false, (43244138311/50000000000)⟩, ⟨239, false, (737867/1000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨58, false, (10924684523/12500000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨12, false, (217879200997/1000000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨345, true, (68897/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56024029391/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (159041602123/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 28, 30, 31, 32, 33, 36, 40, 44, 46, 47, 48, 52, 54, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105, 106, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 122] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 8, [74, 4, 6, 5, 32], ⟨389, true, (224649/1000000)⟩⟩, ⟨.polynomial 9, [15, 73, 35, 74, 42], ⟨356, true, (85987/500000)⟩⟩, ⟨.polynomial 10, [83, 5, 17, 76, 45], ⟨248, true, (154121/1000000)⟩⟩, ⟨.polynomial 11, [82, 6, 0, 69, 49], ⟨148, true, (133211/500000)⟩⟩, ⟨.polynomial 70, [90, 75, 15, 80, 46], ⟨45, true, (127271/500000)⟩⟩, ⟨.polynomial 12, [91, 69, 89, 19, 58], ⟨357, true, (96421/500000)⟩⟩, ⟨.polynomial 14, [39, 70, 17, 23, 48], ⟨17, true, (83241/500000)⟩⟩, ⟨.polynomial 16, [22, 67, 14, 72, 45], ⟨279, true, (40617/250000)⟩⟩]
def state13 : List Endpoint := [⟨279, true, (40617/250000)⟩, ⟨17, true, (83241/500000)⟩, ⟨357, true, (96421/500000)⟩, ⟨45, true, (127271/500000)⟩, ⟨148, true, (133211/500000)⟩, ⟨248, true, (154121/1000000)⟩, ⟨356, true, (85987/500000)⟩, ⟨389, true, (224649/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 18, [84, 1, 79, 29, 83, 92, 50], ⟨47, true, (198879/1000000)⟩⟩, ⟨.polynomial 71, [23, 32, 20, 38, 42, 86, 65], ⟨126, true, (88033/500000)⟩⟩, ⟨.polynomial 72, [79, 39, 10, 88, 84, 87, 41], ⟨268, true, (109859/1000000)⟩⟩, ⟨.polynomial 73, [6, 84, 37, 44, 96, 25, 43], ⟨56, true, (36453/200000)⟩⟩, ⟨.polynomial 74, [7, 17, 81, 45, 24, 26, 44], ⟨58, true, (476643/1000000)⟩⟩, ⟨.polynomial 75, [98, 30, 38, 46, 4, 86, 45], ⟨67, true, (7749/62500)⟩⟩, ⟨.polynomial 76, [99, 18, 38, 47, 30, 87, 46], ⟨69, true, (23281/100000)⟩⟩, ⟨.polynomial 77, [12, 19, 18, 17, 30, 20, 47], ⟨289, true, (461501/1000000)⟩⟩]
def state14 : List Endpoint := [⟨289, true, (461501/1000000)⟩, ⟨69, true, (23281/100000)⟩, ⟨67, true, (7749/62500)⟩, ⟨58, true, (476643/1000000)⟩, ⟨56, true, (36453/200000)⟩, ⟨268, true, (109859/1000000)⟩, ⟨126, true, (88033/500000)⟩, ⟨47, true, (198879/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [13, 88, 19, 45, 31, 43, 60], ⟨346, true, (76829/500000)⟩⟩, ⟨.polynomial 23, [25, 89, 94, 23, 95, 51, 65], ⟨456, true, (36933/250000)⟩⟩, ⟨.polynomial 79, [32, 103, 29, 1, 51, 0, 74], ⟨146, true, (1509/8000)⟩⟩, ⟨.polynomial 80, [103, 22, 28, 87, 6, 84, 73], ⟨578, true, (32339/250000)⟩⟩, ⟨.polynomial 81, [96, 82, 91, 47, 34, 42, 52], ⟨568, true, (209153/1000000)⟩⟩, ⟨.polynomial 82, [17, 93, 26, 45, 95, 51, 53], ⟨689, true, (38273/200000)⟩⟩, ⟨.polynomial 33, [108, 83, 33, 57, 55, 85, 64], ⟨79, true, (9267/62500)⟩⟩, ⟨.polynomial 34, [37, 83, 28, 86, 23, 84, 60], ⟨379, true, (66997/500000)⟩⟩]
def state15 : List Endpoint := [⟨379, true, (66997/500000)⟩, ⟨79, true, (9267/62500)⟩, ⟨689, true, (38273/200000)⟩, ⟨568, true, (209153/1000000)⟩, ⟨578, true, (32339/250000)⟩, ⟨146, true, (1509/8000)⟩, ⟨456, true, (36933/250000)⟩, ⟨346, true, (76829/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 83, [25, 109, 7], ⟨34, true, (232/625)⟩⟩, ⟨.polynomial 36, [16, 2, 90], ⟨49, true, (440151/1000000)⟩⟩, ⟨.polynomial 37, [110, 19, 90], ⟨15, true, (176241/500000)⟩⟩, ⟨.polynomial 84, [15, 109, 6], ⟨58, true, (242209/500000)⟩⟩, ⟨.polynomial 85, [14, 110, 56], ⟨78, true, (339631/1000000)⟩⟩, ⟨.polynomial 86, [111, 14, 7], ⟨89, true, (20687/40000)⟩⟩, ⟨.polynomial 39, [59, 107, 28], ⟨235, true, (95919/250000)⟩⟩, ⟨.polynomial 40, [109, 108, 13], ⟨245, true, (83433/250000)⟩⟩]
def state16 : List Endpoint := [⟨245, true, (83433/250000)⟩, ⟨235, true, (95919/250000)⟩, ⟨89, true, (20687/40000)⟩, ⟨78, true, (339631/1000000)⟩, ⟨58, true, (242209/500000)⟩, ⟨15, true, (176241/500000)⟩, ⟨49, true, (440151/1000000)⟩, ⟨34, true, (232/625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 43, [26, 8, 95], ⟨359, true, (104959/250000)⟩⟩, ⟨.polynomial 48, [13, 96, 93], ⟨589, true, (78839/250000)⟩⟩, ⟨.polynomial 87, [46, 93], ⟨248, true, (6533/40000)⟩⟩, ⟨.polynomial 52, [8], ⟨13, true, (176241/500000)⟩⟩, ⟨.polynomial 54, [50], ⟨345, false, (281879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [94, 20, 122, 38, 10, 51, 108], ⟨156, true, (43599/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [95, 21, 123, 39, 122, 32, 108], ⟨567, true, (105431/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [96, 22, 124, 40, 122, 43, 105], ⟨169, true, (76701/500000)⟩⟩]
def state17 : List Endpoint := [⟨169, true, (76701/500000)⟩, ⟨567, true, (105431/1000000)⟩, ⟨156, true, (43599/125000)⟩, ⟨345, false, (281879/1000000)⟩, ⟨13, true, (176241/500000)⟩, ⟨248, true, (6533/40000)⟩, ⟨589, true, (78839/250000)⟩, ⟨359, true, (104959/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [95, 112, 25, 41, 52, 114, 43], ⟨468, true, (79383/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [96, 113, 26, 42, 13, 41, 7], ⟨568, true, (213791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [97, 114, 27, 43, 13, 61, 102], ⟨678, true, (68233/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [96, 107, 36, 127, 66, 120, 33], ⟨267, true, (108439/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [97, 108, 37, 128, 19, 120, 119], ⟨347, true, (223661/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [97, 3, 127, 33, 133, 14, 125], ⟨236, true, (12393/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [97, 109, 23, 130, 59, 14, 61], ⟨247, true, (368333/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [98, 110, 24, 131, 132, 29, 71], ⟨467, true, (140353/1000000)⟩⟩]
def state18 : List Endpoint := [⟨467, true, (140353/1000000)⟩, ⟨247, true, (368333/1000000)⟩, ⟨236, true, (12393/100000)⟩, ⟨347, true, (223661/1000000)⟩, ⟨267, true, (108439/1000000)⟩, ⟨678, true, (68233/500000)⟩, ⟨568, true, (213791/1000000)⟩, ⟨468, true, (79383/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨467, true, (140353/1000000)⟩, ⟨247, true, (368333/1000000)⟩, ⟨236, true, (12393/100000)⟩, ⟨347, true, (223661/1000000)⟩, ⟨267, true, (108439/1000000)⟩, ⟨678, true, (68233/500000)⟩, ⟨468, true, (79383/500000)⟩, ⟨169, true, (76701/500000)⟩, ⟨567, true, (105431/1000000)⟩, ⟨156, true, (43599/125000)⟩, ⟨345, false, (281879/1000000)⟩, ⟨13, true, (176241/500000)⟩, ⟨248, true, (6533/40000)⟩, ⟨359, true, (104959/250000)⟩, ⟨245, true, (83433/250000)⟩, ⟨89, true, (20687/40000)⟩, ⟨15, true, (176241/500000)⟩, ⟨49, true, (440151/1000000)⟩, ⟨34, true, (232/625)⟩, ⟨379, true, (66997/500000)⟩, ⟨79, true, (9267/62500)⟩, ⟨578, true, (32339/250000)⟩, ⟨146, true, (1509/8000)⟩, ⟨346, true, (76829/500000)⟩, ⟨289, true, (461501/1000000)⟩, ⟨268, true, (109859/1000000)⟩, ⟨126, true, (88033/500000)⟩, ⟨279, true, (40617/250000)⟩, ⟨357, true, (96421/500000)⟩, ⟨389, true, (224649/1000000)⟩, ⟨489, true, (339669/1000000)⟩, ⟨139, true, (65807/200000)⟩, ⟨138, true, (299/1000)⟩, ⟨18, true, (337229/1000000)⟩, ⟨48, true, (66849/200000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (718121/1000000)⟩, ⟨249, true, (707079/1000000)⟩, ⟨137, true, (170999/500000)⟩, ⟨78, false, (17901/25000)⟩, ⟨137, false, (55073/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨145, false, (12504878179/25000000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨289, false, (875661/1000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨124, false, (43244138311/50000000000)⟩, ⟨239, false, (737867/1000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨12, false, (217879200997/1000000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨345, true, (68897/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56024029391/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 21, 22, 23, 24, 25, 28, 29, 31, 32, 37, 38, 40, 42, 47, 51, 52, 53, 58, 60, 61, 62, 63, 65, 66, 68, 80, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134, 135, 136] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [56, 67, 20, 87, 34, 73, 30], ⟨478, true, (163363/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 23, 27, 83, 85, 79, 33], ⟨368, true, (2303/20000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [52, 68, 27, 28, 39, 72, 32], ⟨469, true, (340641/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [53, 69, 28, 29, 30, 68, 67], ⟨679, true, (50443/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [45, 26, 81, 27, 95, 39, 94], ⟨26, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [53, 73, 43, 33, 16, 21], ⟨17, true, (177833/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [54, 74, 44, 34, 16, 47], ⟨347, false, (117263/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [54, 14, 83, 84, 43, 20], ⟨356, true, (6949/40000)⟩⟩]
def state19 : List Endpoint := [⟨356, true, (6949/40000)⟩, ⟨347, false, (117263/250000)⟩, ⟨17, true, (177833/1000000)⟩, ⟨26, true, (60043/500000)⟩, ⟨679, true, (50443/500000)⟩, ⟨469, true, (340641/1000000)⟩, ⟨368, true, (2303/20000)⟩, ⟨478, true, (163363/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [54, 76, 79, 82, 26, 97, 19], ⟨37, true, (40553/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [54, 74, 78, 80, 43, 42, 24], ⟨78, true, (74451/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [55, 75, 79, 81, 88, 42, 39], ⟨378, true, (10127/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [53, 75, 78, 32, 47, 43, 42], ⟨137, true, (363199/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [54, 76, 79, 33, 4, 10, 88], ⟨367, true, (107329/1000000)⟩⟩, ⟨.polynomial 56, [17, 9], ⟨249, true, (28647/40000)⟩⟩, ⟨.polynomial 57, [1, 22], ⟨135, true, (71961/100000)⟩⟩, ⟨.polynomial 58, [10, 103, 97], ⟨24, true, (153043/500000)⟩⟩]
def state20 : List Endpoint := [⟨24, true, (153043/500000)⟩, ⟨135, true, (71961/100000)⟩, ⟨249, true, (28647/40000)⟩, ⟨367, true, (107329/1000000)⟩, ⟨137, true, (363199/1000000)⟩, ⟨378, true, (10127/62500)⟩, ⟨78, true, (74451/200000)⟩, ⟨37, true, (40553/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [104, 101, 22], ⟨48, true, (172383/500000)⟩⟩, ⟨.polynomial 60, [104, 11, 85], ⟨15, true, (363833/1000000)⟩⟩, ⟨.polynomial 88, [20, 22, 5], ⟨237, true, (169849/500000)⟩⟩, ⟨.polynomial 1, [22, 38, 88], ⟨349, true, (90131/200000)⟩⟩, ⟨.polynomial 65, [97, 18, 86], ⟨138, true, (6023/20000)⟩⟩, ⟨.polynomial 66, [98, 97, 28], ⟨139, true, (169701/500000)⟩⟩, ⟨.polynomial 67, [21, 91, 86], ⟨489, true, (349363/1000000)⟩⟩, ⟨.polynomial 69, [112, 100, 34, 15, 71], ⟨36, true, (34449/250000)⟩⟩]
def state21 : List Endpoint := [⟨36, true, (34449/250000)⟩, ⟨489, true, (349363/1000000)⟩, ⟨139, true, (169701/500000)⟩, ⟨138, true, (6023/20000)⟩, ⟨349, true, (90131/200000)⟩, ⟨237, true, (169849/500000)⟩, ⟨15, true, (363833/1000000)⟩, ⟨48, true, (172383/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 6, [104, 3, 102, 9, 65], ⟨358, true, (1203/8000)⟩⟩, ⟨.polynomial 8, [103, 3, 5, 4, 66], ⟨389, true, (232009/1000000)⟩⟩, ⟨.polynomial 11, [109, 3, 38, 96, 77], ⟨148, true, (275557/1000000)⟩⟩, ⟨.polynomial 89, [28, 4, 39, 96, 78], ⟨478, true, (1643/10000)⟩⟩, ⟨.polynomial 70, [117, 103, 10, 108, 76], ⟨45, true, (258473/1000000)⟩⟩, ⟨.polynomial 12, [118, 97, 116, 14, 86], ⟨357, true, (193057/1000000)⟩⟩, ⟨.polynomial 90, [41, 39, 12, 107, 78], ⟨16, true, (36367/200000)⟩⟩, ⟨.polynomial 14, [42, 99, 13, 19, 79], ⟨17, true, (95641/500000)⟩⟩]
def state22 : List Endpoint := [⟨17, true, (95641/500000)⟩, ⟨16, true, (36367/200000)⟩, ⟨357, true, (193057/1000000)⟩, ⟨45, true, (258473/1000000)⟩, ⟨478, true, (1643/10000)⟩, ⟨148, true, (275557/1000000)⟩, ⟨389, true, (232009/1000000)⟩, ⟨358, true, (1203/8000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨17, true, (95641/500000)⟩, ⟨16, true, (36367/200000)⟩, ⟨357, true, (193057/1000000)⟩, ⟨45, true, (258473/1000000)⟩, ⟨478, true, (1643/10000)⟩, ⟨148, true, (275557/1000000)⟩, ⟨389, true, (232009/1000000)⟩, ⟨358, true, (1203/8000)⟩, ⟨36, true, (34449/250000)⟩, ⟨489, true, (349363/1000000)⟩, ⟨139, true, (169701/500000)⟩, ⟨138, true, (6023/20000)⟩, ⟨349, true, (90131/200000)⟩, ⟨237, true, (169849/500000)⟩, ⟨15, true, (363833/1000000)⟩, ⟨48, true, (172383/500000)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (71961/100000)⟩, ⟨249, true, (28647/40000)⟩, ⟨137, true, (363199/1000000)⟩, ⟨378, true, (10127/62500)⟩, ⟨78, true, (74451/200000)⟩, ⟨37, true, (40553/100000)⟩, ⟨347, false, (117263/250000)⟩, ⟨26, true, (60043/500000)⟩, ⟨469, true, (340641/1000000)⟩, ⟨368, true, (2303/20000)⟩, ⟨467, true, (140353/1000000)⟩, ⟨236, true, (12393/100000)⟩, ⟨678, true, (68233/500000)⟩, ⟨169, true, (76701/500000)⟩, ⟨345, false, (281879/1000000)⟩, ⟨13, true, (176241/500000)⟩, ⟨248, true, (6533/40000)⟩, ⟨359, true, (104959/250000)⟩, ⟨245, true, (83433/250000)⟩, ⟨49, true, (440151/1000000)⟩, ⟨379, true, (66997/500000)⟩, ⟨289, true, (461501/1000000)⟩, ⟨78, false, (17901/25000)⟩, ⟨137, false, (55073/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨145, false, (12504878179/25000000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨289, false, (875661/1000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨124, false, (43244138311/50000000000)⟩, ⟨239, false, (737867/1000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨12, false, (217879200997/1000000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨345, true, (68897/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56024029391/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 27, 29, 30, 32, 34, 37, 39, 42, 43, 44, 45, 46, 49, 51, 56, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 91, [19, 68, 37, 69, 23], ⟨179, true, (98579/1000000)⟩⟩, ⟨.polynomial 16, [19, 65, 39, 69, 45], ⟨279, true, (173337/1000000)⟩⟩, ⟨.polynomial 18, [80, 2, 75, 24, 79, 87, 50], ⟨47, true, (43141/200000)⟩⟩, ⟨.polynomial 71, [20, 27, 17, 31, 35, 82, 63], ⟨126, true, (190541/1000000)⟩⟩, ⟨.polynomial 72, [75, 32, 11, 84, 80, 83, 35], ⟨268, true, (3787/31250)⟩⟩, ⟨.polynomial 74, [8, 16, 76, 37, 20, 22, 46], ⟨58, true, (497527/1000000)⟩⟩, ⟨.polynomial 75, [92, 25, 33, 38, 3, 81, 47], ⟨67, true, (143287/1000000)⟩⟩, ⟨.polynomial 76, [93, 17, 32, 39, 43, 82, 48], ⟨69, true, (66771/250000)⟩⟩]
def state23 : List Endpoint := [⟨69, true, (66771/250000)⟩, ⟨67, true, (143287/1000000)⟩, ⟨58, true, (497527/1000000)⟩, ⟨268, true, (3787/31250)⟩, ⟨126, true, (190541/1000000)⟩, ⟨47, true, (43141/200000)⟩, ⟨279, true, (173337/1000000)⟩, ⟨179, true, (98579/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 78, [41, 82, 17, 36, 26, 34, 57], ⟨346, true, (160967/1000000)⟩⟩, ⟨.polynomial 23, [44, 83, 88, 21, 89, 43, 62], ⟨456, true, (151779/1000000)⟩⟩, ⟨.polynomial 79, [27, 96, 24, 1, 42, 0, 70], ⟨146, true, (207593/1000000)⟩⟩, ⟨.polynomial 80, [96, 20, 32, 81, 5, 79, 69], ⟨578, true, (27343/200000)⟩⟩, ⟨.polynomial 82, [17, 86, 23, 37, 88, 42, 53], ⟨689, true, (19761/100000)⟩⟩, ⟨.polynomial 33, [100, 12, 27, 50, 45, 79, 61], ⟨79, true, (165343/1000000)⟩⟩, ⟨.polynomial 34, [31, 78, 25, 80, 21, 13, 57], ⟨379, true, (135517/1000000)⟩⟩, ⟨.polynomial 83, [23, 101, 6], ⟨34, true, (391763/1000000)⟩⟩]
def state24 : List Endpoint := [⟨34, true, (391763/1000000)⟩, ⟨379, true, (135517/1000000)⟩, ⟨79, true, (165343/1000000)⟩, ⟨689, true, (19761/100000)⟩, ⟨578, true, (27343/200000)⟩, ⟨146, true, (207593/1000000)⟩, ⟨456, true, (151779/1000000)⟩, ⟨346, true, (160967/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 36, [13, 2, 84], ⟨49, true, (7407/15625)⟩⟩, ⟨.polynomial 37, [102, 17, 84], ⟨15, true, (188641/500000)⟩⟩, ⟨.polynomial 92, [19, 101, 83], ⟨18, true, (73567/200000)⟩⟩, ⟨.polynomial 85, [12, 102, 48], ⟨78, true, (372753/1000000)⟩⟩, ⟨.polynomial 86, [103, 12, 7], ⟨89, true, (278847/500000)⟩⟩, ⟨.polynomial 40, [101, 100, 11], ⟨245, true, (337779/1000000)⟩⟩, ⟨.polynomial 43, [24, 7, 88], ⟨359, true, (210787/500000)⟩⟩, ⟨.polynomial 93, [92, 91, 22], ⟨149, true, (284579/1000000)⟩⟩]
def state25 : List Endpoint := [⟨149, true, (284579/1000000)⟩, ⟨359, true, (210787/500000)⟩, ⟨245, true, (337779/1000000)⟩, ⟨89, true, (278847/500000)⟩, ⟨78, true, (372753/1000000)⟩, ⟨18, true, (73567/200000)⟩, ⟨15, true, (188641/500000)⟩, ⟨49, true, (7407/15625)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 46, [28, 92, 88], ⟨489, true, (3503/10000)⟩⟩, ⟨.polynomial 87, [40, 88], ⟨248, true, (84233/500000)⟩⟩, ⟨.polynomial 52, [8], ⟨13, true, (188641/500000)⟩⟩, ⟨.polynomial 54, [44], ⟨345, false, (28039/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [89, 19, 114, 36, 10, 45, 101], ⟨156, true, (355041/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [90, 20, 115, 37, 114, 31, 101], ⟨567, true, (52729/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [91, 21, 116, 38, 114, 40, 6], ⟨169, true, (159023/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [90, 105, 23, 39, 46, 107, 6], ⟨468, true, (82917/500000)⟩⟩]
def state26 : List Endpoint := [⟨468, true, (82917/500000)⟩, ⟨169, true, (159023/1000000)⟩, ⟨567, true, (52729/500000)⟩, ⟨156, true, (355041/1000000)⟩, ⟨345, false, (28039/100000)⟩, ⟨13, true, (188641/500000)⟩, ⟨248, true, (84233/500000)⟩, ⟨489, true, (3503/10000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [91, 106, 24, 40, 12, 52, 96], ⟨678, true, (37/250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [90, 100, 33, 118, 57, 112, 29], ⟨267, true, (27743/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [91, 101, 34, 119, 18, 112, 111], ⟨347, true, (113313/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [91, 101, 21, 120, 51, 13, 53], ⟨247, true, (46669/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [92, 102, 22, 121, 122, 26, 61], ⟨467, true, (143783/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [76, 4, 120, 30, 126, 50, 119], ⟨236, true, (125041/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [90, 27, 34, 118, 120, 114, 49], ⟨368, true, (57691/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [90, 107, 37, 3, 90], ⟨279, false, (409309/1000000)⟩⟩]
def state27 : List Endpoint := [⟨279, false, (409309/1000000)⟩, ⟨368, true, (57691/500000)⟩, ⟨236, true, (125041/1000000)⟩, ⟨467, true, (143783/1000000)⟩, ⟨247, true, (46669/125000)⟩, ⟨347, true, (113313/500000)⟩, ⟨267, true, (27743/250000)⟩, ⟨678, true, (37/250)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨279, false, (409309/1000000)⟩, ⟨368, true, (57691/500000)⟩, ⟨236, true, (125041/1000000)⟩, ⟨467, true, (143783/1000000)⟩, ⟨247, true, (46669/125000)⟩, ⟨347, true, (113313/500000)⟩, ⟨267, true, (27743/250000)⟩, ⟨678, true, (37/250)⟩, ⟨468, true, (82917/500000)⟩, ⟨169, true, (159023/1000000)⟩, ⟨567, true, (52729/500000)⟩, ⟨156, true, (355041/1000000)⟩, ⟨345, false, (28039/100000)⟩, ⟨13, true, (188641/500000)⟩, ⟨248, true, (84233/500000)⟩, ⟨489, true, (3503/10000)⟩, ⟨149, true, (284579/1000000)⟩, ⟨359, true, (210787/500000)⟩, ⟨245, true, (337779/1000000)⟩, ⟨89, true, (278847/500000)⟩, ⟨18, true, (73567/200000)⟩, ⟨15, true, (188641/500000)⟩, ⟨49, true, (7407/15625)⟩, ⟨34, true, (391763/1000000)⟩, ⟨379, true, (135517/1000000)⟩, ⟨578, true, (27343/200000)⟩, ⟨146, true, (207593/1000000)⟩, ⟨456, true, (151779/1000000)⟩, ⟨346, true, (160967/1000000)⟩, ⟨268, true, (3787/31250)⟩, ⟨126, true, (190541/1000000)⟩, ⟨279, true, (173337/1000000)⟩, ⟨179, true, (98579/1000000)⟩, ⟨357, true, (193057/1000000)⟩, ⟨389, true, (232009/1000000)⟩, ⟨139, true, (169701/500000)⟩, ⟨138, true, (6023/20000)⟩, ⟨48, true, (172383/500000)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (71961/100000)⟩, ⟨249, true, (28647/40000)⟩, ⟨137, true, (363199/1000000)⟩, ⟨78, false, (17901/25000)⟩, ⟨137, false, (55073/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨145, false, (12504878179/25000000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨289, false, (875661/1000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨124, false, (43244138311/50000000000)⟩, ⟨239, false, (737867/1000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨12, false, (217879200997/1000000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨345, true, (68897/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56024029391/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 28, 29, 30, 31, 35, 36, 38, 39, 42, 46, 50, 51, 55, 56, 57, 58, 59, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [54, 71, 31, 4, 14, 15], ⟨478, true, (167247/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [54, 69, 30, 31, 41, 17, 16], ⟨469, true, (348867/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [55, 70, 31, 32, 33, 34, 69], ⟨679, true, (51473/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [47, 29, 80, 31, 94, 41, 93], ⟨26, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [55, 74, 45, 37, 17, 25], ⟨17, true, (99811/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [56, 75, 46, 38, 17, 49], ⟨347, false, (457627/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [56, 15, 82, 83, 45, 23], ⟨356, true, (87109/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [56, 77, 79, 81, 30, 96, 20], ⟨37, true, (424931/1000000)⟩⟩]
def state28 : List Endpoint := [⟨37, true, (424931/1000000)⟩, ⟨356, true, (87109/500000)⟩, ⟨347, false, (457627/1000000)⟩, ⟨17, true, (99811/500000)⟩, ⟨26, true, (24097/200000)⟩, ⟨679, true, (51473/500000)⟩, ⟨469, true, (348867/1000000)⟩, ⟨478, true, (167247/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [56, 40, 79, 80, 45, 28, 27], ⟨78, true, (78603/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [57, 41, 80, 81, 87, 45, 43], ⟨378, true, (20497/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [55, 77, 79, 35, 49, 46, 45], ⟨137, true, (36727/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [56, 78, 80, 36, 4, 12, 87], ⟨367, true, (10743/100000)⟩⟩, ⟨.polynomial 56, [18, 9], ⟨249, true, (11262/15625)⟩⟩, ⟨.polynomial 57, [1, 23], ⟨135, true, (359869/500000)⟩⟩, ⟨.polynomial 58, [10, 102, 96], ⟨24, true, (61297/200000)⟩⟩, ⟨.polynomial 59, [103, 100, 23], ⟨48, true, (175917/500000)⟩⟩]
def state29 : List Endpoint := [⟨48, true, (175917/500000)⟩, ⟨24, true, (61297/200000)⟩, ⟨135, true, (359869/500000)⟩, ⟨249, true, (11262/15625)⟩, ⟨367, true, (10743/100000)⟩, ⟨137, true, (36727/100000)⟩, ⟨378, true, (20497/125000)⟩, ⟨78, true, (78603/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 60, [103, 11, 86], ⟨15, true, (192811/500000)⟩⟩, ⟨.polynomial 88, [19, 23, 5], ⟨237, true, (343443/1000000)⟩⟩, ⟨.polynomial 94, [24, 47, 25], ⟨278, true, (95039/250000)⟩⟩, ⟨.polynomial 1, [24, 43, 90], ⟨349, true, (455143/1000000)⟩⟩, ⟨.polynomial 65, [97, 21, 88], ⟨138, true, (150691/500000)⟩⟩, ⟨.polynomial 66, [98, 97, 30], ⟨139, true, (345023/1000000)⟩⟩, ⟨.polynomial 67, [21, 93, 89], ⟨489, true, (353247/1000000)⟩⟩, ⟨.polynomial 95, [36, 11, 15, 100, 66], ⟨36, true, (18169/125000)⟩⟩]
def state30 : List Endpoint := [⟨36, true, (18169/125000)⟩, ⟨489, true, (353247/1000000)⟩, ⟨139, true, (345023/1000000)⟩, ⟨138, true, (150691/500000)⟩, ⟨349, true, (455143/1000000)⟩, ⟨278, true, (95039/250000)⟩, ⟨237, true, (343443/1000000)⟩, ⟨15, true, (192811/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 6, [104, 3, 102, 10, 68], ⟨358, true, (30087/200000)⟩⟩, ⟨.polynomial 8, [103, 3, 5, 4, 69], ⟨389, true, (46951/200000)⟩⟩, ⟨.polynomial 11, [109, 3, 40, 42, 80], ⟨148, true, (280753/1000000)⟩⟩, ⟨.polynomial 70, [116, 102, 10, 107, 78], ⟨45, true, (52391/200000)⟩⟩, ⟨.polynomial 12, [117, 98, 115, 14, 88], ⟨357, true, (7723/40000)⟩⟩, ⟨.polynomial 90, [42, 40, 12, 106, 80], ⟨16, true, (24619/125000)⟩⟩, ⟨.polynomial 14, [43, 100, 13, 19, 81], ⟨17, true, (51239/250000)⟩⟩, ⟨.polynomial 96, [13, 102, 35, 55, 25], ⟨279, true, (36071/200000)⟩⟩]
def state31 : List Endpoint := [⟨279, true, (36071/200000)⟩, ⟨17, true, (51239/250000)⟩, ⟨16, true, (24619/125000)⟩, ⟨357, true, (7723/40000)⟩, ⟨45, true, (52391/200000)⟩, ⟨148, true, (280753/1000000)⟩, ⟨389, true, (46951/200000)⟩, ⟨358, true, (30087/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨279, true, (36071/200000)⟩, ⟨17, true, (51239/250000)⟩, ⟨16, true, (24619/125000)⟩, ⟨357, true, (7723/40000)⟩, ⟨45, true, (52391/200000)⟩, ⟨148, true, (280753/1000000)⟩, ⟨389, true, (46951/200000)⟩, ⟨358, true, (30087/200000)⟩, ⟨36, true, (18169/125000)⟩, ⟨489, true, (353247/1000000)⟩, ⟨139, true, (345023/1000000)⟩, ⟨138, true, (150691/500000)⟩, ⟨349, true, (455143/1000000)⟩, ⟨278, true, (95039/250000)⟩, ⟨237, true, (343443/1000000)⟩, ⟨15, true, (192811/500000)⟩, ⟨48, true, (175917/500000)⟩, ⟨24, true, (61297/200000)⟩, ⟨135, true, (359869/500000)⟩, ⟨249, true, (11262/15625)⟩, ⟨137, true, (36727/100000)⟩, ⟨378, true, (20497/125000)⟩, ⟨78, true, (78603/200000)⟩, ⟨37, true, (424931/1000000)⟩, ⟨347, false, (457627/1000000)⟩, ⟨26, true, (24097/200000)⟩, ⟨469, true, (348867/1000000)⟩, ⟨279, false, (409309/1000000)⟩, ⟨368, true, (57691/500000)⟩, ⟨236, true, (125041/1000000)⟩, ⟨467, true, (143783/1000000)⟩, ⟨247, true, (46669/125000)⟩, ⟨169, true, (159023/1000000)⟩, ⟨345, false, (28039/100000)⟩, ⟨13, true, (188641/500000)⟩, ⟨248, true, (84233/500000)⟩, ⟨359, true, (210787/500000)⟩, ⟨245, true, (337779/1000000)⟩, ⟨89, true, (278847/500000)⟩, ⟨49, true, (7407/15625)⟩, ⟨379, true, (135517/1000000)⟩, ⟨456, true, (151779/1000000)⟩, ⟨78, false, (17901/25000)⟩, ⟨137, false, (55073/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨145, false, (12504878179/25000000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨289, false, (875661/1000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨124, false, (43244138311/50000000000)⟩, ⟨239, false, (737867/1000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨12, false, (217879200997/1000000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨345, true, (68897/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56024029391/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 28, 30, 32, 33, 34, 35, 36, 41, 44, 45, 46, 49, 50, 51, 54, 56, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 97, [31, 67, 13, 71, 27], ⟨478, true, (85603/500000)⟩⟩, ⟨.polynomial 91, [21, 72, 41, 73, 25], ⟨179, true, (102177/1000000)⟩⟩, ⟨.polynomial 18, [82, 3, 77, 25, 81, 89, 53], ⟨47, true, (28021/125000)⟩⟩, ⟨.polynomial 71, [21, 28, 18, 32, 37, 84, 66], ⟨126, true, (39439/200000)⟩⟩, ⟨.polynomial 72, [77, 33, 11, 86, 82, 85, 37], ⟨268, true, (15277/125000)⟩⟩, ⟨.polynomial 73, [9, 82, 46, 39, 93, 23, 49], ⟨56, true, (6439/31250)⟩⟩, ⟨.polynomial 75, [94, 26, 36, 40, 3, 83, 50], ⟨67, true, (75763/500000)⟩⟩, ⟨.polynomial 76, [95, 17, 33, 41, 46, 84, 51], ⟨69, true, (288203/1000000)⟩⟩]
def state32 : List Endpoint := [⟨69, true, (288203/1000000)⟩, ⟨67, true, (75763/500000)⟩, ⟨56, true, (6439/31250)⟩, ⟨268, true, (15277/125000)⟩, ⟨126, true, (39439/200000)⟩, ⟨47, true, (28021/125000)⟩, ⟨179, true, (102177/1000000)⟩, ⟨478, true, (85603/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 78, [43, 84, 17, 37, 27, 36, 60], ⟨346, true, (81653/500000)⟩⟩, ⟨.polynomial 23, [46, 85, 90, 21, 91, 45, 65], ⟨456, true, (153073/1000000)⟩⟩, ⟨.polynomial 98, [44, 36, 20, 98, 96, 1, 72], ⟨146, true, (44267/200000)⟩⟩, ⟨.polynomial 99, [27, 80, 20, 98, 49, 85, 72], ⟨578, true, (17701/125000)⟩⟩, ⟨.polynomial 82, [17, 88, 23, 38, 90, 44, 56], ⟨689, true, (202553/1000000)⟩⟩, ⟨.polynomial 33, [102, 11, 28, 53, 47, 82, 64], ⟨79, true, (174669/1000000)⟩⟩, ⟨.polynomial 34, [32, 81, 25, 83, 21, 12, 60], ⟨379, true, (68117/500000)⟩⟩, ⟨.polynomial 83, [23, 103, 6], ⟨34, true, (200829/500000)⟩⟩]
def state33 : List Endpoint := [⟨34, true, (200829/500000)⟩, ⟨379, true, (68117/500000)⟩, ⟨79, true, (174669/1000000)⟩, ⟨689, true, (202553/1000000)⟩, ⟨578, true, (17701/125000)⟩, ⟨146, true, (44267/200000)⟩, ⟨456, true, (153073/1000000)⟩, ⟨346, true, (81653/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 36, [13, 2, 87], ⟨49, true, (491837/1000000)⟩⟩, ⟨.polynomial 37, [104, 18, 87], ⟨15, true, (97739/250000)⟩⟩, ⟨.polynomial 38, [105, 4, 87], ⟨59, true, (360669/1000000)⟩⟩, ⟨.polynomial 92, [21, 104, 87], ⟨18, true, (47869/125000)⟩⟩, ⟨.polynomial 86, [105, 12, 7], ⟨89, true, (145939/250000)⟩⟩, ⟨.polynomial 40, [103, 102, 11], ⟨245, true, (339073/1000000)⟩⟩, ⟨.polynomial 43, [25, 7, 91], ⟨359, true, (422309/1000000)⟩⟩, ⟨.polynomial 93, [95, 94, 21], ⟨149, true, (288177/1000000)⟩⟩]
def state34 : List Endpoint := [⟨149, true, (288177/1000000)⟩, ⟨359, true, (422309/1000000)⟩, ⟨245, true, (339073/1000000)⟩, ⟨89, true, (145939/250000)⟩, ⟨18, true, (47869/125000)⟩, ⟨59, true, (360669/1000000)⟩, ⟨15, true, (97739/250000)⟩, ⟨49, true, (491837/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 46, [23, 95, 91], ⟨489, true, (178603/500000)⟩⟩, ⟨.polynomial 87, [41, 91], ⟨248, true, (171919/1000000)⟩⟩, ⟨.polynomial 52, [8], ⟨13, true, (97739/250000)⟩⟩, ⟨.polynomial 54, [45], ⟨345, false, (140131/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [92, 19, 116, 36, 10, 46, 103], ⟨156, true, (179177/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [93, 20, 117, 37, 116, 32, 103], ⟨567, true, (5273/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [94, 21, 118, 38, 116, 40, 6], ⟨169, true, (162361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [93, 107, 23, 39, 47, 109, 6], ⟨468, true, (34059/200000)⟩⟩]
def state35 : List Endpoint := [⟨468, true, (34059/200000)⟩, ⟨169, true, (162361/1000000)⟩, ⟨567, true, (5273/50000)⟩, ⟨156, true, (179177/500000)⟩, ⟨345, false, (140131/500000)⟩, ⟨13, true, (97739/250000)⟩, ⟨248, true, (171919/1000000)⟩, ⟨489, true, (178603/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [94, 108, 24, 40, 54, 53, 99], ⟨678, true, (38207/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [93, 103, 34, 120, 58, 114, 29], ⟨267, true, (11199/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [94, 104, 35, 121, 18, 114, 113], ⟨347, true, (228053/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [94, 104, 21, 122, 52, 13, 54], ⟨247, true, (23441/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [95, 105, 22, 123, 124, 26, 62], ⟨467, true, (14617/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [95, 105, 122, 39, 23, 35, 104], ⟨679, true, (20859/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [80, 5, 123, 31, 129, 52, 122], ⟨236, true, (125527/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [94, 28, 35, 121, 123, 117, 50], ⟨368, true, (115407/1000000)⟩⟩]
def state36 : List Endpoint := [⟨368, true, (115407/1000000)⟩, ⟨236, true, (125527/1000000)⟩, ⟨679, true, (20859/200000)⟩, ⟨467, true, (14617/100000)⟩, ⟨247, true, (23441/62500)⟩, ⟨347, true, (228053/1000000)⟩, ⟨267, true, (11199/100000)⟩, ⟨678, true, (38207/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨368, true, (115407/1000000)⟩, ⟨236, true, (125527/1000000)⟩, ⟨679, true, (20859/200000)⟩, ⟨467, true, (14617/100000)⟩, ⟨247, true, (23441/62500)⟩, ⟨347, true, (228053/1000000)⟩, ⟨267, true, (11199/100000)⟩, ⟨678, true, (38207/250000)⟩, ⟨468, true, (34059/200000)⟩, ⟨169, true, (162361/1000000)⟩, ⟨567, true, (5273/50000)⟩, ⟨156, true, (179177/500000)⟩, ⟨345, false, (140131/500000)⟩, ⟨13, true, (97739/250000)⟩, ⟨248, true, (171919/1000000)⟩, ⟨489, true, (178603/500000)⟩, ⟨149, true, (288177/1000000)⟩, ⟨359, true, (422309/1000000)⟩, ⟨245, true, (339073/1000000)⟩, ⟨89, true, (145939/250000)⟩, ⟨18, true, (47869/125000)⟩, ⟨59, true, (360669/1000000)⟩, ⟨15, true, (97739/250000)⟩, ⟨49, true, (491837/1000000)⟩, ⟨34, true, (200829/500000)⟩, ⟨379, true, (68117/500000)⟩, ⟨578, true, (17701/125000)⟩, ⟨146, true, (44267/200000)⟩, ⟨456, true, (153073/1000000)⟩, ⟨346, true, (81653/500000)⟩, ⟨56, true, (6439/31250)⟩, ⟨268, true, (15277/125000)⟩, ⟨126, true, (39439/200000)⟩, ⟨179, true, (102177/1000000)⟩, ⟨279, true, (36071/200000)⟩, ⟨357, true, (7723/40000)⟩, ⟨389, true, (46951/200000)⟩, ⟨139, true, (345023/1000000)⟩, ⟨138, true, (150691/500000)⟩, ⟨48, true, (175917/500000)⟩, ⟨24, true, (61297/200000)⟩, ⟨135, true, (359869/500000)⟩, ⟨249, true, (11262/15625)⟩, ⟨137, true, (36727/100000)⟩, ⟨78, false, (17901/25000)⟩, ⟨137, false, (55073/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨145, false, (12504878179/25000000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨289, false, (875661/1000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨124, false, (43244138311/50000000000)⟩, ⟨239, false, (737867/1000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨12, false, (217879200997/1000000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨345, true, (68897/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56024029391/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 34, 35, 36, 38, 40, 43, 46, 50, 51, 56, 57, 58, 59, 60, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [56, 73, 34, 4, 56], ⟨279, false, (81521/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [57, 74, 35, 5, 15, 16], ⟨478, true, (85627/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [57, 72, 33, 34, 44, 18, 17], ⟨469, true, (88477/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [49, 30, 82, 32, 96, 43, 95], ⟨26, true, (15067/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [57, 76, 47, 39, 17, 26], ⟨17, true, (208703/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [58, 77, 48, 40, 17, 51], ⟨347, false, (113873/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [58, 15, 84, 85, 47, 23], ⟨356, true, (3487/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [58, 79, 81, 83, 31, 98, 20], ⟨37, true, (2721/6250)⟩⟩]
def state37 : List Endpoint := [⟨37, true, (2721/6250)⟩, ⟨356, true, (3487/20000)⟩, ⟨347, false, (113873/250000)⟩, ⟨17, true, (208703/1000000)⟩, ⟨26, true, (15067/125000)⟩, ⟨469, true, (88477/250000)⟩, ⟨478, true, (85627/500000)⟩, ⟨279, false, (81521/200000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [58, 41, 81, 82, 47, 28, 27], ⟨78, true, (101403/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [59, 42, 82, 83, 89, 47, 45], ⟨378, true, (32917/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [57, 79, 81, 36, 51, 48, 47], ⟨137, true, (368911/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [58, 80, 82, 37, 4, 11, 89], ⟨367, true, (26863/250000)⟩⟩, ⟨.polynomial 56, [18, 14], ⟨249, true, (144627/200000)⟩⟩, ⟨.polynomial 57, [1, 23], ⟨135, true, (359881/500000)⟩⟩, ⟨.polynomial 58, [10, 104, 98], ⟨24, true, (38317/125000)⟩⟩, ⟨.polynomial 59, [105, 102, 23], ⟨48, true, (71259/200000)⟩⟩]
def state38 : List Endpoint := [⟨48, true, (71259/200000)⟩, ⟨24, true, (38317/125000)⟩, ⟨135, true, (359881/500000)⟩, ⟨249, true, (144627/200000)⟩, ⟨367, true, (26863/250000)⟩, ⟨137, true, (368911/1000000)⟩, ⟨378, true, (32917/200000)⟩, ⟨78, true, (101403/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 60, [105, 11, 88], ⟨15, true, (394703/1000000)⟩⟩, ⟨.polynomial 63, [18, 100, 10], ⟨235, true, (392877/1000000)⟩⟩, ⟨.polynomial 88, [19, 24, 6], ⟨237, true, (344969/1000000)⟩⟩, ⟨.polynomial 94, [25, 50, 26], ⟨278, true, (193517/500000)⟩⟩, ⟨.polynomial 1, [25, 45, 93], ⟨349, true, (457287/1000000)⟩⟩, ⟨.polynomial 65, [100, 21, 91], ⟨138, true, (301407/1000000)⟩⟩, ⟨.polynomial 66, [101, 100, 31], ⟨139, true, (348361/1000000)⟩⟩, ⟨.polynomial 67, [21, 96, 92], ⟨489, true, (178627/500000)⟩⟩]
def state39 : List Endpoint := [⟨489, true, (178627/500000)⟩, ⟨139, true, (348361/1000000)⟩, ⟨138, true, (301407/1000000)⟩, ⟨349, true, (457287/1000000)⟩, ⟨278, true, (193517/500000)⟩, ⟨237, true, (344969/1000000)⟩, ⟨235, true, (392877/1000000)⟩, ⟨15, true, (394703/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 68, [117, 10, 37, 6, 89], ⟨123, true, (12789/50000)⟩⟩, ⟨.polynomial 95, [38, 13, 17, 104, 70], ⟨36, true, (37449/250000)⟩⟩, ⟨.polynomial 6, [108, 4, 106, 12, 72], ⟨358, true, (150443/1000000)⟩⟩, ⟨.polynomial 8, [107, 4, 6, 5, 73], ⟨389, true, (118049/500000)⟩⟩, ⟨.polynomial 9, [14, 106, 45, 107, 80], ⟨356, true, (174353/1000000)⟩⟩, ⟨.polynomial 11, [114, 5, 43, 45, 85], ⟨148, true, (57029/200000)⟩⟩, ⟨.polynomial 70, [121, 107, 13, 112, 83], ⟨45, true, (131703/500000)⟩⟩, ⟨.polynomial 12, [122, 103, 120, 17, 93], ⟨357, true, (193079/1000000)⟩⟩]
def state40 : List Endpoint := [⟨357, true, (193079/1000000)⟩, ⟨45, true, (131703/500000)⟩, ⟨148, true, (57029/200000)⟩, ⟨356, true, (174353/1000000)⟩, ⟨389, true, (118049/500000)⟩, ⟨358, true, (150443/1000000)⟩, ⟨36, true, (37449/250000)⟩, ⟨123, true, (12789/50000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨357, true, (193079/1000000)⟩, ⟨45, true, (131703/500000)⟩, ⟨148, true, (57029/200000)⟩, ⟨356, true, (174353/1000000)⟩, ⟨389, true, (118049/500000)⟩, ⟨358, true, (150443/1000000)⟩, ⟨36, true, (37449/250000)⟩, ⟨123, true, (12789/50000)⟩, ⟨489, true, (178627/500000)⟩, ⟨139, true, (348361/1000000)⟩, ⟨138, true, (301407/1000000)⟩, ⟨349, true, (457287/1000000)⟩, ⟨278, true, (193517/500000)⟩, ⟨237, true, (344969/1000000)⟩, ⟨15, true, (394703/1000000)⟩, ⟨48, true, (71259/200000)⟩, ⟨24, true, (38317/125000)⟩, ⟨135, true, (359881/500000)⟩, ⟨249, true, (144627/200000)⟩, ⟨137, true, (368911/1000000)⟩, ⟨378, true, (32917/200000)⟩, ⟨78, true, (101403/250000)⟩, ⟨37, true, (2721/6250)⟩, ⟨347, false, (113873/250000)⟩, ⟨26, true, (15067/125000)⟩, ⟨469, true, (88477/250000)⟩, ⟨279, false, (81521/200000)⟩, ⟨368, true, (115407/1000000)⟩, ⟨236, true, (125527/1000000)⟩, ⟨467, true, (14617/100000)⟩, ⟨247, true, (23441/62500)⟩, ⟨567, true, (5273/50000)⟩, ⟨156, true, (179177/500000)⟩, ⟨345, false, (140131/500000)⟩, ⟨13, true, (97739/250000)⟩, ⟨248, true, (171919/1000000)⟩, ⟨359, true, (422309/1000000)⟩, ⟨245, true, (339073/1000000)⟩, ⟨89, true, (145939/250000)⟩, ⟨59, true, (360669/1000000)⟩, ⟨49, true, (491837/1000000)⟩, ⟨379, true, (68117/500000)⟩, ⟨456, true, (153073/1000000)⟩, ⟨56, true, (6439/31250)⟩, ⟨78, false, (17901/25000)⟩, ⟨137, false, (55073/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨145, false, (12504878179/25000000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨289, false, (875661/1000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨124, false, (43244138311/50000000000)⟩, ⟨239, false, (737867/1000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨12, false, (217879200997/1000000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨345, true, (68897/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56024029391/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 28, 29, 31, 32, 33, 35, 36, 42, 43, 44, 45, 46, 49, 50, 51, 53, 55, 57, 60, 62, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 90, [34, 32, 14, 79, 53], ⟨16, true, (25633/125000)⟩⟩, ⟨.polynomial 14, [35, 73, 15, 20, 54], ⟨17, true, (4221/20000)⟩⟩, ⟨.polynomial 96, [15, 75, 32, 43, 25], ⟨279, true, (18261/100000)⟩⟩, ⟨.polynomial 97, [33, 72, 15, 76, 29], ⟨478, true, (4347/25000)⟩⟩, ⟨.polynomial 91, [23, 77, 45, 78, 27], ⟨179, true, (103137/1000000)⟩⟩, ⟨.polynomial 100, [84, 44, 83, 19, 14, 48, 70], ⟨169, true, (164727/1000000)⟩⟩, ⟨.polynomial 18, [88, 4, 83, 28, 87, 95, 59], ⟨47, true, (57129/250000)⟩⟩, ⟨.polynomial 71, [24, 31, 21, 35, 41, 90, 72], ⟨126, true, (3129/15625)⟩⟩]
def state41 : List Endpoint := [⟨126, true, (3129/15625)⟩, ⟨47, true, (57129/250000)⟩, ⟨169, true, (164727/1000000)⟩, ⟨179, true, (103137/1000000)⟩, ⟨478, true, (4347/25000)⟩, ⟨279, true, (18261/100000)⟩, ⟨17, true, (4221/20000)⟩, ⟨16, true, (25633/125000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 72, [83, 36, 13, 92, 88, 91, 41], ⟨268, true, (30609/250000)⟩⟩, ⟨.polynomial 101, [25, 88, 93, 43, 99, 16, 55], ⟨26, true, (1537/12500)⟩⟩, ⟨.polynomial 73, [11, 89, 52, 44, 100, 27, 56], ⟨56, true, (104909/500000)⟩⟩, ⟨.polynomial 75, [101, 30, 40, 45, 4, 90, 57], ⟨67, true, (977/6250)⟩⟩, ⟨.polynomial 76, [102, 21, 37, 46, 52, 91, 58], ⟨69, true, (150139/500000)⟩⟩, ⟨.polynomial 78, [48, 91, 21, 41, 31, 40, 67], ⟨346, true, (20597/125000)⟩⟩, ⟨.polynomial 23, [51, 92, 97, 25, 98, 50, 72], ⟨456, true, (153599/1000000)⟩⟩, ⟨.polynomial 98, [49, 40, 24, 105, 103, 1, 79], ⟨146, true, (57557/250000)⟩⟩]
def state42 : List Endpoint := [⟨146, true, (57557/250000)⟩, ⟨456, true, (153599/1000000)⟩, ⟨346, true, (20597/125000)⟩, ⟨69, true, (150139/500000)⟩, ⟨67, true, (977/6250)⟩, ⟨56, true, (104909/500000)⟩, ⟨26, true, (1537/12500)⟩, ⟨268, true, (30609/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 99, [31, 87, 24, 105, 54, 92, 79], ⟨578, true, (3637/25000)⟩⟩, ⟨.polynomial 82, [19, 95, 27, 42, 97, 11, 63], ⟨689, true, (8239/40000)⟩⟩, ⟨.polynomial 33, [109, 13, 32, 59, 52, 89, 71], ⟨79, true, (178589/1000000)⟩⟩, ⟨.polynomial 34, [36, 88, 29, 90, 24, 14, 67], ⟨379, true, (136419/1000000)⟩⟩, ⟨.polynomial 102, [113, 87, 54], ⟨123, true, (66519/250000)⟩⟩, ⟨.polynomial 103, [11, 111, 105], ⟨24, true, (1931/6250)⟩⟩, ⟨.polynomial 83, [28, 112, 8], ⟨34, true, (101893/250000)⟩⟩, ⟨.polynomial 36, [16, 4, 96], ⟨49, true, (100021/200000)⟩⟩]
def state43 : List Endpoint := [⟨49, true, (100021/200000)⟩, ⟨34, true, (101893/250000)⟩, ⟨24, true, (1931/6250)⟩, ⟨123, true, (66519/250000)⟩, ⟨379, true, (136419/1000000)⟩, ⟨79, true, (178589/1000000)⟩, ⟨689, true, (8239/40000)⟩, ⟨578, true, (3637/25000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨49, true, (100021/200000)⟩, ⟨34, true, (101893/250000)⟩, ⟨24, true, (1931/6250)⟩, ⟨123, true, (66519/250000)⟩, ⟨379, true, (136419/1000000)⟩, ⟨79, true, (178589/1000000)⟩, ⟨689, true, (8239/40000)⟩, ⟨578, true, (3637/25000)⟩, ⟨146, true, (57557/250000)⟩, ⟨456, true, (153599/1000000)⟩, ⟨346, true, (20597/125000)⟩, ⟨69, true, (150139/500000)⟩, ⟨67, true, (977/6250)⟩, ⟨56, true, (104909/500000)⟩, ⟨26, true, (1537/12500)⟩, ⟨268, true, (30609/250000)⟩, ⟨126, true, (3129/15625)⟩, ⟨169, true, (164727/1000000)⟩, ⟨179, true, (103137/1000000)⟩, ⟨478, true, (4347/25000)⟩, ⟨279, true, (18261/100000)⟩, ⟨17, true, (4221/20000)⟩, ⟨16, true, (25633/125000)⟩, ⟨357, true, (193079/1000000)⟩, ⟨356, true, (174353/1000000)⟩, ⟨389, true, (118049/500000)⟩, ⟨36, true, (37449/250000)⟩, ⟨138, true, (301407/1000000)⟩, ⟨237, true, (344969/1000000)⟩, ⟨48, true, (71259/200000)⟩, ⟨135, true, (359881/500000)⟩, ⟨249, true, (144627/200000)⟩, ⟨137, true, (368911/1000000)⟩, ⟨378, true, (32917/200000)⟩, ⟨78, true, (101403/250000)⟩, ⟨567, true, (5273/50000)⟩, ⟨78, false, (17901/25000)⟩, ⟨137, false, (55073/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨145, false, (12504878179/25000000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨289, false, (875661/1000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨124, false, (43244138311/50000000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨12, false, (217879200997/1000000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨345, true, (68897/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56024029391/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 27, 28, 30, 34, 37, 39, 41, 42, 43, 44, 45, 55, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 37, [79, 21, 63], ⟨15, true, (7941/20000)⟩⟩, ⟨.polynomial 38, [80, 6, 63], ⟨59, true, (364589/1000000)⟩⟩, ⟨.polynomial 92, [24, 79, 63], ⟨18, true, (48883/125000)⟩⟩, ⟨.polynomial 86, [80, 14, 9], ⟨89, true, (599253/1000000)⟩⟩, ⟨.polynomial 40, [78, 77, 13], ⟨245, true, (339599/1000000)⟩⟩, ⟨.polynomial 43, [28, 9, 67], ⟨359, true, (211249/500000)⟩⟩, ⟨.polynomial 44, [75, 74, 23], ⟨139, true, (350727/1000000)⟩⟩, ⟨.polynomial 93, [72, 71, 25], ⟨149, true, (289137/1000000)⟩⟩]
def state44 : List Endpoint := [⟨149, true, (289137/1000000)⟩, ⟨139, true, (350727/1000000)⟩, ⟨359, true, (211249/500000)⟩, ⟨245, true, (339599/1000000)⟩, ⟨89, true, (599253/1000000)⟩, ⟨18, true, (48883/125000)⟩, ⟨59, true, (364589/1000000)⟩, ⟨15, true, (7941/20000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 46, [27, 72, 68], ⟨489, true, (8997/25000)⟩⟩, ⟨.polynomial 48, [16, 71, 69], ⟨589, true, (8287/25000)⟩⟩, ⟨.polynomial 87, [39, 69], ⟨248, true, (174099/1000000)⟩⟩, ⟨.polynomial 52, [10], ⟨13, true, (7941/20000)⟩⟩, ⟨.polynomial 54, [42], ⟨345, false, (140119/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [70, 23, 93, 39, 12, 43, 80], ⟨156, true, (179961/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [69, 82, 25, 40, 43, 84, 5], ⟨468, true, (43189/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [70, 83, 26, 41, 49, 48, 75], ⟨678, true, (38891/250000)⟩⟩]
def state45 : List Endpoint := [⟨678, true, (38891/250000)⟩, ⟨468, true, (43189/250000)⟩, ⟨156, true, (179961/500000)⟩, ⟨345, false, (140119/500000)⟩, ⟨13, true, (7941/20000)⟩, ⟨248, true, (174099/1000000)⟩, ⟨589, true, (8287/25000)⟩, ⟨489, true, (8997/25000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [69, 79, 37, 95, 30, 89, 32], ⟨267, true, (28197/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [70, 80, 38, 96, 18, 89, 88], ⟨347, true, (114453/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [70, 80, 23, 97, 20, 13, 49], ⟨247, true, (188587/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [70, 80, 96, 41, 24, 37, 79], ⟨679, true, (52451/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [56, 4, 97, 32, 103, 48, 96], ⟨236, true, (5029/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 29, 37, 95, 97, 91, 48], ⟨368, true, (115409/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [70, 86, 42, 3, 70], ⟨279, false, (405487/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [70, 84, 38, 39, 54, 15, 14], ⟨469, true, (44463/125000)⟩⟩]
def state46 : List Endpoint := [⟨469, true, (44463/125000)⟩, ⟨279, false, (405487/1000000)⟩, ⟨368, true, (115409/1000000)⟩, ⟨236, true, (5029/40000)⟩, ⟨679, true, (52451/500000)⟩, ⟨247, true, (188587/500000)⟩, ⟨347, true, (114453/500000)⟩, ⟨267, true, (28197/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [69, 10, 93, 48, 12, 23], ⟨16, true, (52143/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [70, 88, 57, 48, 13, 24], ⟨17, true, (26589/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [71, 89, 58, 49, 13, 64], ⟨347, false, (454643/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [71, 44, 95, 96, 57, 21], ⟨356, true, (87191/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [71, 91, 93, 94, 29, 109, 16], ⟨37, true, (440287/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [71, 47, 93, 94, 109, 4, 40], ⟨67, true, (79503/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [72, 48, 94, 95, 59, 27, 26], ⟨78, true, (103269/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [73, 49, 95, 96, 101, 58, 56], ⟨378, true, (32973/200000)⟩⟩]
def state47 : List Endpoint := [⟨378, true, (32973/200000)⟩, ⟨78, true, (103269/250000)⟩, ⟨67, true, (79503/500000)⟩, ⟨37, true, (440287/1000000)⟩, ⟨356, true, (87191/500000)⟩, ⟨347, false, (454643/1000000)⟩, ⟨17, true, (26589/125000)⟩, ⟨16, true, (52143/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [71, 92, 94, 39, 62, 59, 25], ⟨137, true, (185213/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [72, 93, 95, 40, 5, 11, 101], ⟨367, true, (107457/1000000)⟩⟩, ⟨.polynomial 56, [17, 14], ⟨249, true, (36227/50000)⟩⟩, ⟨.polynomial 57, [1, 70], ⟨135, true, (719767/1000000)⟩⟩, ⟨.polynomial 59, [116, 113, 21], ⟨48, true, (89689/250000)⟩⟩, ⟨.polynomial 60, [116, 11, 100], ⟨15, true, (49839/125000)⟩⟩, ⟨.polynomial 88, [17, 21, 4], ⟨237, true, (34597/100000)⟩⟩, ⟨.polynomial 94, [22, 54, 23], ⟨278, true, (97697/250000)⟩⟩]
def state48 : List Endpoint := [⟨278, true, (97697/250000)⟩, ⟨237, true, (34597/100000)⟩, ⟨15, true, (49839/125000)⟩, ⟨48, true, (89689/250000)⟩, ⟨135, true, (719767/1000000)⟩, ⟨249, true, (36227/50000)⟩, ⟨367, true, (107457/1000000)⟩, ⟨137, true, (185213/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨278, true, (97697/250000)⟩, ⟨237, true, (34597/100000)⟩, ⟨15, true, (49839/125000)⟩, ⟨48, true, (89689/250000)⟩, ⟨135, true, (719767/1000000)⟩, ⟨249, true, (36227/50000)⟩, ⟨367, true, (107457/1000000)⟩, ⟨137, true, (185213/500000)⟩, ⟨378, true, (32973/200000)⟩, ⟨78, true, (103269/250000)⟩, ⟨67, true, (79503/500000)⟩, ⟨37, true, (440287/1000000)⟩, ⟨347, false, (454643/1000000)⟩, ⟨469, true, (44463/125000)⟩, ⟨279, false, (405487/1000000)⟩, ⟨368, true, (115409/1000000)⟩, ⟨236, true, (5029/40000)⟩, ⟨247, true, (188587/500000)⟩, ⟨347, true, (114453/500000)⟩, ⟨468, true, (43189/250000)⟩, ⟨156, true, (179961/500000)⟩, ⟨13, true, (7941/20000)⟩, ⟨248, true, (174099/1000000)⟩, ⟨589, true, (8287/25000)⟩, ⟨489, true, (8997/25000)⟩, ⟨149, true, (289137/1000000)⟩, ⟨139, true, (350727/1000000)⟩, ⟨359, true, (211249/500000)⟩, ⟨245, true, (339599/1000000)⟩, ⟨89, true, (599253/1000000)⟩, ⟨59, true, (364589/1000000)⟩, ⟨49, true, (100021/200000)⟩, ⟨24, true, (1931/6250)⟩, ⟨123, true, (66519/250000)⟩, ⟨379, true, (136419/1000000)⟩, ⟨456, true, (153599/1000000)⟩, ⟨56, true, (104909/500000)⟩, ⟨26, true, (1537/12500)⟩, ⟨357, true, (193079/1000000)⟩, ⟨567, true, (5273/50000)⟩, ⟨78, false, (17901/25000)⟩, ⟨137, false, (55073/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨145, false, (12504878179/25000000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨289, false, (875661/1000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨124, false, (43244138311/50000000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨12, false, (217879200997/1000000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨345, true, (68897/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56024029391/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 18, 19, 21, 22, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 40, 42, 43, 44, 49, 53, 54, 63, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 1, [18, 34, 68], ⟨349, true, (18333/40000)⟩⟩, ⟨.polynomial 65, [74, 16, 66], ⟨138, true, (301409/1000000)⟩⟩, ⟨.polynomial 95, [23, 8, 13, 75, 43], ⟨36, true, (151821/1000000)⟩⟩, ⟨.polynomial 6, [79, 1, 77, 7, 45], ⟨358, true, (37611/250000)⟩⟩, ⟨.polynomial 8, [78, 30, 3, 2, 46], ⟨389, true, (118419/500000)⟩⟩, ⟨.polynomial 9, [9, 77, 32, 78, 53], ⟨356, true, (174383/1000000)⟩⟩, ⟨.polynomial 11, [85, 30, 28, 31, 58], ⟨148, true, (143867/500000)⟩⟩, ⟨.polynomial 70, [92, 78, 9, 83, 56], ⟨45, true, (264047/1000000)⟩⟩]
def state49 : List Endpoint := [⟨45, true, (264047/1000000)⟩, ⟨148, true, (143867/500000)⟩, ⟨356, true, (174383/1000000)⟩, ⟨389, true, (118419/500000)⟩, ⟨358, true, (37611/250000)⟩, ⟨36, true, (151821/1000000)⟩, ⟨138, true, (301409/1000000)⟩, ⟨349, true, (18333/40000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 90, [29, 28, 10, 81, 57], ⟨16, true, (13047/62500)⟩⟩, ⟨.polynomial 14, [30, 76, 11, 16, 58], ⟨17, true, (214123/1000000)⟩⟩, ⟨.polynomial 96, [11, 78, 27, 44, 22], ⟨279, true, (22993/125000)⟩⟩, ⟨.polynomial 97, [28, 75, 11, 79, 25], ⟨478, true, (35227/200000)⟩⟩, ⟨.polynomial 91, [19, 80, 46, 81, 24], ⟨179, true, (51839/500000)⟩⟩, ⟨.polynomial 100, [86, 43, 85, 15, 39, 49, 73], ⟨169, true, (167681/1000000)⟩⟩, ⟨.polynomial 18, [90, 4, 85, 25, 89, 97, 63], ⟨47, true, (115301/500000)⟩⟩, ⟨.polynomial 71, [19, 52, 17, 31, 36, 92, 75], ⟨126, true, (50903/250000)⟩⟩]
def state50 : List Endpoint := [⟨126, true, (50903/250000)⟩, ⟨47, true, (115301/500000)⟩, ⟨169, true, (167681/1000000)⟩, ⟨179, true, (51839/500000)⟩, ⟨478, true, (35227/200000)⟩, ⟨279, true, (22993/125000)⟩, ⟨17, true, (214123/1000000)⟩, ⟨16, true, (13047/62500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 101, [48, 89, 94, 37, 100, 49, 58], ⟨26, true, (62693/500000)⟩⟩, ⟨.polynomial 73, [9, 90, 52, 38, 101, 21, 59], ⟨56, true, (42297/200000)⟩⟩, ⟨.polynomial 76, [102, 44, 31, 39, 49, 91, 60], ⟨69, true, (30563/100000)⟩⟩, ⟨.polynomial 104, [97, 17, 38, 52, 41, 92, 61], ⟨268, true, (3909/31250)⟩⟩, ⟨.polynomial 105, [23, 92, 44, 17, 51, 35, 74], ⟨346, true, (16673/100000)⟩⟩, ⟨.polynomial 98, [42, 34, 47, 105, 103, 0, 80], ⟨146, true, (58569/250000)⟩⟩, ⟨.polynomial 99, [25, 88, 46, 105, 51, 92, 80], ⟨578, true, (147789/1000000)⟩⟩, ⟨.polynomial 82, [16, 95, 21, 36, 97, 9, 65], ⟨689, true, (103721/500000)⟩⟩]
def state51 : List Endpoint := [⟨689, true, (103721/500000)⟩, ⟨578, true, (147789/1000000)⟩, ⟨146, true, (58569/250000)⟩, ⟨346, true, (16673/100000)⟩, ⟨268, true, (3909/31250)⟩, ⟨69, true, (30563/100000)⟩, ⟨56, true, (42297/200000)⟩, ⟨26, true, (62693/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 33, [109, 11, 26, 58, 45, 90, 73], ⟨79, true, (90177/500000)⟩⟩, ⟨.polynomial 34, [29, 89, 23, 91, 21, 12, 69], ⟨379, true, (3413/25000)⟩⟩, ⟨.polynomial 106, [54, 2, 103, 50, 104, 49, 76], ⟨456, true, (38469/250000)⟩⟩, ⟨.polynomial 102, [114, 89, 48], ⟨123, true, (27217/100000)⟩⟩, ⟨.polynomial 103, [11, 112, 106], ⟨24, true, (155693/500000)⟩⟩, ⟨.polynomial 83, [26, 113, 8], ⟨34, true, (411551/1000000)⟩⟩, ⟨.polynomial 36, [15, 5, 98], ⟨49, true, (125989/250000)⟩⟩, ⟨.polynomial 37, [114, 21, 98], ⟨15, true, (400123/1000000)⟩⟩]
def state52 : List Endpoint := [⟨15, true, (400123/1000000)⟩, ⟨49, true, (125989/250000)⟩, ⟨34, true, (411551/1000000)⟩, ⟨24, true, (155693/500000)⟩, ⟨123, true, (27217/100000)⟩, ⟨456, true, (38469/250000)⟩, ⟨379, true, (3413/25000)⟩, ⟨79, true, (90177/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨15, true, (400123/1000000)⟩, ⟨49, true, (125989/250000)⟩, ⟨34, true, (411551/1000000)⟩, ⟨24, true, (155693/500000)⟩, ⟨123, true, (27217/100000)⟩, ⟨456, true, (38469/250000)⟩, ⟨379, true, (3413/25000)⟩, ⟨79, true, (90177/500000)⟩, ⟨689, true, (103721/500000)⟩, ⟨578, true, (147789/1000000)⟩, ⟨146, true, (58569/250000)⟩, ⟨346, true, (16673/100000)⟩, ⟨268, true, (3909/31250)⟩, ⟨69, true, (30563/100000)⟩, ⟨56, true, (42297/200000)⟩, ⟨26, true, (62693/500000)⟩, ⟨126, true, (50903/250000)⟩, ⟨169, true, (167681/1000000)⟩, ⟨179, true, (51839/500000)⟩, ⟨478, true, (35227/200000)⟩, ⟨279, true, (22993/125000)⟩, ⟨17, true, (214123/1000000)⟩, ⟨16, true, (13047/62500)⟩, ⟨356, true, (174383/1000000)⟩, ⟨389, true, (118419/500000)⟩, ⟨36, true, (151821/1000000)⟩, ⟨138, true, (301409/1000000)⟩, ⟨237, true, (34597/100000)⟩, ⟨48, true, (89689/250000)⟩, ⟨135, true, (719767/1000000)⟩, ⟨249, true, (36227/50000)⟩, ⟨137, true, (185213/500000)⟩, ⟨378, true, (32973/200000)⟩, ⟨78, true, (103269/250000)⟩, ⟨67, true, (79503/500000)⟩, ⟨357, true, (193079/1000000)⟩, ⟨567, true, (5273/50000)⟩, ⟨78, false, (17901/25000)⟩, ⟨137, false, (55073/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨145, false, (12504878179/25000000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨289, false, (875661/1000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨124, false, (43244138311/50000000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨12, false, (217879200997/1000000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨345, true, (68897/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56024029391/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 26, 27, 29, 30, 33, 35, 36, 37, 39, 40, 41, 42, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 38, [80, 7, 63], ⟨59, true, (183177/500000)⟩⟩, ⟨.polynomial 92, [23, 79, 63], ⟨18, true, (6168/15625)⟩⟩, ⟨.polynomial 86, [80, 15, 10], ⟨89, true, (75759/125000)⟩⟩, ⟨.polynomial 40, [78, 77, 8], ⟨245, true, (84969/250000)⟩⟩, ⟨.polynomial 43, [39, 10, 67], ⟨359, true, (422599/1000000)⟩⟩, ⟨.polynomial 44, [75, 74, 22], ⟨139, true, (353681/1000000)⟩⟩, ⟨.polynomial 93, [72, 71, 24], ⟨149, true, (144839/500000)⟩⟩, ⟨.polynomial 46, [26, 72, 68], ⟨489, true, (72427/200000)⟩⟩]
def state53 : List Endpoint := [⟨489, true, (72427/200000)⟩, ⟨149, true, (144839/500000)⟩, ⟨139, true, (353681/1000000)⟩, ⟨359, true, (422599/1000000)⟩, ⟨245, true, (84969/250000)⟩, ⟨89, true, (75759/125000)⟩, ⟨18, true, (6168/15625)⟩, ⟨59, true, (183177/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 48, [17, 71, 69], ⟨589, true, (333789/1000000)⟩⟩, ⟨.polynomial 87, [37, 69], ⟨248, true, (87651/500000)⟩⟩, ⟨.polynomial 52, [10], ⟨13, true, (400123/1000000)⟩⟩, ⟨.polynomial 54, [40], ⟨345, false, (280233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [70, 23, 93, 37, 12, 41, 80], ⟨156, true, (360917/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [69, 82, 26, 38, 41, 84, 5], ⟨468, true, (43533/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [70, 83, 27, 39, 47, 46, 75], ⟨678, true, (157003/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [69, 79, 36, 95, 30, 89, 31], ⟨267, true, (56811/500000)⟩⟩]
def state54 : List Endpoint := [⟨267, true, (56811/500000)⟩, ⟨678, true, (157003/1000000)⟩, ⟨468, true, (43533/250000)⟩, ⟨156, true, (360917/1000000)⟩, ⟨345, false, (280233/1000000)⟩, ⟨13, true, (400123/1000000)⟩, ⟨248, true, (87651/500000)⟩, ⟨589, true, (333789/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [70, 80, 37, 96, 18, 89, 88], ⟨347, true, (5737/25000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [70, 80, 24, 97, 20, 13, 47], ⟨247, true, (47367/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [70, 80, 96, 40, 25, 36, 79], ⟨679, true, (105189/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [56, 4, 97, 53, 103, 46, 96], ⟨236, true, (25171/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 30, 36, 95, 97, 91, 46], ⟨368, true, (11541/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [70, 86, 41, 3, 70], ⟨279, false, (16149/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [70, 84, 34, 38, 52, 15, 14], ⟨469, true, (357059/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [69, 10, 93, 46, 12, 23], ⟨16, true, (26331/125000)⟩⟩]
def state55 : List Endpoint := [⟨16, true, (26331/125000)⟩, ⟨469, true, (357059/1000000)⟩, ⟨279, false, (16149/40000)⟩, ⟨368, true, (11541/100000)⟩, ⟨236, true, (25171/200000)⟩, ⟨679, true, (105189/1000000)⟩, ⟨247, true, (47367/125000)⟩, ⟨347, true, (5737/25000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [70, 88, 55, 59, 13, 24], ⟨17, true, (215061/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [71, 89, 56, 60, 13, 64], ⟨347, false, (226933/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [71, 43, 95, 96, 55, 21], ⟨356, true, (87199/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [71, 91, 93, 94, 29, 109, 16], ⟨37, true, (442957/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [71, 46, 93, 94, 109, 4, 41], ⟨67, true, (6421/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [72, 47, 94, 95, 57, 27, 26], ⟨78, true, (416679/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [73, 48, 95, 96, 101, 56, 54], ⟨378, true, (20627/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [71, 92, 94, 40, 60, 57, 25], ⟨137, true, (371253/1000000)⟩⟩]
def state56 : List Endpoint := [⟨137, true, (371253/1000000)⟩, ⟨378, true, (20627/125000)⟩, ⟨78, true, (416679/1000000)⟩, ⟨67, true, (6421/40000)⟩, ⟨37, true, (442957/1000000)⟩, ⟨356, true, (87199/500000)⟩, ⟨347, false, (226933/500000)⟩, ⟨17, true, (215061/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [72, 93, 95, 41, 5, 11, 101], ⟨367, true, (107459/1000000)⟩⟩, ⟨.polynomial 56, [17, 14], ⟨249, true, (725661/1000000)⟩⟩, ⟨.polynomial 57, [1, 70], ⟨135, true, (719769/1000000)⟩⟩, ⟨.polynomial 59, [116, 113, 21], ⟨48, true, (90033/250000)⟩⟩, ⟨.polynomial 60, [116, 11, 100], ⟨15, true, (401061/1000000)⟩⟩, ⟨.polynomial 88, [17, 21, 4], ⟨237, true, (43367/125000)⟩⟩, ⟨.polynomial 94, [22, 50, 23], ⟨278, true, (395713/1000000)⟩⟩, ⟨.polynomial 1, [22, 45, 104], ⟨349, true, (459/1000)⟩⟩]
def state57 : List Endpoint := [⟨349, true, (459/1000)⟩, ⟨278, true, (395713/1000000)⟩, ⟨237, true, (43367/125000)⟩, ⟨15, true, (401061/1000000)⟩, ⟨48, true, (90033/250000)⟩, ⟨135, true, (719769/1000000)⟩, ⟨249, true, (725661/1000000)⟩, ⟨367, true, (107459/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨349, true, (459/1000)⟩, ⟨278, true, (395713/1000000)⟩, ⟨237, true, (43367/125000)⟩, ⟨15, true, (401061/1000000)⟩, ⟨48, true, (90033/250000)⟩, ⟨135, true, (719769/1000000)⟩, ⟨249, true, (725661/1000000)⟩, ⟨367, true, (107459/1000000)⟩, ⟨137, true, (371253/1000000)⟩, ⟨378, true, (20627/125000)⟩, ⟨78, true, (416679/1000000)⟩, ⟨67, true, (6421/40000)⟩, ⟨37, true, (442957/1000000)⟩, ⟨347, false, (226933/500000)⟩, ⟨469, true, (357059/1000000)⟩, ⟨279, false, (16149/40000)⟩, ⟨368, true, (11541/100000)⟩, ⟨236, true, (25171/200000)⟩, ⟨247, true, (47367/125000)⟩, ⟨468, true, (43533/250000)⟩, ⟨156, true, (360917/1000000)⟩, ⟨13, true, (400123/1000000)⟩, ⟨248, true, (87651/500000)⟩, ⟨589, true, (333789/1000000)⟩, ⟨489, true, (72427/200000)⟩, ⟨149, true, (144839/500000)⟩, ⟨139, true, (353681/1000000)⟩, ⟨359, true, (422599/1000000)⟩, ⟨245, true, (84969/250000)⟩, ⟨89, true, (75759/125000)⟩, ⟨59, true, (183177/500000)⟩, ⟨49, true, (125989/250000)⟩, ⟨24, true, (155693/500000)⟩, ⟨123, true, (27217/100000)⟩, ⟨456, true, (38469/250000)⟩, ⟨379, true, (3413/25000)⟩, ⟨56, true, (42297/200000)⟩, ⟨26, true, (62693/500000)⟩, ⟨78, false, (17901/25000)⟩, ⟨137, false, (55073/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨145, false, (12504878179/25000000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨289, false, (875661/1000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨12, false, (217879200997/1000000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨345, true, (68897/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56024029391/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 19, 20, 22, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 41, 43, 44, 45, 46, 54, 55, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 65, [70, 16, 62], ⟨138, true, (30141/100000)⟩⟩, ⟨.polynomial 95, [22, 8, 13, 71, 40], ⟨36, true, (152873/1000000)⟩⟩, ⟨.polynomial 6, [75, 1, 73, 7, 42], ⟨358, true, (30089/200000)⟩⟩, ⟨.polynomial 8, [74, 29, 3, 2, 43], ⟨389, true, (118751/500000)⟩⟩, ⟨.polynomial 9, [9, 73, 31, 74, 50], ⟨356, true, (174399/1000000)⟩⟩, ⟨.polynomial 11, [81, 29, 27, 30, 55], ⟨148, true, (144841/500000)⟩⟩, ⟨.polynomial 70, [88, 74, 9, 79, 53], ⟨45, true, (264423/1000000)⟩⟩, ⟨.polynomial 12, [89, 71, 87, 12, 61], ⟨357, true, (4827/25000)⟩⟩]
def state58 : List Endpoint := [⟨357, true, (4827/25000)⟩, ⟨45, true, (264423/1000000)⟩, ⟨148, true, (144841/500000)⟩, ⟨356, true, (174399/1000000)⟩, ⟨389, true, (118751/500000)⟩, ⟨358, true, (30089/200000)⟩, ⟨36, true, (152873/1000000)⟩, ⟨138, true, (30141/100000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 90, [29, 28, 11, 78, 55], ⟨16, true, (210749/1000000)⟩⟩, ⟨.polynomial 14, [30, 73, 12, 17, 56], ⟨17, true, (215849/1000000)⟩⟩, ⟨.polynomial 96, [12, 75, 28, 45, 23], ⟨279, true, (18507/100000)⟩⟩, ⟨.polynomial 97, [29, 72, 12, 76, 26], ⟨478, true, (44611/250000)⟩⟩, ⟨.polynomial 91, [20, 77, 47, 78, 25], ⟨179, true, (20809/200000)⟩⟩, ⟨.polynomial 100, [83, 43, 82, 16, 39, 49, 70], ⟨169, true, (169527/1000000)⟩⟩, ⟨.polynomial 18, [87, 4, 82, 26, 86, 94, 61], ⟨47, true, (115871/500000)⟩⟩, ⟨.polynomial 71, [20, 52, 18, 32, 36, 89, 72], ⟨126, true, (51593/250000)⟩⟩]
def state59 : List Endpoint := [⟨126, true, (51593/250000)⟩, ⟨47, true, (115871/500000)⟩, ⟨169, true, (169527/1000000)⟩, ⟨179, true, (20809/200000)⟩, ⟨478, true, (44611/250000)⟩, ⟨279, true, (18507/100000)⟩, ⟨17, true, (215849/1000000)⟩, ⟨16, true, (210749/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 101, [48, 86, 91, 37, 97, 49, 56], ⟨26, true, (63441/500000)⟩⟩, ⟨.polynomial 73, [10, 87, 51, 38, 98, 22, 57], ⟨56, true, (106171/500000)⟩⟩, ⟨.polynomial 76, [99, 44, 32, 39, 49, 88, 58], ⟨69, true, (38597/125000)⟩⟩, ⟨.polynomial 104, [94, 18, 38, 52, 41, 89, 59], ⟨268, true, (63611/500000)⟩⟩, ⟨.polynomial 105, [24, 89, 44, 18, 51, 36, 71], ⟨346, true, (168213/1000000)⟩⟩, ⟨.polynomial 99, [25, 84, 45, 101, 50, 88, 76], ⟨578, true, (148961/1000000)⟩⟩, ⟨.polynomial 82, [16, 91, 21, 36, 93, 8, 62], ⟨689, true, (104249/500000)⟩⟩, ⟨.polynomial 33, [105, 10, 26, 58, 44, 86, 70], ⟨79, true, (181367/1000000)⟩⟩]
def state60 : List Endpoint := [⟨79, true, (181367/1000000)⟩, ⟨689, true, (104249/500000)⟩, ⟨578, true, (148961/1000000)⟩, ⟨346, true, (168213/1000000)⟩, ⟨268, true, (63611/500000)⟩, ⟨69, true, (38597/125000)⟩, ⟨56, true, (106171/500000)⟩, ⟨26, true, (63441/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 34, [29, 85, 23, 87, 21, 11, 66], ⟨379, true, (136589/1000000)⟩⟩, ⟨.polynomial 106, [53, 2, 99, 49, 100, 48, 73], ⟨456, true, (38709/250000)⟩⟩, ⟨.polynomial 102, [110, 85, 47], ⟨123, true, (275243/1000000)⟩⟩, ⟨.polynomial 103, [10, 108, 102], ⟨24, true, (156441/500000)⟩⟩, ⟨.polynomial 83, [26, 109, 7], ⟨34, true, (207043/500000)⟩⟩, ⟨.polynomial 36, [14, 5, 94], ⟨49, true, (506109/1000000)⟩⟩, ⟨.polynomial 37, [110, 20, 94], ⟨15, true, (401849/1000000)⟩⟩, ⟨.polynomial 38, [111, 7, 94], ⟨59, true, (367367/1000000)⟩⟩]
def state61 : List Endpoint := [⟨59, true, (367367/1000000)⟩, ⟨15, true, (401849/1000000)⟩, ⟨49, true, (506109/1000000)⟩, ⟨34, true, (207043/500000)⟩, ⟨24, true, (156441/500000)⟩, ⟨123, true, (275243/1000000)⟩, ⟨456, true, (38709/250000)⟩, ⟨379, true, (136589/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨59, true, (367367/1000000)⟩, ⟨15, true, (401849/1000000)⟩, ⟨49, true, (506109/1000000)⟩, ⟨34, true, (207043/500000)⟩, ⟨24, true, (156441/500000)⟩, ⟨123, true, (275243/1000000)⟩, ⟨456, true, (38709/250000)⟩, ⟨379, true, (136589/1000000)⟩, ⟨79, true, (181367/1000000)⟩, ⟨689, true, (104249/500000)⟩, ⟨578, true, (148961/1000000)⟩, ⟨346, true, (168213/1000000)⟩, ⟨268, true, (63611/500000)⟩, ⟨69, true, (38597/125000)⟩, ⟨56, true, (106171/500000)⟩, ⟨26, true, (63441/500000)⟩, ⟨126, true, (51593/250000)⟩, ⟨169, true, (169527/1000000)⟩, ⟨179, true, (20809/200000)⟩, ⟨478, true, (44611/250000)⟩, ⟨279, true, (18507/100000)⟩, ⟨17, true, (215849/1000000)⟩, ⟨16, true, (210749/1000000)⟩, ⟨357, true, (4827/25000)⟩, ⟨356, true, (174399/1000000)⟩, ⟨389, true, (118751/500000)⟩, ⟨358, true, (30089/200000)⟩, ⟨36, true, (152873/1000000)⟩, ⟨138, true, (30141/100000)⟩, ⟨237, true, (43367/125000)⟩, ⟨48, true, (90033/250000)⟩, ⟨135, true, (719769/1000000)⟩, ⟨249, true, (725661/1000000)⟩, ⟨137, true, (371253/1000000)⟩, ⟨378, true, (20627/125000)⟩, ⟨78, true, (416679/1000000)⟩, ⟨67, true, (6421/40000)⟩, ⟨368, true, (11541/100000)⟩, ⟨78, false, (17901/25000)⟩, ⟨137, false, (55073/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨145, false, (12504878179/25000000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨289, false, (875661/1000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨12, false, (217879200997/1000000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨345, true, (68897/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56024029391/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 34, 36, 37, 38, 40, 41, 42, 43, 48, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 92, [22, 78, 62], ⟨18, true, (396749/1000000)⟩⟩, ⟨.polynomial 86, [79, 14, 10], ⟨89, true, (305137/500000)⟩⟩, ⟨.polynomial 40, [77, 76, 8], ⟨245, true, (85209/250000)⟩⟩, ⟨.polynomial 43, [26, 10, 66], ⟨359, true, (422669/1000000)⟩⟩, ⟨.polynomial 44, [74, 73, 21], ⟨139, true, (355527/1000000)⟩⟩, ⟨.polynomial 93, [71, 70, 23], ⟨149, true, (58009/200000)⟩⟩, ⟨.polynomial 46, [25, 71, 67], ⟨489, true, (91111/250000)⟩⟩, ⟨.polynomial 48, [17, 70, 68], ⟨589, true, (334961/1000000)⟩⟩]
def state62 : List Endpoint := [⟨589, true, (334961/1000000)⟩, ⟨489, true, (91111/250000)⟩, ⟨149, true, (58009/200000)⟩, ⟨139, true, (355527/1000000)⟩, ⟨359, true, (422669/1000000)⟩, ⟨245, true, (85209/250000)⟩, ⟨89, true, (305137/500000)⟩, ⟨18, true, (396749/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 87, [38, 68], ⟨248, true, (87987/500000)⟩⟩, ⟨.polynomial 52, [10], ⟨13, true, (401849/1000000)⟩⟩, ⟨.polynomial 54, [41], ⟨345, false, (280231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [69, 22, 92, 38, 12, 42, 79], ⟨156, true, (180773/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [70, 23, 93, 39, 92, 35, 79], ⟨567, true, (105461/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [69, 82, 26, 40, 43, 84, 6], ⟨468, true, (175077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [70, 83, 27, 41, 49, 48, 75], ⟨678, true, (31551/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [69, 79, 36, 95, 30, 89, 31], ⟨267, true, (28559/250000)⟩⟩]
def state63 : List Endpoint := [⟨267, true, (28559/250000)⟩, ⟨678, true, (31551/200000)⟩, ⟨468, true, (175077/1000000)⟩, ⟨567, true, (105461/1000000)⟩, ⟨156, true, (180773/500000)⟩, ⟨345, false, (280231/1000000)⟩, ⟨13, true, (401849/1000000)⟩, ⟨248, true, (87987/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [70, 80, 37, 96, 19, 89, 88], ⟨347, true, (45969/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [70, 80, 25, 97, 21, 14, 49], ⟨247, true, (23767/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [70, 80, 96, 40, 26, 36, 79], ⟨679, true, (105361/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [57, 4, 97, 55, 103, 48, 96], ⟨236, true, (125981/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [70, 85, 40, 2, 70], ⟨279, false, (402389/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [70, 83, 33, 37, 53, 15, 14], ⟨469, true, (71649/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [69, 10, 92, 46, 12, 23], ⟨16, true, (4237/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [70, 87, 56, 46, 13, 24], ⟨17, true, (108187/500000)⟩⟩]
def state64 : List Endpoint := [⟨17, true, (108187/500000)⟩, ⟨16, true, (4237/20000)⟩, ⟨469, true, (71649/200000)⟩, ⟨279, false, (402389/1000000)⟩, ⟨236, true, (125981/1000000)⟩, ⟨679, true, (105361/1000000)⟩, ⟨247, true, (23767/62500)⟩, ⟨347, true, (45969/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [71, 88, 57, 47, 13, 64], ⟨347, false, (453443/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [71, 42, 94, 95, 56, 21], ⟨356, true, (174409/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [71, 90, 92, 93, 29, 108, 16], ⟨37, true, (444513/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [71, 45, 92, 93, 108, 4, 40], ⟨67, true, (80707/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [72, 46, 93, 94, 58, 27, 26], ⟨78, true, (418759/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [73, 47, 94, 95, 100, 57, 54], ⟨378, true, (5161/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [71, 91, 93, 40, 61, 58, 25], ⟨137, true, (371757/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [72, 92, 94, 41, 5, 68, 100], ⟨367, true, (107461/1000000)⟩⟩]
def state65 : List Endpoint := [⟨367, true, (107461/1000000)⟩, ⟨137, true, (371757/1000000)⟩, ⟨378, true, (5161/31250)⟩, ⟨78, true, (418759/1000000)⟩, ⟨67, true, (80707/500000)⟩, ⟨37, true, (444513/1000000)⟩, ⟨356, true, (174409/1000000)⟩, ⟨347, false, (453443/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 56, [16, 13], ⟨249, true, (726447/1000000)⟩⟩, ⟨.polynomial 57, [1, 20], ⟨135, true, (179943/250000)⟩⟩, ⟨.polynomial 59, [115, 112, 20], ⟨48, true, (361077/1000000)⟩⟩, ⟨.polynomial 60, [115, 11, 99], ⟨15, true, (201187/500000)⟩⟩, ⟨.polynomial 88, [16, 20, 4], ⟨237, true, (173839/500000)⟩⟩, ⟨.polynomial 94, [21, 49, 22], ⟨278, true, (399213/1000000)⟩⟩, ⟨.polynomial 1, [21, 45, 103], ⟨349, true, (229717/500000)⟩⟩, ⟨.polynomial 95, [29, 7, 12, 109, 78], ⟨36, true, (76737/500000)⟩⟩]
def state66 : List Endpoint := [⟨36, true, (76737/500000)⟩, ⟨349, true, (229717/500000)⟩, ⟨278, true, (399213/1000000)⟩, ⟨237, true, (173839/500000)⟩, ⟨15, true, (201187/500000)⟩, ⟨48, true, (361077/1000000)⟩, ⟨135, true, (179943/250000)⟩, ⟨249, true, (726447/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨36, true, (76737/500000)⟩, ⟨349, true, (229717/500000)⟩, ⟨278, true, (399213/1000000)⟩, ⟨237, true, (173839/500000)⟩, ⟨15, true, (201187/500000)⟩, ⟨48, true, (361077/1000000)⟩, ⟨135, true, (179943/250000)⟩, ⟨249, true, (726447/1000000)⟩, ⟨137, true, (371757/1000000)⟩, ⟨378, true, (5161/31250)⟩, ⟨78, true, (418759/1000000)⟩, ⟨67, true, (80707/500000)⟩, ⟨37, true, (444513/1000000)⟩, ⟨347, false, (453443/1000000)⟩, ⟨469, true, (71649/200000)⟩, ⟨279, false, (402389/1000000)⟩, ⟨236, true, (125981/1000000)⟩, ⟨247, true, (23767/62500)⟩, ⟨468, true, (175077/1000000)⟩, ⟨567, true, (105461/1000000)⟩, ⟨156, true, (180773/500000)⟩, ⟨13, true, (401849/1000000)⟩, ⟨248, true, (87987/500000)⟩, ⟨589, true, (334961/1000000)⟩, ⟨489, true, (91111/250000)⟩, ⟨149, true, (58009/200000)⟩, ⟨139, true, (355527/1000000)⟩, ⟨359, true, (422669/1000000)⟩, ⟨245, true, (85209/250000)⟩, ⟨89, true, (305137/500000)⟩, ⟨59, true, (367367/1000000)⟩, ⟨49, true, (506109/1000000)⟩, ⟨24, true, (156441/500000)⟩, ⟨123, true, (275243/1000000)⟩, ⟨456, true, (38709/250000)⟩, ⟨379, true, (136589/1000000)⟩, ⟨56, true, (106171/500000)⟩, ⟨26, true, (63441/500000)⟩, ⟨357, true, (4827/25000)⟩, ⟨358, true, (30089/200000)⟩, ⟨138, true, (30141/100000)⟩, ⟨368, true, (11541/100000)⟩, ⟨78, false, (17901/25000)⟩, ⟨137, false, (55073/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨139, false, (152294627979/250000000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨289, false, (875661/1000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨12, false, (217879200997/1000000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (12495121821/25000000000)⟩, ⟨345, true, (68897/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56024029391/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 18, 19, 20, 22, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 42, 44, 45, 46, 47, 54, 55, 63, 66, 68, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 8, [74, 26, 1, 40, 44], ⟨389, true, (118961/500000)⟩⟩, ⟨.polynomial 9, [7, 73, 28, 74, 50], ⟨356, true, (17441/100000)⟩⟩, ⟨.polynomial 11, [81, 26, 24, 27, 55], ⟨148, true, (58291/200000)⟩⟩, ⟨.polynomial 70, [88, 74, 7, 79, 53], ⟨45, true, (33079/125000)⟩⟩, ⟨.polynomial 90, [25, 24, 8, 77, 54], ⟨16, true, (211907/1000000)⟩⟩, ⟨.polynomial 14, [26, 72, 9, 13, 55], ⟨17, true, (54209/250000)⟩⟩, ⟨.polynomial 96, [9, 74, 23, 41, 19], ⟨279, true, (37171/200000)⟩⟩, ⟨.polynomial 97, [24, 71, 9, 75, 22], ⟨478, true, (90077/500000)⟩⟩]
def state67 : List Endpoint := [⟨478, true, (90077/500000)⟩, ⟨279, true, (37171/200000)⟩, ⟨17, true, (54209/250000)⟩, ⟨16, true, (211907/1000000)⟩, ⟨45, true, (33079/125000)⟩, ⟨148, true, (58291/200000)⟩, ⟨356, true, (17441/100000)⟩, ⟨389, true, (118961/500000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 91, [16, 76, 43, 77, 21], ⟨179, true, (5213/50000)⟩⟩, ⟨.polynomial 100, [82, 39, 81, 13, 35, 45, 69], ⟨169, true, (21323/125000)⟩⟩, ⟨.polynomial 18, [86, 4, 81, 22, 85, 93, 60], ⟨47, true, (232403/1000000)⟩⟩, ⟨.polynomial 71, [17, 48, 15, 27, 32, 88, 71], ⟨126, true, (104029/500000)⟩⟩, ⟨.polynomial 101, [44, 85, 90, 33, 96, 45, 56], ⟨26, true, (63847/500000)⟩⟩, ⟨.polynomial 73, [9, 86, 47, 34, 97, 19, 57], ⟨56, true, (213273/1000000)⟩⟩, ⟨.polynomial 76, [98, 40, 28, 35, 45, 87, 58], ⟨69, true, (310807/1000000)⟩⟩, ⟨.polynomial 104, [93, 55, 33, 48, 37, 88, 59], ⟨268, true, (32103/250000)⟩⟩]
def state68 : List Endpoint := [⟨268, true, (32103/250000)⟩, ⟨69, true, (310807/1000000)⟩, ⟨56, true, (213273/1000000)⟩, ⟨26, true, (63847/500000)⟩, ⟨126, true, (104029/500000)⟩, ⟨47, true, (232403/1000000)⟩, ⟨169, true, (21323/125000)⟩, ⟨179, true, (5213/50000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 105, [21, 88, 40, 16, 47, 57, 70], ⟨346, true, (42313/250000)⟩⟩, ⟨.polynomial 98, [38, 31, 43, 101, 99, 0, 76], ⟨146, true, (119247/500000)⟩⟩, ⟨.polynomial 99, [23, 84, 42, 101, 47, 88, 76], ⟨578, true, (149797/1000000)⟩⟩, ⟨.polynomial 82, [16, 91, 59, 33, 93, 9, 63], ⟨689, true, (209359/1000000)⟩⟩, ⟨.polynomial 33, [105, 11, 24, 55, 41, 86, 70], ⟨79, true, (45487/250000)⟩⟩, ⟨.polynomial 34, [27, 85, 61, 87, 60, 12, 67], ⟨379, true, (136629/1000000)⟩⟩, ⟨.polynomial 106, [50, 2, 99, 46, 100, 45, 73], ⟨456, true, (15577/100000)⟩⟩, ⟨.polynomial 102, [110, 85, 44], ⟨123, true, (276969/1000000)⟩⟩]
def state69 : List Endpoint := [⟨123, true, (276969/1000000)⟩, ⟨456, true, (15577/100000)⟩, ⟨379, true, (136629/1000000)⟩, ⟨79, true, (45487/250000)⟩, ⟨689, true, (209359/1000000)⟩, ⟨578, true, (149797/1000000)⟩, ⟨146, true, (119247/500000)⟩, ⟨346, true, (42313/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨123, true, (276969/1000000)⟩, ⟨456, true, (15577/100000)⟩, ⟨379, true, (136629/1000000)⟩, ⟨79, true, (45487/250000)⟩, ⟨689, true, (209359/1000000)⟩, ⟨578, true, (149797/1000000)⟩, ⟨146, true, (119247/500000)⟩, ⟨346, true, (42313/250000)⟩, ⟨268, true, (32103/250000)⟩, ⟨69, true, (310807/1000000)⟩, ⟨56, true, (213273/1000000)⟩, ⟨26, true, (63847/500000)⟩, ⟨126, true, (104029/500000)⟩, ⟨47, true, (232403/1000000)⟩, ⟨169, true, (21323/125000)⟩, ⟨179, true, (5213/50000)⟩, ⟨478, true, (90077/500000)⟩, ⟨279, true, (37171/200000)⟩, ⟨17, true, (54209/250000)⟩, ⟨16, true, (211907/1000000)⟩, ⟨356, true, (17441/100000)⟩, ⟨389, true, (118961/500000)⟩, ⟨36, true, (76737/500000)⟩, ⟨237, true, (173839/500000)⟩, ⟨48, true, (361077/1000000)⟩, ⟨135, true, (179943/250000)⟩, ⟨249, true, (726447/1000000)⟩, ⟨137, true, (371757/1000000)⟩, ⟨378, true, (5161/31250)⟩, ⟨78, true, (418759/1000000)⟩, ⟨67, true, (80707/500000)⟩, ⟨567, true, (105461/1000000)⟩, ⟨357, true, (4827/25000)⟩, ⟨138, true, (30141/100000)⟩, ⟨368, true, (11541/100000)⟩, ⟨78, false, (17901/25000)⟩, ⟨137, false, (55073/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨149, false, (1421496219/3125000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨289, false, (875661/1000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨12, false, (217879200997/1000000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (68897/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56024029391/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 27, 29, 30, 31, 32, 33, 34, 35, 43, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 103, [11, 75, 69], ⟨24, true, (156847/500000)⟩⟩, ⟨.polynomial 83, [23, 76, 8], ⟨34, true, (207863/500000)⟩⟩, ⟨.polynomial 36, [15, 5, 62], ⟨49, true, (507351/1000000)⟩⟩, ⟨.polynomial 37, [77, 21, 62], ⟨15, true, (100709/250000)⟩⟩, ⟨.polynomial 38, [78, 7, 62], ⟨59, true, (91987/250000)⟩⟩, ⟨.polynomial 92, [24, 77, 62], ⟨18, true, (397907/1000000)⟩⟩, ⟨.polynomial 86, [78, 15, 10], ⟨89, true, (306583/500000)⟩⟩, ⟨.polynomial 40, [76, 75, 8], ⟨245, true, (34177/100000)⟩⟩]
def state70 : List Endpoint := [⟨245, true, (34177/100000)⟩, ⟨89, true, (306583/500000)⟩, ⟨18, true, (397907/1000000)⟩, ⟨59, true, (91987/250000)⟩, ⟨15, true, (100709/250000)⟩, ⟨49, true, (507351/1000000)⟩, ⟨34, true, (207863/500000)⟩, ⟨24, true, (156847/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 107, [15, 73, 14], ⟨134, true, (250373/500000)⟩⟩, ⟨.polynomial 44, [74, 73, 23], ⟨139, true, (44573/125000)⟩⟩, ⟨.polynomial 93, [71, 70, 25], ⟨149, true, (14513/50000)⟩⟩, ⟨.polynomial 46, [27, 71, 67], ⟨489, true, (183077/500000)⟩⟩, ⟨.polynomial 48, [17, 70, 68], ⟨589, true, (335797/1000000)⟩⟩, ⟨.polynomial 87, [37, 68], ⟨248, true, (44109/250000)⟩⟩, ⟨.polynomial 52, [10], ⟨13, true, (100709/250000)⟩⟩, ⟨.polynomial 53, [6], ⟨145, false, (249627/500000)⟩⟩]
def state71 : List Endpoint := [⟨145, false, (249627/500000)⟩, ⟨13, true, (100709/250000)⟩, ⟨248, true, (44109/250000)⟩, ⟨589, true, (335797/1000000)⟩, ⟨489, true, (183077/500000)⟩, ⟨149, true, (14513/50000)⟩, ⟨139, true, (44573/125000)⟩, ⟨134, true, (250373/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 54, [41], ⟨345, false, (70057/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [70, 24, 92, 39, 13, 42, 80], ⟨156, true, (361941/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [69, 82, 27, 40, 42, 84, 6], ⟨468, true, (5491/31250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [70, 83, 28, 41, 48, 47, 75], ⟨678, true, (158227/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [69, 79, 38, 94, 31, 88, 32], ⟨267, true, (28649/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [69, 79, 24, 95, 20, 13, 47], ⟨247, true, (381139/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [69, 79, 94, 41, 25, 37, 78], ⟨679, true, (5273/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [58, 3, 95, 53, 101, 46, 94], ⟨236, true, (126077/1000000)⟩⟩]
def state72 : List Endpoint := [⟨236, true, (126077/1000000)⟩, ⟨679, true, (5273/50000)⟩, ⟨247, true, (381139/1000000)⟩, ⟨267, true, (28649/250000)⟩, ⟨678, true, (158227/1000000)⟩, ⟨468, true, (5491/31250)⟩, ⟨156, true, (361941/1000000)⟩, ⟨345, false, (70057/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [69, 84, 41, 2, 69], ⟨279, false, (200761/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [69, 82, 33, 37, 51, 14, 13], ⟨469, true, (179529/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [68, 8, 91, 46, 11, 22], ⟨16, true, (42511/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [69, 86, 54, 59, 12, 23], ⟨17, true, (217141/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [70, 87, 55, 60, 11, 65], ⟨347, false, (7081/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [13, 88, 90, 91, 27, 105, 14], ⟨37, true, (222759/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [71, 45, 90, 91, 105, 3, 39], ⟨67, true, (161973/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [72, 46, 91, 92, 55, 25, 24], ⟨78, true, (210073/500000)⟩⟩]
def state73 : List Endpoint := [⟨78, true, (210073/500000)⟩, ⟨67, true, (161973/1000000)⟩, ⟨37, true, (222759/500000)⟩, ⟨347, false, (7081/15625)⟩, ⟨17, true, (217141/1000000)⟩, ⟨16, true, (42511/200000)⟩, ⟨469, true, (179529/500000)⟩, ⟨279, false, (200761/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [73, 47, 92, 93, 98, 65, 53], ⟨378, true, (82619/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [73, 89, 93, 49, 40, 67, 97], ⟨367, true, (107521/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [72, 90, 92, 39, 59, 67, 24], ⟨137, true, (372063/1000000)⟩⟩, ⟨.polynomial 56, [14, 12], ⟨249, true, (363453/500000)⟩⟩, ⟨.polynomial 57, [2, 67], ⟨135, true, (89979/125000)⟩⟩, ⟨.polynomial 59, [112, 109, 18], ⟨48, true, (22607/62500)⟩⟩, ⟨.polynomial 60, [112, 10, 97], ⟨15, true, (403141/1000000)⟩⟩, ⟨.polynomial 88, [15, 18, 5], ⟨237, true, (174097/500000)⟩⟩]
def state74 : List Endpoint := [⟨237, true, (174097/500000)⟩, ⟨15, true, (403141/1000000)⟩, ⟨48, true, (22607/62500)⟩, ⟨135, true, (89979/125000)⟩, ⟨249, true, (363453/500000)⟩, ⟨137, true, (372063/1000000)⟩, ⟨367, true, (107521/1000000)⟩, ⟨378, true, (82619/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨237, true, (174097/500000)⟩, ⟨15, true, (403141/1000000)⟩, ⟨48, true, (22607/62500)⟩, ⟨135, true, (89979/125000)⟩, ⟨249, true, (363453/500000)⟩, ⟨137, true, (372063/1000000)⟩, ⟨367, true, (107521/1000000)⟩, ⟨378, true, (82619/500000)⟩, ⟨78, true, (210073/500000)⟩, ⟨67, true, (161973/1000000)⟩, ⟨37, true, (222759/500000)⟩, ⟨347, false, (7081/15625)⟩, ⟨469, true, (179529/500000)⟩, ⟨279, false, (200761/500000)⟩, ⟨236, true, (126077/1000000)⟩, ⟨247, true, (381139/1000000)⟩, ⟨267, true, (28649/250000)⟩, ⟨678, true, (158227/1000000)⟩, ⟨468, true, (5491/31250)⟩, ⟨156, true, (361941/1000000)⟩, ⟨13, true, (100709/250000)⟩, ⟨248, true, (44109/250000)⟩, ⟨589, true, (335797/1000000)⟩, ⟨489, true, (183077/500000)⟩, ⟨149, true, (14513/50000)⟩, ⟨139, true, (44573/125000)⟩, ⟨134, true, (250373/500000)⟩, ⟨245, true, (34177/100000)⟩, ⟨89, true, (306583/500000)⟩, ⟨59, true, (91987/250000)⟩, ⟨49, true, (507351/1000000)⟩, ⟨24, true, (156847/500000)⟩, ⟨123, true, (276969/1000000)⟩, ⟨379, true, (136629/1000000)⟩, ⟨268, true, (32103/250000)⟩, ⟨56, true, (213273/1000000)⟩, ⟨26, true, (63847/500000)⟩, ⟨138, true, (30141/100000)⟩, ⟨368, true, (11541/100000)⟩, ⟨78, false, (17901/25000)⟩, ⟨137, false, (55073/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨158, false, (101236578089/125000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨289, false, (875661/1000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨49, false, (414657088617/500000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨12, false, (217879200997/1000000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (68897/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (56024029391/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 39, 40, 42, 48, 50, 51, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 94, [16, 34, 17], ⟨278, true, (80247/200000)⟩⟩, ⟨.polynomial 95, [21, 7, 11, 69, 41], ⟨36, true, (3847/25000)⟩⟩, ⟨.polynomial 6, [72, 39, 71, 5, 43], ⟨358, true, (150453/1000000)⟩⟩, ⟨.polynomial 11, [76, 26, 24, 27, 51], ⟨148, true, (146373/500000)⟩⟩, ⟨.polynomial 12, [83, 66, 81, 7, 56], ⟨357, true, (193089/1000000)⟩⟩, ⟨.polynomial 90, [25, 24, 6, 73, 50], ⟨16, true, (53147/250000)⟩⟩, ⟨.polynomial 14, [26, 68, 7, 11, 51], ⟨17, true, (27177/125000)⟩⟩, ⟨.polynomial 96, [7, 70, 22, 40, 18], ⟨279, true, (93181/500000)⟩⟩]
def state75 : List Endpoint := [⟨279, true, (93181/500000)⟩, ⟨17, true, (27177/125000)⟩, ⟨16, true, (53147/250000)⟩, ⟨357, true, (193089/1000000)⟩, ⟨148, true, (146373/500000)⟩, ⟨358, true, (150453/1000000)⟩, ⟨36, true, (3847/25000)⟩, ⟨278, true, (80247/200000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 97, [23, 67, 7, 71, 21], ⟨478, true, (45303/250000)⟩⟩, ⟨.polynomial 91, [14, 72, 42, 73, 20], ⟨179, true, (104391/1000000)⟩⟩, ⟨.polynomial 100, [78, 39, 77, 11, 35, 45, 65], ⟨169, true, (1371/8000)⟩⟩, ⟨.polynomial 18, [81, 4, 77, 21, 37, 88, 56], ⟨47, true, (116461/500000)⟩⟩, ⟨.polynomial 71, [15, 48, 13, 26, 32, 83, 67], ⟨126, true, (13063/62500)⟩⟩, ⟨.polynomial 101, [44, 81, 85, 33, 91, 45, 54], ⟨26, true, (32037/250000)⟩⟩, ⟨.polynomial 76, [92, 39, 26, 34, 44, 82, 55], ⟨69, true, (312049/1000000)⟩⟩, ⟨.polynomial 104, [87, 52, 33, 47, 36, 83, 56], ⟨268, true, (25827/200000)⟩⟩]
def state76 : List Endpoint := [⟨268, true, (25827/200000)⟩, ⟨69, true, (312049/1000000)⟩, ⟨26, true, (32037/250000)⟩, ⟨126, true, (13063/62500)⟩, ⟨47, true, (116461/500000)⟩, ⟨169, true, (1371/8000)⟩, ⟨179, true, (104391/1000000)⟩, ⟨478, true, (45303/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 105, [18, 83, 39, 14, 46, 54, 65], ⟨346, true, (84977/500000)⟩⟩, ⟨.polynomial 98, [37, 29, 42, 95, 93, 0, 71], ⟨146, true, (239539/1000000)⟩⟩, ⟨.polynomial 99, [20, 79, 41, 95, 46, 83, 71], ⟨578, true, (9399/62500)⟩⟩, ⟨.polynomial 82, [15, 86, 56, 31, 88, 8, 60], ⟨689, true, (209967/1000000)⟩⟩, ⟨.polynomial 33, [99, 10, 21, 53, 40, 81, 65], ⟨79, true, (182289/1000000)⟩⟩, ⟨.polynomial 34, [24, 80, 58, 82, 18, 11, 64], ⟨379, true, (136661/1000000)⟩⟩, ⟨.polynomial 106, [49, 2, 93, 45, 94, 44, 68], ⟨456, true, (156501/1000000)⟩⟩, ⟨.polynomial 102, [104, 80, 43], ⟨123, true, (69489/250000)⟩⟩]
def state77 : List Endpoint := [⟨123, true, (69489/250000)⟩, ⟨456, true, (156501/1000000)⟩, ⟨379, true, (136661/1000000)⟩, ⟨79, true, (182289/1000000)⟩, ⟨689, true, (209967/1000000)⟩, ⟨578, true, (9399/62500)⟩, ⟨146, true, (239539/1000000)⟩, ⟨346, true, (84977/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨123, true, (69489/250000)⟩, ⟨456, true, (156501/1000000)⟩, ⟨379, true, (136661/1000000)⟩, ⟨79, true, (182289/1000000)⟩, ⟨578, true, (9399/62500)⟩, ⟨146, true, (239539/1000000)⟩, ⟨346, true, (84977/500000)⟩, ⟨268, true, (25827/200000)⟩, ⟨69, true, (312049/1000000)⟩, ⟨26, true, (32037/250000)⟩, ⟨126, true, (13063/62500)⟩, ⟨47, true, (116461/500000)⟩, ⟨169, true, (1371/8000)⟩, ⟨179, true, (104391/1000000)⟩, ⟨478, true, (45303/250000)⟩, ⟨279, true, (93181/500000)⟩, ⟨17, true, (27177/125000)⟩, ⟨16, true, (53147/250000)⟩, ⟨357, true, (193089/1000000)⟩, ⟨36, true, (3847/25000)⟩, ⟨237, true, (174097/500000)⟩, ⟨48, true, (22607/62500)⟩, ⟨135, true, (89979/125000)⟩, ⟨249, true, (363453/500000)⟩, ⟨137, true, (372063/1000000)⟩, ⟨378, true, (82619/500000)⟩, ⟨78, true, (210073/500000)⟩, ⟨67, true, (161973/1000000)⟩, ⟨138, true, (30141/100000)⟩, ⟨368, true, (11541/100000)⟩, ⟨78, false, (17901/25000)⟩, ⟨137, false, (55073/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨249, false, (875661/1000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨18, false, (373969/500000)⟩, ⟨59, false, (80609756149/125000000000)⟩, ⟨15, false, (161219157807/250000000000)⟩, ⟨39, false, (50516118633/62500000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨34, false, (373462204751/500000000000)⟩, ⟨24, false, (1046244200421/2000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 26, 27, 28, 29, 31, 32, 33, 61, 62, 63, 64, 65, 66, 68, 69, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 103, [9, 63, 58], ⟨24, true, (78537/250000)⟩⟩, ⟨.polynomial 83, [20, 64, 7], ⟨34, true, (208417/500000)⟩⟩, ⟨.polynomial 36, [13, 5, 52], ⟨49, true, (508211/1000000)⟩⟩, ⟨.polynomial 37, [65, 19, 52], ⟨15, true, (50427/125000)⟩⟩, ⟨.polynomial 40, [62, 61, 5], ⟨245, true, (342501/1000000)⟩⟩, ⟨.polynomial 107, [11, 60, 10], ⟨134, true, (502493/1000000)⟩⟩, ⟨.polynomial 44, [61, 60, 18], ⟨139, true, (2859/8000)⟩⟩, ⟨.polynomial 93, [58, 57, 20], ⟨149, true, (290391/1000000)⟩⟩]
def state78 : List Endpoint := [⟨149, true, (290391/1000000)⟩, ⟨139, true, (2859/8000)⟩, ⟨134, true, (502493/1000000)⟩, ⟨245, true, (342501/1000000)⟩, ⟨15, true, (50427/125000)⟩, ⟨49, true, (508211/1000000)⟩, ⟨34, true, (208417/500000)⟩, ⟨24, true, (78537/250000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 46, [22, 58, 54], ⟨489, true, (91803/250000)⟩⟩, ⟨.polynomial 87, [30, 54], ⟨248, true, (88373/500000)⟩⟩, ⟨.polynomial 52, [6], ⟨13, true, (50427/125000)⟩⟩, ⟨.polynomial 53, [5], ⟨145, false, (497507/1000000)⟩⟩, ⟨.polynomial 54, [34], ⟨345, false, (35021/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [57, 19, 76, 32, 75, 31, 65], ⟨567, true, (52731/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [56, 68, 22, 33, 35, 70, 5], ⟨468, true, (44031/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [57, 69, 23, 34, 41, 40, 61], ⟨678, true, (158531/1000000)⟩⟩]
def state79 : List Endpoint := [⟨678, true, (158531/1000000)⟩, ⟨468, true, (44031/250000)⟩, ⟨567, true, (52731/500000)⟩, ⟨345, false, (35021/125000)⟩, ⟨145, false, (497507/1000000)⟩, ⟨13, true, (50427/125000)⟩, ⟨248, true, (88373/500000)⟩, ⟨489, true, (91803/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [57, 65, 32, 78, 25, 73, 26], ⟨267, true, (57399/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [57, 65, 20, 79, 16, 12, 40], ⟨247, true, (381687/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [57, 65, 78, 35, 21, 31, 64], ⟨679, true, (52759/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [49, 3, 79, 46, 85, 39, 78], ⟨236, true, (1971/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [57, 70, 35, 2, 57], ⟨279, false, (200487/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [57, 68, 28, 31, 44, 13, 12], ⟨469, true, (359551/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [57, 71, 46, 40, 11, 18], ⟨17, true, (217597/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [58, 72, 47, 41, 10, 55], ⟨347, false, (226501/500000)⟩⟩]
def state80 : List Endpoint := [⟨347, false, (226501/500000)⟩, ⟨17, true, (217597/1000000)⟩, ⟨469, true, (359551/1000000)⟩, ⟨279, false, (200487/500000)⟩, ⟨236, true, (1971/15625)⟩, ⟨679, true, (52759/500000)⟩, ⟨247, true, (381687/1000000)⟩, ⟨267, true, (57399/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨347, false, (226501/500000)⟩, ⟨17, true, (217597/1000000)⟩, ⟨469, true, (359551/1000000)⟩, ⟨279, false, (200487/500000)⟩, ⟨236, true, (1971/15625)⟩, ⟨679, true, (52759/500000)⟩, ⟨247, true, (381687/1000000)⟩, ⟨267, true, (57399/500000)⟩, ⟨678, true, (158531/1000000)⟩, ⟨468, true, (44031/250000)⟩, ⟨567, true, (52731/500000)⟩, ⟨145, false, (497507/1000000)⟩, ⟨13, true, (50427/125000)⟩, ⟨248, true, (88373/500000)⟩, ⟨489, true, (91803/250000)⟩, ⟨139, true, (2859/8000)⟩, ⟨49, true, (508211/1000000)⟩, ⟨34, true, (208417/500000)⟩, ⟨123, true, (69489/250000)⟩, ⟨379, true, (136661/1000000)⟩, ⟨578, true, (9399/62500)⟩, ⟨346, true, (84977/500000)⟩, ⟨268, true, (25827/200000)⟩, ⟨26, true, (32037/250000)⟩, ⟨478, true, (45303/250000)⟩, ⟨135, true, (89979/125000)⟩, ⟨138, true, (30141/100000)⟩, ⟨368, true, (11541/100000)⟩, ⟨137, false, (55073/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (13353265833/20000000000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨135, false, (431103/500000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨35, false, (431103/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (15477/25000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 21, 22, 24, 26, 28, 30, 31, 33, 38, 46, 52, 53, 55, 56, 57, 58, 59, 60, 62, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [11, 39, 41, 42, 17, 54, 12], ⟨37, true, (223119/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [32, 37, 41, 25, 22, 28, 45], ⟨367, true, (861/8000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [32, 38, 40, 22, 27, 28, 17], ⟨137, true, (186149/500000)⟩⟩, ⟨.polynomial 56, [10, 8], ⟨249, true, (363583/500000)⟩⟩, ⟨.polynomial 57, [2, 14], ⟨135, true, (719937/1000000)⟩⟩, ⟨.polynomial 59, [58, 55, 14], ⟨48, true, (90531/250000)⟩⟩, ⟨.polynomial 60, [58, 7, 45], ⟨15, true, (403597/1000000)⟩⟩, ⟨.polynomial 88, [11, 14, 5], ⟨237, true, (348567/1000000)⟩⟩]
def state81 : List Endpoint := [⟨237, true, (348567/1000000)⟩, ⟨15, true, (403597/1000000)⟩, ⟨48, true, (90531/250000)⟩, ⟨135, true, (719937/1000000)⟩, ⟨249, true, (363583/500000)⟩, ⟨137, true, (186149/500000)⟩, ⟨367, true, (861/8000)⟩, ⟨37, true, (223119/500000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 94, [15, 30, 16], ⟨278, true, (12577/31250)⟩⟩, ⟨.polynomial 95, [21, 7, 8, 54, 37], ⟨36, true, (154191/1000000)⟩⟩, ⟨.polynomial 14, [22, 49, 3, 7, 42], ⟨17, true, (43557/200000)⟩⟩, ⟨.polynomial 96, [3, 51, 17, 30, 11], ⟨279, true, (93353/500000)⟩⟩, ⟨.polynomial 97, [18, 48, 3, 52, 15], ⟨478, true, (11367/62500)⟩⟩, ⟨.polynomial 91, [10, 53, 32, 54, 13], ⟨179, true, (104487/1000000)⟩⟩, ⟨.polynomial 71, [9, 37, 7, 18, 26, 61, 49], ⟨126, true, (52391/250000)⟩⟩, ⟨.polynomial 76, [68, 30, 17, 27, 31, 60, 44], ⟨69, true, (156413/500000)⟩⟩]
def state82 : List Endpoint := [⟨69, true, (156413/500000)⟩, ⟨126, true, (52391/250000)⟩, ⟨179, true, (104487/1000000)⟩, ⟨478, true, (11367/62500)⟩, ⟨279, true, (93353/500000)⟩, ⟨17, true, (43557/200000)⟩, ⟨36, true, (154191/1000000)⟩, ⟨278, true, (12577/31250)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨69, true, (156413/500000)⟩, ⟨126, true, (52391/250000)⟩, ⟨179, true, (104487/1000000)⟩, ⟨478, true, (11367/62500)⟩, ⟨279, true, (93353/500000)⟩, ⟨17, true, (43557/200000)⟩, ⟨36, true, (154191/1000000)⟩, ⟨48, true, (90531/250000)⟩, ⟨135, true, (719937/1000000)⟩, ⟨249, true, (363583/500000)⟩, ⟨468, true, (44031/250000)⟩, ⟨248, true, (88373/500000)⟩, ⟨489, true, (91803/250000)⟩, ⟨49, true, (508211/1000000)⟩, ⟨123, true, (69489/250000)⟩, ⟨138, true, (30141/100000)⟩, ⟨368, true, (11541/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨489, false, (157963269907/250000000000)⟩, ⟨128, false, (819140561883/1000000000000)⟩, ⟨89, false, (436987875661/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 25, 29, 30, 32, 34, 42, 43, 45, 47, 49, 50, 52, 53, 55, 56, 57, 59, 60, 61, 62, 64, 65, 66, 67, 68, 71, 72] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 104, [30, 15, 10, 14, 11, 28, 17], ⟨268, true, (64787/500000)⟩⟩, ⟨.polynomial 105, [8, 28, 13, 7, 14, 17, 21], ⟨346, true, (170429/1000000)⟩⟩, ⟨.polynomial 37, [36, 7, 25], ⟨15, true, (80757/200000)⟩⟩, ⟨.polynomial 93, [28, 27, 5], ⟨149, true, (290487/1000000)⟩⟩, ⟨.polynomial 46, [7, 28, 25], ⟨489, true, (5748/15625)⟩⟩, ⟨.polynomial 52, [2], ⟨13, true, (80757/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [25, 28, 5, 7, 15, 2, 1], ⟨469, true, (179931/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [25, 28, 31, 10, 5, 23, 34], ⟨367, true, (53847/500000)⟩⟩]
def state83 : List Endpoint := [⟨367, true, (53847/500000)⟩, ⟨469, true, (179931/500000)⟩, ⟨13, true, (80757/200000)⟩, ⟨489, true, (5748/15625)⟩, ⟨149, true, (290487/1000000)⟩, ⟨15, true, (80757/200000)⟩, ⟨346, true, (170429/1000000)⟩, ⟨268, true, (64787/500000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-80757/200000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-90531/250000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-363583/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-719937/1000000),[])]
def factor8 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-5748/15625),[])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((721/1000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-290487/1000000),[])]
def factor11 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-53847/500000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93353/500000),[])]
def factor14 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-156413/500000),[])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-179931/500000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state83, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (80757/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((80757/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (90531/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((90531/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (363583/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((363583/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (719937/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((719937/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (5748/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((5748/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (290487/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((290487/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (53847/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((53847/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93353/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93353/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (156413/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((156413/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (179931/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((179931/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((126183/1000000),(202533/500000)), ((124383/1000000),(582613/2000000)), ((9744/15625),(430691/500000)), ((97657/200000),(24909/31250)), ((9744/15625),(430691/500000)), ((297467/500000),(873817/1000000)), ((371237/1000000),(335943/500000)), ((219183/1000000),(265907/500000)), ((311089/1000000),(30633/50000)), ((62257/100000),(855633/1000000)), ((9997/12500),1), ((126183/1000000),(423389/1000000)), ((124383/1000000),(428409/1000000)), ((839731/1000000),1)]

def box0 : Box := [((63019/500000),(202823/500000)), ((124339/1000000),(582613/2000000)), ((15477/25000),(431103/500000)), ((9763/20000),(399463/500000)), ((15477/25000),(431103/500000)), ((297177/500000),(436981/500000)), ((366253/1000000),(67411/100000)), ((13689/62500),(268569/500000)), ((307849/1000000),(306877/500000)), ((154753/250000),(171191/200000)), ((159027/200000),1), ((63019/500000),(433059/1000000)), ((124339/1000000),(428539/1000000)), ((104329/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(63019/500000)⟩, ⟨1,0,false,(202823/500000)⟩, ⟨1,5,true,(297177/500000)⟩, ⟨2,3,true,(9763/20000)⟩, ⟨3,11,true,(63019/500000)⟩, ⟨4,12,false,(428539/1000000)⟩, ⟨5,10,true,(159027/200000)⟩, ⟨6,3,false,(399463/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((63019/500000),(202823/500000)), ((124339/1000000),(582613/2000000)), ((15477/25000),(431103/500000)), ((9763/20000),(797691/1000000)), ((311419/500000),(431103/500000)), ((297177/500000),(436981/500000)), ((366253/1000000),(42049/62500)), ((13689/62500),(268569/500000)), ((62209/200000),(306877/500000)), ((62217/100000),(855819/1000000)), ((159027/200000),1), ((63019/500000),(425861/1000000)), ((124339/1000000),(428539/1000000)), ((26229/31250),1)]
def cutGroup1 : List Cut := [⟨7,4,true,(311419/500000)⟩, ⟨8,11,false,(425861/1000000)⟩, ⟨9,3,false,(797691/1000000)⟩, ⟨10,13,true,(26229/31250)⟩, ⟨11,9,false,(855819/1000000)⟩, ⟨12,6,false,(42049/62500)⟩, ⟨13,8,true,(62209/200000)⟩, ⟨14,9,true,(62217/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((63019/500000),(202823/500000)), ((124339/1000000),(582613/2000000)), ((311419/500000),(26923/31250)), ((9763/20000),(797691/1000000)), ((311419/500000),(26923/31250)), ((297177/500000),(873847/1000000)), ((371171/1000000),(42049/62500)), ((109519/500000),(532013/1000000)), ((62209/200000),(613553/1000000)), ((62217/100000),(855819/1000000)), ((159027/200000),1), ((63019/500000),(425861/1000000)), ((124339/1000000),(428539/1000000)), ((26229/31250),1)]
def cutGroup2 : List Cut := [⟨15,8,false,(613553/1000000)⟩, ⟨16,7,true,(109519/500000)⟩, ⟨17,6,true,(371171/1000000)⟩, ⟨18,7,false,(532013/1000000)⟩, ⟨19,2,true,(311419/500000)⟩, ⟨20,2,false,(26923/31250)⟩, ⟨21,4,false,(26923/31250)⟩, ⟨22,5,false,(873847/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((126157/1000000),(405167/1000000)), ((124383/1000000),(582613/2000000)), ((311419/500000),(26923/31250)), ((244081/500000),(797691/1000000)), ((311419/500000),(26923/31250)), ((594837/1000000),(873847/1000000)), ((371171/1000000),(42049/62500)), ((109519/500000),(532013/1000000)), ((62209/200000),(613553/1000000)), ((62217/100000),(855819/1000000)), ((159027/200000),1), ((63019/500000),(425861/1000000)), ((124383/1000000),(428539/1000000)), ((26229/31250),1)]
def cutGroup3 : List Cut := [⟨23,12,true,(124363/1000000)⟩, ⟨24,1,true,(124363/1000000)⟩, ⟨0,0,true,(126157/1000000)⟩, ⟨25,1,true,(124383/1000000)⟩, ⟨1,0,false,(405167/1000000)⟩, ⟨1,5,true,(594837/1000000)⟩, ⟨2,3,true,(244081/500000)⟩, ⟨26,12,true,(124383/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((126157/1000000),(405167/1000000)), ((124383/1000000),(582613/2000000)), ((311419/500000),(861511/1000000)), ((244081/500000),(398591/500000)), ((311753/500000),(26923/31250)), ((594837/1000000),(873847/1000000)), ((371171/1000000),(42049/62500)), ((109519/500000),(532013/1000000)), ((62209/200000),(613553/1000000)), ((62217/100000),(855819/1000000)), ((31963/40000),1), ((126161/1000000),(423761/1000000)), ((124383/1000000),(85697/200000)), ((26229/31250),1)]
def cutGroup4 : List Cut := [⟨3,11,true,(126161/1000000)⟩, ⟨4,12,false,(85697/200000)⟩, ⟨5,2,false,(861511/1000000)⟩, ⟨5,10,true,(31963/40000)⟩, ⟨6,3,false,(797399/1000000)⟩, ⟨7,4,true,(311753/500000)⟩, ⟨8,11,false,(423761/1000000)⟩, ⟨9,3,false,(398591/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((126157/1000000),(405167/1000000)), ((124383/1000000),(582613/2000000)), ((311419/500000),(861511/1000000)), ((244081/500000),(398591/500000)), ((311753/500000),(26923/31250)), ((594837/1000000),(873847/1000000)), ((185613/500000),(134439/200000)), ((109579/500000),(532013/1000000)), ((311089/1000000),(153221/250000)), ((311193/500000),(427871/500000)), ((31963/40000),1), ((126161/1000000),(423761/1000000)), ((124383/1000000),(85697/200000)), ((167923/200000),1)]
def cutGroup5 : List Cut := [⟨10,13,true,(167923/200000)⟩, ⟨11,9,false,(427871/500000)⟩, ⟨12,6,false,(134439/200000)⟩, ⟨13,8,true,(311089/1000000)⟩, ⟨14,9,true,(311193/500000)⟩, ⟨15,8,false,(153221/250000)⟩, ⟨16,7,true,(109579/500000)⟩, ⟨17,6,true,(185613/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((126183/1000000),(202533/500000)), ((124383/1000000),(582613/2000000)), ((311753/500000),(430703/500000)), ((244081/500000),(398591/500000)), ((311753/500000),(430703/500000)), ((594837/1000000),(873817/1000000)), ((185613/500000),(134439/200000)), ((109579/500000),(132961/250000)), ((311089/1000000),(153221/250000)), ((311193/500000),(427871/500000)), ((31963/40000),1), ((126161/1000000),(423761/1000000)), ((124383/1000000),(85697/200000)), ((167923/200000),1)]
def cutGroup6 : List Cut := [⟨18,7,false,(132961/250000)⟩, ⟨19,2,true,(311753/500000)⟩, ⟨19,4,false,(861511/1000000)⟩, ⟨20,2,false,(430703/500000)⟩, ⟨21,4,false,(430703/500000)⟩, ⟨22,5,false,(873817/1000000)⟩, ⟨0,0,true,(126183/1000000)⟩, ⟨1,0,false,(202533/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126183/1000000),(202533/500000)), ((124383/1000000),(582613/2000000)), ((311753/500000),(430703/500000)), ((97657/200000),(797123/1000000)), ((9744/15625),(430703/500000)), ((297467/500000),(873817/1000000)), ((185613/500000),(134439/200000)), ((109579/500000),(132961/250000)), ((311089/1000000),(153221/250000)), ((311193/500000),(427871/500000)), ((9997/12500),1), ((126183/1000000),(423389/1000000)), ((124383/1000000),(428409/1000000)), ((167923/200000),1)]
def cutGroup7 : List Cut := [⟨1,5,true,(297467/500000)⟩, ⟨2,3,true,(97657/200000)⟩, ⟨3,11,true,(126183/1000000)⟩, ⟨4,12,false,(428409/1000000)⟩, ⟨5,10,true,(9997/12500)⟩, ⟨6,3,false,(797123/1000000)⟩, ⟨7,4,true,(9744/15625)⟩, ⟨8,11,false,(423389/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((126183/1000000),(202533/500000)), ((124383/1000000),(582613/2000000)), ((311753/500000),(430703/500000)), ((97657/200000),(24909/31250)), ((9744/15625),(430703/500000)), ((297467/500000),(873817/1000000)), ((371237/1000000),(335943/500000)), ((219183/1000000),(132961/250000)), ((311089/1000000),(30633/50000)), ((62257/100000),(855633/1000000)), ((9997/12500),1), ((126183/1000000),(423389/1000000)), ((124383/1000000),(428409/1000000)), ((839731/1000000),1)]
def cutGroup8 : List Cut := [⟨9,3,false,(24909/31250)⟩, ⟨10,13,true,(839731/1000000)⟩, ⟨11,9,false,(855633/1000000)⟩, ⟨12,6,false,(335943/500000)⟩, ⟨14,9,true,(62257/100000)⟩, ⟨15,8,false,(30633/50000)⟩, ⟨16,7,true,(219183/1000000)⟩, ⟨17,6,true,(371237/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨18,7,false,(265907/500000)⟩, ⟨19,2,true,(9744/15625)⟩, ⟨20,2,false,(430691/500000)⟩, ⟨21,4,false,(430691/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state83, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck9
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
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
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  exact coordinate_bounds p hbox hs hstate83


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (3,7,9) true, Bracket.fact (6,8,9) true, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((608798979/62500000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-130825275669/500000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((566804963/25000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-91119447797/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-8136261493/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((45263005639/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-77966569157/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-222805609353/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-94257435857/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((20943897669/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-360980716967/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-77199620451/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-20144504097/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-7936682741/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨589, false, (26648736937/40000000000)⟩, ⟨569, false, (575461348183/1000000000000)⟩, ⟨158, false, (404419836941/500000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨149, false, (450755391441/1000000000000)⟩, ⟨145, false, (248465764459/500000000000)⟩, ⟨139, false, (301895820609/500000000000)⟩, ⟨359, false, (736999/1000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨349, false, (24197394797/31250000000)⟩, ⟨134, false, (12905743249/15625000000)⟩, ⟨289, false, (875617/1000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨124, false, (864273216793/1000000000000)⟩, ⟨245, false, (126369802919/200000000000)⟩, ⟨239, false, (736999/1000000)⟩, ⟨235, false, (736999/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨58, false, (873817/1000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨49, false, (414388833467/500000000000)⟩, ⟨48, false, (134181/200000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨25, false, (522224702483/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (23863138983/62500000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (1033500193/10000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (20774663003/100000000000)⟩, ⟨134, true, (251534235541/500000000000)⟩, ⟨345, true, (69309/500000)⟩, ⟨289, true, (92229118909/250000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (12344813319/125000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (210696842811/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1127732906163/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (64904697683/400000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (110708996307/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (64313326399/250000000000)⟩, ⟨39, true, (160723686459/500000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨34, true, (5499931263/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (26648736937/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((26648736937/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (575461348183/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((575461348183/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (404419836941/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((404419836941/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (125617384453/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((125617384453/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (450755391441/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((450755391441/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (248465764459/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((248465764459/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (301895820609/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((301895820609/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (736999/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((736999/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (430691/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((430691/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (24197394797/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((24197394797/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (12905743249/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((12905743249/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (875617/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((875617/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (204447853519/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((204447853519/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (875617/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((875617/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (864273216793/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((864273216793/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (126369802919/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((126369802919/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (736999/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((736999/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (736999/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((736999/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (873817/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((873817/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (373817/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((373817/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (644002255183/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((644002255183/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (873817/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((873817/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (160999617547/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((160999617547/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (414388833467/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((414388833467/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (134181/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((134181/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (806748167941/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((806748167941/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (430691/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((430691/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (185686673601/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((185686673601/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (217790643821/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((217790643821/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (522224702483/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((522224702483/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (519264556743/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((519264556743/1000000000000))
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
    floor_seed hs (5,1,8) true (23863138983/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-23863138983/62500000000))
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
    floor_seed hs (4,5,6) true (1033500193/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-1033500193/10000000000))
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
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (20774663003/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-20774663003/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (251534235541/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-251534235541/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (69309/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-69309/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (92229118909/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-92229118909/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (12344813319/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-12344813319/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (210696842811/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-210696842811/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (1127732906163/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-1127732906163/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (64904697683/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-64904697683/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (110708996307/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-110708996307/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (64313326399/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-64313326399/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (160723686459/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-160723686459/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (9744/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-9744/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (5499931263/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-5499931263/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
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
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 8 4 1 7 9
def clause : Clause := [[(-1,[147, 389]), (-1,[179, 348]), (-1,[479, 138]), (1,[149, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 8 3 1 6 9
def clause : Clause := [[(-1,[136, 489]), (-1,[169, 348]), (-1,[369, 148]), (1,[139, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (1,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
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
def terms : SignedPoly := earSupportTerms (4,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 1 0 4 5 8
def clause : Clause := [[(-1,[45, 138]), (-1,[458, 13]), (1,[58, 134]), (-1,[48, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 1 2 4 8 9
def clause : Clause := [[(-1,[248, 139]), (-1,[489, 123]), (1,[289, 134]), (-1,[249, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 4 9 0 5 7 8
def clause : Clause := [[(-1,[57, 489]), (1,[578, 49]), (-1,[78, 459]), (-1,[58, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(-1,[247, 489]), (-1,[248, 479]), (1,[249, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (1,[169, 35]), (-1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(-1,[23]), (-1,[13]), (1,[12]), (1,[123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(-1,[246, 138]), (-1,[468, 123]), (1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C50.terms (by simpa [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.1
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.2
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 4 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [73, 69, 48], ⟨245, true, (5787/20000)⟩⟩, ⟨.polynomial 1, [61, 51, 43], ⟨349, true, (196873/500000)⟩⟩, ⟨.polynomial 2, [96, 84, 94, 91, 31], ⟨13, true, (160741/1000000)⟩⟩, ⟨.polynomial 3, [96, 70, 95, 74, 17], ⟨29, true, (53279/500000)⟩⟩, ⟨.polynomial 4, [78, 73, 77, 74, 19], ⟨126, true, (145017/1000000)⟩⟩, ⟨.polynomial 5, [78, 73, 76, 74, 20], ⟨269, true, (143213/1000000)⟩⟩, ⟨.polynomial 6, [68, 60, 65, 64, 16], ⟨358, true, (31241/250000)⟩⟩, ⟨.polynomial 7, [68, 58, 5, 63, 13], ⟨346, true, (138133/1000000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (138133/1000000)⟩, ⟨358, true, (31241/250000)⟩, ⟨269, true, (143213/1000000)⟩, ⟨126, true, (145017/1000000)⟩, ⟨29, true, (53279/500000)⟩, ⟨13, true, (160741/1000000)⟩, ⟨349, true, (196873/500000)⟩, ⟨245, true, (5787/20000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [67, 61, 6, 62, 18], ⟨389, true, (32883/200000)⟩⟩, ⟨.polynomial 9, [67, 60, 66, 65, 15], ⟨356, true, (149867/1000000)⟩⟩, ⟨.polynomial 10, [87, 51, 81, 69, 19], ⟨248, true, (141819/1000000)⟩⟩, ⟨.polynomial 11, [85, 52, 0, 54, 24], ⟨148, true, (112427/500000)⟩⟩, ⟨.polynomial 12, [101, 52, 93, 70, 34], ⟨357, true, (190277/1000000)⟩⟩, ⟨.polynomial 13, [94, 52, 93, 53, 35], ⟨578, true, (119087/1000000)⟩⟩, ⟨.polynomial 14, [11, 54, 96, 69, 22], ⟨17, true, (53861/500000)⟩⟩, ⟨.polynomial 15, [11, 58, 94, 86, 38], ⟨129, true, (113747/1000000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (113747/1000000)⟩, ⟨17, true, (53861/500000)⟩, ⟨578, true, (119087/1000000)⟩, ⟨357, true, (190277/1000000)⟩, ⟨148, true, (112427/500000)⟩, ⟨248, true, (141819/1000000)⟩, ⟨356, true, (149867/1000000)⟩, ⟨389, true, (32883/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [87, 47, 79, 58, 19], ⟨279, true, (19673/125000)⟩⟩, ⟨.polynomial 17, [48, 101, 58, 98, 59, 97, 37], ⟨478, true, (141389/1000000)⟩⟩, ⟨.polynomial 18, [80, 3, 67, 105, 79, 99, 26], ⟨47, true, (162017/1000000)⟩⟩, ⟨.polynomial 19, [75, 87, 70, 89, 72, 88, 36], ⟨169, true, (123587/1000000)⟩⟩, ⟨.polynomial 20, [64, 11, 53, 79, 62, 74, 24], ⟨378, true, (110673/1000000)⟩⟩, ⟨.polynomial 21, [103, 71, 61, 106, 102, 74, 28], ⟨17, true, (4439/40000)⟩⟩, ⟨.polynomial 22, [21, 73, 91, 20, 95, 79, 38], ⟨456, true, (30351/250000)⟩⟩, ⟨.polynomial 23, [96, 73, 89, 21, 95, 74, 39], ⟨467, true, (96627/1000000)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (96627/1000000)⟩, ⟨456, true, (30351/250000)⟩, ⟨17, true, (4439/40000)⟩, ⟨378, true, (110673/1000000)⟩, ⟨169, true, (123587/1000000)⟩, ⟨47, true, (162017/1000000)⟩, ⟨478, true, (141389/1000000)⟩, ⟨279, true, (19673/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [80, 65, 4, 83, 75, 12, 30], ⟨468, true, (48321/500000)⟩⟩, ⟨.polynomial 25, [114, 68, 107, 23, 22, 70, 33], ⟨49, true, (86719/250000)⟩⟩, ⟨.polynomial 26, [5, 64, 57, 84, 17, 66, 28], ⟨379, true, (4457/40000)⟩⟩, ⟨.polynomial 27, [120, 63, 1, 96, 23, 4, 40], ⟨56, true, (70257/500000)⟩⟩, ⟨.polynomial 28, [121, 63, 99, 109, 24, 75, 51], ⟨257, true, (6057/50000)⟩⟩, ⟨.polynomial 29, [103, 61, 72, 95, 13, 5, 42], ⟨167, true, (102073/1000000)⟩⟩, ⟨.polynomial 30, [92, 0, 79, 82, 91, 67, 38], ⟨467, true, (50431/500000)⟩⟩, ⟨.polynomial 31, [70, 82, 85, 67, 24, 11, 39], ⟨689, true, (149519/1000000)⟩⟩]
def state3 : List Endpoint := [⟨689, true, (149519/1000000)⟩, ⟨467, true, (50431/500000)⟩, ⟨167, true, (102073/1000000)⟩, ⟨257, true, (6057/50000)⟩, ⟨56, true, (70257/500000)⟩, ⟨379, true, (4457/40000)⟩, ⟨49, true, (86719/250000)⟩, ⟨468, true, (48321/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨689, true, (149519/1000000)⟩, ⟨467, true, (50431/500000)⟩, ⟨257, true, (6057/50000)⟩, ⟨56, true, (70257/500000)⟩, ⟨379, true, (4457/40000)⟩, ⟨468, true, (48321/500000)⟩, ⟨456, true, (30351/250000)⟩, ⟨17, true, (4439/40000)⟩, ⟨169, true, (123587/1000000)⟩, ⟨47, true, (162017/1000000)⟩, ⟨478, true, (141389/1000000)⟩, ⟨279, true, (19673/125000)⟩, ⟨578, true, (119087/1000000)⟩, ⟨357, true, (190277/1000000)⟩, ⟨148, true, (112427/500000)⟩, ⟨356, true, (149867/1000000)⟩, ⟨346, true, (138133/1000000)⟩, ⟨358, true, (31241/250000)⟩, ⟨269, true, (143213/1000000)⟩, ⟨126, true, (145017/1000000)⟩, ⟨29, true, (53279/500000)⟩, ⟨13, true, (160741/1000000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨569, false, (575461348183/1000000000000)⟩, ⟨158, false, (404419836941/500000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨149, false, (450755391441/1000000000000)⟩, ⟨145, false, (248465764459/500000000000)⟩, ⟨139, false, (301895820609/500000000000)⟩, ⟨359, false, (736999/1000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨349, false, (24197394797/31250000000)⟩, ⟨289, false, (875617/1000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨124, false, (864273216793/1000000000000)⟩, ⟨245, false, (126369802919/200000000000)⟩, ⟨239, false, (736999/1000000)⟩, ⟨235, false, (736999/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨58, false, (873817/1000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨49, false, (414388833467/500000000000)⟩, ⟨48, false, (134181/200000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (251534235541/500000000000)⟩, ⟨345, true, (69309/500000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1127732906163/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (64904697683/400000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (110708996307/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (64313326399/250000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨34, true, (5499931263/15625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 3, 4, 5, 7, 9, 10, 12, 13, 14, 15, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 72, 74, 75, 76, 77, 78, 79, 81, 83, 86, 88, 90, 91, 93, 94, 96, 97, 101, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 120, 121, 122, 123, 124, 125, 126] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [89, 53, 84, 4, 21, 55, 30], ⟨79, true, (60387/500000)⟩⟩, ⟨.polynomial 33, [68, 52, 66, 56, 18, 54, 25], ⟨379, true, (126243/1000000)⟩⟩, ⟨.polynomial 34, [87, 82, 7], ⟨48, true, (141321/500000)⟩⟩, ⟨.polynomial 35, [12, 2, 60], ⟨49, true, (375791/1000000)⟩⟩, ⟨.polynomial 36, [87, 11, 60], ⟨15, true, (11879/40000)⟩⟩, ⟨.polynomial 37, [88, 4, 60], ⟨59, true, (153387/500000)⟩⟩, ⟨.polynomial 38, [84, 79, 21], ⟨235, true, (335867/1000000)⟩⟩, ⟨.polynomial 39, [82, 80, 13], ⟨245, true, (76851/250000)⟩⟩]
def state4 : List Endpoint := [⟨245, true, (76851/250000)⟩, ⟨235, true, (335867/1000000)⟩, ⟨59, true, (153387/500000)⟩, ⟨15, true, (11879/40000)⟩, ⟨49, true, (375791/1000000)⟩, ⟨48, true, (141321/500000)⟩, ⟨379, true, (126243/1000000)⟩, ⟨79, true, (60387/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [10, 19, 63], ⟨259, true, (92881/250000)⟩⟩, ⟨.polynomial 41, [39, 24, 75], ⟨156, false, (123703/200000)⟩⟩, ⟨.polynomial 42, [23, 8, 65], ⟨359, true, (5119/12500)⟩⟩, ⟨.polynomial 43, [77, 75, 19], ⟨139, true, (309587/1000000)⟩⟩, ⟨.polynomial 44, [13, 69, 64], ⟨469, true, (143431/500000)⟩⟩, ⟨.polynomial 45, [23, 70, 64], ⟨489, true, (327389/1000000)⟩⟩, ⟨.polynomial 46, [26, 69, 65], ⟨589, true, (305087/1000000)⟩⟩, ⟨.polynomial 47, [10, 5], ⟨16, true, (117421/1000000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (117421/1000000)⟩, ⟨589, true, (305087/1000000)⟩, ⟨489, true, (327389/1000000)⟩, ⟨469, true, (143431/500000)⟩, ⟨139, true, (309587/1000000)⟩, ⟨359, true, (5119/12500)⟩, ⟨156, false, (123703/200000)⟩, ⟨259, true, (92881/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [10, 39], ⟨69, true, (67103/500000)⟩⟩, ⟨.polynomial 49, [4, 43], ⟨146, true, (10029/62500)⟩⟩, ⟨.polynomial 50, [13], ⟨13, true, (11879/40000)⟩⟩, ⟨.polynomial 51, [82], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 52, [87], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [69, 37, 106, 109, 16, 88, 84], ⟨156, true, (66861/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [70, 38, 107, 110, 105, 35, 84], ⟨567, true, (5259/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [71, 39, 108, 111, 104, 11, 81], ⟨169, true, (8963/62500)⟩⟩]
def state6 : List Endpoint := [⟨169, true, (8963/62500)⟩, ⟨567, true, (5259/50000)⟩, ⟨156, true, (66861/200000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (11879/40000)⟩, ⟨146, true, (10029/62500)⟩, ⟨69, true, (67103/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [70, 88, 7, 112, 106, 41, 9], ⟨568, true, (182371/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 81, 32, 108, 116, 98, 44], ⟨267, true, (100511/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [69, 82, 33, 109, 116, 96, 95], ⟨347, true, (111031/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [70, 83, 34, 110, 114, 44, 92], ⟨378, true, (15671/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [70, 3, 108, 31, 122, 21, 105], ⟨236, true, (1857/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [70, 84, 28, 112, 26, 90, 15], ⟨478, true, (77117/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [70, 84, 110, 14, 116, 93, 91], ⟨456, true, (17071/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [69, 46, 104, 2, 123, 12, 26], ⟨16, true, (151631/1000000)⟩⟩]
def state7 : List Endpoint := [⟨16, true, (151631/1000000)⟩, ⟨456, true, (17071/125000)⟩, ⟨478, true, (77117/500000)⟩, ⟨236, true, (1857/15625)⟩, ⟨378, true, (15671/125000)⟩, ⟨347, true, (111031/500000)⟩, ⟨267, true, (100511/1000000)⟩, ⟨568, true, (182371/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [69, 96, 50, 3, 103, 4, 83], ⟨678, true, (3069/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,9, true⟩, [69, 2, 106, 108, 53, 29, 27], ⟨69, true, (87827/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [70, 3, 107, 109, 108, 25], ⟨269, true, (156831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 17, 54, 110, 112, 103, 100], ⟨368, true, (56507/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [69, 90, 108, 55, 28, 99, 97], ⟨456, true, (69267/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [70, 91, 109, 56, 111, 95, 23], ⟨469, true, (167387/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [71, 92, 110, 57, 49, 91, 89], ⟨679, true, (100321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [19, 21, 105, 55, 133, 132, 131], ⟨26, true, (116991/1000000)⟩⟩]
def state8 : List Endpoint := [⟨26, true, (116991/1000000)⟩, ⟨679, true, (100321/1000000)⟩, ⟨469, true, (167387/500000)⟩, ⟨456, true, (69267/500000)⟩, ⟨368, true, (56507/500000)⟩, ⟨269, true, (156831/1000000)⟩, ⟨69, true, (87827/500000)⟩, ⟨678, true, (3069/25000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨26, true, (116991/1000000)⟩, ⟨679, true, (100321/1000000)⟩, ⟨469, true, (167387/500000)⟩, ⟨456, true, (69267/500000)⟩, ⟨368, true, (56507/500000)⟩, ⟨269, true, (156831/1000000)⟩, ⟨69, true, (87827/500000)⟩, ⟨678, true, (3069/25000)⟩, ⟨16, true, (151631/1000000)⟩, ⟨478, true, (77117/500000)⟩, ⟨236, true, (1857/15625)⟩, ⟨347, true, (111031/500000)⟩, ⟨267, true, (100511/1000000)⟩, ⟨169, true, (8963/62500)⟩, ⟨567, true, (5259/50000)⟩, ⟨156, true, (66861/200000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (11879/40000)⟩, ⟨489, true, (327389/1000000)⟩, ⟨139, true, (309587/1000000)⟩, ⟨359, true, (5119/12500)⟩, ⟨15, true, (11879/40000)⟩, ⟨379, true, (126243/1000000)⟩, ⟨689, true, (149519/1000000)⟩, ⟨578, true, (119087/1000000)⟩, ⟨357, true, (190277/1000000)⟩, ⟨148, true, (112427/500000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨158, false, (404419836941/500000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨149, false, (450755391441/1000000000000)⟩, ⟨145, false, (248465764459/500000000000)⟩, ⟨139, false, (301895820609/500000000000)⟩, ⟨359, false, (736999/1000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨349, false, (24197394797/31250000000)⟩, ⟨289, false, (875617/1000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨124, false, (864273216793/1000000000000)⟩, ⟨239, false, (736999/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨58, false, (873817/1000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨49, false, (414388833467/500000000000)⟩, ⟨48, false, (134181/200000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (251534235541/500000000000)⟩, ⟨345, true, (69309/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1127732906163/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (64904697683/400000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (64313326399/250000000000)⟩, ⟨35, true, (9744/15625)⟩, ⟨34, true, (5499931263/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 26, 28, 29, 35, 38, 40, 52, 53, 54, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 119, 120, 121, 123, 125, 126, 129, 130, 132, 134] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [34, 57, 23, 26, 18, 22, 81], ⟨17, true, (76839/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [34, 14, 67, 69, 70, 22], ⟨356, true, (169971/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [35, 15, 68, 70, 72, 29, 21], ⟨468, true, (149411/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [35, 61, 64, 67, 89, 88, 21], ⟨37, true, (184201/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [35, 59, 63, 65, 87, 12, 10], ⟨67, true, (122149/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [36, 60, 64, 66, 22, 38], ⟨137, false, (548061/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,8, true⟩, [36, 60, 65, 15, 54, 48], ⟨78, false, (178597/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [35, 61, 64, 32, 76, 74, 27], ⟨137, true, (171199/500000)⟩⟩]
def state9 : List Endpoint := [⟨137, true, (171199/500000)⟩, ⟨78, false, (178597/250000)⟩, ⟨137, false, (548061/1000000)⟩, ⟨67, true, (122149/1000000)⟩, ⟨37, true, (184201/500000)⟩, ⟨468, true, (149411/1000000)⟩, ⟨356, true, (169971/1000000)⟩, ⟨17, true, (76839/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [36, 62, 65, 33, 6, 12, 74], ⟨367, true, (53269/500000)⟩⟩, ⟨.polynomial 53, [84, 62], ⟨49, true, (414751/1000000)⟩⟩, ⟨.polynomial 54, [22, 11], ⟨249, true, (353841/500000)⟩⟩, ⟨.polynomial 55, [2, 25], ⟨135, true, (89821/125000)⟩⟩, ⟨.polynomial 56, [12, 95, 88], ⟨24, true, (302991/1000000)⟩⟩, ⟨.polynomial 57, [96, 93, 10], ⟨48, true, (335411/1000000)⟩⟩, ⟨.polynomial 58, [96, 13, 72], ⟨15, true, (169839/500000)⟩⟩, ⟨.polynomial 59, [10, 95, 22], ⟨78, true, (337909/1000000)⟩⟩]
def state10 : List Endpoint := [⟨78, true, (337909/1000000)⟩, ⟨15, true, (169839/500000)⟩, ⟨48, true, (335411/1000000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (89821/125000)⟩, ⟨249, true, (353841/500000)⟩, ⟨49, true, (414751/1000000)⟩, ⟨367, true, (53269/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [26, 90, 14], ⟨235, true, (381819/1000000)⟩⟩, ⟨.polynomial 0, [93, 91, 20], ⟨245, true, (162267/500000)⟩⟩, ⟨.polynomial 61, [91, 23, 42], ⟨289, true, (7987/20000)⟩⟩, ⟨.polynomial 1, [30, 42, 78], ⟨349, true, (88261/200000)⟩⟩, ⟨.polynomial 62, [88, 24, 76], ⟨138, true, (149507/500000)⟩⟩, ⟨.polynomial 63, [89, 87, 34], ⟨139, true, (5147/15625)⟩⟩, ⟨.polynomial 64, [31, 81, 76], ⟨489, true, (170117/500000)⟩⟩, ⟨.polynomial 65, [111, 11, 41, 6, 73], ⟨123, true, (209219/1000000)⟩⟩]
def state11 : List Endpoint := [⟨123, true, (209219/1000000)⟩, ⟨489, true, (170117/500000)⟩, ⟨139, true, (5147/15625)⟩, ⟨138, true, (149507/500000)⟩, ⟨349, true, (88261/200000)⟩, ⟨289, true, (7987/20000)⟩, ⟨245, true, (162267/500000)⟩, ⟨235, true, (381819/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [109, 92, 42, 22, 59], ⟨36, true, (125929/1000000)⟩⟩, ⟨.polynomial 6, [97, 4, 95, 13, 42], ⟨358, true, (75087/500000)⟩⟩, ⟨.polynomial 8, [96, 4, 6, 5, 43], ⟨389, true, (56377/250000)⟩⟩, ⟨.polynomial 9, [15, 93, 48, 95, 60], ⟨356, true, (34751/200000)⟩⟩, ⟨.polynomial 10, [107, 5, 17, 98, 64], ⟨248, true, (78147/500000)⟩⟩, ⟨.polynomial 11, [106, 6, 0, 89, 68], ⟨148, true, (268899/1000000)⟩⟩, ⟨.polynomial 12, [115, 88, 112, 18, 76], ⟨357, true, (7753/40000)⟩⟩, ⟨.polynomial 67, [49, 46, 16, 99, 66], ⟨16, true, (15193/100000)⟩⟩]
def state12 : List Endpoint := [⟨16, true, (15193/100000)⟩, ⟨357, true, (7753/40000)⟩, ⟨148, true, (268899/1000000)⟩, ⟨248, true, (78147/500000)⟩, ⟨356, true, (34751/200000)⟩, ⟨389, true, (56377/250000)⟩, ⟨358, true, (75087/500000)⟩, ⟨36, true, (125929/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 14, [50, 90, 17, 24, 67], ⟨17, true, (41771/250000)⟩⟩, ⟨.polynomial 16, [22, 87, 14, 92, 63], ⟨279, true, (40979/250000)⟩⟩, ⟨.polynomial 18, [106, 1, 99, 30, 105, 116, 69], ⟨47, true, (200527/1000000)⟩⟩, ⟨.polynomial 68, [23, 35, 20, 45, 53, 109, 85], ⟨126, true, (44131/250000)⟩⟩, ⟨.polynomial 69, [99, 46, 10, 112, 106, 110, 52], ⟨268, true, (55013/500000)⟩⟩, ⟨.polynomial 70, [121, 105, 40, 55, 120, 25, 54], ⟨56, true, (182929/1000000)⟩⟩, ⟨.polynomial 71, [122, 17, 101, 56, 24, 26, 55], ⟨58, true, (239637/500000)⟩⟩, ⟨.polynomial 72, [122, 17, 41, 57, 29, 107, 56], ⟨69, true, (116939/500000)⟩⟩]
def state13 : List Endpoint := [⟨69, true, (116939/500000)⟩, ⟨58, true, (239637/500000)⟩, ⟨56, true, (182929/1000000)⟩, ⟨268, true, (55013/500000)⟩, ⟨126, true, (44131/250000)⟩, ⟨47, true, (200527/1000000)⟩, ⟨279, true, (40979/250000)⟩, ⟨17, true, (41771/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨69, true, (116939/500000)⟩, ⟨58, true, (239637/500000)⟩, ⟨56, true, (182929/1000000)⟩, ⟨268, true, (55013/500000)⟩, ⟨126, true, (44131/250000)⟩, ⟨47, true, (200527/1000000)⟩, ⟨279, true, (40979/250000)⟩, ⟨17, true, (41771/250000)⟩, ⟨16, true, (15193/100000)⟩, ⟨357, true, (7753/40000)⟩, ⟨148, true, (268899/1000000)⟩, ⟨248, true, (78147/500000)⟩, ⟨356, true, (34751/200000)⟩, ⟨389, true, (56377/250000)⟩, ⟨358, true, (75087/500000)⟩, ⟨36, true, (125929/1000000)⟩, ⟨123, true, (209219/1000000)⟩, ⟨489, true, (170117/500000)⟩, ⟨139, true, (5147/15625)⟩, ⟨138, true, (149507/500000)⟩, ⟨349, true, (88261/200000)⟩, ⟨245, true, (162267/500000)⟩, ⟨78, true, (337909/1000000)⟩, ⟨15, true, (169839/500000)⟩, ⟨48, true, (335411/1000000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (89821/125000)⟩, ⟨249, true, (353841/500000)⟩, ⟨137, true, (171199/500000)⟩, ⟨78, false, (178597/250000)⟩, ⟨137, false, (548061/1000000)⟩, ⟨468, true, (149411/1000000)⟩, ⟨26, true, (116991/1000000)⟩, ⟨469, true, (167387/500000)⟩, ⟨368, true, (56507/500000)⟩, ⟨236, true, (1857/15625)⟩, ⟨169, true, (8963/62500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (11879/40000)⟩, ⟨359, true, (5119/12500)⟩, ⟨379, true, (126243/1000000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨158, false, (404419836941/500000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨149, false, (450755391441/1000000000000)⟩, ⟨145, false, (248465764459/500000000000)⟩, ⟨139, false, (301895820609/500000000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨289, false, (875617/1000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨124, false, (864273216793/1000000000000)⟩, ⟨239, false, (736999/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨58, false, (873817/1000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨49, false, (414388833467/500000000000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (251534235541/500000000000)⟩, ⟨345, true, (69309/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1127732906163/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 37, 40, 42, 44, 50, 53, 57, 58, 61, 63, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112, 114, 116, 117, 118, 120, 121, 122, 123, 125, 127, 128] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [11, 18, 17, 16, 27, 19, 37], ⟨289, true, (231813/500000)⟩⟩, ⟨.polynomial 74, [12, 77, 18, 36, 28, 35, 49], ⟨346, true, (154119/1000000)⟩⟩, ⟨.polynomial 22, [23, 78, 83, 22, 84, 41, 54], ⟨456, true, (29663/200000)⟩⟩, ⟨.polynomial 75, [29, 91, 26, 1, 41, 0, 63], ⟨146, true, (18949/100000)⟩⟩, ⟨.polynomial 76, [91, 21, 26, 76, 5, 73, 62], ⟨578, true, (129877/1000000)⟩⟩, ⟨.polynomial 77, [85, 71, 80, 39, 31, 36, 42], ⟨568, true, (210519/1000000)⟩⟩, ⟨.polynomial 78, [16, 82, 25, 39, 84, 42, 43], ⟨689, true, (9601/50000)⟩⟩, ⟨.polynomial 32, [96, 72, 30, 47, 45, 74, 54], ⟨79, true, (5967/40000)⟩⟩]
def state14 : List Endpoint := [⟨79, true, (5967/40000)⟩, ⟨689, true, (9601/50000)⟩, ⟨568, true, (210519/1000000)⟩, ⟨578, true, (129877/1000000)⟩, ⟨146, true, (18949/100000)⟩, ⟨456, true, (29663/200000)⟩, ⟨346, true, (154119/1000000)⟩, ⟨289, true, (231813/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 33, [34, 72, 27, 75, 22, 73, 50], ⟨379, true, (33567/250000)⟩⟩, ⟨.polynomial 79, [24, 97, 7], ⟨34, true, (46631/125000)⟩⟩, ⟨.polynomial 35, [15, 2, 79], ⟨49, true, (221351/500000)⟩⟩, ⟨.polynomial 36, [98, 18, 79], ⟨15, true, (88271/250000)⟩⟩, ⟨.polynomial 80, [14, 97, 6], ⟨58, true, (30403/62500)⟩⟩, ⟨.polynomial 81, [21, 98, 79], ⟨18, true, (33793/100000)⟩⟩, ⟨.polynomial 82, [99, 14, 7], ⟨89, true, (259449/500000)⟩⟩, ⟨.polynomial 38, [50, 96, 27], ⟨235, true, (385603/1000000)⟩⟩]
def state15 : List Endpoint := [⟨235, true, (385603/1000000)⟩, ⟨89, true, (259449/500000)⟩, ⟨18, true, (33793/100000)⟩, ⟨58, true, (30403/62500)⟩, ⟨15, true, (88271/250000)⟩, ⟨49, true, (221351/500000)⟩, ⟨34, true, (46631/125000)⟩, ⟨379, true, (33567/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 39, [98, 97, 13], ⟨245, true, (66863/200000)⟩⟩, ⟨.polynomial 42, [26, 8, 84], ⟨359, true, (421093/1000000)⟩⟩, ⟨.polynomial 46, [13, 85, 82], ⟨589, true, (315877/1000000)⟩⟩, ⟨.polynomial 83, [43, 82], ⟨248, true, (165159/1000000)⟩⟩, ⟨.polynomial 50, [8], ⟨13, true, (88271/250000)⟩⟩, ⟨.polynomial 52, [47], ⟨345, false, (35179/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [83, 20, 110, 37, 10, 48, 97], ⟨156, true, (349411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [84, 21, 111, 38, 110, 32, 97], ⟨567, true, (13203/125000)⟩⟩]
def state16 : List Endpoint := [⟨567, true, (13203/125000)⟩, ⟨156, true, (349411/1000000)⟩, ⟨345, false, (35179/125000)⟩, ⟨13, true, (88271/250000)⟩, ⟨248, true, (165159/1000000)⟩, ⟨589, true, (315877/1000000)⟩, ⟨359, true, (421093/1000000)⟩, ⟨245, true, (66863/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [85, 22, 112, 39, 110, 42, 94], ⟨169, true, (19267/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [84, 101, 25, 40, 49, 103, 42], ⟨468, true, (9971/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [85, 102, 26, 41, 13, 40, 7], ⟨568, true, (53701/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [84, 95, 34, 114, 59, 108, 31], ⟨267, true, (54263/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [85, 96, 35, 115, 18, 108, 107], ⟨347, true, (112551/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [85, 2, 114, 31, 120, 13, 113], ⟨236, true, (124141/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [85, 97, 22, 117, 55, 13, 57], ⟨247, true, (23043/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [86, 98, 23, 118, 119, 28, 64], ⟨467, true, (140727/1000000)⟩⟩]
def state17 : List Endpoint := [⟨467, true, (140727/1000000)⟩, ⟨247, true, (23043/62500)⟩, ⟨236, true, (124141/1000000)⟩, ⟨347, true, (112551/500000)⟩, ⟨267, true, (54263/500000)⟩, ⟨568, true, (53701/250000)⟩, ⟨468, true, (9971/62500)⟩, ⟨169, true, (19267/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨467, true, (140727/1000000)⟩, ⟨247, true, (23043/62500)⟩, ⟨236, true, (124141/1000000)⟩, ⟨347, true, (112551/500000)⟩, ⟨267, true, (54263/500000)⟩, ⟨468, true, (9971/62500)⟩, ⟨169, true, (19267/125000)⟩, ⟨567, true, (13203/125000)⟩, ⟨156, true, (349411/1000000)⟩, ⟨345, false, (35179/125000)⟩, ⟨13, true, (88271/250000)⟩, ⟨248, true, (165159/1000000)⟩, ⟨359, true, (421093/1000000)⟩, ⟨245, true, (66863/200000)⟩, ⟨89, true, (259449/500000)⟩, ⟨18, true, (33793/100000)⟩, ⟨15, true, (88271/250000)⟩, ⟨49, true, (221351/500000)⟩, ⟨34, true, (46631/125000)⟩, ⟨379, true, (33567/250000)⟩, ⟨79, true, (5967/40000)⟩, ⟨578, true, (129877/1000000)⟩, ⟨146, true, (18949/100000)⟩, ⟨346, true, (154119/1000000)⟩, ⟨289, true, (231813/500000)⟩, ⟨268, true, (55013/500000)⟩, ⟨126, true, (44131/250000)⟩, ⟨279, true, (40979/250000)⟩, ⟨357, true, (7753/40000)⟩, ⟨389, true, (56377/250000)⟩, ⟨489, true, (170117/500000)⟩, ⟨139, true, (5147/15625)⟩, ⟨138, true, (149507/500000)⟩, ⟨48, true, (335411/1000000)⟩, ⟨24, true, (302991/1000000)⟩, ⟨135, true, (89821/125000)⟩, ⟨249, true, (353841/500000)⟩, ⟨137, true, (171199/500000)⟩, ⟨78, false, (178597/250000)⟩, ⟨137, false, (548061/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨158, false, (404419836941/500000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨149, false, (450755391441/1000000000000)⟩, ⟨145, false, (248465764459/500000000000)⟩, ⟨139, false, (301895820609/500000000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨289, false, (875617/1000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨124, false, (864273216793/1000000000000)⟩, ⟨239, false, (736999/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨49, false, (414388833467/500000000000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (251534235541/500000000000)⟩, ⟨345, true, (69309/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1127732906163/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 21, 22, 23, 24, 27, 28, 30, 31, 35, 36, 38, 41, 45, 49, 50, 51, 56, 57, 58, 59, 60, 61, 62, 69, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [55, 66, 20, 86, 33, 72, 30], ⟨478, true, (163709/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [52, 23, 27, 82, 84, 78, 33], ⟨368, true, (3599/31250)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [51, 67, 27, 28, 38, 71, 32], ⟨469, true, (340967/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [52, 68, 28, 29, 30, 67, 66], ⟨679, true, (12633/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [44, 26, 80, 27, 94, 38, 93], ⟨26, true, (60043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [52, 72, 42, 33, 15, 21], ⟨17, true, (178471/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [53, 73, 43, 34, 15, 46], ⟨347, false, (468429/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [53, 13, 82, 83, 42, 19], ⟨356, true, (87769/500000)⟩⟩]
def state18 : List Endpoint := [⟨356, true, (87769/500000)⟩, ⟨347, false, (468429/1000000)⟩, ⟨17, true, (178471/1000000)⟩, ⟨26, true, (60043/500000)⟩, ⟨679, true, (12633/125000)⟩, ⟨469, true, (340967/1000000)⟩, ⟨368, true, (3599/31250)⟩, ⟨478, true, (163709/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 75, 78, 81, 26, 96, 18], ⟨37, true, (407449/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [53, 73, 77, 79, 42, 24, 23], ⟨78, true, (373787/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [54, 74, 78, 80, 87, 42, 39], ⟨378, true, (162843/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [52, 74, 77, 32, 46, 43, 42], ⟨137, true, (181753/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [53, 75, 78, 33, 4, 10, 87], ⟨367, true, (3363/31250)⟩⟩, ⟨.polynomial 54, [17, 9], ⟨249, true, (17911/25000)⟩⟩, ⟨.polynomial 55, [1, 21], ⟨135, true, (72009/100000)⟩⟩, ⟨.polynomial 56, [10, 102, 96], ⟨24, true, (153043/500000)⟩⟩]
def state19 : List Endpoint := [⟨24, true, (153043/500000)⟩, ⟨135, true, (72009/100000)⟩, ⟨249, true, (17911/25000)⟩, ⟨367, true, (3363/31250)⟩, ⟨137, true, (181753/500000)⟩, ⟨378, true, (162843/1000000)⟩, ⟨78, true, (373787/1000000)⟩, ⟨37, true, (407449/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 57, [103, 100, 21], ⟨48, true, (5399/15625)⟩⟩, ⟨.polynomial 58, [103, 11, 84], ⟨15, true, (364471/1000000)⟩⟩, ⟨.polynomial 84, [20, 22, 5], ⟨237, true, (340283/1000000)⟩⟩, ⟨.polynomial 1, [22, 38, 87], ⟨349, true, (45237/100000)⟩⟩, ⟨.polynomial 62, [96, 18, 85], ⟨138, true, (18823/62500)⟩⟩, ⟨.polynomial 63, [97, 96, 27], ⟨139, true, (42517/125000)⟩⟩, ⟨.polynomial 64, [21, 90, 85], ⟨489, true, (349709/1000000)⟩⟩, ⟨.polynomial 66, [111, 99, 33, 15, 70], ⟨36, true, (139283/1000000)⟩⟩]
def state20 : List Endpoint := [⟨36, true, (139283/1000000)⟩, ⟨489, true, (349709/1000000)⟩, ⟨139, true, (42517/125000)⟩, ⟨138, true, (18823/62500)⟩, ⟨349, true, (45237/100000)⟩, ⟨237, true, (340283/1000000)⟩, ⟨15, true, (364471/1000000)⟩, ⟨48, true, (5399/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 6, [103, 3, 101, 9, 64], ⟨358, true, (2356/15625)⟩⟩, ⟨.polynomial 8, [102, 3, 5, 4, 65], ⟨389, true, (3638/15625)⟩⟩, ⟨.polynomial 11, [108, 3, 37, 95, 76], ⟨148, true, (11113/40000)⟩⟩, ⟨.polynomial 85, [28, 4, 38, 95, 77], ⟨478, true, (16479/100000)⟩⟩, ⟨.polynomial 86, [116, 102, 10, 107, 75], ⟨45, true, (1629/6250)⟩⟩, ⟨.polynomial 12, [117, 96, 115, 14, 85], ⟨357, true, (48511/250000)⟩⟩, ⟨.polynomial 67, [40, 38, 12, 106, 77], ⟨16, true, (7303/40000)⟩⟩, ⟨.polynomial 14, [41, 98, 13, 19, 78], ⟨17, true, (191929/1000000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (191929/1000000)⟩, ⟨16, true, (7303/40000)⟩, ⟨357, true, (48511/250000)⟩, ⟨45, true, (1629/6250)⟩, ⟨478, true, (16479/100000)⟩, ⟨148, true, (11113/40000)⟩, ⟨389, true, (3638/15625)⟩, ⟨358, true, (2356/15625)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨17, true, (191929/1000000)⟩, ⟨16, true, (7303/40000)⟩, ⟨357, true, (48511/250000)⟩, ⟨45, true, (1629/6250)⟩, ⟨478, true, (16479/100000)⟩, ⟨148, true, (11113/40000)⟩, ⟨389, true, (3638/15625)⟩, ⟨358, true, (2356/15625)⟩, ⟨36, true, (139283/1000000)⟩, ⟨489, true, (349709/1000000)⟩, ⟨139, true, (42517/125000)⟩, ⟨138, true, (18823/62500)⟩, ⟨349, true, (45237/100000)⟩, ⟨237, true, (340283/1000000)⟩, ⟨15, true, (364471/1000000)⟩, ⟨48, true, (5399/15625)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (72009/100000)⟩, ⟨249, true, (17911/25000)⟩, ⟨137, true, (181753/500000)⟩, ⟨378, true, (162843/1000000)⟩, ⟨78, true, (373787/1000000)⟩, ⟨37, true, (407449/1000000)⟩, ⟨347, false, (468429/1000000)⟩, ⟨26, true, (60043/500000)⟩, ⟨469, true, (340967/1000000)⟩, ⟨368, true, (3599/31250)⟩, ⟨467, true, (140727/1000000)⟩, ⟨236, true, (124141/1000000)⟩, ⟨169, true, (19267/125000)⟩, ⟨345, false, (35179/125000)⟩, ⟨13, true, (88271/250000)⟩, ⟨248, true, (165159/1000000)⟩, ⟨359, true, (421093/1000000)⟩, ⟨245, true, (66863/200000)⟩, ⟨49, true, (221351/500000)⟩, ⟨379, true, (33567/250000)⟩, ⟨289, true, (231813/500000)⟩, ⟨78, false, (178597/250000)⟩, ⟨137, false, (548061/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨158, false, (404419836941/500000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨149, false, (450755391441/1000000000000)⟩, ⟨145, false, (248465764459/500000000000)⟩, ⟨139, false, (301895820609/500000000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨289, false, (875617/1000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨124, false, (864273216793/1000000000000)⟩, ⟨239, false, (736999/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨49, false, (414388833467/500000000000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (251534235541/500000000000)⟩, ⟨345, true, (69309/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1127732906163/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 27, 29, 30, 32, 34, 38, 41, 42, 43, 44, 45, 49, 51, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 87, [19, 67, 36, 68, 23], ⟨179, true, (49413/500000)⟩⟩, ⟨.polynomial 16, [19, 64, 38, 68, 44], ⟨279, true, (17473/100000)⟩⟩, ⟨.polynomial 18, [79, 2, 74, 24, 78, 86, 49], ⟨47, true, (54293/250000)⟩⟩, ⟨.polynomial 68, [20, 27, 17, 31, 34, 81, 62], ⟨126, true, (47759/250000)⟩⟩, ⟨.polynomial 69, [74, 32, 11, 83, 79, 82, 34], ⟨268, true, (121581/1000000)⟩⟩, ⟨.polynomial 71, [8, 16, 75, 36, 20, 22, 45], ⟨58, true, (249757/500000)⟩⟩, ⟨.polynomial 88, [91, 25, 33, 37, 3, 80, 46], ⟨67, true, (17977/125000)⟩⟩, ⟨.polynomial 72, [92, 17, 32, 38, 42, 81, 47], ⟨69, true, (16747/62500)⟩⟩]
def state22 : List Endpoint := [⟨69, true, (16747/62500)⟩, ⟨67, true, (17977/125000)⟩, ⟨58, true, (249757/500000)⟩, ⟨268, true, (121581/1000000)⟩, ⟨126, true, (47759/250000)⟩, ⟨47, true, (54293/250000)⟩, ⟨279, true, (17473/100000)⟩, ⟨179, true, (49413/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 74, [40, 81, 17, 36, 26, 34, 56], ⟨346, true, (161353/1000000)⟩⟩, ⟨.polynomial 22, [43, 82, 87, 21, 88, 42, 61], ⟨456, true, (76203/500000)⟩⟩, ⟨.polynomial 75, [27, 95, 24, 1, 41, 0, 69], ⟨146, true, (208489/1000000)⟩⟩, ⟨.polynomial 76, [95, 20, 32, 80, 5, 78, 68], ⟨578, true, (68619/500000)⟩⟩, ⟨.polynomial 78, [17, 85, 23, 37, 87, 41, 52], ⟨689, true, (99071/500000)⟩⟩, ⟨.polynomial 32, [99, 12, 27, 49, 44, 78, 60], ⟨79, true, (2081/12500)⟩⟩, ⟨.polynomial 33, [31, 77, 25, 79, 21, 13, 56], ⟨379, true, (67923/500000)⟩⟩, ⟨.polynomial 79, [23, 100, 6], ⟨34, true, (98409/250000)⟩⟩]
def state23 : List Endpoint := [⟨34, true, (98409/250000)⟩, ⟨379, true, (67923/500000)⟩, ⟨79, true, (2081/12500)⟩, ⟨689, true, (99071/500000)⟩, ⟨578, true, (68619/500000)⟩, ⟨146, true, (208489/1000000)⟩, ⟨456, true, (76203/500000)⟩, ⟨346, true, (161353/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 35, [13, 2, 83], ⟨49, true, (119163/250000)⟩⟩, ⟨.polynomial 36, [101, 17, 83], ⟨15, true, (377929/1000000)⟩⟩, ⟨.polynomial 81, [19, 100, 82], ⟨18, true, (14743/40000)⟩⟩, ⟨.polynomial 82, [101, 11, 6], ⟨89, true, (279547/500000)⟩⟩, ⟨.polynomial 39, [99, 98, 10], ⟨245, true, (169203/500000)⟩⟩, ⟨.polynomial 42, [23, 6, 86], ⟨359, true, (42289/100000)⟩⟩, ⟨.polynomial 89, [90, 89, 21], ⟨149, true, (142413/500000)⟩⟩, ⟨.polynomial 45, [27, 90, 86], ⟨489, true, (35079/100000)⟩⟩]
def state24 : List Endpoint := [⟨489, true, (35079/100000)⟩, ⟨149, true, (142413/500000)⟩, ⟨359, true, (42289/100000)⟩, ⟨245, true, (169203/500000)⟩, ⟨89, true, (279547/500000)⟩, ⟨18, true, (14743/40000)⟩, ⟨15, true, (377929/1000000)⟩, ⟨49, true, (119163/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 83, [39, 86], ⟨248, true, (34029/200000)⟩⟩, ⟨.polynomial 50, [7], ⟨13, true, (377929/1000000)⟩⟩, ⟨.polynomial 52, [43], ⟨345, false, (27991/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [87, 18, 112, 35, 9, 44, 99], ⟨156, true, (8893/25000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [88, 19, 113, 36, 112, 30, 99], ⟨567, true, (105651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [89, 20, 114, 37, 112, 39, 6], ⟨169, true, (39979/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [88, 103, 22, 38, 45, 105, 6], ⟨468, true, (83309/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [89, 104, 23, 39, 52, 51, 94], ⟨678, true, (29713/200000)⟩⟩]
def state25 : List Endpoint := [⟨678, true, (29713/200000)⟩, ⟨468, true, (83309/500000)⟩, ⟨169, true, (39979/250000)⟩, ⟨567, true, (105651/1000000)⟩, ⟨156, true, (8893/25000)⟩, ⟨345, false, (27991/100000)⟩, ⟨13, true, (377929/1000000)⟩, ⟨248, true, (34029/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [88, 98, 32, 116, 56, 110, 28], ⟨267, true, (27767/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [89, 99, 33, 117, 17, 110, 109], ⟨347, true, (9123/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [89, 99, 20, 118, 50, 13, 52], ⟨247, true, (373699/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [90, 100, 21, 119, 120, 25, 60], ⟨467, true, (28833/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [74, 4, 118, 29, 124, 49, 117], ⟨236, true, (125191/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [88, 26, 33, 116, 118, 112, 48], ⟨368, true, (115399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [88, 105, 36, 3, 88], ⟨279, false, (204459/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [89, 106, 37, 4, 14, 15], ⟨478, true, (83891/500000)⟩⟩]
def state26 : List Endpoint := [⟨478, true, (83891/500000)⟩, ⟨279, false, (204459/500000)⟩, ⟨368, true, (115399/1000000)⟩, ⟨236, true, (125191/1000000)⟩, ⟨467, true, (28833/200000)⟩, ⟨247, true, (373699/1000000)⟩, ⟨347, true, (9123/40000)⟩, ⟨267, true, (27767/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨478, true, (83891/500000)⟩, ⟨279, false, (204459/500000)⟩, ⟨368, true, (115399/1000000)⟩, ⟨236, true, (125191/1000000)⟩, ⟨467, true, (28833/200000)⟩, ⟨247, true, (373699/1000000)⟩, ⟨347, true, (9123/40000)⟩, ⟨267, true, (27767/250000)⟩, ⟨678, true, (29713/200000)⟩, ⟨468, true, (83309/500000)⟩, ⟨169, true, (39979/250000)⟩, ⟨567, true, (105651/1000000)⟩, ⟨156, true, (8893/25000)⟩, ⟨345, false, (27991/100000)⟩, ⟨13, true, (377929/1000000)⟩, ⟨248, true, (34029/200000)⟩, ⟨489, true, (35079/100000)⟩, ⟨149, true, (142413/500000)⟩, ⟨359, true, (42289/100000)⟩, ⟨245, true, (169203/500000)⟩, ⟨89, true, (279547/500000)⟩, ⟨18, true, (14743/40000)⟩, ⟨15, true, (377929/1000000)⟩, ⟨49, true, (119163/250000)⟩, ⟨34, true, (98409/250000)⟩, ⟨379, true, (67923/500000)⟩, ⟨578, true, (68619/500000)⟩, ⟨146, true, (208489/1000000)⟩, ⟨456, true, (76203/500000)⟩, ⟨346, true, (161353/1000000)⟩, ⟨268, true, (121581/1000000)⟩, ⟨126, true, (47759/250000)⟩, ⟨279, true, (17473/100000)⟩, ⟨179, true, (49413/500000)⟩, ⟨357, true, (48511/250000)⟩, ⟨389, true, (3638/15625)⟩, ⟨139, true, (42517/125000)⟩, ⟨138, true, (18823/62500)⟩, ⟨48, true, (5399/15625)⟩, ⟨24, true, (153043/500000)⟩, ⟨135, true, (72009/100000)⟩, ⟨249, true, (17911/25000)⟩, ⟨137, true, (181753/500000)⟩, ⟨78, false, (178597/250000)⟩, ⟨137, false, (548061/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨158, false, (404419836941/500000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨149, false, (450755391441/1000000000000)⟩, ⟨145, false, (248465764459/500000000000)⟩, ⟨139, false, (301895820609/500000000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨289, false, (875617/1000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨124, false, (864273216793/1000000000000)⟩, ⟨239, false, (736999/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨49, false, (414388833467/500000000000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (251534235541/500000000000)⟩, ⟨345, true, (69309/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1127732906163/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 35, 36, 38, 39, 42, 46, 50, 51, 55, 56, 57, 58, 59, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [54, 69, 30, 31, 41, 17, 16], ⟨469, true, (174659/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [55, 70, 31, 32, 33, 34, 69], ⟨679, true, (2579/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [47, 29, 80, 31, 94, 41, 93], ⟨26, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [55, 74, 45, 37, 17, 25], ⟨17, true, (20029/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [56, 75, 46, 38, 17, 49], ⟨347, false, (57127/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [56, 15, 82, 83, 45, 23], ⟨356, true, (176049/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [56, 77, 79, 81, 30, 96, 20], ⟨37, true, (13339/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [56, 40, 79, 80, 45, 28, 27], ⟨78, true, (7887/20000)⟩⟩]
def state27 : List Endpoint := [⟨78, true, (7887/20000)⟩, ⟨37, true, (13339/31250)⟩, ⟨356, true, (176049/1000000)⟩, ⟨347, false, (57127/125000)⟩, ⟨17, true, (20029/100000)⟩, ⟨26, true, (24097/200000)⟩, ⟨679, true, (2579/25000)⟩, ⟨469, true, (174659/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [57, 41, 80, 81, 87, 45, 43], ⟨378, true, (164799/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [55, 77, 79, 35, 49, 46, 45], ⟨137, true, (183837/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [56, 78, 80, 36, 4, 12, 87], ⟨367, true, (107719/1000000)⟩⟩, ⟨.polynomial 54, [18, 9], ⟨249, true, (360539/500000)⟩⟩, ⟨.polynomial 55, [1, 23], ⟨135, true, (36011/50000)⟩⟩, ⟨.polynomial 56, [10, 102, 96], ⟨24, true, (61297/200000)⟩⟩, ⟨.polynomial 57, [103, 100, 23], ⟨48, true, (176309/500000)⟩⟩, ⟨.polynomial 58, [103, 11, 86], ⟨15, true, (38629/100000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (38629/100000)⟩, ⟨48, true, (176309/500000)⟩, ⟨24, true, (61297/200000)⟩, ⟨135, true, (36011/50000)⟩, ⟨249, true, (360539/500000)⟩, ⟨367, true, (107719/1000000)⟩, ⟨137, true, (183837/500000)⟩, ⟨378, true, (164799/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 60, [19, 98, 10], ⟨235, true, (1232/3125)⟩⟩, ⟨.polynomial 84, [20, 24, 6], ⟨237, true, (171989/500000)⟩⟩, ⟨.polynomial 90, [25, 48, 26], ⟨278, true, (190607/500000)⟩⟩, ⟨.polynomial 1, [25, 44, 91], ⟨349, true, (456921/1000000)⟩⟩, ⟨.polynomial 62, [98, 22, 89], ⟨138, true, (301399/1000000)⟩⟩, ⟨.polynomial 63, [99, 98, 31], ⟨139, true, (86479/250000)⟩⟩, ⟨.polynomial 64, [22, 94, 90], ⟨489, true, (176891/500000)⟩⟩, ⟨.polynomial 65, [115, 10, 37, 6, 87], ⟨123, true, (250731/1000000)⟩⟩]
def state29 : List Endpoint := [⟨123, true, (250731/1000000)⟩, ⟨489, true, (176891/500000)⟩, ⟨139, true, (86479/250000)⟩, ⟨138, true, (301399/1000000)⟩, ⟨349, true, (456921/1000000)⟩, ⟨278, true, (190607/500000)⟩, ⟨237, true, (171989/500000)⟩, ⟨235, true, (1232/3125)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 91, [38, 13, 17, 102, 68], ⟨36, true, (146711/1000000)⟩⟩, ⟨.polynomial 6, [106, 4, 104, 12, 70], ⟨358, true, (30169/200000)⟩⟩, ⟨.polynomial 8, [105, 4, 6, 5, 71], ⟨389, true, (377/1600)⟩⟩, ⟨.polynomial 11, [111, 4, 42, 44, 82], ⟨148, true, (8849/31250)⟩⟩, ⟨.polynomial 86, [118, 104, 12, 109, 80], ⟨45, true, (264151/1000000)⟩⟩, ⟨.polynomial 12, [119, 100, 117, 16, 90], ⟨357, true, (194063/1000000)⟩⟩, ⟨.polynomial 67, [44, 42, 14, 108, 82], ⟨16, true, (197777/1000000)⟩⟩, ⟨.polynomial 14, [45, 102, 15, 21, 83], ⟨17, true, (25711/125000)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (25711/125000)⟩, ⟨16, true, (197777/1000000)⟩, ⟨357, true, (194063/1000000)⟩, ⟨45, true, (264151/1000000)⟩, ⟨148, true, (8849/31250)⟩, ⟨389, true, (377/1600)⟩, ⟨358, true, (30169/200000)⟩, ⟨36, true, (146711/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨17, true, (25711/125000)⟩, ⟨16, true, (197777/1000000)⟩, ⟨357, true, (194063/1000000)⟩, ⟨45, true, (264151/1000000)⟩, ⟨148, true, (8849/31250)⟩, ⟨389, true, (377/1600)⟩, ⟨358, true, (30169/200000)⟩, ⟨36, true, (146711/1000000)⟩, ⟨123, true, (250731/1000000)⟩, ⟨489, true, (176891/500000)⟩, ⟨139, true, (86479/250000)⟩, ⟨138, true, (301399/1000000)⟩, ⟨349, true, (456921/1000000)⟩, ⟨278, true, (190607/500000)⟩, ⟨237, true, (171989/500000)⟩, ⟨15, true, (38629/100000)⟩, ⟨48, true, (176309/500000)⟩, ⟨24, true, (61297/200000)⟩, ⟨135, true, (36011/50000)⟩, ⟨249, true, (360539/500000)⟩, ⟨137, true, (183837/500000)⟩, ⟨378, true, (164799/1000000)⟩, ⟨78, true, (7887/20000)⟩, ⟨37, true, (13339/31250)⟩, ⟨347, false, (57127/125000)⟩, ⟨26, true, (24097/200000)⟩, ⟨469, true, (174659/500000)⟩, ⟨279, false, (204459/500000)⟩, ⟨368, true, (115399/1000000)⟩, ⟨236, true, (125191/1000000)⟩, ⟨467, true, (28833/200000)⟩, ⟨247, true, (373699/1000000)⟩, ⟨169, true, (39979/250000)⟩, ⟨345, false, (27991/100000)⟩, ⟨13, true, (377929/1000000)⟩, ⟨248, true, (34029/200000)⟩, ⟨359, true, (42289/100000)⟩, ⟨245, true, (169203/500000)⟩, ⟨89, true, (279547/500000)⟩, ⟨49, true, (119163/250000)⟩, ⟨379, true, (67923/500000)⟩, ⟨456, true, (76203/500000)⟩, ⟨78, false, (178597/250000)⟩, ⟨137, false, (548061/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨158, false, (404419836941/500000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨149, false, (450755391441/1000000000000)⟩, ⟨145, false, (248465764459/500000000000)⟩, ⟨139, false, (301895820609/500000000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨289, false, (875617/1000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨124, false, (864273216793/1000000000000)⟩, ⟨239, false, (736999/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨49, false, (414388833467/500000000000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (251534235541/500000000000)⟩, ⟨345, true, (69309/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1127732906163/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 29, 31, 33, 34, 35, 36, 37, 42, 45, 46, 47, 50, 51, 52, 55, 57, 60, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 92, [14, 71, 31, 40, 24], ⟨279, true, (181077/1000000)⟩⟩, ⟨.polynomial 93, [32, 68, 14, 72, 28], ⟨478, true, (171689/1000000)⟩⟩, ⟨.polynomial 87, [22, 73, 42, 74, 26], ⟨179, true, (102463/1000000)⟩⟩, ⟨.polynomial 18, [83, 3, 78, 26, 82, 90, 54], ⟨47, true, (225669/1000000)⟩⟩, ⟨.polynomial 68, [22, 29, 19, 33, 38, 85, 67], ⟨126, true, (39537/200000)⟩⟩, ⟨.polynomial 69, [78, 34, 11, 87, 83, 86, 38], ⟨268, true, (30653/250000)⟩⟩, ⟨.polynomial 94, [23, 83, 88, 40, 94, 14, 50], ⟨26, true, (60311/500000)⟩⟩, ⟨.polynomial 70, [10, 84, 48, 41, 95, 25, 51], ⟨56, true, (103429/500000)⟩⟩]
def state31 : List Endpoint := [⟨56, true, (103429/500000)⟩, ⟨26, true, (60311/500000)⟩, ⟨268, true, (30653/250000)⟩, ⟨126, true, (39537/200000)⟩, ⟨47, true, (225669/1000000)⟩, ⟨179, true, (102463/1000000)⟩, ⟨478, true, (171689/1000000)⟩, ⟨279, true, (181077/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 88, [96, 28, 38, 42, 4, 85, 52], ⟨67, true, (152101/1000000)⟩⟩, ⟨.polynomial 72, [97, 19, 35, 43, 48, 86, 53], ⟨69, true, (72301/250000)⟩⟩, ⟨.polynomial 74, [45, 86, 19, 39, 29, 38, 62], ⟨346, true, (32737/200000)⟩⟩, ⟨.polynomial 22, [48, 87, 92, 23, 93, 47, 67], ⟨456, true, (153723/1000000)⟩⟩, ⟨.polynomial 95, [46, 38, 22, 100, 98, 1, 74], ⟨146, true, (111193/500000)⟩⟩, ⟨.polynomial 96, [29, 82, 22, 100, 51, 87, 74], ⟨578, true, (28401/200000)⟩⟩, ⟨.polynomial 78, [18, 90, 25, 40, 92, 46, 58], ⟨689, true, (203177/1000000)⟩⟩, ⟨.polynomial 32, [104, 12, 30, 55, 49, 84, 66], ⟨79, true, (5497/31250)⟩⟩]
def state32 : List Endpoint := [⟨79, true, (5497/31250)⟩, ⟨689, true, (203177/1000000)⟩, ⟨578, true, (28401/200000)⟩, ⟨146, true, (111193/500000)⟩, ⟨456, true, (153723/1000000)⟩, ⟨346, true, (32737/200000)⟩, ⟨69, true, (72301/250000)⟩, ⟨67, true, (152101/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 33, [34, 83, 27, 85, 22, 13, 62], ⟨379, true, (68287/500000)⟩⟩, ⟨.polynomial 97, [10, 105, 99], ⟨24, true, (153311/500000)⟩⟩, ⟨.polynomial 79, [25, 106, 7], ⟨34, true, (100849/250000)⟩⟩, ⟨.polynomial 35, [15, 3, 90], ⟨49, true, (494573/1000000)⟩⟩, ⟨.polynomial 36, [107, 20, 90], ⟨15, true, (48961/125000)⟩⟩, ⟨.polynomial 37, [108, 5, 90], ⟨59, true, (22619/62500)⟩⟩, ⟨.polynomial 81, [23, 107, 90], ⟨18, true, (383777/1000000)⟩⟩, ⟨.polynomial 82, [108, 13, 8], ⟨89, true, (585381/1000000)⟩⟩]
def state33 : List Endpoint := [⟨89, true, (585381/1000000)⟩, ⟨18, true, (383777/1000000)⟩, ⟨59, true, (22619/62500)⟩, ⟨15, true, (48961/125000)⟩, ⟨49, true, (494573/1000000)⟩, ⟨34, true, (100849/250000)⟩, ⟨24, true, (153311/500000)⟩, ⟨379, true, (68287/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 39, [106, 105, 12], ⟨245, true, (339723/1000000)⟩⟩, ⟨.polynomial 42, [27, 8, 94], ⟨359, true, (423637/1000000)⟩⟩, ⟨.polynomial 89, [98, 97, 23], ⟨149, true, (288463/1000000)⟩⟩, ⟨.polynomial 45, [25, 98, 94], ⟨489, true, (357689/1000000)⟩⟩, ⟨.polynomial 83, [44, 94], ⟨248, true, (2713/15625)⟩⟩, ⟨.polynomial 50, [8], ⟨13, true, (48961/125000)⟩⟩, ⟨.polynomial 52, [48], ⟨345, false, (13989/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [95, 20, 119, 38, 10, 49, 106], ⟨156, true, (359079/1000000)⟩⟩]
def state34 : List Endpoint := [⟨156, true, (359079/1000000)⟩, ⟨345, false, (13989/50000)⟩, ⟨13, true, (48961/125000)⟩, ⟨248, true, (2713/15625)⟩, ⟨489, true, (357689/1000000)⟩, ⟨149, true, (288463/1000000)⟩, ⟨359, true, (423637/1000000)⟩, ⟨245, true, (339723/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [96, 21, 120, 39, 119, 34, 106], ⟨567, true, (52827/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [97, 22, 121, 40, 119, 43, 6], ⟨169, true, (40819/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [96, 110, 24, 41, 50, 112, 6], ⟨468, true, (171063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [97, 111, 25, 42, 57, 56, 102], ⟨678, true, (153477/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [96, 106, 36, 123, 29, 117, 31], ⟨267, true, (56053/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [97, 107, 37, 124, 18, 117, 116], ⟨347, true, (45897/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [97, 107, 22, 125, 20, 13, 57], ⟨247, true, (187757/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [98, 108, 23, 126, 127, 27, 65], ⟨467, true, (733/5000)⟩⟩]
def state35 : List Endpoint := [⟨467, true, (733/5000)⟩, ⟨247, true, (187757/500000)⟩, ⟨347, true, (45897/200000)⟩, ⟨267, true, (56053/500000)⟩, ⟨678, true, (153477/1000000)⟩, ⟨468, true, (171063/1000000)⟩, ⟨169, true, (40819/250000)⟩, ⟨567, true, (52827/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨467, true, (733/5000)⟩, ⟨247, true, (187757/500000)⟩, ⟨347, true, (45897/200000)⟩, ⟨267, true, (56053/500000)⟩, ⟨678, true, (153477/1000000)⟩, ⟨468, true, (171063/1000000)⟩, ⟨169, true, (40819/250000)⟩, ⟨567, true, (52827/500000)⟩, ⟨156, true, (359079/1000000)⟩, ⟨345, false, (13989/50000)⟩, ⟨13, true, (48961/125000)⟩, ⟨248, true, (2713/15625)⟩, ⟨489, true, (357689/1000000)⟩, ⟨149, true, (288463/1000000)⟩, ⟨359, true, (423637/1000000)⟩, ⟨245, true, (339723/1000000)⟩, ⟨89, true, (585381/1000000)⟩, ⟨18, true, (383777/1000000)⟩, ⟨59, true, (22619/62500)⟩, ⟨15, true, (48961/125000)⟩, ⟨49, true, (494573/1000000)⟩, ⟨34, true, (100849/250000)⟩, ⟨24, true, (153311/500000)⟩, ⟨379, true, (68287/500000)⟩, ⟨79, true, (5497/31250)⟩, ⟨578, true, (28401/200000)⟩, ⟨146, true, (111193/500000)⟩, ⟨456, true, (153723/1000000)⟩, ⟨67, true, (152101/1000000)⟩, ⟨56, true, (103429/500000)⟩, ⟨26, true, (60311/500000)⟩, ⟨268, true, (30653/250000)⟩, ⟨126, true, (39537/200000)⟩, ⟨179, true, (102463/1000000)⟩, ⟨279, true, (181077/1000000)⟩, ⟨16, true, (197777/1000000)⟩, ⟨357, true, (194063/1000000)⟩, ⟨389, true, (377/1600)⟩, ⟨139, true, (86479/250000)⟩, ⟨138, true, (301399/1000000)⟩, ⟨237, true, (171989/500000)⟩, ⟨48, true, (176309/500000)⟩, ⟨135, true, (36011/50000)⟩, ⟨249, true, (360539/500000)⟩, ⟨137, true, (183837/500000)⟩, ⟨78, false, (178597/250000)⟩, ⟨137, false, (548061/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨158, false, (404419836941/500000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨149, false, (450755391441/1000000000000)⟩, ⟨145, false, (248465764459/500000000000)⟩, ⟨139, false, (301895820609/500000000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨289, false, (875617/1000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨124, false, (864273216793/1000000000000)⟩, ⟨239, false, (736999/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨49, false, (414388833467/500000000000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (251534235541/500000000000)⟩, ⟨345, true, (69309/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1127732906163/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31, 32, 33, 34, 35, 37, 39, 41, 42, 45, 50, 51, 54, 56, 58, 59, 60, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [61, 71, 88, 35, 24, 33, 70], ⟨679, true, (104489/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [46, 5, 89, 29, 95, 41, 88], ⟨236, true, (15709/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 28, 34, 87, 89, 83, 41], ⟨368, true, (3607/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [60, 77, 37, 4, 60], ⟨279, false, (407103/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [61, 78, 38, 5, 15, 16], ⟨478, true, (85919/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [61, 76, 36, 37, 48, 18, 17], ⟨469, true, (177197/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [60, 79, 50, 42, 16, 25], ⟨17, true, (209477/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [61, 80, 51, 43, 16, 54], ⟨347, false, (227413/500000)⟩⟩]
def state36 : List Endpoint := [⟨347, false, (227413/500000)⟩, ⟨17, true, (209477/1000000)⟩, ⟨469, true, (177197/500000)⟩, ⟨478, true, (85919/500000)⟩, ⟨279, false, (407103/1000000)⟩, ⟨368, true, (3607/31250)⟩, ⟨236, true, (15709/125000)⟩, ⟨679, true, (104489/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [61, 14, 87, 88, 50, 22], ⟨356, true, (22023/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [61, 82, 84, 86, 30, 101, 19], ⟨37, true, (109321/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [61, 43, 84, 85, 51, 27, 26], ⟨78, true, (40707/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [62, 44, 85, 86, 92, 50, 48], ⟨378, true, (165423/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [60, 82, 84, 37, 54, 51, 50], ⟨137, true, (46169/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [61, 83, 85, 38, 4, 10, 92], ⟨367, true, (53871/500000)⟩⟩, ⟨.polynomial 54, [17, 13], ⟨249, true, (144689/200000)⟩⟩, ⟨.polynomial 55, [1, 22], ⟨135, true, (360123/500000)⟩⟩]
def state37 : List Endpoint := [⟨135, true, (360123/500000)⟩, ⟨249, true, (144689/200000)⟩, ⟨367, true, (53871/500000)⟩, ⟨137, true, (46169/125000)⟩, ⟨378, true, (165423/1000000)⟩, ⟨78, true, (40707/100000)⟩, ⟨37, true, (109321/250000)⟩, ⟨356, true, (22023/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 57, [107, 104, 21], ⟨48, true, (357063/1000000)⟩⟩, ⟨.polynomial 58, [107, 10, 90], ⟨15, true, (395477/1000000)⟩⟩, ⟨.polynomial 60, [16, 102, 9], ⟨235, true, (49357/125000)⟩⟩, ⟨.polynomial 84, [17, 22, 5], ⟨237, true, (4319/12500)⟩⟩, ⟨.polynomial 90, [23, 51, 24], ⟨278, true, (77639/200000)⟩⟩, ⟨.polynomial 1, [23, 44, 95], ⟨349, true, (459059/1000000)⟩⟩, ⟨.polynomial 62, [102, 19, 93], ⟨138, true, (18839/62500)⟩⟩, ⟨.polynomial 63, [103, 102, 29], ⟨139, true, (87319/250000)⟩⟩]
def state38 : List Endpoint := [⟨139, true, (87319/250000)⟩, ⟨138, true, (18839/62500)⟩, ⟨349, true, (459059/1000000)⟩, ⟨278, true, (77639/200000)⟩, ⟨237, true, (4319/12500)⟩, ⟨235, true, (49357/125000)⟩, ⟨15, true, (395477/1000000)⟩, ⟨48, true, (357063/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 64, [19, 98, 94], ⟨489, true, (178919/500000)⟩⟩, ⟨.polynomial 65, [119, 9, 35, 6, 91], ⟨123, true, (257311/1000000)⟩⟩, ⟨.polynomial 91, [36, 12, 16, 106, 72], ⟨36, true, (151203/1000000)⟩⟩, ⟨.polynomial 6, [110, 4, 108, 11, 74], ⟨358, true, (150853/1000000)⟩⟩, ⟨.polynomial 8, [109, 4, 6, 5, 75], ⟨389, true, (29621/125000)⟩⟩, ⟨.polynomial 9, [13, 108, 43, 109, 82], ⟨356, true, (44047/250000)⟩⟩, ⟨.polynomial 11, [116, 5, 41, 43, 87], ⟨148, true, (71909/250000)⟩⟩, ⟨.polynomial 86, [123, 109, 13, 114, 85], ⟨45, true, (26563/100000)⟩⟩]
def state39 : List Endpoint := [⟨45, true, (26563/100000)⟩, ⟨148, true, (71909/250000)⟩, ⟨356, true, (44047/250000)⟩, ⟨389, true, (29621/125000)⟩, ⟨358, true, (150853/1000000)⟩, ⟨36, true, (151203/1000000)⟩, ⟨123, true, (257311/1000000)⟩, ⟨489, true, (178919/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨45, true, (26563/100000)⟩, ⟨148, true, (71909/250000)⟩, ⟨356, true, (44047/250000)⟩, ⟨389, true, (29621/125000)⟩, ⟨358, true, (150853/1000000)⟩, ⟨36, true, (151203/1000000)⟩, ⟨123, true, (257311/1000000)⟩, ⟨489, true, (178919/500000)⟩, ⟨139, true, (87319/250000)⟩, ⟨138, true, (18839/62500)⟩, ⟨349, true, (459059/1000000)⟩, ⟨278, true, (77639/200000)⟩, ⟨237, true, (4319/12500)⟩, ⟨15, true, (395477/1000000)⟩, ⟨48, true, (357063/1000000)⟩, ⟨135, true, (360123/500000)⟩, ⟨249, true, (144689/200000)⟩, ⟨137, true, (46169/125000)⟩, ⟨378, true, (165423/1000000)⟩, ⟨78, true, (40707/100000)⟩, ⟨37, true, (109321/250000)⟩, ⟨347, false, (227413/500000)⟩, ⟨469, true, (177197/500000)⟩, ⟨279, false, (407103/1000000)⟩, ⟨368, true, (3607/31250)⟩, ⟨236, true, (15709/125000)⟩, ⟨467, true, (733/5000)⟩, ⟨247, true, (187757/500000)⟩, ⟨567, true, (52827/500000)⟩, ⟨156, true, (359079/1000000)⟩, ⟨345, false, (13989/50000)⟩, ⟨13, true, (48961/125000)⟩, ⟨359, true, (423637/1000000)⟩, ⟨245, true, (339723/1000000)⟩, ⟨89, true, (585381/1000000)⟩, ⟨59, true, (22619/62500)⟩, ⟨49, true, (494573/1000000)⟩, ⟨24, true, (153311/500000)⟩, ⟨379, true, (68287/500000)⟩, ⟨456, true, (153723/1000000)⟩, ⟨56, true, (103429/500000)⟩, ⟨26, true, (60311/500000)⟩, ⟨78, false, (178597/250000)⟩, ⟨137, false, (548061/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨158, false, (404419836941/500000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨149, false, (450755391441/1000000000000)⟩, ⟨145, false, (248465764459/500000000000)⟩, ⟨139, false, (301895820609/500000000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨289, false, (875617/1000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨124, false, (864273216793/1000000000000)⟩, ⟨239, false, (736999/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨49, false, (414388833467/500000000000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (251534235541/500000000000)⟩, ⟨345, true, (69309/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1127732906163/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24, 26, 28, 29, 30, 32, 33, 39, 40, 41, 42, 46, 47, 48, 50, 52, 54, 55, 59, 61, 62, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 12, [89, 70, 87, 15, 60], ⟨357, true, (194067/1000000)⟩⟩, ⟨.polynomial 67, [32, 30, 14, 78, 52], ⟨16, true, (102989/500000)⟩⟩, ⟨.polynomial 14, [33, 72, 15, 19, 53], ⟨17, true, (42373/200000)⟩⟩, ⟨.polynomial 92, [15, 74, 30, 41, 24], ⟨279, true, (11463/62500)⟩⟩, ⟨.polynomial 93, [31, 71, 15, 75, 27], ⟨478, true, (2726/15625)⟩⟩, ⟨.polynomial 87, [22, 76, 43, 77, 26], ⟨179, true, (12931/125000)⟩⟩, ⟨.polynomial 98, [83, 41, 82, 19, 14, 46, 69], ⟨169, true, (10353/62500)⟩⟩, ⟨.polynomial 18, [87, 4, 82, 27, 86, 94, 58], ⟨47, true, (57511/250000)⟩⟩]
def state40 : List Endpoint := [⟨47, true, (57511/250000)⟩, ⟨169, true, (10353/62500)⟩, ⟨179, true, (12931/125000)⟩, ⟨478, true, (2726/15625)⟩, ⟨279, true, (11463/62500)⟩, ⟨17, true, (42373/200000)⟩, ⟨16, true, (102989/500000)⟩, ⟨357, true, (194067/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 68, [23, 49, 21, 33, 39, 89, 71], ⟨126, true, (40169/200000)⟩⟩, ⟨.polynomial 69, [82, 34, 13, 91, 87, 90, 39], ⟨268, true, (122831/1000000)⟩⟩, ⟨.polynomial 94, [47, 87, 92, 41, 98, 16, 54], ⟨26, true, (123263/1000000)⟩⟩, ⟨.polynomial 70, [11, 88, 50, 42, 99, 26, 55], ⟨56, true, (52669/250000)⟩⟩, ⟨.polynomial 88, [100, 29, 38, 43, 4, 89, 56], ⟨67, true, (39239/250000)⟩⟩, ⟨.polynomial 72, [101, 21, 35, 44, 49, 90, 57], ⟨69, true, (75343/250000)⟩⟩, ⟨.polynomial 99, [28, 90, 21, 19, 50, 38, 71], ⟨346, true, (661/4000)⟩⟩, ⟨.polynomial 22, [48, 91, 96, 25, 97, 47, 71], ⟨456, true, (154253/1000000)⟩⟩]
def state41 : List Endpoint := [⟨456, true, (154253/1000000)⟩, ⟨346, true, (661/4000)⟩, ⟨69, true, (75343/250000)⟩, ⟨67, true, (39239/250000)⟩, ⟨56, true, (52669/250000)⟩, ⟨26, true, (123263/1000000)⟩, ⟨268, true, (122831/1000000)⟩, ⟨126, true, (40169/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 95, [47, 38, 24, 104, 102, 1, 78], ⟨146, true, (14461/62500)⟩⟩, ⟨.polynomial 96, [31, 86, 24, 104, 51, 91, 78], ⟨578, true, (145909/1000000)⟩⟩, ⟨.polynomial 78, [19, 94, 27, 40, 96, 11, 62], ⟨689, true, (206627/1000000)⟩⟩, ⟨.polynomial 32, [108, 13, 32, 57, 50, 88, 70], ⟨79, true, (89943/500000)⟩⟩, ⟨.polynomial 33, [35, 87, 29, 89, 24, 14, 66], ⟨379, true, (34191/250000)⟩⟩, ⟨.polynomial 100, [112, 86, 52], ⟨123, true, (266897/1000000)⟩⟩, ⟨.polynomial 97, [11, 110, 104], ⟨24, true, (309263/1000000)⟩⟩, ⟨.polynomial 79, [28, 111, 8], ⟨34, true, (409453/1000000)⟩⟩]
def state42 : List Endpoint := [⟨34, true, (409453/1000000)⟩, ⟨24, true, (309263/1000000)⟩, ⟨123, true, (266897/1000000)⟩, ⟨379, true, (34191/250000)⟩, ⟨79, true, (89943/500000)⟩, ⟨689, true, (206627/1000000)⟩, ⟨578, true, (145909/1000000)⟩, ⟨146, true, (14461/62500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 35, [16, 4, 95], ⟨49, true, (50293/100000)⟩⟩, ⟨.polynomial 36, [112, 22, 95], ⟨15, true, (79573/200000)⟩⟩, ⟨.polynomial 37, [113, 6, 95], ⟨59, true, (182943/500000)⟩⟩, ⟨.polynomial 81, [25, 112, 95], ⟨18, true, (195989/500000)⟩⟩, ⟨.polynomial 82, [113, 14, 9], ⟨89, true, (600999/1000000)⟩⟩, ⟨.polynomial 39, [111, 110, 13], ⟨245, true, (340253/1000000)⟩⟩, ⟨.polynomial 42, [29, 9, 99], ⟨359, true, (423831/1000000)⟩⟩, ⟨.polynomial 43, [108, 107, 24], ⟨139, true, (10989/31250)⟩⟩]
def state43 : List Endpoint := [⟨139, true, (10989/31250)⟩, ⟨359, true, (423831/1000000)⟩, ⟨245, true, (340253/1000000)⟩, ⟨89, true, (600999/1000000)⟩, ⟨18, true, (195989/500000)⟩, ⟨59, true, (182943/500000)⟩, ⟨15, true, (79573/200000)⟩, ⟨49, true, (50293/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨139, true, (10989/31250)⟩, ⟨359, true, (423831/1000000)⟩, ⟨245, true, (340253/1000000)⟩, ⟨89, true, (600999/1000000)⟩, ⟨18, true, (195989/500000)⟩, ⟨59, true, (182943/500000)⟩, ⟨15, true, (79573/200000)⟩, ⟨49, true, (50293/100000)⟩, ⟨34, true, (409453/1000000)⟩, ⟨24, true, (309263/1000000)⟩, ⟨123, true, (266897/1000000)⟩, ⟨379, true, (34191/250000)⟩, ⟨79, true, (89943/500000)⟩, ⟨578, true, (145909/1000000)⟩, ⟨146, true, (14461/62500)⟩, ⟨456, true, (154253/1000000)⟩, ⟨346, true, (661/4000)⟩, ⟨69, true, (75343/250000)⟩, ⟨67, true, (39239/250000)⟩, ⟨56, true, (52669/250000)⟩, ⟨26, true, (123263/1000000)⟩, ⟨268, true, (122831/1000000)⟩, ⟨126, true, (40169/200000)⟩, ⟨169, true, (10353/62500)⟩, ⟨179, true, (12931/125000)⟩, ⟨478, true, (2726/15625)⟩, ⟨279, true, (11463/62500)⟩, ⟨17, true, (42373/200000)⟩, ⟨16, true, (102989/500000)⟩, ⟨357, true, (194067/1000000)⟩, ⟨356, true, (44047/250000)⟩, ⟨389, true, (29621/125000)⟩, ⟨36, true, (151203/1000000)⟩, ⟨138, true, (18839/62500)⟩, ⟨237, true, (4319/12500)⟩, ⟨48, true, (357063/1000000)⟩, ⟨135, true, (360123/500000)⟩, ⟨249, true, (144689/200000)⟩, ⟨137, true, (46169/125000)⟩, ⟨378, true, (165423/1000000)⟩, ⟨78, true, (40707/100000)⟩, ⟨567, true, (52827/500000)⟩, ⟨78, false, (178597/250000)⟩, ⟨137, false, (548061/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨158, false, (404419836941/500000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨149, false, (450755391441/1000000000000)⟩, ⟨145, false, (248465764459/500000000000)⟩, ⟨139, false, (301895820609/500000000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨289, false, (875617/1000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨124, false, (864273216793/1000000000000)⟩, ⟨239, false, (736999/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨49, false, (414388833467/500000000000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (251534235541/500000000000)⟩, ⟨345, true, (69309/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1127732906163/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 34, 35, 37, 41, 44, 46, 47, 48, 49, 50, 51, 60, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 89, [72, 71, 24], ⟨149, true, (36181/125000)⟩⟩, ⟨.polynomial 45, [26, 72, 68], ⟨489, true, (22529/62500)⟩⟩, ⟨.polynomial 83, [37, 68], ⟨248, true, (175821/1000000)⟩⟩, ⟨.polynomial 50, [9], ⟨13, true, (79573/200000)⟩⟩, ⟨.polynomial 52, [40], ⟨345, false, (139877/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [69, 21, 92, 37, 11, 41, 79], ⟨156, true, (180347/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [68, 81, 23, 38, 41, 83, 4], ⟨468, true, (173569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [69, 82, 24, 39, 47, 46, 74], ⟨678, true, (156259/1000000)⟩⟩]
def state44 : List Endpoint := [⟨678, true, (156259/1000000)⟩, ⟨468, true, (173569/1000000)⟩, ⟨156, true, (180347/500000)⟩, ⟨345, false, (139877/500000)⟩, ⟨13, true, (79573/200000)⟩, ⟨248, true, (175821/1000000)⟩, ⟨489, true, (22529/62500)⟩, ⟨149, true, (36181/125000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [68, 78, 35, 94, 28, 88, 30], ⟨267, true, (7059/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [69, 79, 36, 95, 17, 88, 87], ⟨347, true, (230359/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [69, 79, 22, 96, 19, 12, 47], ⟨247, true, (377731/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [69, 79, 95, 39, 23, 35, 78], ⟨679, true, (105107/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [54, 4, 96, 30, 102, 46, 95], ⟨236, true, (125873/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 27, 35, 94, 96, 90, 46], ⟨368, true, (115427/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [68, 85, 40, 3, 68], ⟨279, false, (202443/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [68, 83, 36, 37, 52, 14, 13], ⟨469, true, (356243/1000000)⟩⟩]
def state45 : List Endpoint := [⟨469, true, (356243/1000000)⟩, ⟨279, false, (202443/500000)⟩, ⟨368, true, (115427/1000000)⟩, ⟨236, true, (125873/1000000)⟩, ⟨679, true, (105107/1000000)⟩, ⟨247, true, (377731/1000000)⟩, ⟨347, true, (230359/1000000)⟩, ⟨267, true, (7059/62500)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [67, 10, 92, 46, 12, 22], ⟨16, true, (209557/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [68, 87, 55, 46, 13, 23], ⟨17, true, (53389/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [69, 88, 56, 47, 13, 62], ⟨347, false, (90791/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [69, 42, 94, 95, 55, 20], ⟨356, true, (88109/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [69, 90, 92, 93, 28, 108, 16], ⟨37, true, (221141/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [69, 45, 92, 93, 108, 4, 38], ⟨67, true, (160039/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [70, 46, 93, 94, 57, 26, 25], ⟨78, true, (82919/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [71, 47, 94, 95, 100, 56, 54], ⟨378, true, (33141/200000)⟩⟩]
def state46 : List Endpoint := [⟨378, true, (33141/200000)⟩, ⟨78, true, (82919/200000)⟩, ⟨67, true, (160039/1000000)⟩, ⟨37, true, (221141/500000)⟩, ⟨356, true, (88109/500000)⟩, ⟨347, false, (90791/200000)⟩, ⟨17, true, (53389/250000)⟩, ⟨16, true, (209557/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [69, 91, 93, 37, 60, 57, 24], ⟨137, true, (46361/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [70, 92, 94, 38, 5, 11, 100], ⟨367, true, (107747/1000000)⟩⟩, ⟨.polynomial 54, [17, 14], ⟨249, true, (724901/1000000)⟩⟩, ⟨.polynomial 55, [1, 68], ⟨135, true, (720251/1000000)⟩⟩, ⟨.polynomial 57, [115, 112, 21], ⟨48, true, (359569/1000000)⟩⟩, ⟨.polynomial 58, [115, 11, 99], ⟨15, true, (99889/250000)⟩⟩, ⟨.polynomial 84, [17, 21, 4], ⟨237, true, (86641/250000)⟩⟩, ⟨.polynomial 90, [22, 52, 23], ⟨278, true, (196017/500000)⟩⟩]
def state47 : List Endpoint := [⟨278, true, (196017/500000)⟩, ⟨237, true, (86641/250000)⟩, ⟨15, true, (99889/250000)⟩, ⟨48, true, (359569/1000000)⟩, ⟨135, true, (720251/1000000)⟩, ⟨249, true, (724901/1000000)⟩, ⟨367, true, (107747/1000000)⟩, ⟨137, true, (46361/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨278, true, (196017/500000)⟩, ⟨237, true, (86641/250000)⟩, ⟨15, true, (99889/250000)⟩, ⟨48, true, (359569/1000000)⟩, ⟨135, true, (720251/1000000)⟩, ⟨249, true, (724901/1000000)⟩, ⟨367, true, (107747/1000000)⟩, ⟨137, true, (46361/125000)⟩, ⟨378, true, (33141/200000)⟩, ⟨78, true, (82919/200000)⟩, ⟨67, true, (160039/1000000)⟩, ⟨37, true, (221141/500000)⟩, ⟨347, false, (90791/200000)⟩, ⟨469, true, (356243/1000000)⟩, ⟨279, false, (202443/500000)⟩, ⟨368, true, (115427/1000000)⟩, ⟨236, true, (125873/1000000)⟩, ⟨247, true, (377731/1000000)⟩, ⟨347, true, (230359/1000000)⟩, ⟨468, true, (173569/1000000)⟩, ⟨156, true, (180347/500000)⟩, ⟨13, true, (79573/200000)⟩, ⟨248, true, (175821/1000000)⟩, ⟨489, true, (22529/62500)⟩, ⟨149, true, (36181/125000)⟩, ⟨139, true, (10989/31250)⟩, ⟨359, true, (423831/1000000)⟩, ⟨245, true, (340253/1000000)⟩, ⟨89, true, (600999/1000000)⟩, ⟨59, true, (182943/500000)⟩, ⟨49, true, (50293/100000)⟩, ⟨24, true, (309263/1000000)⟩, ⟨123, true, (266897/1000000)⟩, ⟨379, true, (34191/250000)⟩, ⟨456, true, (154253/1000000)⟩, ⟨56, true, (52669/250000)⟩, ⟨26, true, (123263/1000000)⟩, ⟨567, true, (52827/500000)⟩, ⟨78, false, (178597/250000)⟩, ⟨137, false, (548061/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨158, false, (404419836941/500000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨149, false, (450755391441/1000000000000)⟩, ⟨145, false, (248465764459/500000000000)⟩, ⟨139, false, (301895820609/500000000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨289, false, (875617/1000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨239, false, (736999/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨49, false, (414388833467/500000000000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (251534235541/500000000000)⟩, ⟨345, true, (69309/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1127732906163/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 18, 19, 21, 22, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 39, 41, 42, 43, 47, 51, 52, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 1, [18, 33, 66], ⟨349, true, (460123/1000000)⟩⟩, ⟨.polynomial 62, [72, 16, 64], ⟨138, true, (301427/1000000)⟩⟩, ⟨.polynomial 91, [23, 8, 13, 73, 41], ⟨36, true, (153269/1000000)⟩⟩, ⟨.polynomial 6, [77, 1, 75, 7, 43], ⟨358, true, (30171/200000)⟩⟩, ⟨.polynomial 8, [76, 29, 3, 2, 44], ⟨389, true, (5943/25000)⟩⟩, ⟨.polynomial 9, [9, 75, 31, 76, 51], ⟨356, true, (176219/1000000)⟩⟩, ⟨.polynomial 11, [83, 29, 28, 30, 56], ⟨148, true, (145123/500000)⟩⟩, ⟨.polynomial 86, [90, 76, 9, 81, 54], ⟨45, true, (133143/500000)⟩⟩]
def state48 : List Endpoint := [⟨45, true, (133143/500000)⟩, ⟨148, true, (145123/500000)⟩, ⟨356, true, (176219/1000000)⟩, ⟨389, true, (5943/25000)⟩, ⟨358, true, (30171/200000)⟩, ⟨36, true, (153269/1000000)⟩, ⟨138, true, (301427/1000000)⟩, ⟨349, true, (460123/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 12, [91, 73, 89, 12, 63], ⟨357, true, (48517/250000)⟩⟩, ⟨.polynomial 67, [30, 29, 11, 80, 56], ⟨16, true, (209739/1000000)⟩⟩, ⟨.polynomial 14, [31, 75, 12, 17, 57], ⟨17, true, (107497/500000)⟩⟩, ⟨.polynomial 92, [12, 77, 28, 44, 23], ⟨279, true, (184799/1000000)⟩⟩, ⟨.polynomial 93, [29, 74, 12, 78, 26], ⟨478, true, (17681/100000)⟩⟩, ⟨.polynomial 87, [20, 79, 46, 80, 25], ⟨179, true, (13/125)⟩⟩, ⟨.polynomial 98, [85, 43, 84, 16, 39, 49, 72], ⟨169, true, (168647/1000000)⟩⟩, ⟨.polynomial 18, [89, 4, 84, 26, 88, 96, 62], ⟨47, true, (116083/500000)⟩⟩]
def state49 : List Endpoint := [⟨47, true, (116083/500000)⟩, ⟨169, true, (168647/1000000)⟩, ⟨179, true, (13/125)⟩, ⟨478, true, (17681/100000)⟩, ⟨279, true, (184799/1000000)⟩, ⟨17, true, (107497/500000)⟩, ⟨16, true, (209739/1000000)⟩, ⟨357, true, (48517/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 68, [20, 52, 18, 32, 37, 91, 74], ⟨126, true, (204409/1000000)⟩⟩, ⟨.polynomial 94, [48, 88, 93, 38, 99, 49, 57], ⟨26, true, (125637/1000000)⟩⟩, ⟨.polynomial 70, [10, 89, 52, 39, 100, 22, 58], ⟨56, true, (212371/1000000)⟩⟩, ⟨.polynomial 72, [101, 44, 32, 40, 49, 90, 59], ⟨69, true, (306813/1000000)⟩⟩, ⟨.polynomial 101, [96, 18, 39, 52, 42, 91, 60], ⟨268, true, (12581/100000)⟩⟩, ⟨.polynomial 99, [24, 91, 44, 18, 51, 36, 73], ⟨346, true, (167929/1000000)⟩⟩, ⟨.polynomial 22, [49, 92, 97, 21, 98, 48, 73], ⟨456, true, (154479/1000000)⟩⟩, ⟨.polynomial 96, [26, 87, 46, 104, 51, 91, 79], ⟨578, true, (148237/1000000)⟩⟩]
def state50 : List Endpoint := [⟨578, true, (148237/1000000)⟩, ⟨456, true, (154479/1000000)⟩, ⟨346, true, (167929/1000000)⟩, ⟨268, true, (12581/100000)⟩, ⟨69, true, (306813/1000000)⟩, ⟨56, true, (212371/1000000)⟩, ⟨26, true, (125637/1000000)⟩, ⟨126, true, (204409/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 78, [17, 94, 22, 37, 96, 9, 64], ⟨689, true, (333/1600)⟩⟩, ⟨.polynomial 32, [108, 11, 27, 58, 46, 89, 72], ⟨79, true, (181687/1000000)⟩⟩, ⟨.polynomial 33, [30, 88, 24, 90, 22, 12, 68], ⟨379, true, (34217/250000)⟩⟩, ⟨.polynomial 100, [112, 87, 48], ⟨123, true, (136537/500000)⟩⟩, ⟨.polynomial 97, [10, 110, 104], ⟨24, true, (311637/1000000)⟩⟩, ⟨.polynomial 79, [26, 111, 7], ⟨34, true, (207099/500000)⟩⟩, ⟨.polynomial 35, [14, 4, 96], ⟨49, true, (506853/1000000)⟩⟩, ⟨.polynomial 36, [112, 20, 96], ⟨15, true, (200497/500000)⟩⟩]
def state51 : List Endpoint := [⟨15, true, (200497/500000)⟩, ⟨49, true, (506853/1000000)⟩, ⟨34, true, (207099/500000)⟩, ⟨24, true, (311637/1000000)⟩, ⟨123, true, (136537/500000)⟩, ⟨379, true, (34217/250000)⟩, ⟨79, true, (181687/1000000)⟩, ⟨689, true, (333/1600)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨15, true, (200497/500000)⟩, ⟨49, true, (506853/1000000)⟩, ⟨34, true, (207099/500000)⟩, ⟨24, true, (311637/1000000)⟩, ⟨123, true, (136537/500000)⟩, ⟨379, true, (34217/250000)⟩, ⟨79, true, (181687/1000000)⟩, ⟨689, true, (333/1600)⟩, ⟨578, true, (148237/1000000)⟩, ⟨456, true, (154479/1000000)⟩, ⟨346, true, (167929/1000000)⟩, ⟨268, true, (12581/100000)⟩, ⟨69, true, (306813/1000000)⟩, ⟨56, true, (212371/1000000)⟩, ⟨26, true, (125637/1000000)⟩, ⟨126, true, (204409/1000000)⟩, ⟨169, true, (168647/1000000)⟩, ⟨179, true, (13/125)⟩, ⟨478, true, (17681/100000)⟩, ⟨279, true, (184799/1000000)⟩, ⟨17, true, (107497/500000)⟩, ⟨16, true, (209739/1000000)⟩, ⟨357, true, (48517/250000)⟩, ⟨356, true, (176219/1000000)⟩, ⟨389, true, (5943/25000)⟩, ⟨358, true, (30171/200000)⟩, ⟨36, true, (153269/1000000)⟩, ⟨138, true, (301427/1000000)⟩, ⟨237, true, (86641/250000)⟩, ⟨48, true, (359569/1000000)⟩, ⟨135, true, (720251/1000000)⟩, ⟨249, true, (724901/1000000)⟩, ⟨137, true, (46361/125000)⟩, ⟨378, true, (33141/200000)⟩, ⟨78, true, (82919/200000)⟩, ⟨67, true, (160039/1000000)⟩, ⟨368, true, (115427/1000000)⟩, ⟨567, true, (52827/500000)⟩, ⟨78, false, (178597/250000)⟩, ⟨137, false, (548061/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨158, false, (404419836941/500000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨149, false, (450755391441/1000000000000)⟩, ⟨145, false, (248465764459/500000000000)⟩, ⟨139, false, (301895820609/500000000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨289, false, (875617/1000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨49, false, (414388833467/500000000000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (251534235541/500000000000)⟩, ⟨345, true, (69309/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1127732906163/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 33, 35, 36, 37, 39, 40, 41, 42, 47, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 37, [80, 6, 63], ⟨59, true, (367687/1000000)⟩⟩, ⟨.polynomial 81, [22, 79, 63], ⟨18, true, (395739/1000000)⟩⟩, ⟨.polynomial 82, [80, 14, 9], ⟨89, true, (303969/500000)⟩⟩, ⟨.polynomial 39, [78, 77, 12], ⟨245, true, (340479/1000000)⟩⟩, ⟨.polynomial 42, [26, 9, 67], ⟨359, true, (6624/15625)⟩⟩, ⟨.polynomial 43, [75, 74, 21], ⟨139, true, (354647/1000000)⟩⟩, ⟨.polynomial 89, [72, 71, 23], ⟨149, true, (29/100)⟩⟩, ⟨.polynomial 45, [25, 72, 68], ⟨489, true, (36281/100000)⟩⟩]
def state52 : List Endpoint := [⟨489, true, (36281/100000)⟩, ⟨149, true, (29/100)⟩, ⟨139, true, (354647/1000000)⟩, ⟨359, true, (6624/15625)⟩, ⟨245, true, (340479/1000000)⟩, ⟨89, true, (303969/500000)⟩, ⟨18, true, (395739/1000000)⟩, ⟨59, true, (367687/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 46, [16, 71, 69], ⟨589, true, (334237/1000000)⟩⟩, ⟨.polynomial 83, [38, 69], ⟨248, true, (35411/200000)⟩⟩, ⟨.polynomial 50, [10], ⟨13, true, (200497/500000)⟩⟩, ⟨.polynomial 52, [41], ⟨345, false, (279749/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [70, 22, 93, 38, 12, 42, 80], ⟨156, true, (361831/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [69, 82, 25, 39, 42, 84, 5], ⟨468, true, (43747/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [70, 83, 26, 40, 48, 47, 75], ⟨678, true, (157723/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [69, 79, 35, 95, 29, 89, 30], ⟨267, true, (113801/1000000)⟩⟩]
def state53 : List Endpoint := [⟨267, true, (113801/1000000)⟩, ⟨678, true, (157723/1000000)⟩, ⟨468, true, (43747/250000)⟩, ⟨156, true, (361831/1000000)⟩, ⟨345, false, (279749/1000000)⟩, ⟨13, true, (200497/500000)⟩, ⟨248, true, (35411/200000)⟩, ⟨589, true, (334237/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [70, 80, 36, 96, 18, 89, 88], ⟨347, true, (57761/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [70, 80, 23, 97, 20, 13, 48], ⟨247, true, (379453/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [70, 80, 96, 39, 24, 35, 79], ⟨679, true, (527/5000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [57, 4, 97, 54, 103, 47, 96], ⟨236, true, (126009/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [70, 85, 39, 2, 70], ⟨279, false, (100791/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [70, 83, 32, 36, 52, 14, 13], ⟨469, true, (44707/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [69, 9, 92, 45, 11, 22], ⟨16, true, (105867/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [70, 87, 55, 45, 12, 23], ⟨17, true, (215951/1000000)⟩⟩]
def state54 : List Endpoint := [⟨17, true, (215951/1000000)⟩, ⟨16, true, (105867/500000)⟩, ⟨469, true, (44707/125000)⟩, ⟨279, false, (100791/250000)⟩, ⟨236, true, (126009/1000000)⟩, ⟨679, true, (527/5000)⟩, ⟨247, true, (379453/1000000)⟩, ⟨347, true, (57761/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [71, 88, 56, 46, 12, 64], ⟨347, false, (226583/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [71, 41, 94, 95, 55, 20], ⟨356, true, (35247/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [71, 90, 92, 93, 28, 108, 15], ⟨37, true, (55641/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [71, 44, 92, 93, 108, 4, 39], ⟨67, true, (161611/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [72, 45, 93, 94, 57, 26, 25], ⟨78, true, (16731/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [73, 46, 94, 95, 100, 56, 53], ⟨378, true, (165861/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [71, 91, 93, 38, 60, 57, 24], ⟨137, true, (371733/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [72, 92, 94, 39, 5, 67, 100], ⟨367, true, (107749/1000000)⟩⟩]
def state55 : List Endpoint := [⟨367, true, (107749/1000000)⟩, ⟨137, true, (371733/1000000)⟩, ⟨378, true, (165861/1000000)⟩, ⟨78, true, (16731/40000)⟩, ⟨67, true, (161611/1000000)⟩, ⟨37, true, (55641/125000)⟩, ⟨356, true, (35247/200000)⟩, ⟨347, false, (226583/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 54, [16, 13], ⟨249, true, (726051/1000000)⟩⟩, ⟨.polynomial 55, [1, 70], ⟨135, true, (720253/1000000)⟩⟩, ⟨.polynomial 57, [115, 112, 20], ⟨48, true, (90247/250000)⟩⟩, ⟨.polynomial 58, [115, 11, 99], ⟨15, true, (401951/1000000)⟩⟩, ⟨.polynomial 84, [16, 20, 4], ⟨237, true, (347559/1000000)⟩⟩, ⟨.polynomial 90, [21, 48, 22], ⟨278, true, (198667/500000)⟩⟩, ⟨.polynomial 1, [21, 43, 103], ⟨349, true, (28807/62500)⟩⟩, ⟨.polynomial 91, [28, 7, 12, 109, 78], ⟨36, true, (2412/15625)⟩⟩]
def state56 : List Endpoint := [⟨36, true, (2412/15625)⟩, ⟨349, true, (28807/62500)⟩, ⟨278, true, (198667/500000)⟩, ⟨237, true, (347559/1000000)⟩, ⟨15, true, (401951/1000000)⟩, ⟨48, true, (90247/250000)⟩, ⟨135, true, (720253/1000000)⟩, ⟨249, true, (726051/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨36, true, (2412/15625)⟩, ⟨349, true, (28807/62500)⟩, ⟨278, true, (198667/500000)⟩, ⟨237, true, (347559/1000000)⟩, ⟨15, true, (401951/1000000)⟩, ⟨48, true, (90247/250000)⟩, ⟨135, true, (720253/1000000)⟩, ⟨249, true, (726051/1000000)⟩, ⟨137, true, (371733/1000000)⟩, ⟨378, true, (165861/1000000)⟩, ⟨78, true, (16731/40000)⟩, ⟨67, true, (161611/1000000)⟩, ⟨37, true, (55641/125000)⟩, ⟨356, true, (35247/200000)⟩, ⟨347, false, (226583/500000)⟩, ⟨469, true, (44707/125000)⟩, ⟨279, false, (100791/250000)⟩, ⟨236, true, (126009/1000000)⟩, ⟨247, true, (379453/1000000)⟩, ⟨468, true, (43747/250000)⟩, ⟨156, true, (361831/1000000)⟩, ⟨13, true, (200497/500000)⟩, ⟨248, true, (35411/200000)⟩, ⟨589, true, (334237/1000000)⟩, ⟨489, true, (36281/100000)⟩, ⟨149, true, (29/100)⟩, ⟨139, true, (354647/1000000)⟩, ⟨245, true, (340479/1000000)⟩, ⟨89, true, (303969/500000)⟩, ⟨59, true, (367687/1000000)⟩, ⟨49, true, (506853/1000000)⟩, ⟨24, true, (311637/1000000)⟩, ⟨123, true, (136537/500000)⟩, ⟨379, true, (34217/250000)⟩, ⟨456, true, (154479/1000000)⟩, ⟨56, true, (212371/1000000)⟩, ⟨26, true, (125637/1000000)⟩, ⟨357, true, (48517/250000)⟩, ⟨358, true, (30171/200000)⟩, ⟨138, true, (301427/1000000)⟩, ⟨368, true, (115427/1000000)⟩, ⟨567, true, (52827/500000)⟩, ⟨78, false, (178597/250000)⟩, ⟨137, false, (548061/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨158, false, (404419836941/500000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨149, false, (450755391441/1000000000000)⟩, ⟨145, false, (248465764459/500000000000)⟩, ⟨139, false, (301895820609/500000000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨289, false, (875617/1000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨49, false, (414388833467/500000000000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (251534235541/500000000000)⟩, ⟨345, true, (69309/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1127732906163/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 22, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 39, 41, 43, 44, 45, 49, 53, 54, 62, 65, 67, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 8, [75, 26, 1, 39, 44], ⟨389, true, (238437/1000000)⟩⟩, ⟨.polynomial 11, [81, 25, 23, 26, 55], ⟨148, true, (73069/250000)⟩⟩, ⟨.polynomial 86, [88, 74, 6, 79, 53], ⟨45, true, (16667/62500)⟩⟩, ⟨.polynomial 67, [24, 23, 7, 77, 54], ⟨16, true, (105919/500000)⟩⟩, ⟨.polynomial 14, [25, 72, 8, 12, 55], ⟨17, true, (216757/1000000)⟩⟩, ⟨.polynomial 92, [8, 74, 23, 38, 19], ⟨279, true, (185931/1000000)⟩⟩, ⟨.polynomial 93, [24, 71, 8, 75, 22], ⟨478, true, (35837/200000)⟩⟩, ⟨.polynomial 87, [15, 76, 40, 77, 21], ⟨179, true, (13047/125000)⟩⟩]
def state57 : List Endpoint := [⟨179, true, (13047/125000)⟩, ⟨478, true, (35837/200000)⟩, ⟨279, true, (185931/1000000)⟩, ⟨17, true, (216757/1000000)⟩, ⟨16, true, (105919/500000)⟩, ⟨45, true, (16667/62500)⟩, ⟨148, true, (73069/250000)⟩, ⟨389, true, (238437/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 98, [82, 37, 81, 12, 34, 43, 69], ⟨169, true, (170531/1000000)⟩⟩, ⟨.polynomial 18, [86, 4, 81, 21, 85, 93, 60], ⟨47, true, (58343/250000)⟩⟩, ⟨.polynomial 68, [16, 46, 14, 27, 31, 88, 71], ⟨126, true, (103573/500000)⟩⟩, ⟨.polynomial 94, [42, 85, 90, 32, 96, 43, 55], ⟨26, true, (127143/1000000)⟩⟩, ⟨.polynomial 70, [9, 86, 46, 33, 97, 18, 56], ⟨56, true, (6663/31250)⟩⟩, ⟨.polynomial 72, [98, 39, 28, 34, 43, 87, 57], ⟨69, true, (155019/500000)⟩⟩, ⟨.polynomial 101, [93, 53, 33, 46, 36, 88, 58], ⟨268, true, (127993/1000000)⟩⟩, ⟨.polynomial 99, [20, 88, 39, 15, 45, 55, 70], ⟨346, true, (84733/500000)⟩⟩]
def state58 : List Endpoint := [⟨346, true, (84733/500000)⟩, ⟨268, true, (127993/1000000)⟩, ⟨69, true, (155019/500000)⟩, ⟨56, true, (6663/31250)⟩, ⟨26, true, (127143/1000000)⟩, ⟨126, true, (103573/500000)⟩, ⟨47, true, (58343/250000)⟩, ⟨169, true, (170531/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 96, [21, 83, 40, 100, 44, 87, 75], ⟨578, true, (74719/500000)⟩⟩, ⟨.polynomial 78, [15, 90, 56, 32, 92, 8, 61], ⟨689, true, (10461/50000)⟩⟩, ⟨.polynomial 32, [104, 10, 22, 51, 39, 85, 69], ⟨79, true, (91363/500000)⟩⟩, ⟨.polynomial 33, [25, 84, 58, 86, 57, 11, 65], ⟨379, true, (136939/1000000)⟩⟩, ⟨.polynomial 102, [47, 2, 98, 44, 99, 43, 72], ⟨456, true, (38847/250000)⟩⟩, ⟨.polynomial 100, [109, 84, 42], ⟨123, true, (276203/1000000)⟩⟩, ⟨.polynomial 97, [10, 107, 101], ⟨24, true, (313143/1000000)⟩⟩, ⟨.polynomial 79, [23, 108, 7], ⟨34, true, (208417/500000)⟩⟩]
def state59 : List Endpoint := [⟨34, true, (208417/500000)⟩, ⟨24, true, (313143/1000000)⟩, ⟨123, true, (276203/1000000)⟩, ⟨456, true, (38847/250000)⟩, ⟨379, true, (136939/1000000)⟩, ⟨79, true, (91363/500000)⟩, ⟨689, true, (10461/50000)⟩, ⟨578, true, (74719/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 35, [14, 5, 93], ⟨49, true, (254549/500000)⟩⟩, ⟨.polynomial 36, [109, 20, 93], ⟨15, true, (402757/1000000)⟩⟩, ⟨.polynomial 37, [110, 7, 93], ⟨59, true, (184363/500000)⟩⟩, ⟨.polynomial 81, [23, 109, 93], ⟨18, true, (198919/500000)⟩⟩, ⟨.polynomial 82, [110, 14, 10], ⟨89, true, (306129/500000)⟩⟩, ⟨.polynomial 39, [108, 107, 8], ⟨245, true, (85347/250000)⟩⟩, ⟨.polynomial 42, [67, 10, 97], ⟨359, true, (424007/1000000)⟩⟩, ⟨.polynomial 43, [105, 104, 22], ⟨139, true, (356531/1000000)⟩⟩]
def state60 : List Endpoint := [⟨139, true, (356531/1000000)⟩, ⟨359, true, (424007/1000000)⟩, ⟨245, true, (85347/250000)⟩, ⟨89, true, (306129/500000)⟩, ⟨18, true, (198919/500000)⟩, ⟨59, true, (184363/500000)⟩, ⟨15, true, (402757/1000000)⟩, ⟨49, true, (254549/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 89, [102, 101, 24], ⟨149, true, (36297/125000)⟩⟩, ⟨.polynomial 45, [26, 102, 98], ⟨489, true, (73037/200000)⟩⟩, ⟨.polynomial 46, [17, 101, 99], ⟨589, true, (167719/500000)⟩⟩, ⟨.polynomial 83, [40, 99], ⟨248, true, (88877/500000)⟩⟩, ⟨.polynomial 50, [10], ⟨13, true, (402757/1000000)⟩⟩, ⟨.polynomial 52, [43], ⟨345, false, (279747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [100, 22, 123, 38, 12, 44, 110], ⟨156, true, (181243/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [99, 112, 25, 39, 44, 114, 5], ⟨468, true, (87987/500000)⟩⟩]
def state61 : List Endpoint := [⟨468, true, (87987/500000)⟩, ⟨156, true, (181243/500000)⟩, ⟨345, false, (279747/1000000)⟩, ⟨13, true, (402757/1000000)⟩, ⟨248, true, (88877/500000)⟩, ⟨589, true, (167719/500000)⟩, ⟨489, true, (73037/200000)⟩, ⟨149, true, (36297/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨468, true, (87987/500000)⟩, ⟨156, true, (181243/500000)⟩, ⟨345, false, (279747/1000000)⟩, ⟨13, true, (402757/1000000)⟩, ⟨248, true, (88877/500000)⟩, ⟨589, true, (167719/500000)⟩, ⟨489, true, (73037/200000)⟩, ⟨149, true, (36297/125000)⟩, ⟨139, true, (356531/1000000)⟩, ⟨359, true, (424007/1000000)⟩, ⟨245, true, (85347/250000)⟩, ⟨89, true, (306129/500000)⟩, ⟨18, true, (198919/500000)⟩, ⟨59, true, (184363/500000)⟩, ⟨15, true, (402757/1000000)⟩, ⟨49, true, (254549/500000)⟩, ⟨34, true, (208417/500000)⟩, ⟨24, true, (313143/1000000)⟩, ⟨123, true, (276203/1000000)⟩, ⟨456, true, (38847/250000)⟩, ⟨379, true, (136939/1000000)⟩, ⟨79, true, (91363/500000)⟩, ⟨578, true, (74719/500000)⟩, ⟨268, true, (127993/1000000)⟩, ⟨69, true, (155019/500000)⟩, ⟨56, true, (6663/31250)⟩, ⟨26, true, (127143/1000000)⟩, ⟨126, true, (103573/500000)⟩, ⟨169, true, (170531/1000000)⟩, ⟨179, true, (13047/125000)⟩, ⟨279, true, (185931/1000000)⟩, ⟨17, true, (216757/1000000)⟩, ⟨16, true, (105919/500000)⟩, ⟨389, true, (238437/1000000)⟩, ⟨36, true, (2412/15625)⟩, ⟨237, true, (347559/1000000)⟩, ⟨48, true, (90247/250000)⟩, ⟨135, true, (720253/1000000)⟩, ⟨249, true, (726051/1000000)⟩, ⟨137, true, (371733/1000000)⟩, ⟨378, true, (165861/1000000)⟩, ⟨78, true, (16731/40000)⟩, ⟨67, true, (161611/1000000)⟩, ⟨356, true, (35247/200000)⟩, ⟨357, true, (48517/250000)⟩, ⟨358, true, (30171/200000)⟩, ⟨138, true, (301427/1000000)⟩, ⟨368, true, (115427/1000000)⟩, ⟨567, true, (52827/500000)⟩, ⟨78, false, (178597/250000)⟩, ⟨137, false, (548061/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨158, false, (404419836941/500000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨149, false, (450755391441/1000000000000)⟩, ⟨145, false, (248465764459/500000000000)⟩, ⟨139, false, (301895820609/500000000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨289, false, (875617/1000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨49, false, (414388833467/500000000000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (251534235541/500000000000)⟩, ⟨345, true, (69309/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1127732906163/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 39, 40, 43, 45, 46, 47, 48, 49, 50, 51, 53, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [67, 80, 24, 34, 41, 40, 72], ⟨678, true, (158497/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [66, 76, 32, 92, 27, 86, 28], ⟨267, true, (57207/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [67, 77, 33, 93, 18, 86, 85], ⟨347, true, (9257/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [67, 77, 24, 94, 20, 13, 41], ⟨247, true, (23799/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [67, 77, 93, 36, 25, 33, 76], ⟨679, true, (13197/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [54, 4, 94, 47, 100, 40, 93], ⟨236, true, (63069/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [67, 82, 36, 2, 67], ⟨279, false, (401833/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [67, 80, 30, 34, 45, 14, 13], ⟨469, true, (35887/100000)⟩⟩]
def state62 : List Endpoint := [⟨469, true, (35887/100000)⟩, ⟨279, false, (401833/1000000)⟩, ⟨236, true, (63069/500000)⟩, ⟨679, true, (13197/125000)⟩, ⟨247, true, (23799/62500)⟩, ⟨347, true, (9257/40000)⟩, ⟨267, true, (57207/500000)⟩, ⟨678, true, (158497/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [66, 9, 89, 51, 11, 22], ⟨16, true, (212971/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [67, 84, 48, 53, 12, 23], ⟨17, true, (43459/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [68, 85, 49, 54, 12, 61], ⟨347, false, (113183/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [68, 39, 91, 92, 48, 20], ⟨356, true, (88123/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [68, 87, 89, 90, 28, 105, 15], ⟨37, true, (111681/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [68, 42, 89, 90, 105, 4, 37], ⟨67, true, (162531/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [69, 43, 90, 91, 50, 26, 25], ⟨78, true, (420433/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [70, 44, 91, 92, 97, 61, 48], ⟨378, true, (166009/1000000)⟩⟩]
def state63 : List Endpoint := [⟨378, true, (166009/1000000)⟩, ⟨78, true, (420433/1000000)⟩, ⟨67, true, (162531/1000000)⟩, ⟨37, true, (111681/250000)⟩, ⟨356, true, (88123/500000)⟩, ⟨347, false, (113183/250000)⟩, ⟨17, true, (43459/200000)⟩, ⟨16, true, (212971/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [68, 88, 90, 38, 53, 62, 24], ⟨137, true, (93063/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [69, 89, 91, 39, 5, 64, 97], ⟨367, true, (107751/1000000)⟩⟩, ⟨.polynomial 54, [16, 13], ⟨249, true, (18171/25000)⟩⟩, ⟨.polynomial 55, [1, 67], ⟨135, true, (144051/200000)⟩⟩, ⟨.polynomial 57, [112, 109, 20], ⟨48, true, (180987/500000)⟩⟩, ⟨.polynomial 58, [112, 11, 96], ⟨15, true, (80659/200000)⟩⟩, ⟨.polynomial 84, [16, 20, 4], ⟨237, true, (348303/1000000)⟩⟩, ⟨.polynomial 90, [21, 46, 22], ⟨278, true, (50113/125000)⟩⟩]
def state64 : List Endpoint := [⟨278, true, (50113/125000)⟩, ⟨237, true, (348303/1000000)⟩, ⟨15, true, (80659/200000)⟩, ⟨48, true, (180987/500000)⟩, ⟨135, true, (144051/200000)⟩, ⟨249, true, (18171/25000)⟩, ⟨367, true, (107751/1000000)⟩, ⟨137, true, (93063/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨278, true, (50113/125000)⟩, ⟨237, true, (348303/1000000)⟩, ⟨15, true, (80659/200000)⟩, ⟨48, true, (180987/500000)⟩, ⟨135, true, (144051/200000)⟩, ⟨249, true, (18171/25000)⟩, ⟨367, true, (107751/1000000)⟩, ⟨137, true, (93063/250000)⟩, ⟨378, true, (166009/1000000)⟩, ⟨78, true, (420433/1000000)⟩, ⟨67, true, (162531/1000000)⟩, ⟨37, true, (111681/250000)⟩, ⟨356, true, (88123/500000)⟩, ⟨347, false, (113183/250000)⟩, ⟨469, true, (35887/100000)⟩, ⟨279, false, (401833/1000000)⟩, ⟨236, true, (63069/500000)⟩, ⟨247, true, (23799/62500)⟩, ⟨347, true, (9257/40000)⟩, ⟨468, true, (87987/500000)⟩, ⟨156, true, (181243/500000)⟩, ⟨13, true, (402757/1000000)⟩, ⟨248, true, (88877/500000)⟩, ⟨589, true, (167719/500000)⟩, ⟨489, true, (73037/200000)⟩, ⟨149, true, (36297/125000)⟩, ⟨139, true, (356531/1000000)⟩, ⟨245, true, (85347/250000)⟩, ⟨89, true, (306129/500000)⟩, ⟨59, true, (184363/500000)⟩, ⟨49, true, (254549/500000)⟩, ⟨24, true, (313143/1000000)⟩, ⟨123, true, (276203/1000000)⟩, ⟨456, true, (38847/250000)⟩, ⟨379, true, (136939/1000000)⟩, ⟨56, true, (6663/31250)⟩, ⟨26, true, (127143/1000000)⟩, ⟨357, true, (48517/250000)⟩, ⟨358, true, (30171/200000)⟩, ⟨138, true, (301427/1000000)⟩, ⟨368, true, (115427/1000000)⟩, ⟨567, true, (52827/500000)⟩, ⟨78, false, (178597/250000)⟩, ⟨137, false, (548061/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨158, false, (404419836941/500000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨149, false, (450755391441/1000000000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨289, false, (875617/1000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨49, false, (414388833467/500000000000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (251534235541/500000000000)⟩, ⟨345, true, (69309/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1127732906163/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 24, 25, 27, 28, 29, 30, 31, 32, 34, 35, 37, 39, 41, 42, 43, 44, 49, 50, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 1, [18, 34, 67], ⟨349, true, (115341/250000)⟩⟩, ⟨.polynomial 91, [22, 7, 12, 73, 44], ⟨36, true, (154987/1000000)⟩⟩, ⟨.polynomial 8, [75, 28, 1, 41, 46], ⟨389, true, (238869/1000000)⟩⟩, ⟨.polynomial 11, [81, 27, 25, 28, 55], ⟨148, true, (294113/1000000)⟩⟩, ⟨.polynomial 86, [88, 74, 6, 79, 53], ⟨45, true, (33361/125000)⟩⟩, ⟨.polynomial 67, [26, 25, 7, 77, 54], ⟨16, true, (21303/100000)⟩⟩, ⟨.polynomial 14, [27, 72, 8, 13, 55], ⟨17, true, (21777/100000)⟩⟩, ⟨.polynomial 92, [8, 74, 24, 41, 20], ⟨279, true, (46681/250000)⟩⟩]
def state65 : List Endpoint := [⟨279, true, (46681/250000)⟩, ⟨17, true, (21777/100000)⟩, ⟨16, true, (21303/100000)⟩, ⟨45, true, (33361/125000)⟩, ⟨148, true, (294113/1000000)⟩, ⟨389, true, (238869/1000000)⟩, ⟨36, true, (154987/1000000)⟩, ⟨349, true, (115341/250000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 93, [25, 71, 8, 75, 23], ⟨478, true, (180913/1000000)⟩⟩, ⟨.polynomial 87, [16, 76, 43, 77, 22], ⟨179, true, (104597/1000000)⟩⟩, ⟨.polynomial 98, [82, 39, 81, 12, 36, 45, 69], ⟨169, true, (171603/1000000)⟩⟩, ⟨.polynomial 18, [86, 4, 81, 22, 85, 93, 60], ⟨47, true, (58513/250000)⟩⟩, ⟨.polynomial 68, [16, 48, 14, 28, 33, 88, 71], ⟨126, true, (208853/1000000)⟩⟩, ⟨.polynomial 94, [44, 85, 90, 34, 96, 45, 57], ⟨26, true, (3999/31250)⟩⟩, ⟨.polynomial 70, [9, 86, 47, 35, 97, 18, 58], ⟨56, true, (21413/100000)⟩⟩, ⟨.polynomial 72, [98, 41, 29, 36, 45, 87, 59], ⟨69, true, (312123/1000000)⟩⟩]
def state66 : List Endpoint := [⟨69, true, (312123/1000000)⟩, ⟨56, true, (21413/100000)⟩, ⟨26, true, (3999/31250)⟩, ⟨126, true, (208853/1000000)⟩, ⟨47, true, (58513/250000)⟩, ⟨169, true, (171603/1000000)⟩, ⟨179, true, (104597/1000000)⟩, ⟨478, true, (180913/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 101, [93, 55, 35, 48, 38, 88, 60], ⟨268, true, (129221/1000000)⟩⟩, ⟨.polynomial 99, [20, 88, 41, 15, 47, 57, 70], ⟨346, true, (85273/500000)⟩⟩, ⟨.polynomial 95, [39, 32, 44, 101, 99, 0, 76], ⟨146, true, (2999/12500)⟩⟩, ⟨.polynomial 96, [22, 84, 43, 101, 47, 88, 76], ⟨578, true, (1503/10000)⟩⟩, ⟨.polynomial 78, [16, 91, 59, 34, 93, 9, 64], ⟨689, true, (210103/1000000)⟩⟩, ⟨.polynomial 32, [105, 11, 23, 55, 42, 86, 70], ⟨79, true, (183323/1000000)⟩⟩, ⟨.polynomial 33, [26, 85, 61, 87, 60, 12, 68], ⟨379, true, (6849/50000)⟩⟩, ⟨.polynomial 102, [50, 2, 99, 47, 100, 46, 73], ⟨456, true, (156329/1000000)⟩⟩]
def state67 : List Endpoint := [⟨456, true, (156329/1000000)⟩, ⟨379, true, (6849/50000)⟩, ⟨79, true, (183323/1000000)⟩, ⟨689, true, (210103/1000000)⟩, ⟨578, true, (1503/10000)⟩, ⟨146, true, (2999/12500)⟩, ⟨346, true, (85273/500000)⟩, ⟨268, true, (129221/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨456, true, (156329/1000000)⟩, ⟨379, true, (6849/50000)⟩, ⟨79, true, (183323/1000000)⟩, ⟨689, true, (210103/1000000)⟩, ⟨578, true, (1503/10000)⟩, ⟨146, true, (2999/12500)⟩, ⟨346, true, (85273/500000)⟩, ⟨268, true, (129221/1000000)⟩, ⟨69, true, (312123/1000000)⟩, ⟨56, true, (21413/100000)⟩, ⟨26, true, (3999/31250)⟩, ⟨126, true, (208853/1000000)⟩, ⟨47, true, (58513/250000)⟩, ⟨169, true, (171603/1000000)⟩, ⟨179, true, (104597/1000000)⟩, ⟨478, true, (180913/1000000)⟩, ⟨279, true, (46681/250000)⟩, ⟨17, true, (21777/100000)⟩, ⟨16, true, (21303/100000)⟩, ⟨389, true, (238869/1000000)⟩, ⟨36, true, (154987/1000000)⟩, ⟨237, true, (348303/1000000)⟩, ⟨48, true, (180987/500000)⟩, ⟨135, true, (144051/200000)⟩, ⟨249, true, (18171/25000)⟩, ⟨137, true, (93063/250000)⟩, ⟨378, true, (166009/1000000)⟩, ⟨78, true, (420433/1000000)⟩, ⟨67, true, (162531/1000000)⟩, ⟨356, true, (88123/500000)⟩, ⟨13, true, (402757/1000000)⟩, ⟨357, true, (48517/250000)⟩, ⟨138, true, (301427/1000000)⟩, ⟨368, true, (115427/1000000)⟩, ⟨567, true, (52827/500000)⟩, ⟨78, false, (178597/250000)⟩, ⟨137, false, (548061/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨158, false, (404419836941/500000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨149, false, (450755391441/1000000000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨289, false, (875617/1000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨49, false, (414388833467/500000000000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (69309/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1127732906163/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 25, 27, 28, 29, 31, 32, 33, 34, 36, 45, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 100, [78, 54, 30], ⟨123, true, (138983/500000)⟩⟩, ⟨.polynomial 97, [11, 76, 70], ⟨24, true, (19623/62500)⟩⟩, ⟨.polynomial 79, [22, 77, 8], ⟨34, true, (418533/1000000)⟩⟩, ⟨.polynomial 35, [15, 5, 63], ⟨49, true, (4083/8000)⟩⟩, ⟨.polynomial 36, [78, 21, 63], ⟨15, true, (40377/100000)⟩⟩, ⟨.polynomial 37, [79, 7, 63], ⟨59, true, (369323/1000000)⟩⟩, ⟨.polynomial 81, [24, 78, 63], ⟨18, true, (39903/100000)⟩⟩, ⟨.polynomial 82, [79, 15, 10], ⟨89, true, (307613/500000)⟩⟩]
def state68 : List Endpoint := [⟨89, true, (307613/500000)⟩, ⟨18, true, (39903/100000)⟩, ⟨59, true, (369323/1000000)⟩, ⟨15, true, (40377/100000)⟩, ⟨49, true, (4083/8000)⟩, ⟨34, true, (418533/1000000)⟩, ⟨24, true, (19623/62500)⟩, ⟨123, true, (138983/500000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 39, [77, 76, 8], ⟨245, true, (342329/1000000)⟩⟩, ⟨.polynomial 103, [15, 74, 14], ⟨134, true, (251733/500000)⟩⟩, ⟨.polynomial 43, [75, 74, 23], ⟨139, true, (357603/1000000)⟩⟩, ⟨.polynomial 89, [72, 71, 25], ⟨149, true, (290597/1000000)⟩⟩, ⟨.polynomial 45, [27, 72, 68], ⟨489, true, (366913/1000000)⟩⟩, ⟨.polynomial 46, [17, 71, 69], ⟨589, true, (3363/10000)⟩⟩, ⟨.polynomial 83, [36, 69], ⟨248, true, (178239/1000000)⟩⟩, ⟨.polynomial 50, [10], ⟨13, true, (40377/100000)⟩⟩]
def state69 : List Endpoint := [⟨13, true, (40377/100000)⟩, ⟨248, true, (178239/1000000)⟩, ⟨589, true, (3363/10000)⟩, ⟨489, true, (366913/1000000)⟩, ⟨149, true, (290597/1000000)⟩, ⟨139, true, (357603/1000000)⟩, ⟨134, true, (251733/500000)⟩, ⟨245, true, (342329/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 51, [6], ⟨145, false, (248267/500000)⟩⟩, ⟨.polynomial 52, [40], ⟨345, false, (55949/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [71, 24, 93, 38, 13, 41, 81], ⟨156, true, (362899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [70, 83, 27, 39, 41, 85, 6], ⟨468, true, (44157/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [71, 84, 28, 40, 47, 46, 76], ⟨678, true, (9937/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [70, 80, 38, 95, 31, 89, 32], ⟨267, true, (5739/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [70, 80, 24, 96, 20, 13, 46], ⟨247, true, (381663/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [70, 80, 95, 41, 25, 37, 79], ⟨679, true, (52839/500000)⟩⟩]
def state70 : List Endpoint := [⟨679, true, (52839/500000)⟩, ⟨247, true, (381663/1000000)⟩, ⟨267, true, (5739/50000)⟩, ⟨678, true, (9937/62500)⟩, ⟨468, true, (44157/250000)⟩, ⟨156, true, (362899/1000000)⟩, ⟨345, false, (55949/200000)⟩, ⟨145, false, (248267/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [59, 3, 96, 52, 102, 45, 95], ⟨236, true, (25247/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [70, 85, 41, 2, 70], ⟨279, false, (200477/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [70, 83, 33, 37, 50, 14, 13], ⟨469, true, (359697/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,1, true⟩, [69, 8, 92, 56, 11, 22], ⟨16, true, (213701/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [70, 87, 53, 59, 12, 23], ⟨17, true, (43617/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [71, 88, 54, 60, 11, 66], ⟨347, false, (226233/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [13, 89, 91, 92, 27, 106, 14], ⟨37, true, (447711/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [72, 45, 91, 92, 106, 3, 39], ⟨67, true, (20389/125000)⟩⟩]
def state71 : List Endpoint := [⟨67, true, (20389/125000)⟩, ⟨37, true, (447711/1000000)⟩, ⟨347, false, (226233/500000)⟩, ⟨17, true, (43617/200000)⟩, ⟨16, true, (213701/1000000)⟩, ⟨469, true, (359697/1000000)⟩, ⟨279, false, (200477/500000)⟩, ⟨236, true, (25247/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [73, 46, 92, 93, 54, 25, 24], ⟨78, true, (42187/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [74, 47, 93, 94, 99, 65, 52], ⟨378, true, (83049/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [74, 90, 94, 49, 40, 67, 98], ⟨367, true, (53901/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [73, 91, 93, 39, 58, 67, 24], ⟨137, true, (186283/500000)⟩⟩, ⟨.polynomial 54, [14, 12], ⟨249, true, (181827/250000)⟩⟩, ⟨.polynomial 55, [2, 71], ⟨135, true, (360153/500000)⟩⟩, ⟨.polynomial 57, [113, 110, 18], ⟨48, true, (90657/250000)⟩⟩, ⟨.polynomial 58, [113, 10, 98], ⟨15, true, (80817/200000)⟩⟩]
def state72 : List Endpoint := [⟨15, true, (80817/200000)⟩, ⟨48, true, (90657/250000)⟩, ⟨135, true, (360153/500000)⟩, ⟨249, true, (181827/250000)⟩, ⟨137, true, (186283/500000)⟩, ⟨367, true, (53901/500000)⟩, ⟨378, true, (83049/500000)⟩, ⟨78, true, (42187/100000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨15, true, (80817/200000)⟩, ⟨48, true, (90657/250000)⟩, ⟨135, true, (360153/500000)⟩, ⟨249, true, (181827/250000)⟩, ⟨137, true, (186283/500000)⟩, ⟨367, true, (53901/500000)⟩, ⟨378, true, (83049/500000)⟩, ⟨78, true, (42187/100000)⟩, ⟨67, true, (20389/125000)⟩, ⟨37, true, (447711/1000000)⟩, ⟨347, false, (226233/500000)⟩, ⟨469, true, (359697/1000000)⟩, ⟨279, false, (200477/500000)⟩, ⟨236, true, (25247/200000)⟩, ⟨247, true, (381663/1000000)⟩, ⟨267, true, (5739/50000)⟩, ⟨678, true, (9937/62500)⟩, ⟨468, true, (44157/250000)⟩, ⟨156, true, (362899/1000000)⟩, ⟨13, true, (40377/100000)⟩, ⟨248, true, (178239/1000000)⟩, ⟨589, true, (3363/10000)⟩, ⟨489, true, (366913/1000000)⟩, ⟨149, true, (290597/1000000)⟩, ⟨139, true, (357603/1000000)⟩, ⟨134, true, (251733/500000)⟩, ⟨245, true, (342329/1000000)⟩, ⟨89, true, (307613/500000)⟩, ⟨59, true, (369323/1000000)⟩, ⟨49, true, (4083/8000)⟩, ⟨24, true, (19623/62500)⟩, ⟨123, true, (138983/500000)⟩, ⟨379, true, (6849/50000)⟩, ⟨268, true, (129221/1000000)⟩, ⟨56, true, (21413/100000)⟩, ⟨26, true, (3999/31250)⟩, ⟨138, true, (301427/1000000)⟩, ⟨368, true, (115427/1000000)⟩, ⟨78, false, (178597/250000)⟩, ⟨137, false, (548061/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨158, false, (404419836941/500000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨289, false, (875617/1000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨49, false, (414388833467/500000000000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (69309/500000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1127732906163/2000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 38, 39, 41, 47, 49, 50, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 84, [13, 15, 5], ⟨237, true, (348817/1000000)⟩⟩, ⟨.polynomial 90, [16, 34, 17], ⟨278, true, (402993/1000000)⟩⟩, ⟨.polynomial 91, [21, 7, 11, 69, 41], ⟨36, true, (2428/15625)⟩⟩, ⟨.polynomial 6, [72, 39, 71, 5, 43], ⟨358, true, (75431/500000)⟩⟩, ⟨.polynomial 11, [76, 26, 24, 27, 51], ⟨148, true, (36929/125000)⟩⟩, ⟨.polynomial 12, [83, 66, 81, 7, 56], ⟨357, true, (48519/250000)⟩⟩, ⟨.polynomial 67, [25, 24, 6, 73, 50], ⟨16, true, (42747/200000)⟩⟩, ⟨.polynomial 14, [26, 68, 7, 11, 51], ⟨17, true, (3412/15625)⟩⟩]
def state73 : List Endpoint := [⟨17, true, (3412/15625)⟩, ⟨16, true, (42747/200000)⟩, ⟨357, true, (48519/250000)⟩, ⟨148, true, (36929/125000)⟩, ⟨358, true, (75431/500000)⟩, ⟨36, true, (2428/15625)⟩, ⟨278, true, (402993/1000000)⟩, ⟨237, true, (348817/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 92, [7, 70, 22, 40, 18], ⟨279, true, (4681/25000)⟩⟩, ⟨.polynomial 93, [23, 67, 7, 71, 21], ⟨478, true, (90999/500000)⟩⟩, ⟨.polynomial 87, [14, 72, 42, 73, 20], ⟨179, true, (26183/250000)⟩⟩, ⟨.polynomial 98, [78, 39, 77, 11, 35, 45, 65], ⟨169, true, (172397/1000000)⟩⟩, ⟨.polynomial 18, [81, 4, 77, 21, 37, 88, 56], ⟨47, true, (23451/100000)⟩⟩, ⟨.polynomial 68, [15, 48, 13, 26, 32, 83, 67], ⟨126, true, (209821/1000000)⟩⟩, ⟨.polynomial 94, [44, 81, 85, 33, 91, 45, 54], ⟨26, true, (128433/1000000)⟩⟩, ⟨.polynomial 72, [92, 39, 26, 34, 44, 82, 55], ⟨69, true, (313393/1000000)⟩⟩]
def state74 : List Endpoint := [⟨69, true, (313393/1000000)⟩, ⟨26, true, (128433/1000000)⟩, ⟨126, true, (209821/1000000)⟩, ⟨47, true, (23451/100000)⟩, ⟨169, true, (172397/1000000)⟩, ⟨179, true, (26183/250000)⟩, ⟨478, true, (90999/500000)⟩, ⟨279, true, (4681/25000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 101, [87, 52, 33, 47, 36, 83, 56], ⟨268, true, (64983/500000)⟩⟩, ⟨.polynomial 99, [18, 83, 39, 14, 46, 54, 65], ⟨346, true, (171261/1000000)⟩⟩, ⟨.polynomial 95, [37, 29, 42, 95, 93, 0, 71], ⟨146, true, (240991/1000000)⟩⟩, ⟨.polynomial 96, [20, 79, 41, 95, 46, 83, 71], ⟨578, true, (1509/10000)⟩⟩, ⟨.polynomial 78, [15, 86, 56, 31, 88, 8, 60], ⟨689, true, (210721/1000000)⟩⟩, ⟨.polynomial 32, [99, 10, 21, 53, 40, 81, 65], ⟨79, true, (7347/40000)⟩⟩, ⟨.polynomial 33, [24, 80, 58, 82, 18, 11, 64], ⟨379, true, (34253/250000)⟩⟩, ⟨.polynomial 102, [49, 2, 93, 45, 94, 44, 68], ⟨456, true, (157071/1000000)⟩⟩]
def state75 : List Endpoint := [⟨456, true, (157071/1000000)⟩, ⟨379, true, (34253/250000)⟩, ⟨79, true, (7347/40000)⟩, ⟨689, true, (210721/1000000)⟩, ⟨578, true, (1509/10000)⟩, ⟨146, true, (240991/1000000)⟩, ⟨346, true, (171261/1000000)⟩, ⟨268, true, (64983/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨456, true, (157071/1000000)⟩, ⟨379, true, (34253/250000)⟩, ⟨79, true, (7347/40000)⟩, ⟨578, true, (1509/10000)⟩, ⟨146, true, (240991/1000000)⟩, ⟨346, true, (171261/1000000)⟩, ⟨268, true, (64983/500000)⟩, ⟨69, true, (313393/1000000)⟩, ⟨26, true, (128433/1000000)⟩, ⟨126, true, (209821/1000000)⟩, ⟨47, true, (23451/100000)⟩, ⟨169, true, (172397/1000000)⟩, ⟨179, true, (26183/250000)⟩, ⟨478, true, (90999/500000)⟩, ⟨279, true, (4681/25000)⟩, ⟨17, true, (3412/15625)⟩, ⟨16, true, (42747/200000)⟩, ⟨357, true, (48519/250000)⟩, ⟨36, true, (2428/15625)⟩, ⟨237, true, (348817/1000000)⟩, ⟨48, true, (90657/250000)⟩, ⟨135, true, (360153/500000)⟩, ⟨249, true, (181827/250000)⟩, ⟨137, true, (186283/500000)⟩, ⟨378, true, (83049/500000)⟩, ⟨78, true, (42187/100000)⟩, ⟨67, true, (20389/125000)⟩, ⟨13, true, (40377/100000)⟩, ⟨138, true, (301427/1000000)⟩, ⟨368, true, (115427/1000000)⟩, ⟨78, false, (178597/250000)⟩, ⟨137, false, (548061/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨249, false, (875617/1000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨18, false, (373817/500000)⟩, ⟨59, false, (644002255183/1000000000000)⟩, ⟨15, false, (160999617547/250000000000)⟩, ⟨39, false, (806748167941/1000000000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨34, false, (185686673601/250000000000)⟩, ⟨12, false, (217790643821/1000000000000)⟩, ⟨24, false, (519264556743/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 23, 25, 26, 27, 28, 30, 31, 32, 43, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 100, [67, 45, 27], ⟨123, true, (278979/1000000)⟩⟩, ⟨.polynomial 97, [9, 65, 60], ⟨24, true, (314433/1000000)⟩⟩, ⟨.polynomial 79, [20, 66, 7], ⟨34, true, (419653/1000000)⟩⟩, ⟨.polynomial 35, [13, 5, 54], ⟨49, true, (102237/200000)⟩⟩, ⟨.polynomial 36, [67, 19, 54], ⟨15, true, (25273/62500)⟩⟩, ⟨.polynomial 39, [64, 63, 5], ⟨245, true, (343071/1000000)⟩⟩, ⟨.polynomial 103, [11, 62, 10], ⟨134, true, (126313/250000)⟩⟩, ⟨.polynomial 43, [63, 62, 18], ⟨139, true, (358397/1000000)⟩⟩]
def state76 : List Endpoint := [⟨139, true, (358397/1000000)⟩, ⟨134, true, (126313/250000)⟩, ⟨245, true, (343071/1000000)⟩, ⟨15, true, (25273/62500)⟩, ⟨49, true, (102237/200000)⟩, ⟨34, true, (419653/1000000)⟩, ⟨24, true, (314433/1000000)⟩, ⟨123, true, (278979/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 89, [60, 59, 20], ⟨149, true, (72683/250000)⟩⟩, ⟨.polynomial 45, [22, 60, 56], ⟨489, true, (183999/500000)⟩⟩, ⟨.polynomial 83, [30, 56], ⟨248, true, (178561/1000000)⟩⟩, ⟨.polynomial 50, [6], ⟨13, true, (25273/62500)⟩⟩, ⟨.polynomial 51, [5], ⟨145, false, (123687/250000)⟩⟩, ⟨.polynomial 52, [34], ⟨345, false, (139847/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [58, 19, 78, 32, 77, 31, 67], ⟨567, true, (21131/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [57, 70, 22, 33, 35, 72, 5], ⟨468, true, (3541/20000)⟩⟩]
def state77 : List Endpoint := [⟨468, true, (3541/20000)⟩, ⟨567, true, (21131/200000)⟩, ⟨345, false, (139847/500000)⟩, ⟨145, false, (123687/250000)⟩, ⟨13, true, (25273/62500)⟩, ⟨248, true, (178561/1000000)⟩, ⟨489, true, (183999/500000)⟩, ⟨149, true, (72683/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [58, 71, 23, 34, 41, 40, 63], ⟨678, true, (159307/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [58, 67, 32, 80, 25, 75, 26], ⟨267, true, (114987/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [58, 67, 20, 81, 16, 12, 40], ⟨247, true, (382223/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [58, 67, 80, 35, 21, 31, 66], ⟨679, true, (52869/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [50, 3, 81, 46, 87, 39, 80], ⟨236, true, (63151/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [58, 72, 35, 2, 58], ⟨279, false, (200197/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [58, 70, 28, 31, 44, 13, 12], ⟨469, true, (360203/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [58, 73, 46, 40, 11, 18], ⟨17, true, (43711/200000)⟩⟩]
def state78 : List Endpoint := [⟨17, true, (43711/200000)⟩, ⟨469, true, (360203/1000000)⟩, ⟨279, false, (200197/500000)⟩, ⟨236, true, (63151/500000)⟩, ⟨679, true, (52869/500000)⟩, ⟨247, true, (382223/1000000)⟩, ⟨267, true, (114987/1000000)⟩, ⟨678, true, (159307/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨17, true, (43711/200000)⟩, ⟨469, true, (360203/1000000)⟩, ⟨279, false, (200197/500000)⟩, ⟨236, true, (63151/500000)⟩, ⟨679, true, (52869/500000)⟩, ⟨247, true, (382223/1000000)⟩, ⟨267, true, (114987/1000000)⟩, ⟨678, true, (159307/1000000)⟩, ⟨468, true, (3541/20000)⟩, ⟨567, true, (21131/200000)⟩, ⟨345, false, (139847/500000)⟩, ⟨145, false, (123687/250000)⟩, ⟨13, true, (25273/62500)⟩, ⟨248, true, (178561/1000000)⟩, ⟨489, true, (183999/500000)⟩, ⟨139, true, (358397/1000000)⟩, ⟨49, true, (102237/200000)⟩, ⟨34, true, (419653/1000000)⟩, ⟨123, true, (278979/1000000)⟩, ⟨379, true, (34253/250000)⟩, ⟨578, true, (1509/10000)⟩, ⟨346, true, (171261/1000000)⟩, ⟨268, true, (64983/500000)⟩, ⟨26, true, (128433/1000000)⟩, ⟨478, true, (90999/500000)⟩, ⟨357, true, (48519/250000)⟩, ⟨135, true, (360153/500000)⟩, ⟨137, true, (186283/500000)⟩, ⟨138, true, (301427/1000000)⟩, ⟨368, true, (115427/1000000)⟩, ⟨137, false, (548061/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (26648736937/40000000000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨135, false, (430691/500000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨35, false, (430691/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (9744/15625)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20, 21, 23, 25, 27, 29, 30, 32, 37, 41, 45, 47, 52, 53, 55, 56, 57, 58, 59, 60, 62, 67, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [34, 41, 27, 25, 10, 31], ⟨347, false, (452283/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [12, 42, 44, 45, 18, 57, 13], ⟨37, true, (224227/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [35, 40, 44, 26, 23, 31, 48], ⟨367, true, (26977/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [35, 41, 43, 23, 29, 31, 18], ⟨137, true, (372803/1000000)⟩⟩, ⟨.polynomial 54, [10, 8], ⟨249, true, (29103/40000)⟩⟩, ⟨.polynomial 55, [2, 14], ⟨135, true, (720413/1000000)⟩⟩, ⟨.polynomial 57, [61, 58, 14], ⟨48, true, (7261/20000)⟩⟩, ⟨.polynomial 58, [61, 7, 48], ⟨15, true, (80911/200000)⟩⟩]
def state79 : List Endpoint := [⟨15, true, (80911/200000)⟩, ⟨48, true, (7261/20000)⟩, ⟨135, true, (720413/1000000)⟩, ⟨249, true, (29103/40000)⟩, ⟨137, true, (372803/1000000)⟩, ⟨367, true, (26977/250000)⟩, ⟨37, true, (224227/500000)⟩, ⟨347, false, (452283/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 84, [11, 14, 5], ⟨237, true, (349197/1000000)⟩⟩, ⟨.polynomial 90, [15, 31, 16], ⟨278, true, (20213/50000)⟩⟩, ⟨.polynomial 91, [22, 7, 8, 57, 40], ⟨36, true, (155713/1000000)⟩⟩, ⟨.polynomial 14, [23, 52, 3, 7, 45], ⟨17, true, (218747/1000000)⟩⟩, ⟨.polynomial 92, [3, 54, 17, 31, 11], ⟨279, true, (187591/1000000)⟩⟩, ⟨.polynomial 93, [18, 51, 3, 55, 15], ⟨478, true, (182677/1000000)⟩⟩, ⟨.polynomial 87, [10, 56, 33, 57, 13], ⟨179, true, (104829/1000000)⟩⟩, ⟨.polynomial 68, [9, 38, 7, 18, 27, 64, 52], ⟨126, true, (210391/1000000)⟩⟩]
def state80 : List Endpoint := [⟨126, true, (210391/1000000)⟩, ⟨179, true, (104829/1000000)⟩, ⟨478, true, (182677/1000000)⟩, ⟨279, true, (187591/1000000)⟩, ⟨17, true, (218747/1000000)⟩, ⟨36, true, (155713/1000000)⟩, ⟨278, true, (20213/50000)⟩, ⟨237, true, (349197/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨126, true, (210391/1000000)⟩, ⟨179, true, (104829/1000000)⟩, ⟨478, true, (182677/1000000)⟩, ⟨279, true, (187591/1000000)⟩, ⟨17, true, (218747/1000000)⟩, ⟨36, true, (155713/1000000)⟩, ⟨48, true, (7261/20000)⟩, ⟨135, true, (720413/1000000)⟩, ⟨249, true, (29103/40000)⟩, ⟨469, true, (360203/1000000)⟩, ⟨468, true, (3541/20000)⟩, ⟨13, true, (25273/62500)⟩, ⟨248, true, (178561/1000000)⟩, ⟨489, true, (183999/500000)⟩, ⟨139, true, (358397/1000000)⟩, ⟨49, true, (102237/200000)⟩, ⟨123, true, (278979/1000000)⟩, ⟨138, true, (301427/1000000)⟩, ⟨368, true, (115427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨489, false, (125617384453/200000000000)⟩, ⟨128, false, (204447853519/250000000000)⟩, ⟨89, false, (873817/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 9, 10, 11, 17, 24, 28, 29, 30, 31, 32, 34, 44, 45, 47, 49, 51, 52, 54, 55, 57, 58, 59, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 73, 74] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 72, [37, 14, 9, 11, 15, 30, 19], ⟨69, true, (157091/500000)⟩⟩, ⟨.polynomial 101, [33, 18, 11, 17, 13, 31, 20], ⟨268, true, (130419/1000000)⟩⟩, ⟨.polynomial 99, [8, 31, 15, 7, 17, 20, 24], ⟨346, true, (171741/1000000)⟩⟩, ⟨.polynomial 36, [39, 7, 28], ⟨15, true, (404747/1000000)⟩⟩, ⟨.polynomial 89, [31, 30, 5], ⟨149, true, (290829/1000000)⟩⟩, ⟨.polynomial 45, [7, 31, 28], ⟨489, true, (368677/1000000)⟩⟩, ⟨.polynomial 50, [2], ⟨13, true, (404747/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [28, 31, 5, 7, 15, 2, 1], ⟨469, true, (360523/1000000)⟩⟩]
def state81 : List Endpoint := [⟨469, true, (360523/1000000)⟩, ⟨13, true, (404747/1000000)⟩, ⟨489, true, (368677/1000000)⟩, ⟨149, true, (290829/1000000)⟩, ⟨15, true, (404747/1000000)⟩, ⟨346, true, (171741/1000000)⟩, ⟨268, true, (130419/1000000)⟩, ⟨69, true, (157091/500000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [28, 31, 34, 10, 5, 26, 37], ⟨367, true, (107979/1000000)⟩⟩]
def state82 : List Endpoint := [⟨367, true, (107979/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-404747/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-7261/20000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-29103/40000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-720413/1000000),[])]
def factor6 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-368677/1000000),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((721/1000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-290829/1000000),[])]
def factor9 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-107979/1000000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-187591/1000000),[])]
def factor12 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-157091/500000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-360523/1000000),[])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (404747/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((404747/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (7261/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((7261/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (29103/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((29103/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (720413/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((720413/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (368677/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((368677/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (290829/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((290829/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (107979/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((107979/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (187591/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((187591/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (157091/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((157091/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (360523/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((360523/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((63131/500000),(100731/250000)), ((124563/1000000),(582613/2000000)), ((625161/1000000),(861093/1000000)), ((4893/10000),(795773/1000000)), ((625161/1000000),(861093/1000000)), ((298147/500000),(872867/1000000)), ((11651/31250),(671017/1000000)), ((109631/500000),(530267/1000000)), ((312137/1000000),(611997/1000000)), ((623801/1000000),(855239/1000000)), ((801457/1000000),1), ((63131/500000),(420973/1000000)), ((124563/1000000),(106693/250000)), ((42073/50000),1)]

def box0 : Box := [((126183/1000000),(403937/1000000)), ((124383/1000000),(582613/2000000)), ((9744/15625),(430691/500000)), ((489233/1000000),(398203/500000)), ((624881/1000000),(430691/500000)), ((596063/1000000),(873817/1000000)), ((371237/1000000),(335943/500000)), ((219183/1000000),(265907/500000)), ((311089/1000000),(30633/50000)), ((62257/100000),(855633/1000000)), ((399937/500000),1), ((126183/1000000),(421891/1000000)), ((124383/1000000),(53373/125000)), ((839731/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(403937/1000000)⟩, ⟨0,5,true,(596063/1000000)⟩, ⟨1,3,true,(489233/1000000)⟩, ⟨2,12,false,(53373/125000)⟩, ⟨3,10,true,(399937/500000)⟩, ⟨4,3,false,(398203/500000)⟩, ⟨5,4,true,(624881/1000000)⟩, ⟨6,11,false,(421891/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((126183/1000000),(403937/1000000)), ((124383/1000000),(582613/2000000)), ((9744/15625),(430691/500000)), ((489233/1000000),(796001/1000000)), ((624881/1000000),(430691/500000)), ((596063/1000000),(873059/1000000)), ((371237/1000000),(134283/200000)), ((219183/1000000),(265907/500000)), ((155987/500000),(76549/125000)), ((155903/250000),(855381/1000000)), ((399937/500000),1), ((126183/1000000),(421891/1000000)), ((124383/1000000),(53373/125000)), ((841277/1000000),1)]
def cutGroup1 : List Cut := [⟨7,3,false,(796001/1000000)⟩, ⟨8,5,false,(873059/1000000)⟩, ⟨8,13,true,(841277/1000000)⟩, ⟨9,9,false,(855381/1000000)⟩, ⟨10,6,false,(134283/200000)⟩, ⟨11,8,true,(155987/500000)⟩, ⟨12,9,true,(155903/250000)⟩, ⟨13,8,false,(76549/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((126249/1000000),(403937/1000000)), ((62259/500000),(582613/2000000)), ((624881/1000000),(861157/1000000)), ((489233/1000000),(796001/1000000)), ((624881/1000000),(861157/1000000)), ((596063/1000000),(873059/1000000)), ((372789/1000000),(134283/200000)), ((219183/1000000),(66299/125000)), ((155987/500000),(76549/125000)), ((155903/250000),(855381/1000000)), ((399937/500000),1), ((126183/1000000),(421891/1000000)), ((62259/500000),(53373/125000)), ((841277/1000000),1)]
def cutGroup2 : List Cut := [⟨14,6,true,(372789/1000000)⟩, ⟨15,7,false,(66299/125000)⟩, ⟨16,2,true,(624881/1000000)⟩, ⟨17,2,false,(861157/1000000)⟩, ⟨18,4,false,(861157/1000000)⟩, ⟨19,12,true,(62259/500000)⟩, ⟨20,1,true,(62259/500000)⟩, ⟨21,0,true,(126249/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((126249/1000000),(25191/62500)), ((124529/1000000),(582613/2000000)), ((624881/1000000),(861143/1000000)), ((489233/1000000),(796001/1000000)), ((624881/1000000),(861157/1000000)), ((149063/250000),(873059/1000000)), ((372789/1000000),(134283/200000)), ((219183/1000000),(66299/125000)), ((155987/500000),(76549/125000)), ((155903/250000),(855381/1000000)), ((80121/100000),1), ((101/800),(421891/1000000)), ((124529/1000000),(426831/1000000)), ((841277/1000000),1)]
def cutGroup3 : List Cut := [⟨22,1,true,(124529/1000000)⟩, ⟨0,0,false,(25191/62500)⟩, ⟨0,5,true,(149063/250000)⟩, ⟨23,12,true,(124529/1000000)⟩, ⟨24,11,true,(101/800)⟩, ⟨2,12,false,(426831/1000000)⟩, ⟨3,2,false,(861143/1000000)⟩, ⟨3,10,true,(80121/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((126249/1000000),(25191/62500)), ((124529/1000000),(582613/2000000)), ((624881/1000000),(861143/1000000)), ((489233/1000000),(198953/250000)), ((312559/500000),(861157/1000000)), ((149063/250000),(218239/250000)), ((372789/1000000),(41947/62500)), ((219183/1000000),(66299/125000)), ((155987/500000),(76549/125000)), ((155903/250000),(855307/1000000)), ((80121/100000),1), ((101/800),(105279/250000)), ((124529/1000000),(426831/1000000)), ((841401/1000000),1)]
def cutGroup4 : List Cut := [⟨4,3,false,(795887/1000000)⟩, ⟨5,4,true,(312559/500000)⟩, ⟨6,11,false,(105279/250000)⟩, ⟨7,3,false,(198953/250000)⟩, ⟨8,5,false,(218239/250000)⟩, ⟨8,13,true,(841401/1000000)⟩, ⟨9,9,false,(855307/1000000)⟩, ⟨10,6,false,(41947/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((126249/1000000),(25191/62500)), ((124529/1000000),(582613/2000000)), ((312559/500000),(861143/1000000)), ((489233/1000000),(198953/250000)), ((312559/500000),(861143/1000000)), ((149063/250000),(218239/250000)), ((11651/31250),(41947/62500)), ((219249/1000000),(132571/250000)), ((7803/25000),(38257/62500)), ((311857/500000),(855307/1000000)), ((80121/100000),1), ((101/800),(105279/250000)), ((124529/1000000),(426831/1000000)), ((841401/1000000),1)]
def cutGroup5 : List Cut := [⟨11,8,true,(7803/25000)⟩, ⟨12,9,true,(311857/500000)⟩, ⟨13,8,false,(38257/62500)⟩, ⟨25,7,true,(219249/1000000)⟩, ⟨14,6,true,(11651/31250)⟩, ⟨15,7,false,(132571/250000)⟩, ⟨16,2,true,(312559/500000)⟩, ⟨16,4,false,(861143/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((63131/500000),(100731/250000)), ((62273/500000),(582613/2000000)), ((312559/500000),(53819/62500)), ((4893/10000),(198953/250000)), ((312559/500000),(53819/62500)), ((298147/500000),(218239/250000)), ((11651/31250),(41947/62500)), ((219249/1000000),(132571/250000)), ((7803/25000),(38257/62500)), ((311857/500000),(855307/1000000)), ((80121/100000),1), ((101/800),(105279/250000)), ((62273/500000),(426831/1000000)), ((841401/1000000),1)]
def cutGroup6 : List Cut := [⟨17,2,false,(53819/62500)⟩, ⟨18,4,false,(53819/62500)⟩, ⟨19,12,true,(62273/500000)⟩, ⟨20,1,true,(62273/500000)⟩, ⟨21,0,true,(63131/500000)⟩, ⟨0,0,false,(100731/250000)⟩, ⟨0,5,true,(298147/500000)⟩, ⟨1,3,true,(4893/10000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((63131/500000),(100731/250000)), ((62273/500000),(582613/2000000)), ((312559/500000),(53819/62500)), ((4893/10000),(795773/1000000)), ((625161/1000000),(53819/62500)), ((298147/500000),(872867/1000000)), ((11651/31250),(41947/62500)), ((219249/1000000),(132571/250000)), ((7803/25000),(38257/62500)), ((311857/500000),(855307/1000000)), ((801457/1000000),1), ((63131/500000),(420973/1000000)), ((62273/500000),(106693/250000)), ((841401/1000000),1)]
def cutGroup7 : List Cut := [⟨24,11,true,(63131/500000)⟩, ⟨2,12,false,(106693/250000)⟩, ⟨3,10,true,(801457/1000000)⟩, ⟨4,3,false,(397893/500000)⟩, ⟨5,4,true,(625161/1000000)⟩, ⟨6,11,false,(420973/1000000)⟩, ⟨7,3,false,(795773/1000000)⟩, ⟨8,5,false,(872867/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((63131/500000),(100731/250000)), ((62273/500000),(582613/2000000)), ((312559/500000),(53819/62500)), ((4893/10000),(795773/1000000)), ((625161/1000000),(53819/62500)), ((298147/500000),(872867/1000000)), ((11651/31250),(671017/1000000)), ((109631/500000),(530267/1000000)), ((312137/1000000),(611997/1000000)), ((623801/1000000),(855239/1000000)), ((801457/1000000),1), ((63131/500000),(420973/1000000)), ((62273/500000),(106693/250000)), ((42073/50000),1)]
def cutGroup8 : List Cut := [⟨8,13,true,(42073/50000)⟩, ⟨9,9,false,(855239/1000000)⟩, ⟨10,6,false,(671017/1000000)⟩, ⟨11,8,true,(312137/1000000)⟩, ⟨12,9,true,(623801/1000000)⟩, ⟨13,8,false,(611997/1000000)⟩, ⟨25,7,true,(109631/500000)⟩, ⟨15,7,false,(530267/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨16,2,true,(625161/1000000)⟩, ⟨17,2,false,(861093/1000000)⟩, ⟨18,4,false,(861093/1000000)⟩, ⟨19,12,true,(124563/1000000)⟩, ⟨20,1,true,(124563/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck9
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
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
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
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
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  exact coordinate_bounds p hbox hs hstate82


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨1,(582613/2000000),true⟩)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmmpmmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmpmmpmmmpml
