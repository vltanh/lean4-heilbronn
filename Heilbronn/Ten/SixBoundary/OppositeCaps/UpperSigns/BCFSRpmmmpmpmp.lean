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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmpmpm

/-! The scalar contradiction of the BC/FS route Rpmmmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmpmpmp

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

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (3,7,9) true, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-94702775061/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2495649747/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-3456950203/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-4281536923/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((1315297909/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-132516786343/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-27424557903/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-79693720147/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((40549115729/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,4) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (3,7,9) true) :=
    Plucker.infer_sound (p := ⟨3,0,6,7,9⟩) ht18
      (by decide : Plucker.infer ⟨3,0,6,7,9⟩ tb18 = some (Bracket.fact (3,7,9) true))
  let tb19 := (Bracket.fact (3,7,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    apply Bracket.fact_intro (8,9,7) false
    change sarea (W 8) (W 9) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,9,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,9,7) true) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,9,7) true hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (3,8,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 8 9 true
          [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((664656721869/1000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (8,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨179, false, (8191739667/25000000000)⟩, ⟨159, false, (350051267627/1000000000000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨459, false, (386362395771/1000000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨379, false, (2156935204409/3921875000000)⟩, ⟨139, false, (69/100)⟩, ⟨137, false, (10794154262817/15687500000000)⟩, ⟨359, false, (748547/1000000)⟩, ⟨135, false, (219063/250000)⟩, ⟨349, false, (410030373997/500000000000)⟩, ⟨129, false, (66527495967/125000000000)⟩, ⟨128, false, (1325694463/1600000000)⟩, ⟨259, false, (748547/1000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨248, false, (32777531379/50000000000)⟩, ⟨245, false, (164021743653/250000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨59, false, (19940543533/31250000000)⟩, ⟨15, false, (15952386723/25000000000)⟩, ⟨45, false, (647023785541/1000000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨34, false, (20965042827/25000000000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (26922989949/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (63360843717/500000000000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨345, true, (30937/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (85978256347/250000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨245, true, (87990256337/500000000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (102571981251/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,7,9) true (8191739667/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((8191739667/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (350051267627/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((350051267627/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (206314460623/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((206314460623/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (386362395771/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((386362395771/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (467641/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((467641/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (2156935204409/3921875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((2156935204409/3921875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,7) false (10794154262817/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((10794154262817/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (748547/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((748547/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (219063/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((219063/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (410030373997/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((410030373997/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (66527495967/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((66527495967/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (1325694463/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((1325694463/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (748547/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((748547/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (102729746573/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((102729746573/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (412009743663/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((412009743663/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (32777531379/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((32777531379/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (164021743653/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((164021743653/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (748547/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((748547/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (327774508907/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((327774508907/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (19940543533/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((19940543533/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (15952386723/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((15952386723/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (647023785541/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((647023785541/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (53746657443/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((53746657443/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (219063/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((219063/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (20965042827/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((20965042827/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (22664702953/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((22664702953/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (26922989949/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((26922989949/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (63360843717/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-63360843717/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (532359/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-532359/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (30937/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-30937/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (85978256347/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-85978256347/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (532359/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-532359/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (87990256337/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-87990256337/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (102571981251/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-102571981251/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,6,9⟩
def clause : Clause := [[(-1,[35, 369]), (1,[36, 359]), (-1,[39, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,5,1,9⟩
def clause : Clause := [[(-1,[345, 139]), (-1,[134, 359]), (1,[349, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,5,8,9⟩
def clause : Clause := [[(-1,[345, 389]), (-1,[348, 359]), (1,[349, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(1,[346, 379]), (-1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨3,5,6,7,9⟩
def clause : Clause := [[(1,[356, 379]), (-1,[357, 369]), (-1,[359, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(1,[35, 579]), (-1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨5,3,6,7,9⟩
def clause : Clause := [[(-1,[356, 579]), (1,[357, 569]), (-1,[359, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 4 3 6 7 9
def clause : Clause := [[(-1,[367, 249]), (1,[679, 234]), (-1,[379, 246]), (-1,[369, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (1,[379]), (-1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (3,2,0,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (3,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (6,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := earSupportTerms (9,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,7,9) 6
def clause : Clause := [[(1,[379]), (-1,[367]), (-1,[679]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,2,6,7,9⟩
def clause : Clause := [[(1,[236, 379]), (-1,[237, 369]), (-1,[239, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 8 3 5 1 9
def clause : Clause := [[(1,[135, 89]), (-1,[159, 38]), (-1,[139, 58]), (-1,[359, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 2 1 3 5 7 9
def clause : Clause := [[(-1,[357, 129]), (-1,[579, 123]), (-1,[379, 125]), (1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 5 0 6 8 9
def clause : Clause := [[(-1,[68, 359]), (1,[689, 35]), (-1,[89, 356]), (-1,[69, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨3,6,7,8,9⟩
def clause : Clause := [[(-1,[367, 389]), (1,[368, 379]), (-1,[369, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(1,[36, 569]), (-1,[56, 369]), (-1,[69, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 0 9 2 3 5 1
def clause : Clause := [[(-1,[235, 19]), (-1,[135, 29]), (1,[125, 39]), (-1,[123, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 0 9 3 4 1 7
def clause : Clause := [[(-1,[134, 79]), (-1,[147, 39]), (1,[137, 49]), (-1,[347, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 0 9 4 1 6 8
def clause : Clause := [[(1,[146, 89]), (-1,[168, 49]), (-1,[468, 19]), (-1,[148, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 3 9 2 4 5 7
def clause : Clause := [[(-1,[245, 379]), (-1,[457, 239]), (-1,[257, 349]), (1,[247, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 3 9 2 5 6 7
def clause : Clause := [[(-1,[256, 379]), (-1,[567, 239]), (1,[267, 359]), (-1,[257, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 5 7 4 1 6 8
def clause : Clause := [[(1,[146, 578]), (-1,[168, 457]), (-1,[468, 157]), (-1,[148, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [[(-1,[345, 168]), (-1,[458, 136]), (1,[358, 146]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 1 7 0 3 4 9
def clause : Clause := [[(-1,[34, 179]), (-1,[349, 17]), (1,[49, 137]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(-1,[245]), (1,[256]), (-1,[246]), (1,[456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C123

namespace C124
def rel : Relation := Relation.supportPent (3,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C124

namespace C125
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨1,0,4,6,8⟩
def clause : Clause := [[(-1,[14, 168]), (-1,[16, 148]), (1,[18, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨1,4,6,7,9⟩
def clause : Clause := [[(-1,[146, 179]), (-1,[147, 169]), (1,[149, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(1,[56, 168]), (-1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨6,3,5,1,9⟩
def clause : Clause := [[(-1,[356, 169]), (1,[136, 569]), (-1,[369, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 0 5 4 1 6 8
def clause : Clause := [[(1,[146, 58]), (-1,[168, 45]), (-1,[468, 15]), (-1,[148, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [[(-1,[36, 257]), (-1,[367, 25]), (1,[67, 235]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 2 5 3 6 7 9
def clause : Clause := [[(-1,[367, 259]), (1,[679, 235]), (-1,[379, 256]), (-1,[369, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 5 6 0 4 1 7
def clause : Clause := [[(-1,[14, 567]), (-1,[147, 56]), (-1,[17, 456]), (1,[47, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 5 8 2 4 1 6
def clause : Clause := [[(-1,[124, 568]), (1,[146, 258]), (-1,[126, 458]), (-1,[246, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [[(-1,[235, 169]), (1,[135, 269]), (-1,[125, 369]), (-1,[123, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(-1,[25]), (1,[56]), (1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(1,[56]), (-1,[68]), (-1,[58]), (1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(-1,[125]), (1,[126]), (-1,[256]), (1,[156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C155

namespace C156
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨1,0,2,3,7⟩
def clause : Clause := [[(-1,[12, 137]), (1,[13, 127]), (-1,[17, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨1,0,5,6,9⟩
def clause : Clause := [[(1,[15, 169]), (-1,[16, 159]), (-1,[19, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(-1,[46, 156]), (1,[56, 146]), (-1,[16, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (1,[256, 469]), (-1,[269, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨6,3,4,7,9⟩
def clause : Clause := [[(1,[346, 679]), (-1,[367, 469]), (-1,[369, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨6,3,5,7,9⟩
def clause : Clause := [[(1,[356, 679]), (-1,[367, 569]), (-1,[369, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (-1,[17, 379]), (1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨7,0,4,1,6⟩
def clause : Clause := [[(1,[47, 167]), (-1,[17, 467]), (-1,[67, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (1,[67, 579]), (-1,[79, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [[(-1,[29, 159]), (1,[59, 129]), (-1,[19, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 0 1 3 5 6 9
def clause : Clause := [[(-1,[356, 19]), (-1,[569, 13]), (-1,[369, 15]), (1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 0 1 3 5 7 9
def clause : Clause := [[(-1,[357, 19]), (-1,[579, 13]), (-1,[379, 15]), (1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.six 0 7 2 4 5 6
def clause : Clause := [[(1,[245, 67]), (-1,[456, 27]), (-1,[256, 47]), (-1,[246, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.six 0 9 2 3 1 6
def clause : Clause := [[(-1,[123, 69]), (-1,[136, 29]), (1,[126, 39]), (-1,[236, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.six 2 5 0 3 7 9
def clause : Clause := [[(1,[37, 259]), (-1,[379, 25]), (-1,[79, 235]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.six 2 1 3 5 6 9
def clause : Clause := [[(-1,[356, 129]), (-1,[569, 123]), (-1,[369, 125]), (1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(1,[135, 269]), (-1,[159, 236]), (-1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.six 3 5 2 4 6 9
def clause : Clause := [[(-1,[246, 359]), (1,[469, 235]), (-1,[269, 345]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.six 4 6 2 3 1 9
def clause : Clause := [[(-1,[123, 469]), (-1,[139, 246]), (-1,[129, 346]), (1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.six 6 9 0 2 5 1
def clause : Clause := [[(-1,[25, 169]), (1,[125, 69]), (-1,[15, 269]), (-1,[12, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.six 6 9 0 2 5 7
def clause : Clause := [[(-1,[25, 679]), (-1,[257, 69]), (-1,[57, 269]), (1,[27, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C187

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C57.terms (by simpa [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C58.terms (by simpa [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C59.terms (by
      have h := p.upper_area.1
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have h := p.upper_area.2
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel true (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel false (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel false (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel true (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel true (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel true (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel true (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel true (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel true (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel false (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel true (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel false (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel false (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [81, 74, 59], ⟨25, true, (288571/1000000)⟩⟩, ⟨.polynomial 1, [27, 70, 57], ⟨26, false, (190309/500000)⟩⟩, ⟨.polynomial 2, [26, 76, 51], ⟨37, false, (172563/250000)⟩⟩, ⟨.polynomial 3, [11, 53, 45], ⟨569, false, (562547/1000000)⟩⟩, ⟨.polynomial 4, [8, 42, 40], ⟨157, false, (281641/1000000)⟩⟩, ⟨.polynomial 5, [89, 81, 88, 84, 32], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [89, 67, 86, 69, 18], ⟨24, true, (13161/62500)⟩⟩, ⟨.polynomial 7, [70, 63, 69, 65, 23], ⟨126, true, (115103/1000000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (115103/1000000)⟩, ⟨24, true, (13161/62500)⟩, ⟨13, true, (106073/1000000)⟩, ⟨157, false, (281641/1000000)⟩, ⟨569, false, (562547/1000000)⟩, ⟨37, false, (172563/250000)⟩, ⟨26, false, (190309/500000)⟩, ⟨25, true, (288571/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [87, 53, 2, 56, 17], ⟨39, true, (157667/1000000)⟩⟩, ⟨.polynomial 9, [88, 53, 87, 58, 6], ⟨356, true, (21207/200000)⟩⟩, ⟨.polynomial 10, [89, 52, 1, 0, 18], ⟨36, true, (108557/1000000)⟩⟩, ⟨.polynomial 11, [66, 56, 65, 59, 20], ⟨349, true, (434767/1000000)⟩⟩, ⟨.polynomial 12, [67, 52, 64, 60, 22], ⟨358, true, (24161/200000)⟩⟩, ⟨.polynomial 13, [66, 55, 1, 57, 18], ⟨346, true, (47473/500000)⟩⟩, ⟨.polynomial 14, [65, 58, 63, 61, 21], ⟨356, true, (10637/100000)⟩⟩, ⟨.polynomial 15, [66, 57, 0, 60, 23], ⟨136, true, (49719/500000)⟩⟩]
def state1 : List Endpoint := [⟨136, true, (49719/500000)⟩, ⟨356, true, (10637/100000)⟩, ⟨346, true, (47473/500000)⟩, ⟨358, true, (24161/200000)⟩, ⟨349, true, (434767/1000000)⟩, ⟨36, true, (108557/1000000)⟩, ⟨356, true, (21207/200000)⟩, ⟨39, true, (157667/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [65, 58, 64, 60, 21], ⟨356, true, (3327/25000)⟩⟩, ⟨.polynomial 17, [10, 54, 94, 78, 34], ⟨48, true, (148493/1000000)⟩⟩, ⟨.polynomial 18, [82, 54, 81, 56, 22], ⟨247, true, (140867/1000000)⟩⟩, ⟨.polynomial 19, [98, 78, 93, 86, 46], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 20, [99, 53, 96, 68, 29], ⟨59, true, (147313/1000000)⟩⟩, ⟨.polynomial 21, [95, 69, 0, 1, 45], ⟨579, true, (11963/125000)⟩⟩, ⟨.polynomial 22, [5, 0, 70, 54, 18], ⟨357, true, (34343/250000)⟩⟩, ⟨.polynomial 23, [106, 58, 93, 86, 34], ⟨14, true, (4371/40000)⟩⟩]
def state2 : List Endpoint := [⟨14, true, (4371/40000)⟩, ⟨357, true, (34343/250000)⟩, ⟨579, true, (11963/125000)⟩, ⟨59, true, (147313/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨247, true, (140867/1000000)⟩, ⟨48, true, (148493/1000000)⟩, ⟨356, true, (3327/25000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [18, 57, 94, 75, 30], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 24, [19, 58, 95, 76, 46], ⟨139, true, (116607/1000000)⟩⟩, ⟨.polynomial 25, [89, 60, 86, 62, 30], ⟨127, true, (21783/125000)⟩⟩, ⟨.polynomial 26, [81, 60, 1, 66, 36], ⟨149, true, (93629/1000000)⟩⟩, ⟨.polynomial 27, [19, 61, 98, 76, 48], ⟨139, true, (62063/500000)⟩⟩, ⟨.polynomial 28, [62, 97, 0, 93, 77, 92, 38], ⟨249, true, (476173/1000000)⟩⟩, ⟨.polynomial 29, [14, 11, 74, 93, 76, 92, 49], ⟨167, true, (136471/1000000)⟩⟩, ⟨.polynomial 30, [75, 1, 72, 93, 73, 12, 50], ⟨679, true, (127117/1000000)⟩⟩]
def state3 : List Endpoint := [⟨679, true, (127117/1000000)⟩, ⟨167, true, (136471/1000000)⟩, ⟨249, true, (476173/1000000)⟩, ⟨139, true, (62063/500000)⟩, ⟨149, true, (93629/1000000)⟩, ⟨127, true, (21783/125000)⟩, ⟨139, true, (116607/1000000)⟩, ⟨15, true, (21567/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨679, true, (127117/1000000)⟩, ⟨167, true, (136471/1000000)⟩, ⟨139, true, (62063/500000)⟩, ⟨149, true, (93629/1000000)⟩, ⟨127, true, (21783/125000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (4371/40000)⟩, ⟨357, true, (34343/250000)⟩, ⟨579, true, (11963/125000)⟩, ⟨59, true, (147313/1000000)⟩, ⟨48, true, (148493/1000000)⟩, ⟨356, true, (3327/25000)⟩, ⟨136, true, (49719/500000)⟩, ⟨346, true, (47473/500000)⟩, ⟨358, true, (24161/200000)⟩, ⟨36, true, (108557/1000000)⟩, ⟨126, true, (115103/1000000)⟩, ⟨24, true, (13161/62500)⟩, ⟨13, true, (106073/1000000)⟩, ⟨157, false, (281641/1000000)⟩, ⟨26, false, (190309/500000)⟩, ⟨25, true, (288571/1000000)⟩, ⟨179, false, (8191739667/25000000000)⟩, ⟨159, false, (350051267627/1000000000000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨459, false, (386362395771/1000000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨359, false, (748547/1000000)⟩, ⟨135, false, (219063/250000)⟩, ⟨259, false, (748547/1000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨59, false, (19940543533/31250000000)⟩, ⟨45, false, (647023785541/1000000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨34, false, (20965042827/25000000000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (26922989949/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨345, true, (30937/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨245, true, (87990256337/500000000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 14, 15, 16, 18, 19, 21, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 40, 41, 45, 46, 47, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 73, 74, 75, 76, 80, 83, 84, 86, 87, 88, 89, 91, 93, 94, 95, 96, 97, 98, 101, 102, 103, 104, 105, 106, 107, 109, 111, 114, 115, 116] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [60, 79, 77, 69, 78, 65, 38], ⟨256, true, (30407/250000)⟩⟩, ⟨.polynomial 32, [18, 12, 66, 79, 80, 61, 33], ⟨46, true, (69517/500000)⟩⟩, ⟨.polynomial 33, [8, 9, 50, 80, 75, 62, 30], ⟨47, true, (51961/500000)⟩⟩, ⟨.polynomial 34, [77, 17, 73, 60, 75, 14, 40], ⟨168, true, (50301/500000)⟩⟩, ⟨.polynomial 35, [70, 15, 20, 64, 69, 61, 36], ⟨146, true, (24987/125000)⟩⟩, ⟨.polynomial 36, [47, 62, 48, 12, 49, 19, 32], ⟨178, true, (118299/1000000)⟩⟩, ⟨.polynomial 37, [27, 54, 69, 12, 81, 72, 32], ⟨27, true, (18499/100000)⟩⟩, ⟨.polynomial 38, [83, 55, 52, 13, 82, 2, 33], ⟨67, true, (116969/1000000)⟩⟩]
def state4 : List Endpoint := [⟨67, true, (116969/1000000)⟩, ⟨27, true, (18499/100000)⟩, ⟨178, true, (118299/1000000)⟩, ⟨146, true, (24987/125000)⟩, ⟨168, true, (50301/500000)⟩, ⟨47, true, (51961/500000)⟩, ⟨46, true, (69517/500000)⟩, ⟨256, true, (30407/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [86, 52, 13, 60, 26, 16, 36], ⟨79, true, (14947/125000)⟩⟩, ⟨.polynomial 40, [2, 84, 72], ⟨25, true, (37099/100000)⟩⟩, ⟨.polynomial 41, [25, 2, 65], ⟨37, true, (159263/500000)⟩⟩, ⟨.polynomial 42, [8, 86, 61], ⟨45, true, (144961/500000)⟩⟩, ⟨.polynomial 43, [87, 4, 57], ⟨56, true, (302969/1000000)⟩⟩, ⟨.polynomial 44, [82, 78, 26], ⟨234, true, (140473/500000)⟩⟩, ⟨.polynomial 45, [83, 13, 25], ⟨235, true, (86927/250000)⟩⟩, ⟨.polynomial 46, [78, 19, 62], ⟨125, true, (45033/125000)⟩⟩]
def state5 : List Endpoint := [⟨125, true, (45033/125000)⟩, ⟨235, true, (86927/250000)⟩, ⟨234, true, (140473/500000)⟩, ⟨56, true, (302969/1000000)⟩, ⟨45, true, (144961/500000)⟩, ⟨37, true, (159263/500000)⟩, ⟨25, true, (37099/100000)⟩, ⟨79, true, (14947/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [44, 72, 39], ⟨139, false, (33269/62500)⟩⟩, ⟨.polynomial 48, [28, 44, 70], ⟨569, false, (522467/1000000)⟩⟩, ⟨.polynomial 49, [25, 45, 26], ⟨379, false, (515471/1000000)⟩⟩, ⟨.polynomial 50, [31, 74, 20], ⟨137, true, (328909/1000000)⟩⟩, ⟨.polynomial 51, [75, 73, 20], ⟨379, true, (313117/1000000)⟩⟩, ⟨.polynomial 52, [66, 29, 21], ⟨569, true, (315821/1000000)⟩⟩, ⟨.polynomial 53, [90, 3], ⟨239, true, (138417/1000000)⟩⟩, ⟨.polynomial 54, [13, 52], ⟨29, true, (9953/100000)⟩⟩]
def state6 : List Endpoint := [⟨29, true, (9953/100000)⟩, ⟨239, true, (138417/1000000)⟩, ⟨569, true, (315821/1000000)⟩, ⟨379, true, (313117/1000000)⟩, ⟨137, true, (328909/1000000)⟩, ⟨379, false, (515471/1000000)⟩, ⟨569, false, (522467/1000000)⟩, ⟨139, false, (33269/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [102, 51], ⟨39, true, (46547/250000)⟩⟩, ⟨.polynomial 56, [12, 7], ⟨69, true, (37059/250000)⟩⟩, ⟨.polynomial 57, [12], ⟨123, true, (140473/500000)⟩⟩, ⟨.polynomial 58, [32], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 59, [79], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 60, [86], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [70, 93, 105, 23, 71, 62], ⟨237, false, (24193/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [71, 94, 106, 24, 109, 16], ⟨357, true, (35101/250000)⟩⟩]
def state7 : List Endpoint := [⟨357, true, (35101/250000)⟩, ⟨237, false, (24193/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨123, true, (140473/500000)⟩, ⟨69, true, (37059/250000)⟩, ⟨39, true, (46547/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [72, 95, 107, 25, 4, 5, 60], ⟨137, false, (117529/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,9, false⟩, [73, 96, 108, 26, 8, 10, 60], ⟨379, false, (251507/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [74, 97, 109, 27, 44, 98, 83], ⟨478, true, (125549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [74, 96, 105, 114, 23, 102, 84], ⟨456, true, (6947/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [73, 4, 111, 25, 45, 92], ⟨579, true, (97261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 5, 112, 26, 108, 39, 83], ⟨179, true, (96303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [74, 92, 108, 53, 111, 18, 32], ⟨167, true, (13893/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [75, 93, 109, 54, 30, 18, 81], ⟨679, true, (67843/500000)⟩⟩]
def state8 : List Endpoint := [⟨679, true, (67843/500000)⟩, ⟨167, true, (13893/100000)⟩, ⟨179, true, (96303/1000000)⟩, ⟨579, true, (97261/1000000)⟩, ⟨456, true, (6947/50000)⟩, ⟨478, true, (125549/1000000)⟩, ⟨379, false, (251507/500000)⟩, ⟨137, false, (117529/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨679, true, (67843/500000)⟩, ⟨167, true, (13893/100000)⟩, ⟨179, true, (96303/1000000)⟩, ⟨579, true, (97261/1000000)⟩, ⟨456, true, (6947/50000)⟩, ⟨478, true, (125549/1000000)⟩, ⟨379, false, (251507/500000)⟩, ⟨137, false, (117529/200000)⟩, ⟨357, true, (35101/250000)⟩, ⟨237, false, (24193/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨123, true, (140473/500000)⟩, ⟨69, true, (37059/250000)⟩, ⟨39, true, (46547/250000)⟩, ⟨29, true, (9953/100000)⟩, ⟨569, true, (315821/1000000)⟩, ⟨379, true, (313117/1000000)⟩, ⟨569, false, (522467/1000000)⟩, ⟨139, false, (33269/62500)⟩, ⟨125, true, (45033/125000)⟩, ⟨234, true, (140473/500000)⟩, ⟨45, true, (144961/500000)⟩, ⟨25, true, (37099/100000)⟩, ⟨168, true, (50301/500000)⟩, ⟨47, true, (51961/500000)⟩, ⟨46, true, (69517/500000)⟩, ⟨256, true, (30407/250000)⟩, ⟨139, true, (62063/500000)⟩, ⟨149, true, (93629/1000000)⟩, ⟨127, true, (21783/125000)⟩, ⟨15, true, (21567/200000)⟩, ⟨356, true, (3327/25000)⟩, ⟨346, true, (47473/500000)⟩, ⟨157, false, (281641/1000000)⟩, ⟨26, false, (190309/500000)⟩, ⟨179, false, (8191739667/25000000000)⟩, ⟨159, false, (350051267627/1000000000000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨459, false, (386362395771/1000000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨359, false, (748547/1000000)⟩, ⟨135, false, (219063/250000)⟩, ⟨259, false, (748547/1000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨59, false, (19940543533/31250000000)⟩, ⟨45, false, (647023785541/1000000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨34, false, (20965042827/25000000000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨345, true, (30937/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24, 26, 28, 30, 36, 37, 38, 39, 42, 43, 44, 45, 51, 53, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 115, 118, 119, 120, 121] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [50, 61, 81, 26, 83, 75, 28], ⟨267, true, (48799/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [49, 35, 76, 79, 25, 83, 24], ⟨56, true, (89747/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [50, 36, 77, 80, 23, 69, 64], ⟨156, true, (87411/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [51, 37, 78, 81, 76, 11, 64], ⟨567, true, (3989/40000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [13, 69, 3, 82, 78, 72, 9], ⟨468, true, (31651/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [51, 63, 36, 78, 27, 75, 74], ⟨347, true, (93803/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [48, 23, 69, 39, 91, 30, 22], ⟨26, true, (64349/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,3, false⟩, [49, 24, 70, 40, 89, 22], ⟨36, true, (29831/250000)⟩⟩]
def state9 : List Endpoint := [⟨36, true, (29831/250000)⟩, ⟨26, true, (64349/500000)⟩, ⟨347, true, (93803/500000)⟩, ⟨468, true, (31651/250000)⟩, ⟨567, true, (3989/40000)⟩, ⟨156, true, (87411/250000)⟩, ⟨56, true, (89747/250000)⟩, ⟨267, true, (48799/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [50, 25, 71, 41, 20, 40, 88], ⟨16, true, (50551/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,1, true⟩, [51, 26, 72, 42, 22, 30, 81], ⟨126, true, (205501/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [52, 27, 73, 43, 77, 39], ⟨136, true, (10829/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [53, 14, 29, 19, 96, 35, 27], ⟨27, true, (210507/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [54, 15, 30, 20, 24, 44, 92], ⟨17, true, (101133/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [55, 16, 31, 21, 26, 34, 85], ⟨127, true, (7163/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [21, 15, 79, 3, 27, 91], ⟨236, true, (767/8000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [22, 16, 80, 4, 84, 9], ⟨346, true, (59411/500000)⟩⟩]
def state10 : List Endpoint := [⟨346, true, (59411/500000)⟩, ⟨236, true, (767/8000)⟩, ⟨127, true, (7163/31250)⟩, ⟨17, true, (101133/1000000)⟩, ⟨27, true, (210507/1000000)⟩, ⟨136, true, (10829/100000)⟩, ⟨126, true, (205501/1000000)⟩, ⟨16, true, (50551/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [22, 16, 79, 81, 24, 82], ⟨356, true, (154269/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [23, 17, 80, 82, 28, 76, 47], ⟨146, false, (419891/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 5,1, true⟩, [24, 18, 81, 83, 61, 53, 75], ⟨156, false, (587117/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 1,9, false⟩, [25, 19, 82, 84, 39, 56], ⟨169, false, (79211/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [61, 78, 79, 81, 47, 18, 11], ⟨67, true, (159931/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [62, 79, 80, 82, 96, 49, 11], ⟨267, true, (60533/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 23, 18, 80, 92, 91, 6], ⟨347, true, (190229/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [42, 23, 26, 19, 6, 89], ⟨357, true, (5037/31250)⟩⟩]
def state11 : List Endpoint := [⟨357, true, (5037/31250)⟩, ⟨347, true, (190229/1000000)⟩, ⟨267, true, (60533/500000)⟩, ⟨67, true, (159931/1000000)⟩, ⟨169, false, (79211/200000)⟩, ⟨156, false, (587117/1000000)⟩, ⟨146, false, (419891/1000000)⟩, ⟨356, true, (154269/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 1,9, false⟩, [43, 24, 27, 20, 62, 4], ⟨179, false, (9641/31250)⟩⟩, ⟨.polynomial 61, [107, 76], ⟨58, true, (202481/500000)⟩⟩, ⟨.polynomial 62, [92, 66], ⟨349, true, (243111/500000)⟩⟩, ⟨.polynomial 0, [15, 108, 100], ⟨25, true, (396507/1000000)⟩⟩, ⟨.polynomial 1, [21, 107, 99], ⟨28, true, (157349/500000)⟩⟩, ⟨.polynomial 63, [21, 56, 13], ⟨34, true, (18859/50000)⟩⟩, ⟨.polynomial 64, [22, 9, 95], ⟨37, true, (74451/200000)⟩⟩, ⟨.polynomial 65, [23, 110, 95], ⟨38, true, (76331/250000)⟩⟩]
def state12 : List Endpoint := [⟨38, true, (76331/250000)⟩, ⟨37, true, (74451/200000)⟩, ⟨34, true, (18859/50000)⟩, ⟨28, true, (157349/500000)⟩, ⟨25, true, (396507/1000000)⟩, ⟨349, true, (243111/500000)⟩, ⟨58, true, (202481/500000)⟩, ⟨179, false, (9641/31250)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨38, true, (76331/250000)⟩, ⟨37, true, (74451/200000)⟩, ⟨34, true, (18859/50000)⟩, ⟨28, true, (157349/500000)⟩, ⟨25, true, (396507/1000000)⟩, ⟨349, true, (243111/500000)⟩, ⟨58, true, (202481/500000)⟩, ⟨179, false, (9641/31250)⟩, ⟨357, true, (5037/31250)⟩, ⟨347, true, (190229/1000000)⟩, ⟨267, true, (60533/500000)⟩, ⟨67, true, (159931/1000000)⟩, ⟨146, false, (419891/1000000)⟩, ⟨356, true, (154269/1000000)⟩, ⟨346, true, (59411/500000)⟩, ⟨236, true, (767/8000)⟩, ⟨127, true, (7163/31250)⟩, ⟨17, true, (101133/1000000)⟩, ⟨136, true, (10829/100000)⟩, ⟨126, true, (205501/1000000)⟩, ⟨26, true, (64349/500000)⟩, ⟨468, true, (31651/250000)⟩, ⟨567, true, (3989/40000)⟩, ⟨156, true, (87411/250000)⟩, ⟨56, true, (89747/250000)⟩, ⟨679, true, (67843/500000)⟩, ⟨167, true, (13893/100000)⟩, ⟨179, true, (96303/1000000)⟩, ⟨579, true, (97261/1000000)⟩, ⟨456, true, (6947/50000)⟩, ⟨137, false, (117529/200000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (140473/500000)⟩, ⟨69, true, (37059/250000)⟩, ⟨39, true, (46547/250000)⟩, ⟨139, false, (33269/62500)⟩, ⟨45, true, (144961/500000)⟩, ⟨168, true, (50301/500000)⟩, ⟨256, true, (30407/250000)⟩, ⟨139, true, (62063/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨26, false, (190309/500000)⟩, ⟨159, false, (350051267627/1000000000000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨459, false, (386362395771/1000000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨359, false, (748547/1000000)⟩, ⟨135, false, (219063/250000)⟩, ⟨259, false, (748547/1000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨59, false, (19940543533/31250000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨34, false, (20965042827/25000000000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨345, true, (30937/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 21, 22, 25, 27, 28, 29, 30, 32, 33, 34, 35, 36, 39, 42, 43, 45, 46, 47, 52, 55, 57, 60, 61, 64, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 111, 112, 113, 114, 116, 117] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [15, 78, 14], ⟨234, true, (307697/1000000)⟩⟩, ⟨.polynomial 67, [16, 40, 14], ⟨235, true, (92943/250000)⟩⟩, ⟨.polynomial 68, [17, 12, 71], ⟨237, true, (309941/1000000)⟩⟩, ⟨.polynomial 69, [81, 78, 24], ⟨248, true, (78151/250000)⟩⟩, ⟨.polynomial 70, [81, 20, 66], ⟨125, true, (25951/62500)⟩⟩, ⟨.polynomial 3, [52, 18, 72], ⟨569, false, (250639/500000)⟩⟩, ⟨.polynomial 71, [53, 14, 34], ⟨379, false, (245051/500000)⟩⟩, ⟨.polynomial 72, [25, 76, 33], ⟨137, true, (17011/50000)⟩⟩]
def state13 : List Endpoint := [⟨137, true, (17011/50000)⟩, ⟨379, false, (245051/500000)⟩, ⟨569, false, (250639/500000)⟩, ⟨125, true, (25951/62500)⟩, ⟨248, true, (78151/250000)⟩, ⟨237, true, (309941/1000000)⟩, ⟨235, true, (92943/250000)⟩, ⟨234, true, (307697/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [26, 76, 46], ⟨138, true, (75473/250000)⟩⟩, ⟨.polynomial 74, [78, 76, 34], ⟨379, true, (160843/500000)⟩⟩, ⟨.polynomial 75, [94, 16, 13, 51, 69], ⟨18, true, (103763/1000000)⟩⟩, ⟨.polynomial 10, [94, 78, 46, 24, 58], ⟨36, true, (62297/500000)⟩⟩, ⟨.polynomial 76, [10, 52, 45, 82, 60], ⟨239, true, (11007/40000)⟩⟩, ⟨.polynomial 77, [10, 80, 0, 82, 6], ⟨236, true, (111029/1000000)⟩⟩, ⟨.polynomial 78, [88, 5, 86, 85, 46], ⟨358, true, (35333/250000)⟩⟩, ⟨.polynomial 13, [24, 82, 20, 84, 8], ⟨346, true, (3209/25000)⟩⟩]
def state14 : List Endpoint := [⟨346, true, (3209/25000)⟩, ⟨358, true, (35333/250000)⟩, ⟨236, true, (111029/1000000)⟩, ⟨239, true, (11007/40000)⟩, ⟨36, true, (62297/500000)⟩, ⟨18, true, (103763/1000000)⟩, ⟨379, true, (160843/500000)⟩, ⟨138, true, (75473/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 15, [87, 83, 29, 56, 63], ⟨136, true, (27951/250000)⟩⟩, ⟨.polynomial 16, [25, 84, 87, 86, 10], ⟨356, true, (40569/250000)⟩⟩, ⟨.polynomial 79, [20, 82, 55, 90, 49], ⟨48, true, (101373/500000)⟩⟩, ⟨.polynomial 80, [18, 82, 98, 28, 51], ⟨247, true, (90073/500000)⟩⟩, ⟨.polynomial 81, [99, 49, 98, 86, 32], ⟨245, true, (237949/1000000)⟩⟩, ⟨.polynomial 82, [94, 85, 93, 87, 52], ⟨148, true, (246589/1000000)⟩⟩, ⟨.polynomial 83, [63, 30, 104, 93, 78], ⟨157, true, (23373/250000)⟩⟩, ⟨.polynomial 20, [106, 84, 64, 93, 71], ⟨59, true, (159063/1000000)⟩⟩]
def state15 : List Endpoint := [⟨59, true, (159063/1000000)⟩, ⟨157, true, (23373/250000)⟩, ⟨148, true, (246589/1000000)⟩, ⟨245, true, (237949/1000000)⟩, ⟨247, true, (90073/500000)⟩, ⟨48, true, (101373/500000)⟩, ⟨356, true, (40569/250000)⟩, ⟨136, true, (27951/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 21, [106, 94, 0, 32, 80], ⟨579, true, (25729/250000)⟩⟩, ⟨.polynomial 84, [96, 89, 10, 91, 69], ⟨345, true, (125989/1000000)⟩⟩, ⟨.polynomial 22, [8, 1, 96, 48, 20], ⟨357, true, (171381/1000000)⟩⟩, ⟨.polynomial 85, [111, 98, 68, 60, 78], ⟨13, true, (115091/1000000)⟩⟩, ⟨.polynomial 24, [0, 89, 109, 99, 64], ⟨15, true, (70679/500000)⟩⟩, ⟨.polynomial 86, [102, 56, 69, 92, 59], ⟨149, true, (53443/500000)⟩⟩, ⟨.polynomial 27, [65, 91, 111, 100, 84], ⟨139, true, (128283/1000000)⟩⟩, ⟨.polynomial 87, [10, 111, 95, 51, 27, 55, 81], ⟨46, true, (178039/1000000)⟩⟩]
def state16 : List Endpoint := [⟨46, true, (178039/1000000)⟩, ⟨139, true, (128283/1000000)⟩, ⟨149, true, (53443/500000)⟩, ⟨15, true, (70679/500000)⟩, ⟨13, true, (115091/1000000)⟩, ⟨357, true, (171381/1000000)⟩, ⟨345, true, (125989/1000000)⟩, ⟨579, true, (25729/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 88, [93, 32, 1, 38, 102, 21, 80], ⟨89, true, (10867/62500)⟩⟩, ⟨.polynomial 28, [94, 32, 2, 12, 103, 112, 81], ⟨249, true, (244563/500000)⟩⟩, ⟨.polynomial 29, [17, 14, 103, 113, 26, 112, 87], ⟨167, true, (154513/1000000)⟩⟩, ⟨.polynomial 30, [104, 1, 25, 113, 102, 15, 88], ⟨679, true, (140583/1000000)⟩⟩, ⟨.polynomial 89, [119, 112, 106, 120, 12, 69, 87], ⟨39, true, (210883/1000000)⟩⟩, ⟨.polynomial 90, [10, 113, 12, 70, 27, 32, 84], ⟨127, true, (238357/1000000)⟩⟩, ⟨.polynomial 91, [118, 108, 5, 20, 72, 23, 94], ⟨689, true, (64883/500000)⟩⟩, ⟨.polynomial 35, [118, 21, 58, 13, 117, 110, 51], ⟨235, true, (421113/1000000)⟩⟩]
def state17 : List Endpoint := [⟨235, true, (421113/1000000)⟩, ⟨689, true, (64883/500000)⟩, ⟨127, true, (238357/1000000)⟩, ⟨39, true, (210883/1000000)⟩, ⟨679, true, (140583/1000000)⟩, ⟨167, true, (154513/1000000)⟩, ⟨249, true, (244563/500000)⟩, ⟨89, true, (10867/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨235, true, (421113/1000000)⟩, ⟨689, true, (64883/500000)⟩, ⟨127, true, (238357/1000000)⟩, ⟨39, true, (210883/1000000)⟩, ⟨679, true, (140583/1000000)⟩, ⟨167, true, (154513/1000000)⟩, ⟨46, true, (178039/1000000)⟩, ⟨139, true, (128283/1000000)⟩, ⟨149, true, (53443/500000)⟩, ⟨15, true, (70679/500000)⟩, ⟨13, true, (115091/1000000)⟩, ⟨357, true, (171381/1000000)⟩, ⟨345, true, (125989/1000000)⟩, ⟨579, true, (25729/250000)⟩, ⟨157, true, (23373/250000)⟩, ⟨148, true, (246589/1000000)⟩, ⟨245, true, (237949/1000000)⟩, ⟨48, true, (101373/500000)⟩, ⟨356, true, (40569/250000)⟩, ⟨136, true, (27951/250000)⟩, ⟨346, true, (3209/25000)⟩, ⟨358, true, (35333/250000)⟩, ⟨236, true, (111029/1000000)⟩, ⟨239, true, (11007/40000)⟩, ⟨36, true, (62297/500000)⟩, ⟨379, true, (160843/500000)⟩, ⟨138, true, (75473/250000)⟩, ⟨137, true, (17011/50000)⟩, ⟨125, true, (25951/62500)⟩, ⟨248, true, (78151/250000)⟩, ⟨37, true, (74451/200000)⟩, ⟨25, true, (396507/1000000)⟩, ⟨349, true, (243111/500000)⟩, ⟨58, true, (202481/500000)⟩, ⟨179, false, (9641/31250)⟩, ⟨347, true, (190229/1000000)⟩, ⟨67, true, (159931/1000000)⟩, ⟨17, true, (101133/1000000)⟩, ⟨26, true, (64349/500000)⟩, ⟨567, true, (3989/40000)⟩, ⟨156, true, (87411/250000)⟩, ⟨56, true, (89747/250000)⟩, ⟨179, true, (96303/1000000)⟩, ⟨456, true, (6947/50000)⟩, ⟨137, false, (117529/200000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (140473/500000)⟩, ⟨139, false, (33269/62500)⟩, ⟨26, false, (190309/500000)⟩, ⟨159, false, (350051267627/1000000000000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨459, false, (386362395771/1000000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨359, false, (748547/1000000)⟩, ⟨135, false, (219063/250000)⟩, ⟨259, false, (748547/1000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨59, false, (19940543533/31250000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨34, false, (20965042827/25000000000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 35, 36, 41, 44, 45, 46, 47, 49, 51, 57, 60, 62, 63, 64, 67, 69, 70, 71, 72, 73, 76, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 92, [16, 19, 43, 47, 82, 76, 46], ⟨256, true, (36111/200000)⟩⟩, ⟨.polynomial 93, [10, 26, 69, 31, 86, 12, 45], ⟨59, true, (20427/125000)⟩⟩, ⟨.polynomial 94, [33, 27, 83, 5, 88, 25, 56], ⟨27, true, (46157/200000)⟩⟩, ⟨.polynomial 95, [90, 72, 12, 38, 13, 74, 58], ⟨47, true, (116559/1000000)⟩⟩, ⟨.polynomial 96, [19, 22, 30, 47, 81, 44, 50], ⟨568, true, (6351/40000)⟩⟩, ⟨.polynomial 97, [75, 32, 26, 74, 82, 19, 50], ⟨178, true, (10923/62500)⟩⟩, ⟨.polynomial 98, [82, 90, 15, 79, 16, 1, 69], ⟨168, true, (54757/500000)⟩⟩, ⟨.polynomial 39, [94, 49, 16, 32, 17, 20, 62], ⟨79, true, (28337/200000)⟩⟩]
def state18 : List Endpoint := [⟨79, true, (28337/200000)⟩, ⟨168, true, (54757/500000)⟩, ⟨178, true, (10923/62500)⟩, ⟨568, true, (6351/40000)⟩, ⟨47, true, (116559/1000000)⟩, ⟨27, true, (46157/200000)⟩, ⟨59, true, (20427/125000)⟩, ⟨256, true, (36111/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 99, [8, 50, 36, 33, 55, 21, 63], ⟨279, true, (231711/1000000)⟩⟩, ⟨.polynomial 40, [6, 95, 90], ⟨25, true, (83357/200000)⟩⟩, ⟨.polynomial 100, [34, 16, 30], ⟨34, true, (430993/1000000)⟩⟩, ⟨.polynomial 41, [35, 47, 85], ⟨37, true, (15101/40000)⟩⟩, ⟨.polynomial 42, [8, 98, 83], ⟨45, true, (302559/1000000)⟩⟩, ⟨.polynomial 44, [35, 95, 33], ⟨234, true, (332389/1000000)⟩⟩, ⟨.polynomial 45, [36, 13, 32], ⟨235, true, (22693/50000)⟩⟩, ⟨.polynomial 46, [96, 17, 29], ⟨125, true, (424849/1000000)⟩⟩]
def state19 : List Endpoint := [⟨125, true, (424849/1000000)⟩, ⟨235, true, (22693/50000)⟩, ⟨234, true, (332389/1000000)⟩, ⟨45, true, (302559/1000000)⟩, ⟨37, true, (15101/40000)⟩, ⟨34, true, (430993/1000000)⟩, ⟨25, true, (83357/200000)⟩, ⟨279, true, (231711/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 101, [97, 7, 29], ⟨259, true, (427627/1000000)⟩⟩, ⟨.polynomial 48, [35, 71, 89], ⟨569, false, (493271/1000000)⟩⟩, ⟨.polynomial 50, [37, 92, 23], ⟨137, true, (359317/1000000)⟩⟩, ⟨.polynomial 51, [93, 91, 23], ⟨379, true, (326583/1000000)⟩⟩, ⟨.polynomial 102, [93, 92, 21], ⟨389, true, (157883/500000)⟩⟩, ⟨.polynomial 103, [92, 90, 35], ⟨145, true, (69873/250000)⟩⟩, ⟨.polynomial 52, [61, 35, 26], ⟨569, true, (42903/125000)⟩⟩, ⟨.polynomial 54, [13, 79], ⟨29, true, (13977/125000)⟩⟩]
def state20 : List Endpoint := [⟨29, true, (13977/125000)⟩, ⟨569, true, (42903/125000)⟩, ⟨145, true, (69873/250000)⟩, ⟨389, true, (157883/500000)⟩, ⟨379, true, (326583/1000000)⟩, ⟨137, true, (359317/1000000)⟩, ⟨569, false, (493271/1000000)⟩, ⟨259, true, (427627/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 56, [65, 6], ⟨69, true, (18589/100000)⟩⟩, ⟨.polynomial 57, [11], ⟨123, true, (332389/1000000)⟩⟩, ⟨.polynomial 58, [35], ⟨13, true, (70679/500000)⟩⟩, ⟨.polynomial 59, [5], ⟨134, false, (180127/250000)⟩⟩, ⟨.polynomial 60, [40], ⟨135, false, (874011/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [95, 110, 115, 26, 5, 85], ⟨279, false, (265847/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [96, 111, 116, 27, 19, 16, 42], ⟨347, true, (194917/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [97, 112, 117, 28, 4, 5, 2], ⟨137, false, (143639/250000)⟩⟩]
def state21 : List Endpoint := [⟨137, false, (143639/250000)⟩, ⟨347, true, (194917/1000000)⟩, ⟨279, false, (265847/500000)⟩, ⟨135, false, (874011/1000000)⟩, ⟨134, false, (180127/250000)⟩, ⟨13, true, (70679/500000)⟩, ⟨123, true, (332389/1000000)⟩, ⟨69, true, (18589/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [98, 113, 118, 29, 49, 61, 102], ⟨478, true, (13739/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [98, 112, 117, 71, 20, 49, 103], ⟨456, true, (75593/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [97, 45, 120, 22, 43, 110], ⟨157, true, (12663/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [98, 46, 121, 23, 33, 110], ⟨579, true, (52809/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [99, 47, 122, 24, 121, 43, 104], ⟨179, true, (12093/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [99, 110, 121, 61, 33, 6, 4], ⟨467, true, (67473/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [100, 111, 122, 62, 75, 19, 32], ⟨167, true, (162877/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [101, 112, 123, 63, 31, 19, 106], ⟨679, true, (141841/1000000)⟩⟩]
def state22 : List Endpoint := [⟨679, true, (141841/1000000)⟩, ⟨167, true, (162877/1000000)⟩, ⟨467, true, (67473/500000)⟩, ⟨179, true, (12093/125000)⟩, ⟨579, true, (52809/500000)⟩, ⟨157, true, (12663/125000)⟩, ⟨456, true, (75593/500000)⟩, ⟨478, true, (13739/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨679, true, (141841/1000000)⟩, ⟨167, true, (162877/1000000)⟩, ⟨467, true, (67473/500000)⟩, ⟨179, true, (12093/125000)⟩, ⟨579, true, (52809/500000)⟩, ⟨157, true, (12663/125000)⟩, ⟨456, true, (75593/500000)⟩, ⟨137, false, (143639/250000)⟩, ⟨279, false, (265847/500000)⟩, ⟨135, false, (874011/1000000)⟩, ⟨134, false, (180127/250000)⟩, ⟨13, true, (70679/500000)⟩, ⟨123, true, (332389/1000000)⟩, ⟨69, true, (18589/100000)⟩, ⟨29, true, (13977/125000)⟩, ⟨569, true, (42903/125000)⟩, ⟨145, true, (69873/250000)⟩, ⟨389, true, (157883/500000)⟩, ⟨379, true, (326583/1000000)⟩, ⟨569, false, (493271/1000000)⟩, ⟨259, true, (427627/1000000)⟩, ⟨125, true, (424849/1000000)⟩, ⟨235, true, (22693/50000)⟩, ⟨234, true, (332389/1000000)⟩, ⟨45, true, (302559/1000000)⟩, ⟨25, true, (83357/200000)⟩, ⟨279, true, (231711/1000000)⟩, ⟨168, true, (54757/500000)⟩, ⟨59, true, (20427/125000)⟩, ⟨256, true, (36111/200000)⟩, ⟨39, true, (210883/1000000)⟩, ⟨46, true, (178039/1000000)⟩, ⟨139, true, (128283/1000000)⟩, ⟨149, true, (53443/500000)⟩, ⟨15, true, (70679/500000)⟩, ⟨357, true, (171381/1000000)⟩, ⟨345, true, (125989/1000000)⟩, ⟨356, true, (40569/250000)⟩, ⟨136, true, (27951/250000)⟩, ⟨346, true, (3209/25000)⟩, ⟨358, true, (35333/250000)⟩, ⟨236, true, (111029/1000000)⟩, ⟨248, true, (78151/250000)⟩, ⟨349, true, (243111/500000)⟩, ⟨58, true, (202481/500000)⟩, ⟨179, false, (9641/31250)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (33269/62500)⟩, ⟨26, false, (190309/500000)⟩, ⟨159, false, (350051267627/1000000000000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨459, false, (386362395771/1000000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨359, false, (748547/1000000)⟩, ⟨259, false, (748547/1000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨59, false, (19940543533/31250000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨34, false, (20965042827/25000000000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 30, 31, 33, 38, 39, 43, 46, 47, 48, 49, 51, 52, 58, 59, 60, 61, 62, 69, 72, 73, 74, 85, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [58, 39, 79, 41, 25, 84, 24], ⟨56, true, (380457/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [59, 40, 80, 42, 22, 74, 17], ⟨156, true, (183379/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 41, 81, 43, 80, 37, 70], ⟨567, true, (104119/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [60, 40, 32, 44, 45, 77, 70], ⟨468, true, (140607/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [58, 8, 30, 82, 27, 40, 47], ⟨347, true, (199867/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,3, false⟩, [14, 3, 43, 42, 27, 17], ⟨236, true, (29943/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [59, 21, 75, 43, 92, 31, 20], ⟨26, true, (68653/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,3, false⟩, [60, 22, 76, 44, 91, 37], ⟨36, true, (131939/1000000)⟩⟩]
def state23 : List Endpoint := [⟨36, true, (131939/1000000)⟩, ⟨26, true, (68653/500000)⟩, ⟨236, true, (29943/250000)⟩, ⟨347, true, (199867/1000000)⟩, ⟨468, true, (140607/1000000)⟩, ⟨567, true, (104119/1000000)⟩, ⟨156, true, (183379/500000)⟩, ⟨56, true, (380457/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 0,5, false⟩, [61, 23, 77, 45, 69, 36], ⟨56, false, (541999/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [62, 24, 78, 46, 20, 43, 91], ⟨16, true, (121181/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,1, true⟩, [63, 25, 79, 47, 22, 31, 87], ⟨126, true, (243993/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [64, 26, 80, 48, 84, 43], ⟨136, true, (114033/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,5, true⟩, [65, 27, 81, 49, 58, 63], ⟨456, false, (301513/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [66, 17, 31, 48, 99, 38, 27], ⟨27, true, (238571/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [67, 18, 32, 49, 25, 48, 96], ⟨17, true, (120921/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [68, 19, 33, 50, 27, 36, 92], ⟨127, true, (271559/1000000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (271559/1000000)⟩, ⟨17, true, (120921/1000000)⟩, ⟨27, true, (238571/1000000)⟩, ⟨456, false, (301513/1000000)⟩, ⟨136, true, (114033/1000000)⟩, ⟨126, true, (243993/1000000)⟩, ⟨16, true, (121181/1000000)⟩, ⟨56, false, (541999/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [69, 20, 34, 51, 69], ⟨379, false, (117887/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,5, false⟩, [0, 17, 86, 88, 74, 95, 37], ⟨256, false, (350607/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [1, 18, 87, 89, 13, 61], ⟨346, true, (8457/62500)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [2, 19, 88, 90, 54, 91], ⟨356, true, (10667/62500)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [3, 20, 89, 91, 30, 86, 53], ⟨146, false, (79377/200000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 1,9, false⟩, [4, 21, 90, 92, 68, 66], ⟨169, false, (76637/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [74, 27, 88, 90, 53, 21, 12], ⟨67, true, (9253/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [75, 28, 89, 91, 46, 45, 35], ⟨237, true, (71309/200000)⟩⟩]
def state25 : List Endpoint := [⟨237, true, (71309/200000)⟩, ⟨67, true, (9253/50000)⟩, ⟨169, false, (76637/200000)⟩, ⟨146, false, (79377/200000)⟩, ⟨356, true, (10667/62500)⟩, ⟨346, true, (8457/62500)⟩, ⟨256, false, (350607/1000000)⟩, ⟨379, false, (117887/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 3,4, false⟩, [43, 24, 28, 21, 60, 5, 67], ⟨347, true, (102011/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [44, 25, 29, 22, 5, 97], ⟨357, true, (22879/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,8, false⟩, [45, 26, 30, 23, 66, 96, 43], ⟨378, true, (153919/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 1,9, false⟩, [46, 27, 31, 24, 76, 5], ⟨179, false, (36597/125000)⟩⟩, ⟨.polynomial 0, [14, 111, 106], ⟨25, true, (424571/1000000)⟩⟩, ⟨.polynomial 1, [22, 110, 105], ⟨28, true, (161653/500000)⟩⟩, ⟨.polynomial 63, [22, 61, 11], ⟨34, true, (44529/100000)⟩⟩, ⟨.polynomial 64, [23, 8, 102], ⟨37, true, (409999/1000000)⟩⟩]
def state26 : List Endpoint := [⟨37, true, (409999/1000000)⟩, ⟨34, true, (44529/100000)⟩, ⟨28, true, (161653/500000)⟩, ⟨25, true, (424571/1000000)⟩, ⟨179, false, (36597/125000)⟩, ⟨378, true, (153919/1000000)⟩, ⟨357, true, (22879/125000)⟩, ⟨347, true, (102011/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 104, [115, 9, 29], ⟨56, true, (382179/1000000)⟩⟩, ⟨.polynomial 66, [27, 112, 14], ⟨234, true, (87021/250000)⟩⟩, ⟨.polynomial 67, [28, 63, 14], ⟨235, true, (470999/1000000)⟩⟩, ⟨.polynomial 69, [114, 111, 31], ⟨248, true, (326607/1000000)⟩⟩, ⟨.polynomial 70, [114, 20, 41], ⟨125, true, (465863/1000000)⟩⟩, ⟨.polynomial 3, [90, 17, 106], ⟨569, false, (3879/8000)⟩⟩, ⟨.polynomial 71, [91, 12, 42], ⟨379, false, (459897/1000000)⟩⟩, ⟨.polynomial 72, [27, 110, 40], ⟨137, true, (36991/100000)⟩⟩]
def state27 : List Endpoint := [⟨137, true, (36991/100000)⟩, ⟨379, false, (459897/1000000)⟩, ⟨569, false, (3879/8000)⟩, ⟨125, true, (465863/1000000)⟩, ⟨248, true, (326607/1000000)⟩, ⟨235, true, (470999/1000000)⟩, ⟨234, true, (87021/250000)⟩, ⟨56, true, (382179/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨137, true, (36991/100000)⟩, ⟨379, false, (459897/1000000)⟩, ⟨569, false, (3879/8000)⟩, ⟨125, true, (465863/1000000)⟩, ⟨248, true, (326607/1000000)⟩, ⟨235, true, (470999/1000000)⟩, ⟨234, true, (87021/250000)⟩, ⟨56, true, (382179/1000000)⟩, ⟨37, true, (409999/1000000)⟩, ⟨34, true, (44529/100000)⟩, ⟨28, true, (161653/500000)⟩, ⟨25, true, (424571/1000000)⟩, ⟨179, false, (36597/125000)⟩, ⟨378, true, (153919/1000000)⟩, ⟨357, true, (22879/125000)⟩, ⟨347, true, (102011/500000)⟩, ⟨237, true, (71309/200000)⟩, ⟨67, true, (9253/50000)⟩, ⟨146, false, (79377/200000)⟩, ⟨356, true, (10667/62500)⟩, ⟨256, false, (350607/1000000)⟩, ⟨17, true, (120921/1000000)⟩, ⟨456, false, (301513/1000000)⟩, ⟨136, true, (114033/1000000)⟩, ⟨126, true, (243993/1000000)⟩, ⟨16, true, (121181/1000000)⟩, ⟨56, false, (541999/1000000)⟩, ⟨26, true, (68653/500000)⟩, ⟨468, true, (140607/1000000)⟩, ⟨567, true, (104119/1000000)⟩, ⟨679, true, (141841/1000000)⟩, ⟨167, true, (162877/1000000)⟩, ⟨467, true, (67473/500000)⟩, ⟨179, true, (12093/125000)⟩, ⟨157, true, (12663/125000)⟩, ⟨456, true, (75593/500000)⟩, ⟨137, false, (143639/250000)⟩, ⟨279, false, (265847/500000)⟩, ⟨135, false, (874011/1000000)⟩, ⟨134, false, (180127/250000)⟩, ⟨13, true, (70679/500000)⟩, ⟨123, true, (332389/1000000)⟩, ⟨69, true, (18589/100000)⟩, ⟨29, true, (13977/125000)⟩, ⟨389, true, (157883/500000)⟩, ⟨45, true, (302559/1000000)⟩, ⟨168, true, (54757/500000)⟩, ⟨139, true, (128283/1000000)⟩, ⟨15, true, (70679/500000)⟩, ⟨345, true, (125989/1000000)⟩, ⟨349, true, (243111/500000)⟩, ⟨58, true, (202481/500000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (33269/62500)⟩, ⟨26, false, (190309/500000)⟩, ⟨159, false, (350051267627/1000000000000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨359, false, (748547/1000000)⟩, ⟨259, false, (748547/1000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨59, false, (19940543533/31250000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨34, false, (20965042827/25000000000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 25, 27, 28, 29, 30, 31, 33, 36, 37, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 57, 64, 67, 72, 74, 76, 83, 84, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 73, [23, 75, 46], ⟨138, true, (316547/1000000)⟩⟩, ⟨.polynomial 74, [77, 75, 31], ⟨379, true, (327841/1000000)⟩⟩, ⟨.polynomial 4, [75, 73, 36], ⟨145, true, (35913/125000)⟩⟩, ⟨.polynomial 105, [37, 32, 34], ⟨156, true, (3683/10000)⟩⟩, ⟨.polynomial 75, [94, 55, 14, 52, 73], ⟨18, true, (7551/62500)⟩⟩, ⟨.polynomial 8, [94, 52, 45, 82, 43], ⟨39, true, (42821/200000)⟩⟩, ⟨.polynomial 76, [11, 53, 47, 83, 44], ⟨239, true, (333061/1000000)⟩⟩, ⟨.polynomial 77, [23, 81, 0, 83, 8], ⟨236, true, (139451/1000000)⟩⟩]
def state28 : List Endpoint := [⟨236, true, (139451/1000000)⟩, ⟨239, true, (333061/1000000)⟩, ⟨39, true, (42821/200000)⟩, ⟨18, true, (7551/62500)⟩, ⟨156, true, (3683/10000)⟩, ⟨145, true, (35913/125000)⟩, ⟨379, true, (327841/1000000)⟩, ⟨138, true, (316547/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 78, [57, 7, 87, 86, 47], ⟨358, true, (14493/100000)⟩⟩, ⟨.polynomial 13, [24, 83, 59, 85, 10], ⟨346, true, (6979/50000)⟩⟩, ⟨.polynomial 15, [88, 84, 29, 57, 68], ⟨136, true, (7217/62500)⟩⟩, ⟨.polynomial 16, [25, 85, 88, 87, 12], ⟨356, true, (22169/125000)⟩⟩, ⟨.polynomial 106, [88, 56, 86, 25, 13], ⟨368, true, (94979/1000000)⟩⟩, ⟨.polynomial 79, [22, 85, 58, 92, 65], ⟨48, true, (227287/1000000)⟩⟩, ⟨.polynomial 81, [99, 49, 98, 11, 32], ⟨245, true, (135057/500000)⟩⟩, ⟨.polynomial 107, [100, 47, 99, 86, 33], ⟨247, true, (202801/1000000)⟩⟩]
def state29 : List Endpoint := [⟨247, true, (202801/1000000)⟩, ⟨245, true, (135057/500000)⟩, ⟨48, true, (227287/1000000)⟩, ⟨368, true, (94979/1000000)⟩, ⟨356, true, (22169/125000)⟩, ⟨136, true, (7217/62500)⟩, ⟨346, true, (6979/50000)⟩, ⟨358, true, (14493/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 82, [96, 88, 95, 13, 68], ⟨148, true, (249113/1000000)⟩⟩, ⟨.polynomial 83, [65, 31, 105, 95, 83], ⟨157, true, (103183/1000000)⟩⟩, ⟨.polynomial 20, [107, 88, 66, 95, 56], ⟨59, true, (186089/1000000)⟩⟩, ⟨.polynomial 21, [107, 96, 0, 33, 85], ⟨579, true, (112527/1000000)⟩⟩, ⟨.polynomial 84, [98, 92, 11, 17, 76], ⟨345, true, (128663/1000000)⟩⟩, ⟨.polynomial 22, [9, 1, 98, 50, 23], ⟨357, true, (23773/125000)⟩⟩, ⟨.polynomial 24, [62, 92, 109, 100, 75], ⟨15, true, (145947/1000000)⟩⟩, ⟨.polynomial 86, [103, 56, 70, 94, 59], ⟨149, true, (110403/1000000)⟩⟩]
def state30 : List Endpoint := [⟨149, true, (110403/1000000)⟩, ⟨15, true, (145947/1000000)⟩, ⟨357, true, (23773/125000)⟩, ⟨345, true, (128663/1000000)⟩, ⟨579, true, (112527/1000000)⟩, ⟨59, true, (186089/1000000)⟩, ⟨157, true, (103183/1000000)⟩, ⟨148, true, (249113/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 108, [31, 98, 66, 12, 26], ⟨36, true, (28259/200000)⟩⟩, ⟨.polynomial 27, [19, 95, 112, 102, 89], ⟨139, true, (2068/15625)⟩⟩, ⟨.polynomial 87, [11, 112, 98, 53, 30, 33, 86], ⟨46, true, (39597/200000)⟩⟩, ⟨.polynomial 109, [97, 35, 1, 115, 104, 48, 65], ⟨79, true, (6149/40000)⟩⟩, ⟨.polynomial 110, [33, 115, 106, 71, 69, 9, 89], ⟨39, true, (111197/500000)⟩⟩, ⟨.polynomial 111, [109, 1, 100, 0, 44, 116, 65], ⟨49, true, (3304/15625)⟩⟩, ⟨.polynomial 112, [76, 0, 58, 117, 13, 72, 48], ⟨89, true, (207973/1000000)⟩⟩, ⟨.polynomial 28, [101, 37, 5, 16, 108, 116, 69], ⟨249, true, (31291/62500)⟩⟩]
def state31 : List Endpoint := [⟨249, true, (31291/62500)⟩, ⟨89, true, (207973/1000000)⟩, ⟨49, true, (3304/15625)⟩, ⟨39, true, (111197/500000)⟩, ⟨79, true, (6149/40000)⟩, ⟨46, true, (39597/200000)⟩, ⟨139, true, (2068/15625)⟩, ⟨36, true, (28259/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 29, [21, 16, 108, 117, 32, 116, 95], ⟨167, true, (163723/1000000)⟩⟩, ⟨.polynomial 30, [109, 1, 31, 117, 107, 17, 96], ⟨679, true, (29261/200000)⟩⟩, ⟨.polynomial 89, [123, 116, 111, 124, 15, 75, 95], ⟨39, true, (46343/200000)⟩⟩, ⟨.polynomial 90, [13, 117, 15, 76, 33, 38, 93], ⟨127, true, (277629/1000000)⟩⟩, ⟨.polynomial 34, [61, 27, 122, 114, 31, 24, 102], ⟨168, true, (14769/125000)⟩⟩, ⟨.polynomial 91, [123, 114, 6, 25, 79, 28, 103], ⟨689, true, (2289/15625)⟩⟩, ⟨.polynomial 35, [123, 26, 62, 17, 122, 116, 100], ⟨146, true, (63573/250000)⟩⟩, ⟨.polynomial 35, [124, 27, 63, 18, 123, 117, 57], ⟨235, true, (479609/1000000)⟩⟩]
def state32 : List Endpoint := [⟨235, true, (479609/1000000)⟩, ⟨146, true, (63573/250000)⟩, ⟨689, true, (2289/15625)⟩, ⟨168, true, (14769/125000)⟩, ⟨127, true, (277629/1000000)⟩, ⟨39, true, (46343/200000)⟩, ⟨679, true, (29261/200000)⟩, ⟨167, true, (163723/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨235, true, (479609/1000000)⟩, ⟨146, true, (63573/250000)⟩, ⟨689, true, (2289/15625)⟩, ⟨168, true, (14769/125000)⟩, ⟨127, true, (277629/1000000)⟩, ⟨39, true, (46343/200000)⟩, ⟨679, true, (29261/200000)⟩, ⟨167, true, (163723/1000000)⟩, ⟨46, true, (39597/200000)⟩, ⟨139, true, (2068/15625)⟩, ⟨36, true, (28259/200000)⟩, ⟨149, true, (110403/1000000)⟩, ⟨15, true, (145947/1000000)⟩, ⟨357, true, (23773/125000)⟩, ⟨345, true, (128663/1000000)⟩, ⟨579, true, (112527/1000000)⟩, ⟨59, true, (186089/1000000)⟩, ⟨157, true, (103183/1000000)⟩, ⟨148, true, (249113/1000000)⟩, ⟨245, true, (135057/500000)⟩, ⟨48, true, (227287/1000000)⟩, ⟨368, true, (94979/1000000)⟩, ⟨356, true, (22169/125000)⟩, ⟨136, true, (7217/62500)⟩, ⟨346, true, (6979/50000)⟩, ⟨236, true, (139451/1000000)⟩, ⟨239, true, (333061/1000000)⟩, ⟨156, true, (3683/10000)⟩, ⟨145, true, (35913/125000)⟩, ⟨379, true, (327841/1000000)⟩, ⟨137, true, (36991/100000)⟩, ⟨125, true, (465863/1000000)⟩, ⟨248, true, (326607/1000000)⟩, ⟨56, true, (382179/1000000)⟩, ⟨34, true, (44529/100000)⟩, ⟨25, true, (424571/1000000)⟩, ⟨179, false, (36597/125000)⟩, ⟨347, true, (102011/500000)⟩, ⟨67, true, (9253/50000)⟩, ⟨146, false, (79377/200000)⟩, ⟨256, false, (350607/1000000)⟩, ⟨17, true, (120921/1000000)⟩, ⟨456, false, (301513/1000000)⟩, ⟨56, false, (541999/1000000)⟩, ⟨26, true, (68653/500000)⟩, ⟨468, true, (140607/1000000)⟩, ⟨567, true, (104119/1000000)⟩, ⟨179, true, (12093/125000)⟩, ⟨456, true, (75593/500000)⟩, ⟨137, false, (143639/250000)⟩, ⟨279, false, (265847/500000)⟩, ⟨135, false, (874011/1000000)⟩, ⟨134, false, (180127/250000)⟩, ⟨13, true, (70679/500000)⟩, ⟨123, true, (332389/1000000)⟩, ⟨349, true, (243111/500000)⟩, ⟨345, false, (153/500)⟩, ⟨26, false, (190309/500000)⟩, ⟨159, false, (350051267627/1000000000000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨359, false, (748547/1000000)⟩, ⟨259, false, (748547/1000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨34, false, (20965042827/25000000000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 36, 37, 38, 40, 43, 44, 47, 49, 51, 52, 55, 57, 58, 60, 61, 62, 66, 67, 68, 69, 73, 75, 76, 77, 78, 79, 80, 81, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 92, [19, 23, 48, 54, 85, 79, 52], ⟨256, true, (101307/500000)⟩⟩, ⟨.polynomial 94, [36, 30, 85, 6, 90, 27, 62], ⟨27, true, (256117/1000000)⟩⟩, ⟨.polynomial 113, [21, 31, 77, 28, 86, 57, 63], ⟨247, true, (22009/100000)⟩⟩, ⟨.polynomial 114, [2, 32, 49, 29, 87, 79, 64], ⟨267, true, (7331/50000)⟩⟩, ⟨.polynomial 95, [94, 77, 16, 41, 57, 79, 55], ⟨47, true, (24591/200000)⟩⟩, ⟨.polynomial 115, [8, 80, 50, 22, 23, 51, 44], ⟨578, true, (129593/1000000)⟩⟩, ⟨.polynomial 116, [20, 9, 80, 29, 86, 33, 45], ⟨358, true, (75831/500000)⟩⟩, ⟨.polynomial 117, [41, 54, 62, 48, 12, 80, 56], ⟨49, true, (107407/500000)⟩⟩]
def state33 : List Endpoint := [⟨49, true, (107407/500000)⟩, ⟨358, true, (75831/500000)⟩, ⟨578, true, (129593/1000000)⟩, ⟨47, true, (24591/200000)⟩, ⟨267, true, (7331/50000)⟩, ⟨247, true, (22009/100000)⟩, ⟨27, true, (256117/1000000)⟩, ⟨256, true, (101307/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 97, [82, 38, 1, 81, 88, 25, 64], ⟨178, true, (47469/250000)⟩⟩, ⟨.polynomial 118, [23, 12, 37, 30, 88, 54, 61], ⟨568, true, (38881/200000)⟩⟩, ⟨.polynomial 99, [10, 57, 41, 39, 64, 25, 61], ⟨279, true, (270627/1000000)⟩⟩, ⟨.polynomial 40, [9, 100, 95], ⟨25, true, (442117/1000000)⟩⟩, ⟨.polynomial 119, [22, 45, 34], ⟨35, true, (350413/500000)⟩⟩, ⟨.polynomial 41, [23, 51, 90], ⟨37, true, (83871/200000)⟩⟩, ⟨.polynomial 120, [24, 101, 35], ⟨38, true, (164637/500000)⟩⟩, ⟨.polynomial 42, [10, 104, 90], ⟨45, true, (61791/200000)⟩⟩]
def state34 : List Endpoint := [⟨45, true, (61791/200000)⟩, ⟨38, true, (164637/500000)⟩, ⟨37, true, (83871/200000)⟩, ⟨35, true, (350413/500000)⟩, ⟨25, true, (442117/1000000)⟩, ⟨279, true, (270627/1000000)⟩, ⟨568, true, (38881/200000)⟩, ⟨178, true, (47469/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 44, [41, 101, 40], ⟨234, true, (372031/1000000)⟩⟩, ⟨.polynomial 45, [42, 16, 39], ⟨235, true, (519417/1000000)⟩⟩, ⟨.polynomial 121, [43, 14, 95], ⟨237, true, (379071/1000000)⟩⟩, ⟨.polynomial 122, [104, 59, 61], ⟨245, false, (6989/12500)⟩⟩, ⟨.polynomial 46, [104, 24, 37], ⟨125, true, (118453/250000)⟩⟩, ⟨.polynomial 101, [105, 10, 36], ⟨259, true, (238077/500000)⟩⟩, ⟨.polynomial 47, [73, 100, 80], ⟨139, false, (530063/1000000)⟩⟩, ⟨.polynomial 48, [45, 84, 99], ⟨569, false, (95639/200000)⟩⟩]
def state35 : List Endpoint := [⟨569, false, (95639/200000)⟩, ⟨139, false, (530063/1000000)⟩, ⟨259, true, (238077/500000)⟩, ⟨125, true, (118453/250000)⟩, ⟨245, false, (6989/12500)⟩, ⟨237, true, (379071/1000000)⟩, ⟨235, true, (519417/1000000)⟩, ⟨234, true, (372031/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 49, [37, 85, 39], ⟨379, false, (111459/250000)⟩⟩, ⟨.polynomial 50, [48, 102, 32], ⟨137, true, (74439/200000)⟩⟩, ⟨.polynomial 51, [103, 102, 32], ⟨379, true, (66461/200000)⟩⟩, ⟨.polynomial 102, [48, 103, 29], ⟨389, true, (13379/40000)⟩⟩, ⟨.polynomial 103, [103, 101, 45], ⟨145, true, (289183/1000000)⟩⟩, ⟨.polynomial 52, [75, 44, 35], ⟨569, true, (362951/1000000)⟩⟩, ⟨.polynomial 123, [28, 80], ⟨29, true, (61501/500000)⟩⟩, ⟨.polynomial 124, [17, 6], ⟨39, true, (118297/500000)⟩⟩]
def state36 : List Endpoint := [⟨39, true, (118297/500000)⟩, ⟨29, true, (61501/500000)⟩, ⟨569, true, (362951/1000000)⟩, ⟨145, true, (289183/1000000)⟩, ⟨389, true, (13379/40000)⟩, ⟨379, true, (66461/200000)⟩, ⟨137, true, (74439/200000)⟩, ⟨379, false, (111459/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 56, [65, 8], ⟨69, true, (203531/1000000)⟩⟩, ⟨.polynomial 57, [16], ⟨123, true, (372031/1000000)⟩⟩, ⟨.polynomial 58, [46], ⟨13, true, (145947/1000000)⟩⟩, ⟨.polynomial 59, [6], ⟨134, false, (710817/1000000)⟩⟩, ⟨.polynomial 60, [50], ⟨135, false, (871337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [108, 121, 126, 35, 6, 99], ⟨279, false, (530187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [109, 122, 127, 36, 58, 70, 112], ⟨478, true, (28517/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [109, 121, 126, 83, 23, 58, 113], ⟨456, true, (31503/200000)⟩⟩]
def state37 : List Endpoint := [⟨456, true, (31503/200000)⟩, ⟨478, true, (28517/200000)⟩, ⟨279, false, (530187/1000000)⟩, ⟨135, false, (871337/1000000)⟩, ⟨134, false, (710817/1000000)⟩, ⟨13, true, (145947/1000000)⟩, ⟨123, true, (372031/1000000)⟩, ⟨69, true, (203531/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨456, true, (31503/200000)⟩, ⟨478, true, (28517/200000)⟩, ⟨279, false, (530187/1000000)⟩, ⟨135, false, (871337/1000000)⟩, ⟨134, false, (710817/1000000)⟩, ⟨13, true, (145947/1000000)⟩, ⟨123, true, (372031/1000000)⟩, ⟨69, true, (203531/1000000)⟩, ⟨39, true, (118297/500000)⟩, ⟨29, true, (61501/500000)⟩, ⟨569, true, (362951/1000000)⟩, ⟨389, true, (13379/40000)⟩, ⟨379, true, (66461/200000)⟩, ⟨137, true, (74439/200000)⟩, ⟨569, false, (95639/200000)⟩, ⟨139, false, (530063/1000000)⟩, ⟨259, true, (238077/500000)⟩, ⟨125, true, (118453/250000)⟩, ⟨245, false, (6989/12500)⟩, ⟨237, true, (379071/1000000)⟩, ⟨235, true, (519417/1000000)⟩, ⟨234, true, (372031/1000000)⟩, ⟨45, true, (61791/200000)⟩, ⟨38, true, (164637/500000)⟩, ⟨37, true, (83871/200000)⟩, ⟨35, true, (350413/500000)⟩, ⟨25, true, (442117/1000000)⟩, ⟨279, true, (270627/1000000)⟩, ⟨568, true, (38881/200000)⟩, ⟨178, true, (47469/250000)⟩, ⟨49, true, (107407/500000)⟩, ⟨358, true, (75831/500000)⟩, ⟨578, true, (129593/1000000)⟩, ⟨47, true, (24591/200000)⟩, ⟨247, true, (22009/100000)⟩, ⟨256, true, (101307/500000)⟩, ⟨146, true, (63573/250000)⟩, ⟨689, true, (2289/15625)⟩, ⟨168, true, (14769/125000)⟩, ⟨679, true, (29261/200000)⟩, ⟨46, true, (39597/200000)⟩, ⟨139, true, (2068/15625)⟩, ⟨36, true, (28259/200000)⟩, ⟨149, true, (110403/1000000)⟩, ⟨15, true, (145947/1000000)⟩, ⟨357, true, (23773/125000)⟩, ⟨345, true, (128663/1000000)⟩, ⟨59, true, (186089/1000000)⟩, ⟨368, true, (94979/1000000)⟩, ⟨356, true, (22169/125000)⟩, ⟨346, true, (6979/50000)⟩, ⟨236, true, (139451/1000000)⟩, ⟨239, true, (333061/1000000)⟩, ⟨248, true, (326607/1000000)⟩, ⟨56, true, (382179/1000000)⟩, ⟨179, false, (36597/125000)⟩, ⟨67, true, (9253/50000)⟩, ⟨17, true, (120921/1000000)⟩, ⟨56, false, (541999/1000000)⟩, ⟨26, true, (68653/500000)⟩, ⟨567, true, (104119/1000000)⟩, ⟨349, true, (243111/500000)⟩, ⟨345, false, (153/500)⟩, ⟨26, false, (190309/500000)⟩, ⟨159, false, (350051267627/1000000000000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨359, false, (748547/1000000)⟩, ⟨259, false, (748547/1000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨34, false, (20965042827/25000000000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 39, 41, 42, 43, 46, 48, 49, 50, 51, 52, 53, 54, 56, 61, 62, 64, 65, 66, 72, 73, 76, 78, 81, 83, 84, 86, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [76, 87, 92, 59, 33, 34, 1], ⟨467, true, (71827/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 50, 55, 43, 94, 42, 78], ⟨169, true, (110163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [76, 47, 96, 26, 7, 5], ⟨137, false, (111613/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [77, 48, 97, 27, 47, 87], ⟨157, true, (105333/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [78, 49, 98, 28, 51, 87], ⟨579, true, (57023/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [79, 50, 99, 29, 98, 46, 82], ⟨179, true, (12147/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [79, 54, 98, 48, 63, 19, 35], ⟨167, true, (182527/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [65, 67, 63, 101, 30, 38, 55], ⟨378, true, (159341/1000000)⟩⟩]
def state38 : List Endpoint := [⟨378, true, (159341/1000000)⟩, ⟨167, true, (182527/1000000)⟩, ⟨179, true, (12147/125000)⟩, ⟨579, true, (57023/500000)⟩, ⟨157, true, (105333/1000000)⟩, ⟨137, false, (111613/200000)⟩, ⟨169, true, (110163/1000000)⟩, ⟨467, true, (71827/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [80, 58, 98, 59, 34, 33, 30], ⟨56, true, (392901/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [81, 59, 99, 60, 98, 54, 89], ⟨567, true, (106787/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [81, 59, 45, 61, 63, 95, 89], ⟨468, true, (37087/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [79, 6, 38, 100, 32, 57, 72], ⟨347, true, (42033/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [79, 22, 93, 61, 108, 38, 21], ⟨26, true, (71741/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,3, false⟩, [80, 23, 94, 62, 38, 21], ⟨36, true, (71563/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,5, false⟩, [81, 24, 95, 63, 88, 61], ⟨56, false, (64461/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [82, 25, 96, 64, 20, 59, 108], ⟨16, true, (501/4000)⟩⟩]
def state39 : List Endpoint := [⟨16, true, (501/4000)⟩, ⟨56, false, (64461/125000)⟩, ⟨36, true, (71563/500000)⟩, ⟨26, true, (71741/500000)⟩, ⟨347, true, (42033/200000)⟩, ⟨468, true, (37087/250000)⟩, ⟨567, true, (106787/1000000)⟩, ⟨56, true, (392901/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 2,1, true⟩, [83, 26, 97, 65, 22, 33, 104], ⟨126, true, (275607/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [84, 27, 98, 66, 101, 58], ⟨136, true, (5879/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [85, 28, 99, 67, 21, 95], ⟨156, false, (534603/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [86, 14, 31, 64, 24, 63, 112], ⟨17, true, (124571/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [87, 15, 32, 65, 26, 37, 108], ⟨127, true, (304567/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [88, 16, 33, 66, 88], ⟨379, false, (444317/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,4, false⟩, [0, 61, 103, 104, 97, 55, 52], ⟨46, false, (26053/62500)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,3, false⟩, [1, 62, 104, 105, 42, 75], ⟨236, true, (2329/15625)⟩⟩]
def state40 : List Endpoint := [⟨236, true, (2329/15625)⟩, ⟨46, false, (26053/62500)⟩, ⟨379, false, (444317/1000000)⟩, ⟨127, true, (304567/1000000)⟩, ⟨17, true, (124571/1000000)⟩, ⟨156, false, (534603/1000000)⟩, ⟨136, true, (5879/50000)⟩, ⟨126, true, (275607/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 2,5, false⟩, [2, 63, 105, 106, 95, 113, 40], ⟨256, false, (316061/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [3, 64, 106, 107, 13, 86], ⟨346, true, (911/6250)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [4, 65, 107, 108, 71, 109], ⟨356, true, (46267/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,8, false⟩, [5, 66, 108, 109, 19, 38], ⟨368, true, (323/3125)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [6, 67, 109, 110, 32, 106, 71], ⟨146, false, (370681/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 1,7, false⟩, [7, 68, 110, 111, 26, 23], ⟨167, false, (76027/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 1,9, false⟩, [8, 69, 111, 112, 45, 85], ⟨169, false, (369449/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [97, 27, 109, 111, 71, 22, 15], ⟨67, true, (9743/50000)⟩⟩]
def state41 : List Endpoint := [⟨67, true, (9743/50000)⟩, ⟨169, false, (369449/1000000)⟩, ⟨167, false, (76027/250000)⟩, ⟨146, false, (370681/1000000)⟩, ⟨368, true, (323/3125)⟩, ⟨356, true, (46267/250000)⟩, ⟨346, true, (911/6250)⟩, ⟨256, false, (316061/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨67, true, (9743/50000)⟩, ⟨169, false, (369449/1000000)⟩, ⟨167, false, (76027/250000)⟩, ⟨146, false, (370681/1000000)⟩, ⟨368, true, (323/3125)⟩, ⟨356, true, (46267/250000)⟩, ⟨346, true, (911/6250)⟩, ⟨256, false, (316061/1000000)⟩, ⟨236, true, (2329/15625)⟩, ⟨46, false, (26053/62500)⟩, ⟨127, true, (304567/1000000)⟩, ⟨17, true, (124571/1000000)⟩, ⟨156, false, (534603/1000000)⟩, ⟨136, true, (5879/50000)⟩, ⟨126, true, (275607/1000000)⟩, ⟨16, true, (501/4000)⟩, ⟨56, false, (64461/125000)⟩, ⟨36, true, (71563/500000)⟩, ⟨26, true, (71741/500000)⟩, ⟨468, true, (37087/250000)⟩, ⟨567, true, (106787/1000000)⟩, ⟨56, true, (392901/1000000)⟩, ⟨167, true, (182527/1000000)⟩, ⟨179, true, (12147/125000)⟩, ⟨579, true, (57023/500000)⟩, ⟨157, true, (105333/1000000)⟩, ⟨137, false, (111613/200000)⟩, ⟨169, true, (110163/1000000)⟩, ⟨467, true, (71827/500000)⟩, ⟨456, true, (31503/200000)⟩, ⟨279, false, (530187/1000000)⟩, ⟨135, false, (871337/1000000)⟩, ⟨134, false, (710817/1000000)⟩, ⟨13, true, (145947/1000000)⟩, ⟨123, true, (372031/1000000)⟩, ⟨69, true, (203531/1000000)⟩, ⟨39, true, (118297/500000)⟩, ⟨29, true, (61501/500000)⟩, ⟨389, true, (13379/40000)⟩, ⟨379, true, (66461/200000)⟩, ⟨569, false, (95639/200000)⟩, ⟨139, false, (530063/1000000)⟩, ⟨245, false, (6989/12500)⟩, ⟨235, true, (519417/1000000)⟩, ⟨234, true, (372031/1000000)⟩, ⟨45, true, (61791/200000)⟩, ⟨25, true, (442117/1000000)⟩, ⟨279, true, (270627/1000000)⟩, ⟨568, true, (38881/200000)⟩, ⟨178, true, (47469/250000)⟩, ⟨358, true, (75831/500000)⟩, ⟨578, true, (129593/1000000)⟩, ⟨256, true, (101307/500000)⟩, ⟨146, true, (63573/250000)⟩, ⟨689, true, (2289/15625)⟩, ⟨168, true, (14769/125000)⟩, ⟨679, true, (29261/200000)⟩, ⟨139, true, (2068/15625)⟩, ⟨15, true, (145947/1000000)⟩, ⟨345, true, (128663/1000000)⟩, ⟨349, true, (243111/500000)⟩, ⟨345, false, (153/500)⟩, ⟨26, false, (190309/500000)⟩, ⟨159, false, (350051267627/1000000000000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨359, false, (748547/1000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 46, 47, 50, 52, 53, 54, 58, 59, 60, 61, 63, 64, 67, 68, 69, 70, 71, 73, 76, 78, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [65, 25, 75, 77, 44, 43, 34], ⟨237, true, (401341/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [13, 23, 21, 26, 60, 84, 7], ⟨347, true, (212669/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 1,8, true⟩, [14, 24, 22, 27, 66, 57], ⟨178, false, (474533/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [43, 59, 27, 23, 8, 83], ⟨357, true, (49779/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,8, false⟩, [44, 60, 28, 24, 54, 8, 42], ⟨378, true, (169749/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 1,9, false⟩, [45, 61, 29, 25, 68, 6], ⟨179, false, (70253/250000)⟩⟩, ⟨.polynomial 125, [23, 27, 11], ⟨35, true, (144219/200000)⟩⟩, ⟨.polynomial 64, [24, 7, 86], ⟨37, true, (215493/500000)⟩⟩]
def state42 : List Endpoint := [⟨37, true, (215493/500000)⟩, ⟨35, true, (144219/200000)⟩, ⟨179, false, (70253/250000)⟩, ⟨378, true, (169749/1000000)⟩, ⟨357, true, (49779/250000)⟩, ⟨178, false, (474533/1000000)⟩, ⟨347, true, (212669/1000000)⟩, ⟨237, true, (401341/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 104, [99, 8, 28], ⟨56, true, (394647/1000000)⟩⟩, ⟨.polynomial 67, [17, 61, 14], ⟨235, true, (268369/500000)⟩⟩, ⟨.polynomial 69, [97, 94, 29], ⟨248, true, (83587/250000)⟩⟩, ⟨.polynomial 70, [97, 21, 36], ⟨125, true, (5029/10000)⟩⟩, ⟨.polynomial 126, [98, 59, 36], ⟨259, true, (477673/1000000)⟩⟩, ⟨.polynomial 3, [79, 18, 91], ⟨569, false, (470479/1000000)⟩⟩, ⟨.polynomial 71, [80, 10, 38], ⟨379, false, (87077/200000)⟩⟩, ⟨.polynomial 71, [81, 11, 54], ⟨579, false, (108563/500000)⟩⟩]
def state43 : List Endpoint := [⟨579, false, (108563/500000)⟩, ⟨379, false, (87077/200000)⟩, ⟨569, false, (470479/1000000)⟩, ⟨259, true, (477673/1000000)⟩, ⟨125, true, (5029/10000)⟩, ⟨248, true, (83587/250000)⟩, ⟨235, true, (268369/500000)⟩, ⟨56, true, (394647/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 72, [29, 95, 38], ⟨137, true, (393107/1000000)⟩⟩, ⟨.polynomial 73, [30, 21, 72], ⟨138, true, (84773/250000)⟩⟩, ⟨.polynomial 127, [22, 96, 72], ⟨389, true, (42857/125000)⟩⟩, ⟨.polynomial 4, [96, 94, 44], ⟨145, true, (291333/1000000)⟩⟩, ⟨.polynomial 105, [45, 40, 42], ⟨156, true, (394647/1000000)⟩⟩, ⟨.polynomial 128, [46, 72, 70], ⟨158, true, (212401/500000)⟩⟩, ⟨.polynomial 129, [42, 46, 78], ⟨569, true, (183569/500000)⟩⟩, ⟨.polynomial 76, [13, 80, 57, 103, 54], ⟨239, true, (188921/500000)⟩⟩]
def state44 : List Endpoint := [⟨239, true, (188921/500000)⟩, ⟨569, true, (183569/500000)⟩, ⟨158, true, (212401/500000)⟩, ⟨156, true, (394647/1000000)⟩, ⟨145, true, (291333/1000000)⟩, ⟨389, true, (42857/125000)⟩, ⟨138, true, (84773/250000)⟩, ⟨137, true, (393107/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 77, [23, 102, 0, 103, 9], ⟨236, true, (41609/250000)⟩⟩, ⟨.polynomial 78, [84, 7, 107, 106, 57], ⟨358, true, (152177/1000000)⟩⟩, ⟨.polynomial 13, [24, 104, 86, 105, 11], ⟨346, true, (29857/200000)⟩⟩, ⟨.polynomial 16, [23, 105, 107, 106, 12], ⟨356, true, (190773/1000000)⟩⟩, ⟨.polynomial 106, [107, 9, 106, 23, 13], ⟨368, true, (54747/500000)⟩⟩, ⟨.polynomial 81, [117, 58, 116, 9, 32], ⟨245, true, (299309/1000000)⟩⟩, ⟨.polynomial 130, [118, 106, 19, 10, 72], ⟨148, true, (131381/500000)⟩⟩, ⟨.polynomial 83, [89, 27, 122, 112, 103], ⟨157, true, (106821/1000000)⟩⟩]
def state45 : List Endpoint := [⟨157, true, (106821/1000000)⟩, ⟨148, true, (131381/500000)⟩, ⟨245, true, (299309/1000000)⟩, ⟨368, true, (54747/500000)⟩, ⟨356, true, (190773/1000000)⟩, ⟨346, true, (29857/200000)⟩, ⟨358, true, (152177/1000000)⟩, ⟨236, true, (41609/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨157, true, (106821/1000000)⟩, ⟨148, true, (131381/500000)⟩, ⟨245, true, (299309/1000000)⟩, ⟨368, true, (54747/500000)⟩, ⟨356, true, (190773/1000000)⟩, ⟨346, true, (29857/200000)⟩, ⟨358, true, (152177/1000000)⟩, ⟨236, true, (41609/250000)⟩, ⟨239, true, (188921/500000)⟩, ⟨569, true, (183569/500000)⟩, ⟨158, true, (212401/500000)⟩, ⟨156, true, (394647/1000000)⟩, ⟨145, true, (291333/1000000)⟩, ⟨137, true, (393107/1000000)⟩, ⟨579, false, (108563/500000)⟩, ⟨569, false, (470479/1000000)⟩, ⟨259, true, (477673/1000000)⟩, ⟨125, true, (5029/10000)⟩, ⟨248, true, (83587/250000)⟩, ⟨235, true, (268369/500000)⟩, ⟨56, true, (394647/1000000)⟩, ⟨37, true, (215493/500000)⟩, ⟨35, true, (144219/200000)⟩, ⟨179, false, (70253/250000)⟩, ⟨357, true, (49779/250000)⟩, ⟨178, false, (474533/1000000)⟩, ⟨237, true, (401341/1000000)⟩, ⟨167, false, (76027/250000)⟩, ⟨146, false, (370681/1000000)⟩, ⟨256, false, (316061/1000000)⟩, ⟨46, false, (26053/62500)⟩, ⟨17, true, (124571/1000000)⟩, ⟨156, false, (534603/1000000)⟩, ⟨126, true, (275607/1000000)⟩, ⟨16, true, (501/4000)⟩, ⟨56, false, (64461/125000)⟩, ⟨26, true, (71741/500000)⟩, ⟨468, true, (37087/250000)⟩, ⟨567, true, (106787/1000000)⟩, ⟨179, true, (12147/125000)⟩, ⟨137, false, (111613/200000)⟩, ⟨169, true, (110163/1000000)⟩, ⟨467, true, (71827/500000)⟩, ⟨456, true, (31503/200000)⟩, ⟨279, false, (530187/1000000)⟩, ⟨135, false, (871337/1000000)⟩, ⟨134, false, (710817/1000000)⟩, ⟨13, true, (145947/1000000)⟩, ⟨123, true, (372031/1000000)⟩, ⟨69, true, (203531/1000000)⟩, ⟨39, true, (118297/500000)⟩, ⟨29, true, (61501/500000)⟩, ⟨379, true, (66461/200000)⟩, ⟨139, false, (530063/1000000)⟩, ⟨45, true, (61791/200000)⟩, ⟨25, true, (442117/1000000)⟩, ⟨568, true, (38881/200000)⟩, ⟨146, true, (63573/250000)⟩, ⟨168, true, (14769/125000)⟩, ⟨15, true, (145947/1000000)⟩, ⟨349, true, (243111/500000)⟩, ⟨345, false, (153/500)⟩, ⟨26, false, (190309/500000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨359, false, (748547/1000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 34, 35, 39, 41, 43, 44, 46, 47, 48, 50, 51, 52, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 73, 77, 78, 80, 85, 87, 90, 92, 93, 94, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 20, [22, 72, 59, 78, 45], ⟨59, true, (193207/1000000)⟩⟩, ⟨.polynomial 21, [90, 79, 0, 25, 71], ⟨579, true, (2939/25000)⟩⟩, ⟨.polynomial 21, [72, 16, 91, 80, 26], ⟨59, false, (631367/1000000)⟩⟩, ⟨.polynomial 84, [82, 77, 9, 15, 66], ⟨345, true, (131929/1000000)⟩⟩, ⟨.polynomial 22, [8, 2, 82, 42, 19], ⟨357, true, (205189/1000000)⟩⟩, ⟨.polynomial 131, [52, 78, 36, 86, 45], ⟨14, true, (71577/500000)⟩⟩, ⟨.polynomial 24, [53, 78, 94, 85, 59], ⟨15, true, (147369/1000000)⟩⟩, ⟨.polynomial 132, [1, 65, 41, 8, 35], ⟨18, true, (67207/500000)⟩⟩]
def state46 : List Endpoint := [⟨18, true, (67207/500000)⟩, ⟨15, true, (147369/1000000)⟩, ⟨14, true, (71577/500000)⟩, ⟨357, true, (205189/1000000)⟩, ⟨345, true, (131929/1000000)⟩, ⟨59, false, (631367/1000000)⟩, ⟨579, true, (2939/25000)⟩, ⟨59, true, (193207/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 133, [65, 47, 81, 49, 35], ⟨149, true, (57473/500000)⟩⟩, ⟨.polynomial 108, [29, 85, 58, 13, 24], ⟨36, true, (160539/1000000)⟩⟩, ⟨.polynomial 134, [44, 66, 97, 21, 45], ⟨168, true, (29597/250000)⟩⟩, ⟨.polynomial 135, [96, 22, 44, 54, 39], ⟨256, true, (216127/1000000)⟩⟩, ⟨.polynomial 135, [41, 40, 97, 23, 55], ⟨126, false, (510781/1000000)⟩⟩, ⟨.polynomial 136, [17, 54, 89, 24, 28], ⟨136, true, (122679/1000000)⟩⟩, ⟨.polynomial 27, [64, 86, 102, 92, 11], ⟨139, true, (5483/40000)⟩⟩, ⟨.polynomial 137, [4, 69, 52, 8, 16, 35, 43], ⟨58, true, (218701/500000)⟩⟩]
def state47 : List Endpoint := [⟨58, true, (218701/500000)⟩, ⟨139, true, (5483/40000)⟩, ⟨136, true, (122679/1000000)⟩, ⟨126, false, (510781/1000000)⟩, ⟨256, true, (216127/1000000)⟩, ⟨168, true, (29597/250000)⟩, ⟨36, true, (160539/1000000)⟩, ⟨149, true, (57473/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 138, [12, 103, 90, 6, 96, 36, 46], ⟨358, true, (153297/1000000)⟩⟩, ⟨.polynomial 110, [36, 105, 96, 68, 65, 16, 83], ⟨39, true, (1257/5000)⟩⟩, ⟨.polynomial 139, [8, 102, 95, 73, 39, 6, 85], ⟨67, true, (12457/62500)⟩⟩, ⟨.polynomial 140, [5, 103, 96, 36, 32, 7, 86], ⟨167, true, (191223/1000000)⟩⟩, ⟨.polynomial 141, [97, 36, 72, 8, 96, 104, 87], ⟨679, true, (83423/500000)⟩⟩, ⟨.polynomial 90, [16, 104, 19, 69, 73, 38, 85], ⟨127, true, (153587/500000)⟩⟩, ⟨.polynomial 142, [76, 104, 96, 58, 6, 107, 51], ⟨48, true, (32729/125000)⟩⟩, ⟨.polynomial 143, [19, 1, 35, 49, 104, 107, 68], ⟨247, true, (118759/500000)⟩⟩]
def state48 : List Endpoint := [⟨247, true, (118759/500000)⟩, ⟨48, true, (32729/125000)⟩, ⟨127, true, (153587/500000)⟩, ⟨679, true, (83423/500000)⟩, ⟨167, true, (191223/1000000)⟩, ⟨67, true, (12457/62500)⟩, ⟨39, true, (1257/5000)⟩, ⟨358, true, (153297/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨247, true, (118759/500000)⟩, ⟨48, true, (32729/125000)⟩, ⟨127, true, (153587/500000)⟩, ⟨679, true, (83423/500000)⟩, ⟨167, true, (191223/1000000)⟩, ⟨67, true, (12457/62500)⟩, ⟨39, true, (1257/5000)⟩, ⟨358, true, (153297/1000000)⟩, ⟨139, true, (5483/40000)⟩, ⟨136, true, (122679/1000000)⟩, ⟨126, false, (510781/1000000)⟩, ⟨36, true, (160539/1000000)⟩, ⟨149, true, (57473/500000)⟩, ⟨18, true, (67207/500000)⟩, ⟨15, true, (147369/1000000)⟩, ⟨14, true, (71577/500000)⟩, ⟨357, true, (205189/1000000)⟩, ⟨345, true, (131929/1000000)⟩, ⟨579, true, (2939/25000)⟩, ⟨157, true, (106821/1000000)⟩, ⟨245, true, (299309/1000000)⟩, ⟨368, true, (54747/500000)⟩, ⟨356, true, (190773/1000000)⟩, ⟨346, true, (29857/200000)⟩, ⟨236, true, (41609/250000)⟩, ⟨239, true, (188921/500000)⟩, ⟨569, true, (183569/500000)⟩, ⟨158, true, (212401/500000)⟩, ⟨156, true, (394647/1000000)⟩, ⟨137, true, (393107/1000000)⟩, ⟨125, true, (5029/10000)⟩, ⟨248, true, (83587/250000)⟩, ⟨56, true, (394647/1000000)⟩, ⟨179, false, (70253/250000)⟩, ⟨178, false, (474533/1000000)⟩, ⟨146, false, (370681/1000000)⟩, ⟨17, true, (124571/1000000)⟩, ⟨156, false, (534603/1000000)⟩, ⟨126, true, (275607/1000000)⟩, ⟨16, true, (501/4000)⟩, ⟨56, false, (64461/125000)⟩, ⟨567, true, (106787/1000000)⟩, ⟨179, true, (12147/125000)⟩, ⟨137, false, (111613/200000)⟩, ⟨169, true, (110163/1000000)⟩, ⟨467, true, (71827/500000)⟩, ⟨456, true, (31503/200000)⟩, ⟨279, false, (530187/1000000)⟩, ⟨135, false, (871337/1000000)⟩, ⟨134, false, (710817/1000000)⟩, ⟨123, true, (372031/1000000)⟩, ⟨379, true, (66461/200000)⟩, ⟨25, true, (442117/1000000)⟩, ⟨349, true, (243111/500000)⟩, ⟨345, false, (153/500)⟩, ⟨26, false, (190309/500000)⟩, ⟨359, false, (748547/1000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 41, 42, 44, 47, 49, 52, 55, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 76, 79, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 34, [39, 7, 77, 70, 13, 22, 61], ⟨168, true, (3901/31250)⟩⟩, ⟨.polynomial 35, [77, 23, 39, 18, 76, 71, 59], ⟨146, true, (270473/1000000)⟩⟩, ⟨.polynomial 35, [78, 24, 40, 19, 77, 72, 37], ⟨235, true, (54619/100000)⟩⟩, ⟨.polynomial 92, [23, 12, 49, 53, 78, 73, 52], ⟨256, true, (112449/500000)⟩⟩, ⟨.polynomial 144, [79, 33, 49, 54, 4, 13, 53], ⟨267, true, (167611/1000000)⟩⟩, ⟨.polynomial 94, [57, 56, 79, 11, 84, 30, 61], ⟨27, true, (274447/1000000)⟩⟩, ⟨.polynomial 113, [26, 57, 72, 31, 80, 59, 62], ⟨247, true, (9609/40000)⟩⟩, ⟨.polynomial 145, [22, 48, 71, 39, 43, 53, 44], ⟨47, true, (133951/1000000)⟩⟩]
def state49 : List Endpoint := [⟨47, true, (133951/1000000)⟩, ⟨247, true, (9609/40000)⟩, ⟨27, true, (274447/1000000)⟩, ⟨267, true, (167611/1000000)⟩, ⟨256, true, (112449/500000)⟩, ⟨235, true, (54619/100000)⟩, ⟨146, true, (270473/1000000)⟩, ⟨168, true, (3901/31250)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 146, [43, 65, 46, 73, 83, 35, 84], ⟨568, false, (14059/31250)⟩⟩, ⟨.polynomial 116, [26, 8, 74, 18, 80, 37, 44], ⟨358, true, (8711/50000)⟩⟩, ⟨.polynomial 97, [75, 39, 0, 74, 81, 29, 44], ⟨345, true, (3303/25000)⟩⟩, ⟨.polynomial 97, [76, 40, 1, 75, 82, 30, 65], ⟨178, true, (25611/125000)⟩⟩, ⟨.polynomial 147, [9, 56, 42, 79, 62, 38, 60], ⟨269, true, (55897/200000)⟩⟩, ⟨.polynomial 99, [10, 55, 43, 64, 63, 31, 61], ⟨279, true, (3029/10000)⟩⟩, ⟨.polynomial 148, [66, 75, 11], ⟨23, true, (22411/200000)⟩⟩, ⟨.polynomial 149, [70, 55, 11], ⟨25, false, (41963/62500)⟩⟩]
def state50 : List Endpoint := [⟨25, false, (41963/62500)⟩, ⟨23, true, (22411/200000)⟩, ⟨279, true, (3029/10000)⟩, ⟨269, true, (55897/200000)⟩, ⟨178, true, (25611/125000)⟩, ⟨345, true, (3303/25000)⟩, ⟨358, true, (8711/50000)⟩, ⟨568, false, (14059/31250)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 149, [68, 56, 12], ⟨26, true, (151327/1000000)⟩⟩, ⟨.polynomial 40, [11, 96, 91], ⟨25, true, (460447/1000000)⟩⟩, ⟨.polynomial 119, [29, 50, 40], ⟨35, true, (745959/1000000)⟩⟩, ⟨.polynomial 41, [30, 24, 87], ⟨37, true, (452851/1000000)⟩⟩, ⟨.polynomial 120, [31, 97, 41], ⟨38, true, (363033/1000000)⟩⟩, ⟨.polynomial 42, [13, 100, 87], ⟨45, true, (319951/1000000)⟩⟩, ⟨.polynomial 43, [101, 27, 63], ⟨56, true, (399099/1000000)⟩⟩, ⟨.polynomial 150, [63, 100, 14], ⟨58, false, (13634/15625)⟩⟩]
def state51 : List Endpoint := [⟨58, false, (13634/15625)⟩, ⟨56, true, (399099/1000000)⟩, ⟨45, true, (319951/1000000)⟩, ⟨38, true, (363033/1000000)⟩, ⟨37, true, (452851/1000000)⟩, ⟨35, true, (745959/1000000)⟩, ⟨25, true, (460447/1000000)⟩, ⟨26, true, (151327/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨58, false, (13634/15625)⟩, ⟨56, true, (399099/1000000)⟩, ⟨45, true, (319951/1000000)⟩, ⟨38, true, (363033/1000000)⟩, ⟨37, true, (452851/1000000)⟩, ⟨35, true, (745959/1000000)⟩, ⟨25, true, (460447/1000000)⟩, ⟨26, true, (151327/1000000)⟩, ⟨25, false, (41963/62500)⟩, ⟨23, true, (22411/200000)⟩, ⟨279, true, (3029/10000)⟩, ⟨269, true, (55897/200000)⟩, ⟨178, true, (25611/125000)⟩, ⟨345, true, (3303/25000)⟩, ⟨358, true, (8711/50000)⟩, ⟨47, true, (133951/1000000)⟩, ⟨247, true, (9609/40000)⟩, ⟨27, true, (274447/1000000)⟩, ⟨267, true, (167611/1000000)⟩, ⟨256, true, (112449/500000)⟩, ⟨146, true, (270473/1000000)⟩, ⟨48, true, (32729/125000)⟩, ⟨127, true, (153587/500000)⟩, ⟨679, true, (83423/500000)⟩, ⟨167, true, (191223/1000000)⟩, ⟨67, true, (12457/62500)⟩, ⟨139, true, (5483/40000)⟩, ⟨136, true, (122679/1000000)⟩, ⟨126, false, (510781/1000000)⟩, ⟨36, true, (160539/1000000)⟩, ⟨149, true, (57473/500000)⟩, ⟨15, true, (147369/1000000)⟩, ⟨357, true, (205189/1000000)⟩, ⟨579, true, (2939/25000)⟩, ⟨157, true, (106821/1000000)⟩, ⟨245, true, (299309/1000000)⟩, ⟨356, true, (190773/1000000)⟩, ⟨346, true, (29857/200000)⟩, ⟨236, true, (41609/250000)⟩, ⟨239, true, (188921/500000)⟩, ⟨156, true, (394647/1000000)⟩, ⟨248, true, (83587/250000)⟩, ⟨179, false, (70253/250000)⟩, ⟨17, true, (124571/1000000)⟩, ⟨156, false, (534603/1000000)⟩, ⟨56, false, (64461/125000)⟩, ⟨567, true, (106787/1000000)⟩, ⟨137, false, (111613/200000)⟩, ⟨279, false, (530187/1000000)⟩, ⟨379, true, (66461/200000)⟩, ⟨359, false, (748547/1000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 38, 40, 42, 43, 44, 46, 47, 48, 49, 52, 55, 57, 60, 61, 64, 65, 67, 71, 75, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 101, 102, 103, 104] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 44, [38, 67, 37], ⟨234, true, (408721/1000000)⟩⟩, ⟨.polynomial 45, [39, 20, 37], ⟨235, true, (582107/1000000)⟩⟩, ⟨.polynomial 121, [40, 20, 63], ⟨237, true, (427047/1000000)⟩⟩, ⟨.polynomial 151, [22, 31, 47], ⟨125, false, (410243/500000)⟩⟩, ⟨.polynomial 46, [70, 26, 38], ⟨125, true, (101399/200000)⟩⟩, ⟨.polynomial 101, [71, 15, 38], ⟨259, true, (25673/50000)⟩⟩, ⟨.polynomial 152, [43, 33, 26], ⟨134, true, (542437/1000000)⟩⟩, ⟨.polynomial 153, [43, 34, 47], ⟨135, true, (708099/1000000)⟩⟩]
def state52 : List Endpoint := [⟨135, true, (708099/1000000)⟩, ⟨134, true, (542437/1000000)⟩, ⟨259, true, (25673/50000)⟩, ⟨125, true, (101399/200000)⟩, ⟨125, false, (410243/500000)⟩, ⟨237, true, (427047/1000000)⟩, ⟨235, true, (582107/1000000)⟩, ⟨234, true, (408721/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 48, [44, 58, 68], ⟨569, false, (232387/500000)⟩⟩, ⟨.polynomial 49, [41, 59, 42], ⟨379, false, (212899/500000)⟩⟩, ⟨.polynomial 50, [37, 71, 34], ⟨137, true, (203451/500000)⟩⟩, ⟨.polynomial 154, [58, 60, 53], ⟨139, false, (126693/250000)⟩⟩, ⟨.polynomial 51, [73, 72, 35], ⟨379, true, (176423/500000)⟩⟩, ⟨.polynomial 103, [72, 70, 47], ⟨145, true, (292821/1000000)⟩⟩, ⟨.polynomial 52, [60, 47, 37], ⟨569, true, (391193/1000000)⟩⟩, ⟨.polynomial 123, [32, 63], ⟨29, true, (13221/100000)⟩⟩]
def state53 : List Endpoint := [⟨29, true, (13221/100000)⟩, ⟨569, true, (391193/1000000)⟩, ⟨145, true, (292821/1000000)⟩, ⟨379, true, (176423/500000)⟩, ⟨139, false, (126693/250000)⟩, ⟨137, true, (203451/500000)⟩, ⟨379, false, (212899/500000)⟩, ⟨569, false, (232387/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 124, [20, 6], ⟨39, true, (264363/1000000)⟩⟩, ⟨.polynomial 155, [2, 62], ⟨59, true, (38799/200000)⟩⟩, ⟨.polynomial 56, [19, 9], ⟨69, true, (108889/500000)⟩⟩, ⟨.polynomial 57, [18], ⟨123, true, (408721/1000000)⟩⟩, ⟨.polynomial 58, [51], ⟨13, true, (147369/1000000)⟩⟩, ⟨.polynomial 59, [7], ⟨134, false, (707179/1000000)⟩⟩, ⟨.polynomial 59, [15], ⟨145, false, (457563/1000000)⟩⟩, ⟨.polynomial 60, [36], ⟨135, false, (21697/25000)⟩⟩]
def state54 : List Endpoint := [⟨135, false, (21697/25000)⟩, ⟨145, false, (457563/1000000)⟩, ⟨134, false, (707179/1000000)⟩, ⟨13, true, (147369/1000000)⟩, ⟨123, true, (408721/1000000)⟩, ⟨69, true, (108889/500000)⟩, ⟨59, true, (38799/200000)⟩, ⟨39, true, (264363/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [32, 90, 94, 41, 45, 65, 82], ⟨478, true, (18727/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [80, 89, 93, 32, 27, 60, 83], ⟨456, true, (164111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [81, 90, 94, 33, 41, 42, 1], ⟨467, true, (155631/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [81, 63, 28, 56, 30, 41], ⟨368, true, (27739/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [82, 60, 98, 32, 7, 4], ⟨137, false, (33627/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [83, 61, 99, 33, 60, 21], ⟨157, true, (54831/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [84, 62, 100, 34, 12, 92], ⟨579, true, (29771/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [85, 63, 101, 35, 100, 57, 87], ⟨179, true, (97677/1000000)⟩⟩]
def state55 : List Endpoint := [⟨179, true, (97677/1000000)⟩, ⟨579, true, (29771/250000)⟩, ⟨157, true, (54831/500000)⟩, ⟨137, false, (33627/62500)⟩, ⟨368, true, (27739/250000)⟩, ⟨467, true, (155631/1000000)⟩, ⟨456, true, (164111/1000000)⟩, ⟨478, true, (18727/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [85, 4, 100, 61, 75, 21, 44], ⟨167, true, (98707/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [78, 79, 58, 103, 33, 101], ⟨78, false, (517753/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,1, false⟩, [79, 80, 59, 104, 105, 30, 62], ⟨127, false, (35967/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [80, 81, 60, 105, 37, 9], ⟨457, true, (1917/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [88, 73, 103, 74, 42, 41, 38], ⟨56, true, (412381/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [89, 74, 104, 75, 54, 41, 52], ⟨67, true, (105593/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [90, 75, 105, 76, 104, 70, 2], ⟨567, true, (109639/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [89, 24, 99, 75, 18, 70, 108], ⟨16, true, (16021/125000)⟩⟩]
def state56 : List Endpoint := [⟨16, true, (16021/125000)⟩, ⟨567, true, (109639/1000000)⟩, ⟨67, true, (105593/500000)⟩, ⟨56, true, (412381/1000000)⟩, ⟨457, true, (1917/20000)⟩, ⟨127, false, (35967/62500)⟩, ⟨78, false, (517753/1000000)⟩, ⟨167, true, (98707/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨16, true, (16021/125000)⟩, ⟨567, true, (109639/1000000)⟩, ⟨67, true, (105593/500000)⟩, ⟨56, true, (412381/1000000)⟩, ⟨457, true, (1917/20000)⟩, ⟨127, false, (35967/62500)⟩, ⟨78, false, (517753/1000000)⟩, ⟨167, true, (98707/500000)⟩, ⟨179, true, (97677/1000000)⟩, ⟨579, true, (29771/250000)⟩, ⟨157, true, (54831/500000)⟩, ⟨137, false, (33627/62500)⟩, ⟨467, true, (155631/1000000)⟩, ⟨456, true, (164111/1000000)⟩, ⟨135, false, (21697/25000)⟩, ⟨145, false, (457563/1000000)⟩, ⟨134, false, (707179/1000000)⟩, ⟨13, true, (147369/1000000)⟩, ⟨123, true, (408721/1000000)⟩, ⟨69, true, (108889/500000)⟩, ⟨59, true, (38799/200000)⟩, ⟨39, true, (264363/1000000)⟩, ⟨29, true, (13221/100000)⟩, ⟨569, true, (391193/1000000)⟩, ⟨145, true, (292821/1000000)⟩, ⟨379, true, (176423/500000)⟩, ⟨139, false, (126693/250000)⟩, ⟨137, true, (203451/500000)⟩, ⟨135, true, (708099/1000000)⟩, ⟨259, true, (25673/50000)⟩, ⟨125, true, (101399/200000)⟩, ⟨237, true, (427047/1000000)⟩, ⟨235, true, (582107/1000000)⟩, ⟨234, true, (408721/1000000)⟩, ⟨58, false, (13634/15625)⟩, ⟨25, true, (460447/1000000)⟩, ⟨23, true, (22411/200000)⟩, ⟨279, true, (3029/10000)⟩, ⟨269, true, (55897/200000)⟩, ⟨358, true, (8711/50000)⟩, ⟨47, true, (133951/1000000)⟩, ⟨256, true, (112449/500000)⟩, ⟨679, true, (83423/500000)⟩, ⟨139, true, (5483/40000)⟩, ⟨36, true, (160539/1000000)⟩, ⟨149, true, (57473/500000)⟩, ⟨15, true, (147369/1000000)⟩, ⟨357, true, (205189/1000000)⟩, ⟨356, true, (190773/1000000)⟩, ⟨239, true, (188921/500000)⟩, ⟨359, false, (748547/1000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 34, 35, 37, 38, 39, 40, 46, 49, 50, 51, 54, 55, 59, 63, 66, 69, 70, 71, 72, 76, 79, 90, 91, 94, 96, 97, 98, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 2,1, true⟩, [50, 23, 56, 48, 18, 30, 60], ⟨126, true, (309431/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,5, true⟩, [51, 24, 57, 49, 51], ⟨356, false, (132177/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [52, 25, 58, 50, 30, 45], ⟨136, true, (122909/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [53, 12, 28, 50, 39, 38, 25], ⟨27, true, (140901/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,5, false⟩, [54, 13, 29, 51, 56, 24], ⟨57, false, (169837/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [55, 14, 30, 52, 22, 51, 69], ⟨17, true, (127277/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [56, 15, 31, 53, 24, 36, 66], ⟨127, true, (338373/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,5, true⟩, [57, 16, 32, 54, 57], ⟨357, false, (276617/1000000)⟩⟩]
def state57 : List Endpoint := [⟨357, false, (276617/1000000)⟩, ⟨127, true, (338373/1000000)⟩, ⟨17, true, (127277/1000000)⟩, ⟨57, false, (169837/1000000)⟩, ⟨27, true, (140901/500000)⟩, ⟨136, true, (122909/1000000)⟩, ⟨356, false, (132177/500000)⟩, ⟨126, true, (309431/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [58, 17, 33, 55, 58], ⟨379, false, (212137/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 5,1, true⟩, [59, 18, 34, 56, 23, 62], ⟨157, false, (195391/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 5,9, true⟩, [60, 19, 35, 57, 60], ⟨579, false, (11907/62500)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,5, false⟩, [2, 53, 67, 68, 63, 6, 31], ⟨56, false, (121703/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,3, false⟩, [3, 54, 68, 69, 43, 61], ⟨236, true, (17643/100000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,5, false⟩, [4, 55, 69, 70, 64, 74, 42], ⟨256, false, (287453/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [5, 56, 70, 71, 61, 72], ⟨356, true, (1971/10000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [6, 57, 71, 72, 31, 69, 60], ⟨146, false, (175787/500000)⟩⟩]
def state58 : List Endpoint := [⟨146, false, (175787/500000)⟩, ⟨356, true, (1971/10000)⟩, ⟨256, false, (287453/1000000)⟩, ⟨236, true, (17643/100000)⟩, ⟨56, false, (121703/250000)⟩, ⟨579, false, (11907/62500)⟩, ⟨157, false, (195391/1000000)⟩, ⟨379, false, (212137/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 5,1, true⟩, [7, 58, 72, 73, 30, 6, 69], ⟨156, false, (509849/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 5,9, true⟩, [8, 59, 73, 74, 67, 6], ⟨569, false, (462147/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 1,7, false⟩, [9, 60, 74, 75, 29, 26], ⟨167, false, (280751/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [34, 29, 73, 23, 52, 51, 37], ⟨237, true, (443961/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [3, 27, 21, 30, 44, 33], ⟨457, true, (98267/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [3, 63, 30, 22, 6, 79], ⟨357, true, (215431/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 5,1, true⟩, [4, 64, 31, 23, 5, 75], ⟨157, false, (182763/1000000)⟩⟩, ⟨.polynomial 0, [19, 88, 84], ⟨25, true, (233901/500000)⟩⟩]
def state59 : List Endpoint := [⟨25, true, (233901/500000)⟩, ⟨157, false, (182763/1000000)⟩, ⟨357, true, (215431/1000000)⟩, ⟨457, true, (98267/1000000)⟩, ⟨237, true, (443961/1000000)⟩, ⟨167, false, (280751/1000000)⟩, ⟨569, false, (462147/1000000)⟩, ⟨156, false, (509849/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 125, [68, 27, 9], ⟨35, true, (38501/50000)⟩⟩, ⟨.polynomial 2, [77, 90, 3], ⟨37, false, (567821/1000000)⟩⟩, ⟨.polynomial 64, [70, 28, 83], ⟨37, true, (18589/40000)⟩⟩, ⟨.polynomial 156, [67, 92, 6], ⟨45, true, (162609/500000)⟩⟩, ⟨.polynomial 104, [93, 30, 29], ⟨56, true, (16553/40000)⟩⟩, ⟨.polynomial 104, [17, 94, 30], ⟨67, false, (284173/1000000)⟩⟩, ⟨.polynomial 67, [17, 71, 15], ⟨235, true, (149607/250000)⟩⟩, ⟨.polynomial 70, [92, 24, 41], ⟨125, true, (108207/200000)⟩⟩]
def state60 : List Endpoint := [⟨125, true, (108207/200000)⟩, ⟨235, true, (149607/250000)⟩, ⟨67, false, (284173/1000000)⟩, ⟨56, true, (16553/40000)⟩, ⟨45, true, (162609/500000)⟩, ⟨37, true, (18589/40000)⟩, ⟨37, false, (567821/1000000)⟩, ⟨35, true, (38501/50000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨125, true, (108207/200000)⟩, ⟨235, true, (149607/250000)⟩, ⟨67, false, (284173/1000000)⟩, ⟨56, true, (16553/40000)⟩, ⟨45, true, (162609/500000)⟩, ⟨37, true, (18589/40000)⟩, ⟨37, false, (567821/1000000)⟩, ⟨35, true, (38501/50000)⟩, ⟨25, true, (233901/500000)⟩, ⟨157, false, (182763/1000000)⟩, ⟨357, true, (215431/1000000)⟩, ⟨457, true, (98267/1000000)⟩, ⟨237, true, (443961/1000000)⟩, ⟨167, false, (280751/1000000)⟩, ⟨156, false, (509849/1000000)⟩, ⟨146, false, (175787/500000)⟩, ⟨356, true, (1971/10000)⟩, ⟨256, false, (287453/1000000)⟩, ⟨56, false, (121703/250000)⟩, ⟨357, false, (276617/1000000)⟩, ⟨17, true, (127277/1000000)⟩, ⟨136, true, (122909/1000000)⟩, ⟨356, false, (132177/500000)⟩, ⟨126, true, (309431/1000000)⟩, ⟨16, true, (16021/125000)⟩, ⟨567, true, (109639/1000000)⟩, ⟨127, false, (35967/62500)⟩, ⟨78, false, (517753/1000000)⟩, ⟨167, true, (98707/500000)⟩, ⟨179, true, (97677/1000000)⟩, ⟨579, true, (29771/250000)⟩, ⟨157, true, (54831/500000)⟩, ⟨137, false, (33627/62500)⟩, ⟨467, true, (155631/1000000)⟩, ⟨456, true, (164111/1000000)⟩, ⟨135, false, (21697/25000)⟩, ⟨134, false, (707179/1000000)⟩, ⟨123, true, (408721/1000000)⟩, ⟨69, true, (108889/500000)⟩, ⟨39, true, (264363/1000000)⟩, ⟨29, true, (13221/100000)⟩, ⟨379, true, (176423/500000)⟩, ⟨139, false, (126693/250000)⟩, ⟨137, true, (203451/500000)⟩, ⟨58, false, (13634/15625)⟩, ⟨279, true, (3029/10000)⟩, ⟨269, true, (55897/200000)⟩, ⟨358, true, (8711/50000)⟩, ⟨679, true, (83423/500000)⟩, ⟨139, true, (5483/40000)⟩, ⟨15, true, (147369/1000000)⟩, ⟨359, false, (748547/1000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 24, 26, 29, 30, 31, 32, 33, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 50, 51, 53, 54, 57, 58, 59, 66, 69, 70, 71, 74, 75, 78, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 126, [61, 45, 30], ⟨259, true, (64373/125000)⟩⟩, ⟨.polynomial 157, [11, 44, 32], ⟨135, true, (146399/200000)⟩⟩, ⟨.polynomial 3, [53, 18, 59], ⟨569, false, (458447/1000000)⟩⟩, ⟨.polynomial 71, [54, 13, 33], ⟨379, false, (25877/62500)⟩⟩, ⟨.polynomial 71, [55, 14, 45], ⟨579, false, (18027/100000)⟩⟩, ⟨.polynomial 72, [26, 63, 33], ⟨137, true, (413323/1000000)⟩⟩, ⟨.polynomial 74, [2, 64, 63], ⟨679, false, (3563/15625)⟩⟩, ⟨.polynomial 4, [18, 62, 38], ⟨145, true, (300929/1000000)⟩⟩]
def state61 : List Endpoint := [⟨145, true, (300929/1000000)⟩, ⟨679, false, (3563/15625)⟩, ⟨137, true, (413323/1000000)⟩, ⟨579, false, (18027/100000)⟩, ⟨379, false, (25877/62500)⟩, ⟨569, false, (458447/1000000)⟩, ⟨135, true, (146399/200000)⟩, ⟨259, true, (64373/125000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 105, [39, 33, 36], ⟨156, true, (83343/200000)⟩⟩, ⟨.polynomial 129, [34, 39, 57], ⟨569, true, (395569/1000000)⟩⟩, ⟨.polynomial 76, [11, 59, 47, 69, 45], ⟨239, true, (8427/20000)⟩⟩, ⟨.polynomial 77, [23, 68, 0, 69, 7], ⟨236, true, (97183/500000)⟩⟩, ⟨.polynomial 16, [22, 69, 71, 70, 8], ⟨356, true, (51069/250000)⟩⟩, ⟨.polynomial 158, [20, 69, 17, 60, 57], ⟨345, true, (147003/1000000)⟩⟩, ⟨.polynomial 83, [67, 23, 79, 12, 24], ⟨15, false, (427381/1000000)⟩⟩, ⟨.polynomial 20, [22, 69, 65, 74, 50], ⟨59, true, (200357/1000000)⟩⟩]
def state62 : List Endpoint := [⟨59, true, (200357/1000000)⟩, ⟨15, false, (427381/1000000)⟩, ⟨345, true, (147003/1000000)⟩, ⟨356, true, (51069/250000)⟩, ⟨236, true, (97183/500000)⟩, ⟨239, true, (8427/20000)⟩, ⟨569, true, (395569/1000000)⟩, ⟨156, true, (83343/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 21, [81, 75, 0, 26, 69], ⟨579, true, (24583/200000)⟩⟩, ⟨.polynomial 21, [70, 12, 82, 76, 27], ⟨59, false, (433643/1000000)⟩⟩, ⟨.polynomial 22, [5, 1, 77, 43, 15], ⟨357, true, (220741/1000000)⟩⟩, ⟨.polynomial 159, [85, 13, 39, 56, 45], ⟨13, true, (19649/125000)⟩⟩, ⟨.polynomial 24, [0, 74, 84, 18, 62], ⟨15, true, (81589/500000)⟩⟩, ⟨.polynomial 160, [45, 75, 85, 12, 6], ⟨169, true, (14821/125000)⟩⟩, ⟨.polynomial 108, [25, 79, 60, 9, 19], ⟨36, true, (90493/500000)⟩⟩, ⟨.polynomial 161, [41, 38, 47, 57, 14], ⟨46, false, (360239/1000000)⟩⟩]
def state63 : List Endpoint := [⟨46, false, (360239/1000000)⟩, ⟨36, true, (90493/500000)⟩, ⟨169, true, (14821/125000)⟩, ⟨15, true, (81589/500000)⟩, ⟨13, true, (19649/125000)⟩, ⟨357, true, (220741/1000000)⟩, ⟨59, false, (433643/1000000)⟩, ⟨579, true, (24583/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 135, [86, 15, 47, 58, 39], ⟨256, true, (25467/100000)⟩⟩, ⟨.polynomial 135, [87, 16, 48, 59, 42], ⟨146, true, (155739/500000)⟩⟩, ⟨.polynomial 135, [43, 41, 88, 17, 60], ⟨126, false, (379661/1000000)⟩⟩, ⟨.polynomial 162, [89, 17, 73, 61, 44], ⟨469, true, (14377/50000)⟩⟩, ⟨.polynomial 163, [86, 0, 85, 61, 21], ⟨346, true, (180741/1000000)⟩⟩, ⟨.polynomial 136, [16, 7, 86, 20, 26], ⟨136, true, (68683/500000)⟩⟩, ⟨.polynomial 164, [88, 20, 87, 55, 23], ⟨356, true, (103021/500000)⟩⟩, ⟨.polynomial 164, [89, 21, 88, 56, 53], ⟨679, true, (44433/250000)⟩⟩]
def state64 : List Endpoint := [⟨679, true, (44433/250000)⟩, ⟨356, true, (103021/500000)⟩, ⟨136, true, (68683/500000)⟩, ⟨346, true, (180741/1000000)⟩, ⟨469, true, (14377/50000)⟩, ⟨126, false, (379661/1000000)⟩, ⟨146, true, (155739/500000)⟩, ⟨256, true, (25467/100000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨679, true, (44433/250000)⟩, ⟨356, true, (103021/500000)⟩, ⟨136, true, (68683/500000)⟩, ⟨346, true, (180741/1000000)⟩, ⟨126, false, (379661/1000000)⟩, ⟨146, true, (155739/500000)⟩, ⟨256, true, (25467/100000)⟩, ⟨46, false, (360239/1000000)⟩, ⟨36, true, (90493/500000)⟩, ⟨15, true, (81589/500000)⟩, ⟨13, true, (19649/125000)⟩, ⟨357, true, (220741/1000000)⟩, ⟨59, false, (433643/1000000)⟩, ⟨345, true, (147003/1000000)⟩, ⟨236, true, (97183/500000)⟩, ⟨569, true, (395569/1000000)⟩, ⟨145, true, (300929/1000000)⟩, ⟨569, false, (458447/1000000)⟩, ⟨135, true, (146399/200000)⟩, ⟨259, true, (64373/125000)⟩, ⟨125, true, (108207/200000)⟩, ⟨67, false, (284173/1000000)⟩, ⟨56, true, (16553/40000)⟩, ⟨37, true, (18589/40000)⟩, ⟨37, false, (567821/1000000)⟩, ⟨25, true, (233901/500000)⟩, ⟨237, true, (443961/1000000)⟩, ⟨167, false, (280751/1000000)⟩, ⟨156, false, (509849/1000000)⟩, ⟨146, false, (175787/500000)⟩, ⟨56, false, (121703/250000)⟩, ⟨357, false, (276617/1000000)⟩, ⟨17, true, (127277/1000000)⟩, ⟨567, true, (109639/1000000)⟩, ⟨78, false, (517753/1000000)⟩, ⟨179, true, (97677/1000000)⟩, ⟨137, false, (33627/62500)⟩, ⟨467, true, (155631/1000000)⟩, ⟨456, true, (164111/1000000)⟩, ⟨135, false, (21697/25000)⟩, ⟨134, false, (707179/1000000)⟩, ⟨123, true, (408721/1000000)⟩, ⟨39, true, (264363/1000000)⟩, ⟨29, true, (13221/100000)⟩, ⟨379, true, (176423/500000)⟩, ⟨359, false, (748547/1000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 18, 20, 22, 24, 29, 30, 31, 32, 34, 35, 37, 38, 40, 44, 45, 46, 47, 50, 51, 52, 57, 59, 61, 64, 65, 66, 67, 68, 69, 71, 72, 73, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 165, [23, 55, 59, 26, 31], ⟨27, true, (9547/31250)⟩⟩, ⟨.polynomial 166, [24, 34, 60, 53, 32], ⟨67, true, (215463/1000000)⟩⟩, ⟨.polynomial 167, [25, 37, 34, 46, 38], ⟨79, true, (167837/1000000)⟩⟩, ⟨.polynomial 168, [35, 40, 1, 52, 30], ⟨47, true, (141927/1000000)⟩⟩, ⟨.polynomial 169, [63, 4, 1, 37, 25], ⟨579, true, (3073/25000)⟩⟩, ⟨.polynomial 170, [48, 53, 63, 24, 17], ⟨129, true, (69399/500000)⟩⟩, ⟨.polynomial 27, [48, 54, 64, 59, 18], ⟨139, true, (51383/250000)⟩⟩, ⟨.polynomial 171, [8, 65, 22, 17, 58, 16, 52], ⟨16, true, (6447/50000)⟩⟩]
def state65 : List Endpoint := [⟨16, true, (6447/50000)⟩, ⟨139, true, (51383/250000)⟩, ⟨129, true, (69399/500000)⟩, ⟨579, true, (3073/25000)⟩, ⟨47, true, (141927/1000000)⟩, ⟨79, true, (167837/1000000)⟩, ⟨67, true, (215463/1000000)⟩, ⟨27, true, (9547/31250)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 172, [19, 66, 3, 18, 52, 17, 53], ⟨17, true, (26031/200000)⟩⟩, ⟨.polynomial 138, [22, 66, 59, 17, 63, 31, 16], ⟨358, true, (47877/250000)⟩⟩, ⟨.polynomial 173, [58, 18, 3, 32, 63, 2, 49], ⟨69, true, (220503/1000000)⟩⟩, ⟨.polynomial 174, [49, 10, 17, 7, 67, 70, 32], ⟨245, true, (334057/1000000)⟩⟩, ⟨.polynomial 175, [62, 35, 2, 8, 66, 71, 46], ⟨345, true, (38169/250000)⟩⟩, ⟨.polynomial 109, [61, 36, 6, 72, 66, 4, 52], ⟨79, true, (175901/1000000)⟩⟩, ⟨.polynomial 176, [55, 3, 16, 57, 28, 72, 18], ⟨39, true, (166413/500000)⟩⟩, ⟨.polynomial 139, [23, 70, 67, 40, 38, 21, 36], ⟨235, true, (314401/500000)⟩⟩]
def state66 : List Endpoint := [⟨235, true, (314401/500000)⟩, ⟨39, true, (166413/500000)⟩, ⟨79, true, (175901/1000000)⟩, ⟨345, true, (38169/250000)⟩, ⟨245, true, (334057/1000000)⟩, ⟨69, true, (220503/1000000)⟩, ⟨358, true, (47877/250000)⟩, ⟨17, true, (26031/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨235, true, (314401/500000)⟩, ⟨39, true, (166413/500000)⟩, ⟨79, true, (175901/1000000)⟩, ⟨345, true, (38169/250000)⟩, ⟨245, true, (334057/1000000)⟩, ⟨139, true, (51383/250000)⟩, ⟨129, true, (69399/500000)⟩, ⟨356, true, (103021/500000)⟩, ⟨136, true, (68683/500000)⟩, ⟨346, true, (180741/1000000)⟩, ⟨126, false, (379661/1000000)⟩, ⟨146, true, (155739/500000)⟩, ⟨256, true, (25467/100000)⟩, ⟨36, true, (90493/500000)⟩, ⟨15, true, (81589/500000)⟩, ⟨13, true, (19649/125000)⟩, ⟨236, true, (97183/500000)⟩, ⟨569, true, (395569/1000000)⟩, ⟨145, true, (300929/1000000)⟩, ⟨569, false, (458447/1000000)⟩, ⟨135, true, (146399/200000)⟩, ⟨125, true, (108207/200000)⟩, ⟨56, true, (16553/40000)⟩, ⟨37, false, (567821/1000000)⟩, ⟨25, true, (233901/500000)⟩, ⟨156, false, (509849/1000000)⟩, ⟨146, false, (175787/500000)⟩, ⟨56, false, (121703/250000)⟩, ⟨456, true, (164111/1000000)⟩, ⟨135, false, (21697/25000)⟩, ⟨134, false, (707179/1000000)⟩, ⟨123, true, (408721/1000000)⟩, ⟨379, true, (176423/500000)⟩, ⟨359, false, (748547/1000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨159, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 9, 10, 17, 18, 19, 20, 21, 22, 24, 25, 26, 30, 31, 32, 33, 34, 36, 38, 40, 41, 44, 45, 46, 54, 55, 56, 57, 60, 61, 62, 63, 64, 67, 68, 69, 71, 72, 74, 75, 76] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 177, [32, 24, 2, 0, 1, 40, 23], ⟨259, true, (539997/1000000)⟩⟩, ⟨.polynomial 141, [39, 0, 33, 13, 38, 41, 35], ⟨679, true, (6209/31250)⟩⟩, ⟨.polynomial 178, [9, 8, 19, 33, 39, 23, 35], ⟨126, true, (321411/1000000)⟩⟩, ⟨.polynomial 179, [38, 13, 17, 19, 18, 15, 23], ⟨26, false, (71293/200000)⟩⟩, ⟨.polynomial 180, [40, 20, 9, 16, 43, 1, 33], ⟨269, true, (67631/200000)⟩⟩, ⟨.polynomial 181, [23, 0, 16, 4, 33, 11, 30], ⟨249, true, (287081/500000)⟩⟩, ⟨.polynomial 182, [47, 45, 1, 9, 0, 13, 40], ⟨469, true, (62647/200000)⟩⟩, ⟨.polynomial 92, [11, 15, 35, 38, 48, 27, 37], ⟨256, true, (256001/1000000)⟩⟩]
def state67 : List Endpoint := [⟨256, true, (256001/1000000)⟩, ⟨469, true, (62647/200000)⟩, ⟨249, true, (287081/500000)⟩, ⟨269, true, (67631/200000)⟩, ⟨26, false, (71293/200000)⟩, ⟨126, true, (321411/1000000)⟩, ⟨679, true, (6209/31250)⟩, ⟨259, true, (539997/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 183, [42, 34, 28, 49, 39, 36, 17], ⟨125, false, (708299/1000000)⟩⟩, ⟨.polynomial 184, [40, 2, 14, 50, 15, 18, 35], ⟨239, true, (489873/1000000)⟩⟩, ⟨.polynomial 185, [17, 52, 32, 15, 23, 46, 45], ⟨169, true, (69071/500000)⟩⟩, ⟨.polynomial 186, [35, 0, 25, 6, 55, 28, 2], ⟨69, true, (221079/1000000)⟩⟩, ⟨.polynomial 187, [36, 10, 52, 0, 55, 7, 31], ⟨27, true, (316187/1000000)⟩⟩, ⟨.polynomial 149, [9, 40, 5], ⟨25, false, (146819/250000)⟩⟩, ⟨.polynomial 51, [52, 51, 12], ⟨379, true, (24043/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,9, false⟩, [1, 55, 58, 2, 16, 5, 48], ⟨379, false, (381189/1000000)⟩⟩]
def state68 : List Endpoint := [⟨379, false, (381189/1000000)⟩, ⟨379, true, (24043/62500)⟩, ⟨25, false, (146819/250000)⟩, ⟨27, true, (316187/1000000)⟩, ⟨69, true, (221079/1000000)⟩, ⟨169, true, (69071/500000)⟩, ⟨239, true, (489873/1000000)⟩, ⟨125, false, (708299/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR hCPS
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
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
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
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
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
  exact false_of_endpoints (index := areaIndex (3,7,9))
    (l := 1) (u := 0) (low := (24043/62500)) (high := (381189/1000000))
    hstate68 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hbox := BoundsRpmmmpmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmpmpmp
