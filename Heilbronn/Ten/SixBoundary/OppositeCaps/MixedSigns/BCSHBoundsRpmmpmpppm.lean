module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHBoundsRpmmpmppp

/-! The scalar contradiction of the BC/SH route BoundsRpmmpmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.BoundsRpmmpmpppm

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

open MixedSigns.BC_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((732375891/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-27089722441/550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-20932598099/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-117879810937/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-9785574371/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-2227000137/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-27943/200000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-991454855439/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((6247793209/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,7,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-29813946207/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-5821694877/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((66944519827/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (1,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-23546657891/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb18 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,9) true) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht13 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((79185039441/125000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨149, false, (55273/125000)⟩, ⟨145, false, (55273/125000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (14777538803/40000000000)⟩, ⟨124, false, (434261583117/500000000000)⟩, ⟨245, false, (79185039441/125000000000)⟩, ⟨239, false, (361587/500000)⟩, ⟨123, false, (315089442909/500000000000)⟩, ⟨235, false, (361587/500000)⟩, ⟨69, false, (518990191767/1000000000000)⟩, ⟨45, false, (78997442879/125000000000)⟩, ⟨39, false, (8946233599121/11000000000000)⟩, ⟨13, false, (315091670811/500000000000)⟩, ⟨35, false, (848373/1000000)⟩, ⟨28, false, (126675377119/250000000000)⟩, ⟨25, false, (41359912427/62500000000)⟩, ⟨24, false, (165602648733/250000000000)⟩, ⟨23, false, (11030934609/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (29813946207/200000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (991454855439/5500000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (63075164103/500000000000)⟩, ⟨145, true, (8840108359/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115514734297/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (69727/125000)⟩, ⟨345, true, (151627/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (45814960559/125000000000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (85730284009/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (55273/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((55273/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (55273/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((55273/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (14777538803/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((14777538803/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (434261583117/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((434261583117/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (79185039441/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((79185039441/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (361587/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((361587/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (315089442909/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((315089442909/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (361587/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((361587/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (518990191767/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((518990191767/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (78997442879/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((78997442879/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (8946233599121/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((8946233599121/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (315091670811/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((315091670811/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (848373/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((848373/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (126675377119/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((126675377119/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (41359912427/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((41359912427/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (165602648733/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((165602648733/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (11030934609/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((11030934609/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (29813946207/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-29813946207/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (991454855439/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-991454855439/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (63075164103/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-63075164103/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (8840108359/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-8840108359/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (115514734297/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-115514734297/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (69727/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-69727/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (151627/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-151627/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (45814960559/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-45814960559/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (85730284009/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-85730284009/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(1,[35, 79]), (-1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,2,3,4,5⟩
def clause : Clause := [[(-1,[238, 458]), (1,[248, 358]), (-1,[258, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 7 3 5 1 9
def clause : Clause := [[(-1,[135, 679]), (-1,[159, 367]), (1,[139, 567]), (-1,[359, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,0,6,7,9⟩
def clause : Clause := [[(-1,[36, 379]), (1,[37, 369]), (-1,[39, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(-1,[367, 59]), (-1,[679, 35]), (1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    signed_clause hs C28.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 60, 55], ⟨357, false, (476373/1000000)⟩⟩, ⟨.polynomial 1, [45, 42, 29], ⟨245, true, (6243/20000)⟩⟩, ⟨.polynomial 2, [43, 40, 24], ⟨258, true, (335069/1000000)⟩⟩, ⟨.polynomial 3, [63, 56, 61, 58, 16], ⟨79, true, (106661/1000000)⟩⟩, ⟨.polynomial 4, [49, 45, 48, 46, 9], ⟨126, true, (38923/250000)⟩⟩, ⟨.polynomial 5, [68, 38, 66, 39, 17], ⟨356, true, (187653/1000000)⟩⟩, ⟨.polynomial 6, [67, 37, 64, 39, 18], ⟨369, true, (143591/1000000)⟩⟩, ⟨.polynomial 7, [44, 30, 41, 33, 8], ⟨359, true, (30673/200000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (30673/200000)⟩, ⟨369, true, (143591/1000000)⟩, ⟨356, true, (187653/1000000)⟩, ⟨126, true, (38923/250000)⟩, ⟨79, true, (106661/1000000)⟩, ⟨258, true, (335069/1000000)⟩, ⟨245, true, (6243/20000)⟩, ⟨357, false, (476373/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [70, 31, 59, 42, 10], ⟨15, true, (115451/1000000)⟩⟩, ⟨.polynomial 9, [69, 49, 64, 56, 8], ⟨27, true, (21787/200000)⟩⟩, ⟨.polynomial 10, [69, 37, 64, 45, 13], ⟨48, true, (178139/1000000)⟩⟩, ⟨.polynomial 11, [57, 38, 8, 46, 14], ⟨248, true, (107759/1000000)⟩⟩, ⟨.polynomial 12, [70, 35, 63, 4, 14], ⟨59, true, (11421/100000)⟩⟩, ⟨.polynomial 13, [71, 31, 9, 6, 22], ⟨379, true, (153871/1000000)⟩⟩, ⟨.polynomial 14, [40, 34, 38, 37, 14], ⟨569, true, (6037/62500)⟩⟩, ⟨.polynomial 15, [52, 64, 42, 76, 50, 71, 18], ⟨46, true, (65907/500000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (65907/500000)⟩, ⟨569, true, (6037/62500)⟩, ⟨379, true, (153871/1000000)⟩, ⟨59, true, (11421/100000)⟩, ⟨248, true, (107759/1000000)⟩, ⟨48, true, (178139/1000000)⟩, ⟨27, true, (21787/200000)⟩, ⟨15, true, (115451/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [78, 57, 49, 82, 77, 58, 24], ⟨16, true, (118893/1000000)⟩⟩, ⟨.polynomial 17, [15, 50, 58, 53, 61, 51, 24], ⟨456, true, (213623/1000000)⟩⟩, ⟨.polynomial 18, [62, 50, 57, 54, 61, 51, 25], ⟨467, true, (137219/1000000)⟩⟩, ⟨.polynomial 19, [53, 37, 42, 49, 11, 40, 21], ⟨567, true, (27763/250000)⟩⟩, ⟨.polynomial 20, [83, 38, 75, 13, 80, 5, 29], ⟨357, true, (202017/1000000)⟩⟩, ⟨.polynomial 21, [85, 5, 65], ⟨24, true, (158907/500000)⟩⟩, ⟨.polynomial 22, [83, 5, 55], ⟨13, true, (304893/1000000)⟩⟩, ⟨.polynomial 23, [78, 73, 3], ⟨56, true, (74263/250000)⟩⟩]
def state2 : List Endpoint := [⟨56, true, (74263/250000)⟩, ⟨13, true, (304893/1000000)⟩, ⟨24, true, (158907/500000)⟩, ⟨357, true, (202017/1000000)⟩, ⟨567, true, (27763/250000)⟩, ⟨467, true, (137219/1000000)⟩, ⟨456, true, (213623/1000000)⟩, ⟨16, true, (118893/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [72, 19, 57], ⟨123, true, (85423/250000)⟩⟩, ⟨.polynomial 25, [69, 66, 7], ⟨245, true, (399623/1000000)⟩⟩, ⟨.polynomial 26, [70, 65, 7], ⟨247, true, (323219/1000000)⟩⟩, ⟨.polynomial 27, [59, 13, 46], ⟨139, true, (339871/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [44, 72, 12, 92, 43, 38], ⟨56, false, (56467/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [45, 73, 13, 93, 88, 75, 64], ⟨368, true, (119113/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [45, 70, 85, 20, 19, 18, 57], ⟨478, true, (107039/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [45, 69, 80, 95, 88, 4, 0], ⟨467, true, (137831/1000000)⟩⟩]
def state3 : List Endpoint := [⟨467, true, (137831/1000000)⟩, ⟨478, true, (107039/1000000)⟩, ⟨368, true, (119113/1000000)⟩, ⟨56, false, (56467/100000)⟩, ⟨139, true, (339871/1000000)⟩, ⟨247, true, (323219/1000000)⟩, ⟨245, true, (399623/1000000)⟩, ⟨123, true, (85423/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨467, true, (137831/1000000)⟩, ⟨368, true, (119113/1000000)⟩, ⟨56, false, (56467/100000)⟩, ⟨139, true, (339871/1000000)⟩, ⟨245, true, (399623/1000000)⟩, ⟨123, true, (85423/250000)⟩, ⟨56, true, (74263/250000)⟩, ⟨13, true, (304893/1000000)⟩, ⟨24, true, (158907/500000)⟩, ⟨357, true, (202017/1000000)⟩, ⟨567, true, (27763/250000)⟩, ⟨456, true, (213623/1000000)⟩, ⟨379, true, (153871/1000000)⟩, ⟨59, true, (11421/100000)⟩, ⟨15, true, (115451/1000000)⟩, ⟨359, true, (30673/200000)⟩, ⟨356, true, (187653/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (14777538803/40000000000)⟩, ⟨124, false, (434261583117/500000000000)⟩, ⟨245, false, (79185039441/125000000000)⟩, ⟨239, false, (361587/500000)⟩, ⟨123, false, (315089442909/500000000000)⟩, ⟨69, false, (518990191767/1000000000000)⟩, ⟨45, false, (78997442879/125000000000)⟩, ⟨39, false, (8946233599121/11000000000000)⟩, ⟨13, false, (315091670811/500000000000)⟩, ⟨35, false, (848373/1000000)⟩, ⟨25, false, (41359912427/62500000000)⟩, ⟨24, false, (165602648733/250000000000)⟩, ⟨23, false, (11030934609/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (8840108359/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115514734297/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (69727/125000)⟩, ⟨345, true, (151627/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 18, 19, 23, 24, 26, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 47, 48, 49, 50, 52, 53, 55, 57, 59, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 76, 77, 78, 80, 81, 82, 83, 84, 87, 90, 92, 93, 95, 96, 97, 99] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [27, 16, 6, 59, 7, 14], ⟨16, true, (29853/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [28, 17, 7, 60, 26, 16], ⟨369, false, (211279/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [29, 11, 58, 60, 59, 15], ⟨79, true, (113637/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [29, 43, 2, 62, 60, 6], ⟨369, true, (76287/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, true⟩, [29, 16, 1, 62, 34, 25], ⟨237, false, (552093/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 15, 58, 61, 59, 39, 37], ⟨179, true, (123633/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [29, 37, 3, 59, 66, 22, 21], ⟨357, true, (257751/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [30, 38, 4, 60, 64, 3], ⟨379, true, (19721/125000)⟩⟩]
def state4 : List Endpoint := [⟨379, true, (19721/125000)⟩, ⟨357, true, (257751/1000000)⟩, ⟨179, true, (123633/1000000)⟩, ⟨237, false, (552093/1000000)⟩, ⟨369, true, (76287/500000)⟩, ⟨79, true, (113637/1000000)⟩, ⟨369, false, (211279/500000)⟩, ⟨16, true, (29853/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [3, 46, 53, 59, 70, 15, 63], ⟨16, true, (128693/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [29, 20, 56, 57, 37, 33], ⟨56, false, (140059/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [30, 21, 57, 58, 29, 47], ⟨146, false, (592747/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 44, 11, 46, 19, 73, 72], ⟨27, true, (8017/62500)⟩⟩, ⟨.polynomial 28, [50, 22], ⟨35, true, (355451/500000)⟩⟩, ⟨.polynomial 29, [1, 69, 59], ⟨25, true, (9821/31250)⟩⟩, ⟨.polynomial 0, [41, 70, 7], ⟨37, false, (248811/500000)⟩⟩, ⟨.polynomial 30, [74, 6, 55], ⟨13, true, (314693/1000000)⟩⟩]
def state5 : List Endpoint := [⟨13, true, (314693/1000000)⟩, ⟨37, false, (248811/500000)⟩, ⟨25, true, (9821/31250)⟩, ⟨35, true, (355451/500000)⟩, ⟨27, true, (8017/62500)⟩, ⟨146, false, (592747/1000000)⟩, ⟨56, false, (140059/250000)⟩, ⟨16, true, (128693/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [75, 68, 17], ⟨38, true, (305113/1000000)⟩⟩, ⟨.polynomial 32, [70, 14, 48], ⟨69, true, (299637/1000000)⟩⟩, ⟨.polynomial 33, [66, 63, 18], ⟨247, true, (323831/1000000)⟩⟩, ⟨.polynomial 34, [52, 13, 50], ⟨169, true, (309633/1000000)⟩⟩, ⟨.polynomial 5, [7, 60, 79, 61, 46], ⟨356, true, (47537/250000)⟩⟩, ⟨.polynomial 35, [80, 13, 78, 59, 6], ⟨369, true, (31837/200000)⟩⟩, ⟨.polynomial 36, [81, 2, 4, 62, 20], ⟨16, true, (134093/1000000)⟩⟩, ⟨.polynomial 37, [61, 36, 54, 10, 1, 79, 13], ⟨379, true, (81697/500000)⟩⟩]
def state6 : List Endpoint := [⟨379, true, (81697/500000)⟩, ⟨16, true, (134093/1000000)⟩, ⟨369, true, (31837/200000)⟩, ⟨356, true, (47537/250000)⟩, ⟨169, true, (309633/1000000)⟩, ⟨247, true, (323831/1000000)⟩, ⟨69, true, (299637/1000000)⟩, ⟨38, true, (305113/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 15, [68, 76, 60, 83, 66, 30, 42], ⟨46, true, (68179/500000)⟩⟩, ⟨.polynomial 38, [56, 9, 22, 65, 7, 64, 42], ⟨67, true, (98117/1000000)⟩⟩, ⟨.polynomial 17, [30, 66, 73, 69, 74, 67, 48], ⟨456, true, (56633/250000)⟩⟩, ⟨.polynomial 18, [75, 66, 72, 70, 8, 67, 49], ⟨467, true, (28767/200000)⟩⟩, ⟨.polynomial 39, [15, 59, 43, 2, 41, 66, 53], ⟨567, true, (112853/1000000)⟩⟩, ⟨.polynomial 21, [90, 4, 77], ⟨24, true, (161179/500000)⟩⟩, ⟨.polynomial 22, [89, 7, 70], ⟨13, true, (320093/1000000)⟩⟩, ⟨.polynomial 40, [90, 5, 69], ⟨37, true, (284117/1000000)⟩⟩]
def state7 : List Endpoint := [⟨37, true, (284117/1000000)⟩, ⟨13, true, (320093/1000000)⟩, ⟨24, true, (161179/500000)⟩, ⟨567, true, (112853/1000000)⟩, ⟨467, true, (28767/200000)⟩, ⟨456, true, (56633/250000)⟩, ⟨67, true, (98117/1000000)⟩, ⟨46, true, (68179/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨37, true, (284117/1000000)⟩, ⟨13, true, (320093/1000000)⟩, ⟨24, true, (161179/500000)⟩, ⟨567, true, (112853/1000000)⟩, ⟨467, true, (28767/200000)⟩, ⟨456, true, (56633/250000)⟩, ⟨67, true, (98117/1000000)⟩, ⟨46, true, (68179/500000)⟩, ⟨379, true, (81697/500000)⟩, ⟨356, true, (47537/250000)⟩, ⟨169, true, (309633/1000000)⟩, ⟨38, true, (305113/1000000)⟩, ⟨37, false, (248811/500000)⟩, ⟨25, true, (9821/31250)⟩, ⟨35, true, (355451/500000)⟩, ⟨146, false, (592747/1000000)⟩, ⟨56, false, (140059/250000)⟩, ⟨357, true, (257751/1000000)⟩, ⟨79, true, (113637/1000000)⟩, ⟨123, true, (85423/250000)⟩, ⟨59, true, (11421/100000)⟩, ⟨359, true, (30673/200000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (14777538803/40000000000)⟩, ⟨245, false, (79185039441/125000000000)⟩, ⟨123, false, (315089442909/500000000000)⟩, ⟨69, false, (518990191767/1000000000000)⟩, ⟨39, false, (8946233599121/11000000000000)⟩, ⟨13, false, (315091670811/500000000000)⟩, ⟨35, false, (848373/1000000)⟩, ⟨24, false, (165602648733/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115514734297/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (69727/125000)⟩, ⟨345, true, (151627/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 15, 17, 18, 19, 21, 22, 25, 29, 37, 45, 47, 49, 50, 52, 54, 55, 57, 58, 59, 61, 63, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 91, 93, 94, 95] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 23, [53, 6, 3], ⟨56, true, (30397/100000)⟩⟩, ⟨.polynomial 41, [7, 19, 32], ⟨69, true, (152377/500000)⟩⟩, ⟨.polynomial 25, [48, 47, 7], ⟨245, true, (103133/250000)⟩⟩, ⟨.polynomial 26, [49, 46, 7], ⟨247, true, (65967/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [34, 50, 11, 60, 15, 52, 44], ⟨368, true, (122779/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [34, 22, 58, 5, 59, 25], ⟨79, true, (4573/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [18, 42, 12, 61, 60, 14], ⟨369, true, (160237/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [34, 0, 5, 62, 34], ⟨369, false, (20777/50000)⟩⟩]
def state8 : List Endpoint := [⟨369, false, (20777/50000)⟩, ⟨369, true, (160237/1000000)⟩, ⟨79, true, (4573/40000)⟩, ⟨368, true, (122779/1000000)⟩, ⟨247, true, (65967/200000)⟩, ⟨245, true, (103133/250000)⟩, ⟨69, true, (152377/500000)⟩, ⟨56, true, (30397/100000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [24, 11, 14, 61, 59, 41, 18], ⟨179, true, (128961/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [35, 40, 3, 15, 23, 18, 30], ⟨357, true, (2091/8000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [34, 15, 55, 56, 12, 23], ⟨26, true, (46731/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [26, 43, 15, 45, 13, 68, 0], ⟨27, true, (129057/1000000)⟩⟩, ⟨.polynomial 28, [48, 15], ⟨35, true, (712703/1000000)⟩⟩, ⟨.polynomial 42, [2, 20, 59], ⟨24, true, (16141/50000)⟩⟩, ⟨.polynomial 29, [2, 67, 58], ⟨25, true, (315057/1000000)⟩⟩, ⟨.polynomial 0, [44, 68, 5], ⟨37, false, (246999/500000)⟩⟩]
def state9 : List Endpoint := [⟨37, false, (246999/500000)⟩, ⟨25, true, (315057/1000000)⟩, ⟨24, true, (16141/50000)⟩, ⟨35, true, (712703/1000000)⟩, ⟨27, true, (129057/1000000)⟩, ⟨26, true, (46731/500000)⟩, ⟨357, true, (2091/8000)⟩, ⟨179, true, (128961/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 31, [71, 66, 11], ⟨38, true, (308779/1000000)⟩⟩, ⟨.polynomial 32, [23, 11, 48], ⟨69, true, (152721/500000)⟩⟩, ⟨.polynomial 34, [50, 9, 49], ⟨169, true, (314961/1000000)⟩⟩, ⟨.polynomial 43, [5, 64, 4, 65, 43], ⟨26, true, (18729/200000)⟩⟩, ⟨.polynomial 5, [7, 58, 75, 59, 48], ⟨356, true, (190413/1000000)⟩⟩, ⟨.polynomial 35, [76, 29, 75, 57, 5], ⟨369, true, (40353/250000)⟩⟩, ⟨.polynomial 36, [77, 3, 4, 60, 14], ⟨16, true, (138849/1000000)⟩⟩, ⟨.polynomial 37, [59, 43, 54, 10, 1, 76, 39], ⟨379, true, (164063/1000000)⟩⟩]
def state10 : List Endpoint := [⟨379, true, (164063/1000000)⟩, ⟨16, true, (138849/1000000)⟩, ⟨369, true, (40353/250000)⟩, ⟨356, true, (190413/1000000)⟩, ⟨26, true, (18729/200000)⟩, ⟨169, true, (314961/1000000)⟩, ⟨69, true, (152721/500000)⟩, ⟨38, true, (308779/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 15, [66, 74, 59, 79, 64, 23, 47], ⟨46, true, (1381/10000)⟩⟩, ⟨.polynomial 38, [56, 26, 19, 63, 7, 62, 47], ⟨67, true, (2493/25000)⟩⟩, ⟨.polynomial 17, [23, 64, 71, 67, 72, 65, 51], ⟨456, true, (228437/1000000)⟩⟩, ⟨.polynomial 18, [73, 64, 70, 68, 23, 65, 52], ⟨467, true, (144721/1000000)⟩⟩, ⟨.polynomial 39, [15, 59, 49, 2, 48, 64, 55], ⟨567, true, (113361/1000000)⟩⟩, ⟨.polynomial 21, [9, 4, 75], ⟨24, true, (64949/200000)⟩⟩, ⟨.polynomial 22, [85, 7, 68], ⟨13, true, (324849/1000000)⟩⟩, ⟨.polynomial 40, [86, 5, 67], ⟨37, true, (7143/25000)⟩⟩]
def state11 : List Endpoint := [⟨37, true, (7143/25000)⟩, ⟨13, true, (324849/1000000)⟩, ⟨24, true, (64949/200000)⟩, ⟨567, true, (113361/1000000)⟩, ⟨467, true, (144721/1000000)⟩, ⟨456, true, (228437/1000000)⟩, ⟨67, true, (2493/25000)⟩, ⟨46, true, (1381/10000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨37, true, (7143/25000)⟩, ⟨13, true, (324849/1000000)⟩, ⟨24, true, (64949/200000)⟩, ⟨567, true, (113361/1000000)⟩, ⟨467, true, (144721/1000000)⟩, ⟨456, true, (228437/1000000)⟩, ⟨67, true, (2493/25000)⟩, ⟨46, true, (1381/10000)⟩, ⟨379, true, (164063/1000000)⟩, ⟨356, true, (190413/1000000)⟩, ⟨26, true, (18729/200000)⟩, ⟨169, true, (314961/1000000)⟩, ⟨38, true, (308779/1000000)⟩, ⟨37, false, (246999/500000)⟩, ⟨25, true, (315057/1000000)⟩, ⟨35, true, (712703/1000000)⟩, ⟨357, true, (2091/8000)⟩, ⟨79, true, (4573/40000)⟩, ⟨146, false, (592747/1000000)⟩, ⟨56, false, (140059/250000)⟩, ⟨123, true, (85423/250000)⟩, ⟨59, true, (11421/100000)⟩, ⟨359, true, (30673/200000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (14777538803/40000000000)⟩, ⟨245, false, (79185039441/125000000000)⟩, ⟨123, false, (315089442909/500000000000)⟩, ⟨69, false, (518990191767/1000000000000)⟩, ⟨39, false, (8946233599121/11000000000000)⟩, ⟨13, false, (315091670811/500000000000)⟩, ⟨35, false, (848373/1000000)⟩, ⟨24, false, (165602648733/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115514734297/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (69727/125000)⟩, ⟨345, true, (151627/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 16, 17, 19, 22, 26, 47, 48, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [54, 6, 3], ⟨56, true, (306081/1000000)⟩⟩, ⟨.polynomial 41, [7, 18, 33], ⟨69, true, (61409/200000)⟩⟩, ⟨.polynomial 25, [49, 48, 7], ⟨245, true, (414437/1000000)⟩⟩, ⟨.polynomial 26, [50, 47, 7], ⟨247, true, (330721/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [35, 51, 11, 14, 16, 53, 45], ⟨368, true, (61647/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [35, 21, 59, 5, 60, 26], ⟨79, true, (114541/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [19, 43, 12, 62, 61, 14], ⟨369, true, (80769/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [35, 0, 5, 63, 35], ⟨369, false, (413249/1000000)⟩⟩]
def state12 : List Endpoint := [⟨369, false, (413249/1000000)⟩, ⟨369, true, (80769/500000)⟩, ⟨79, true, (114541/1000000)⟩, ⟨368, true, (61647/500000)⟩, ⟨247, true, (330721/1000000)⟩, ⟨245, true, (414437/1000000)⟩, ⟨69, true, (61409/200000)⟩, ⟨56, true, (306081/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [27, 11, 14, 62, 60, 42, 19], ⟨179, true, (25969/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [36, 41, 3, 15, 24, 18, 31], ⟨357, true, (261771/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [35, 15, 56, 57, 12, 24], ⟨26, true, (11741/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [29, 44, 15, 46, 13, 68, 0], ⟨27, true, (25901/200000)⟩⟩, ⟨.polynomial 28, [49, 15], ⟨35, true, (713211/1000000)⟩⟩, ⟨.polynomial 42, [2, 20, 60], ⟨24, true, (81257/250000)⟩⟩, ⟨.polynomial 29, [2, 68, 59], ⟨25, true, (63101/200000)⟩⟩, ⟨.polynomial 0, [45, 69, 5], ⟨37, false, (246801/500000)⟩⟩]
def state13 : List Endpoint := [⟨37, false, (246801/500000)⟩, ⟨25, true, (63101/200000)⟩, ⟨24, true, (81257/250000)⟩, ⟨35, true, (713211/1000000)⟩, ⟨27, true, (25901/200000)⟩, ⟨26, true, (11741/125000)⟩, ⟨357, true, (261771/1000000)⟩, ⟨179, true, (25969/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 31, [72, 67, 11], ⟨38, true, (154647/500000)⟩⟩, ⟨.polynomial 32, [23, 11, 49], ⟨69, true, (307261/1000000)⟩⟩, ⟨.polynomial 34, [51, 9, 50], ⟨169, true, (63169/200000)⟩⟩, ⟨.polynomial 43, [5, 65, 4, 66, 44], ⟨26, true, (18807/200000)⟩⟩, ⟨.polynomial 5, [7, 59, 76, 60, 49], ⟨356, true, (23811/125000)⟩⟩, ⟨.polynomial 35, [77, 29, 76, 58, 5], ⟨369, true, (40417/250000)⟩⟩, ⟨.polynomial 36, [78, 3, 4, 61, 14], ⟨16, true, (140227/1000000)⟩⟩, ⟨.polynomial 37, [60, 44, 55, 10, 1, 77, 42], ⟨379, true, (16419/100000)⟩⟩]
def state14 : List Endpoint := [⟨379, true, (16419/100000)⟩, ⟨16, true, (140227/1000000)⟩, ⟨369, true, (40417/250000)⟩, ⟨356, true, (23811/125000)⟩, ⟨26, true, (18807/200000)⟩, ⟨169, true, (63169/200000)⟩, ⟨69, true, (307261/1000000)⟩, ⟨38, true, (154647/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 15, [67, 75, 60, 80, 65, 23, 48], ⟨46, true, (138631/1000000)⟩⟩, ⟨.polynomial 38, [57, 26, 19, 64, 7, 63, 48], ⟨67, true, (20127/200000)⟩⟩, ⟨.polynomial 17, [23, 65, 72, 68, 73, 66, 52], ⟨456, true, (114359/500000)⟩⟩, ⟨.polynomial 18, [74, 65, 71, 69, 23, 66, 53], ⟨467, true, (36213/250000)⟩⟩, ⟨.polynomial 39, [15, 60, 50, 2, 49, 65, 56], ⟨567, true, (14199/125000)⟩⟩, ⟨.polynomial 21, [9, 4, 76], ⟨24, true, (162833/500000)⟩⟩, ⟨.polynomial 22, [86, 7, 69], ⟨13, true, (326227/1000000)⟩⟩, ⟨.polynomial 40, [87, 5, 68], ⟨37, true, (57327/200000)⟩⟩]
def state15 : List Endpoint := [⟨37, true, (57327/200000)⟩, ⟨13, true, (326227/1000000)⟩, ⟨24, true, (162833/500000)⟩, ⟨567, true, (14199/125000)⟩, ⟨467, true, (36213/250000)⟩, ⟨456, true, (114359/500000)⟩, ⟨67, true, (20127/200000)⟩, ⟨46, true, (138631/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨37, true, (57327/200000)⟩, ⟨13, true, (326227/1000000)⟩, ⟨24, true, (162833/500000)⟩, ⟨567, true, (14199/125000)⟩, ⟨467, true, (36213/250000)⟩, ⟨456, true, (114359/500000)⟩, ⟨67, true, (20127/200000)⟩, ⟨46, true, (138631/1000000)⟩, ⟨379, true, (16419/100000)⟩, ⟨356, true, (23811/125000)⟩, ⟨26, true, (18807/200000)⟩, ⟨169, true, (63169/200000)⟩, ⟨38, true, (154647/500000)⟩, ⟨37, false, (246801/500000)⟩, ⟨25, true, (63101/200000)⟩, ⟨35, true, (713211/1000000)⟩, ⟨357, true, (261771/1000000)⟩, ⟨79, true, (114541/1000000)⟩, ⟨146, false, (592747/1000000)⟩, ⟨56, false, (140059/250000)⟩, ⟨123, true, (85423/250000)⟩, ⟨59, true, (11421/100000)⟩, ⟨359, true, (30673/200000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (14777538803/40000000000)⟩, ⟨245, false, (79185039441/125000000000)⟩, ⟨123, false, (315089442909/500000000000)⟩, ⟨69, false, (518990191767/1000000000000)⟩, ⟨39, false, (8946233599121/11000000000000)⟩, ⟨13, false, (315091670811/500000000000)⟩, ⟨35, false, (848373/1000000)⟩, ⟨24, false, (165602648733/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115514734297/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (69727/125000)⟩, ⟨345, true, (151627/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 16, 17, 19, 22, 26, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [54, 6, 3], ⟨56, true, (307227/1000000)⟩⟩, ⟨.polynomial 41, [7, 18, 33], ⟨69, true, (19261/62500)⟩⟩, ⟨.polynomial 25, [49, 48, 7], ⟨245, true, (207359/500000)⟩⟩, ⟨.polynomial 26, [50, 47, 7], ⟨247, true, (82713/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [35, 51, 11, 14, 16, 53, 45], ⟨368, true, (61683/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [35, 21, 59, 5, 60, 26], ⟨79, true, (14333/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [19, 43, 12, 62, 61, 14], ⟨369, true, (40423/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [35, 0, 5, 63, 35], ⟨369, false, (206059/500000)⟩⟩]
def state16 : List Endpoint := [⟨369, false, (206059/500000)⟩, ⟨369, true, (40423/250000)⟩, ⟨79, true, (14333/125000)⟩, ⟨368, true, (61683/500000)⟩, ⟨247, true, (82713/250000)⟩, ⟨245, true, (207359/500000)⟩, ⟨69, true, (19261/62500)⟩, ⟨56, true, (307227/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [27, 11, 14, 62, 60, 42, 19], ⟨179, true, (16249/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [36, 41, 3, 15, 24, 18, 31], ⟨357, true, (261887/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [35, 15, 56, 57, 12, 24], ⟨26, true, (94129/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [29, 44, 15, 46, 13, 68, 0], ⟨27, true, (129681/1000000)⟩⟩, ⟨.polynomial 28, [49, 15], ⟨35, true, (356721/500000)⟩⟩, ⟨.polynomial 42, [2, 20, 60], ⟨24, true, (1018/3125)⟩⟩, ⟨.polynomial 29, [2, 68, 59], ⟨25, true, (315681/1000000)⟩⟩, ⟨.polynomial 0, [45, 69, 5], ⟨37, false, (246743/500000)⟩⟩]
def state17 : List Endpoint := [⟨37, false, (246743/500000)⟩, ⟨25, true, (315681/1000000)⟩, ⟨24, true, (1018/3125)⟩, ⟨35, true, (356721/500000)⟩, ⟨27, true, (129681/1000000)⟩, ⟨26, true, (94129/1000000)⟩, ⟨357, true, (261887/1000000)⟩, ⟨179, true, (16249/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 31, [72, 67, 11], ⟨38, true, (154683/500000)⟩⟩, ⟨.polynomial 32, [23, 11, 49], ⟨69, true, (308299/1000000)⟩⟩, ⟨.polynomial 34, [51, 9, 50], ⟨169, true, (39499/125000)⟩⟩, ⟨.polynomial 43, [5, 65, 4, 66, 44], ⟨26, true, (11771/125000)⟩⟩, ⟨.polynomial 5, [7, 59, 76, 60, 49], ⟨356, true, (190523/1000000)⟩⟩, ⟨.polynomial 35, [77, 29, 76, 58, 5], ⟨369, true, (16173/100000)⟩⟩, ⟨.polynomial 36, [78, 3, 4, 61, 14], ⟨16, true, (140879/1000000)⟩⟩, ⟨.polynomial 37, [60, 44, 55, 10, 1, 77, 42], ⟨379, true, (82119/500000)⟩⟩]
def state18 : List Endpoint := [⟨379, true, (82119/500000)⟩, ⟨16, true, (140879/1000000)⟩, ⟨369, true, (16173/100000)⟩, ⟨356, true, (190523/1000000)⟩, ⟨26, true, (11771/125000)⟩, ⟨169, true, (39499/125000)⟩, ⟨69, true, (308299/1000000)⟩, ⟨38, true, (154683/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 15, [67, 75, 60, 80, 65, 23, 48], ⟨46, true, (3473/25000)⟩⟩, ⟨.polynomial 38, [57, 26, 19, 64, 7, 63, 48], ⟨67, true, (100977/1000000)⟩⟩, ⟨.polynomial 17, [23, 65, 72, 68, 73, 66, 52], ⟨456, true, (5719/25000)⟩⟩, ⟨.polynomial 18, [74, 65, 71, 69, 23, 66, 53], ⟨467, true, (144871/1000000)⟩⟩, ⟨.polynomial 39, [15, 60, 50, 2, 49, 65, 56], ⟨567, true, (113683/1000000)⟩⟩, ⟨.polynomial 21, [9, 4, 76], ⟨24, true, (40761/125000)⟩⟩, ⟨.polynomial 22, [86, 7, 69], ⟨13, true, (326879/1000000)⟩⟩, ⟨.polynomial 40, [87, 5, 68], ⟨37, true, (286977/1000000)⟩⟩]
def state19 : List Endpoint := [⟨37, true, (286977/1000000)⟩, ⟨13, true, (326879/1000000)⟩, ⟨24, true, (40761/125000)⟩, ⟨567, true, (113683/1000000)⟩, ⟨467, true, (144871/1000000)⟩, ⟨456, true, (5719/25000)⟩, ⟨67, true, (100977/1000000)⟩, ⟨46, true, (3473/25000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨37, true, (286977/1000000)⟩, ⟨13, true, (326879/1000000)⟩, ⟨24, true, (40761/125000)⟩, ⟨567, true, (113683/1000000)⟩, ⟨467, true, (144871/1000000)⟩, ⟨456, true, (5719/25000)⟩, ⟨67, true, (100977/1000000)⟩, ⟨46, true, (3473/25000)⟩, ⟨379, true, (82119/500000)⟩, ⟨356, true, (190523/1000000)⟩, ⟨26, true, (11771/125000)⟩, ⟨169, true, (39499/125000)⟩, ⟨38, true, (154683/500000)⟩, ⟨37, false, (246743/500000)⟩, ⟨25, true, (315681/1000000)⟩, ⟨35, true, (356721/500000)⟩, ⟨357, true, (261887/1000000)⟩, ⟨79, true, (14333/125000)⟩, ⟨146, false, (592747/1000000)⟩, ⟨56, false, (140059/250000)⟩, ⟨123, true, (85423/250000)⟩, ⟨59, true, (11421/100000)⟩, ⟨359, true, (30673/200000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (14777538803/40000000000)⟩, ⟨245, false, (79185039441/125000000000)⟩, ⟨69, false, (518990191767/1000000000000)⟩, ⟨39, false, (8946233599121/11000000000000)⟩, ⟨13, false, (315091670811/500000000000)⟩, ⟨35, false, (848373/1000000)⟩, ⟨24, false, (165602648733/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115514734297/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (151627/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 16, 17, 19, 22, 26, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 23, [51, 6, 3], ⟨56, true, (15383/50000)⟩⟩, ⟨.polynomial 41, [7, 18, 32], ⟨69, true, (308641/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [32, 46, 9, 12, 14, 48, 42], ⟨368, true, (7711/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [32, 19, 54, 3, 55, 24], ⟨79, true, (11471/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [17, 40, 10, 57, 56, 12], ⟨369, true, (161739/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [32, 0, 3, 58, 32], ⟨369, false, (411653/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [25, 9, 12, 57, 55, 39, 17], ⟨179, true, (4063/31250)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [33, 38, 3, 13, 22, 16, 29], ⟨357, true, (13097/50000)⟩⟩]
def state20 : List Endpoint := [⟨357, true, (13097/50000)⟩, ⟨179, true, (4063/31250)⟩, ⟨369, false, (411653/1000000)⟩, ⟨369, true, (161739/1000000)⟩, ⟨79, true, (11471/100000)⟩, ⟨368, true, (7711/62500)⟩, ⟨69, true, (308641/1000000)⟩, ⟨56, true, (15383/50000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [33, 13, 51, 52, 10, 22], ⟨26, true, (11777/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [27, 41, 13, 43, 11, 63, 0], ⟨27, true, (129761/1000000)⟩⟩, ⟨.polynomial 28, [46, 13], ⟨35, true, (713533/1000000)⟩⟩, ⟨.polynomial 42, [2, 18, 55], ⟨24, true, (40767/125000)⟩⟩, ⟨.polynomial 29, [2, 63, 54], ⟨25, true, (315761/1000000)⟩⟩, ⟨.polynomial 0, [42, 64, 5], ⟨37, false, (493433/1000000)⟩⟩, ⟨.polynomial 31, [67, 62, 11], ⟨38, true, (4834/15625)⟩⟩, ⟨.polynomial 32, [21, 11, 46], ⟨69, true, (308687/1000000)⟩⟩]
def state21 : List Endpoint := [⟨69, true, (308687/1000000)⟩, ⟨38, true, (4834/15625)⟩, ⟨37, false, (493433/1000000)⟩, ⟨25, true, (315761/1000000)⟩, ⟨24, true, (40767/125000)⟩, ⟨35, true, (713533/1000000)⟩, ⟨27, true, (129761/1000000)⟩, ⟨26, true, (11777/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 34, [48, 9, 47], ⟨169, true, (19751/62500)⟩⟩, ⟨.polynomial 43, [5, 60, 4, 61, 42], ⟨26, true, (18847/200000)⟩⟩, ⟨.polynomial 5, [7, 56, 71, 57, 46], ⟨356, true, (23817/125000)⟩⟩, ⟨.polynomial 35, [72, 27, 71, 55, 5], ⟨369, true, (40439/250000)⟩⟩, ⟨.polynomial 36, [73, 3, 4, 58, 14], ⟨16, true, (141131/1000000)⟩⟩, ⟨.polynomial 37, [57, 42, 52, 10, 1, 72, 40], ⟨379, true, (82129/500000)⟩⟩, ⟨.polynomial 15, [63, 70, 57, 75, 62, 21, 46], ⟨46, true, (139029/1000000)⟩⟩, ⟨.polynomial 38, [54, 24, 19, 61, 7, 60, 46], ⟨67, true, (25281/250000)⟩⟩]
def state22 : List Endpoint := [⟨67, true, (25281/250000)⟩, ⟨46, true, (139029/1000000)⟩, ⟨379, true, (82129/500000)⟩, ⟨16, true, (141131/1000000)⟩, ⟨369, true, (40439/250000)⟩, ⟨356, true, (23817/125000)⟩, ⟨26, true, (18847/200000)⟩, ⟨169, true, (19751/62500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨67, true, (25281/250000)⟩, ⟨46, true, (139029/1000000)⟩, ⟨379, true, (82129/500000)⟩, ⟨16, true, (141131/1000000)⟩, ⟨356, true, (23817/125000)⟩, ⟨26, true, (18847/200000)⟩, ⟨169, true, (19751/62500)⟩, ⟨38, true, (4834/15625)⟩, ⟨37, false, (493433/1000000)⟩, ⟨35, true, (713533/1000000)⟩, ⟨357, true, (13097/50000)⟩, ⟨79, true, (11471/100000)⟩, ⟨56, false, (140059/250000)⟩, ⟨123, true, (85423/250000)⟩, ⟨59, true, (11421/100000)⟩, ⟨359, true, (30673/200000)⟩, ⟨139, false, (69/100)⟩, ⟨69, false, (518990191767/1000000000000)⟩, ⟨39, false, (8946233599121/11000000000000)⟩, ⟨13, false, (315091670811/500000000000)⟩, ⟨35, false, (848373/1000000)⟩, ⟨24, false, (165602648733/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115514734297/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 5, 6, 7, 9, 10, 13, 16, 20, 43, 44, 45, 46, 47, 50, 51, 52, 53, 54, 55, 56, 57, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 39, [9, 22, 15, 0, 14, 25, 18], ⟨567, true, (113721/1000000)⟩⟩, ⟨.polynomial 22, [41, 4, 28], ⟨13, true, (327131/1000000)⟩⟩, ⟨.polynomial 40, [42, 2, 27], ⟨37, true, (71781/250000)⟩⟩, ⟨.polynomial 41, [3, 14, 25], ⟨69, true, (154417/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [25, 35, 5, 9, 11, 37, 33], ⟨368, true, (61689/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [25, 15, 43, 2, 44, 19], ⟨79, true, (11473/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [14, 31, 6, 46, 45, 8], ⟨369, true, (1011/6250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [25, 0, 3, 47, 25], ⟨369, false, (20573/50000)⟩⟩]
def state23 : List Endpoint := [⟨369, false, (20573/50000)⟩, ⟨369, true, (1011/6250)⟩, ⟨79, true, (11473/100000)⟩, ⟨368, true, (61689/500000)⟩, ⟨69, true, (154417/500000)⟩, ⟨37, true, (71781/250000)⟩, ⟨13, true, (327131/1000000)⟩, ⟨567, true, (113721/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [20, 7, 8, 46, 44, 32, 14], ⟨179, true, (6501/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [26, 31, 3, 9, 18, 13, 24], ⟨357, true, (6549/25000)⟩⟩, ⟨.polynomial 28, [35, 9], ⟨35, true, (713571/1000000)⟩⟩, ⟨.polynomial 0, [31, 49, 1], ⟨37, false, (493413/1000000)⟩⟩, ⟨.polynomial 31, [52, 47, 7], ⟨38, true, (154689/500000)⟩⟩, ⟨.polynomial 32, [13, 7, 35], ⟨69, true, (154427/500000)⟩⟩, ⟨.polynomial 34, [37, 5, 36], ⟨169, true, (15801/50000)⟩⟩, ⟨.polynomial 5, [4, 42, 55, 43, 34], ⟨356, true, (95271/500000)⟩⟩]
def state24 : List Endpoint := [⟨356, true, (95271/500000)⟩, ⟨169, true, (15801/50000)⟩, ⟨69, true, (154427/500000)⟩, ⟨38, true, (154689/500000)⟩, ⟨37, false, (493413/1000000)⟩, ⟨35, true, (713571/1000000)⟩, ⟨357, true, (6549/25000)⟩, ⟨179, true, (6501/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 35, [56, 18, 55, 41, 4], ⟨369, true, (161767/1000000)⟩⟩, ⟨.polynomial 36, [57, 2, 3, 44, 9], ⟨16, true, (35309/250000)⟩⟩, ⟨.polynomial 37, [43, 32, 40, 7, 1, 56, 30], ⟨379, true, (82133/500000)⟩⟩, ⟨.polynomial 38, [41, 17, 13, 46, 5, 45, 35], ⟨67, true, (101183/1000000)⟩⟩, ⟨.polynomial 39, [9, 42, 35, 0, 34, 45, 38], ⟨567, true, (14217/125000)⟩⟩, ⟨.polynomial 22, [61, 3, 48], ⟨13, true, (81809/250000)⟩⟩, ⟨.polynomial 40, [62, 2, 47], ⟨37, true, (287183/1000000)⟩⟩, ⟨.polynomial 41, [3, 17, 45], ⟨69, true, (308913/1000000)⟩⟩]
def state25 : List Endpoint := [⟨69, true, (308913/1000000)⟩, ⟨37, true, (287183/1000000)⟩, ⟨13, true, (81809/250000)⟩, ⟨567, true, (14217/125000)⟩, ⟨67, true, (101183/1000000)⟩, ⟨379, true, (82133/500000)⟩, ⟨16, true, (35309/250000)⟩, ⟨369, true, (161767/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [44, 14, 62, 1, 63, 38], ⟨79, true, (57369/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [13, 50, 5, 65, 64, 6], ⟨369, true, (20221/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [44, 0, 2, 66, 44], ⟨369, false, (411381/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [39, 6, 7, 65, 63, 51, 12], ⟨179, true, (130021/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [45, 50, 3, 8, 17, 12, 43], ⟨357, true, (261969/1000000)⟩⟩, ⟨.polynomial 28, [54, 8], ⟨35, true, (356793/500000)⟩⟩, ⟨.polynomial 0, [50, 68, 1], ⟨37, false, (123351/250000)⟩⟩, ⟨.polynomial 32, [11, 6, 53], ⟨69, true, (308921/1000000)⟩⟩]
def state26 : List Endpoint := [⟨69, true, (308921/1000000)⟩, ⟨37, false, (123351/250000)⟩, ⟨35, true, (356793/500000)⟩, ⟨357, true, (261969/1000000)⟩, ⟨179, true, (130021/1000000)⟩, ⟨369, false, (411381/1000000)⟩, ⟨369, true, (20221/125000)⟩, ⟨79, true, (57369/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨69, true, (308921/1000000)⟩, ⟨37, false, (123351/250000)⟩, ⟨35, true, (356793/500000)⟩, ⟨357, true, (261969/1000000)⟩, ⟨179, true, (130021/1000000)⟩, ⟨369, false, (411381/1000000)⟩, ⟨79, true, (57369/500000)⟩, ⟨13, true, (81809/250000)⟩, ⟨379, true, (82133/500000)⟩, ⟨38, true, (154689/500000)⟩, ⟨56, false, (140059/250000)⟩, ⟨123, true, (85423/250000)⟩, ⟨59, true, (11421/100000)⟩, ⟨359, true, (30673/200000)⟩, ⟨139, false, (69/100)⟩, ⟨69, false, (518990191767/1000000000000)⟩, ⟨39, false, (8946233599121/11000000000000)⟩, ⟨13, false, (315091670811/500000000000)⟩, ⟨35, false, (848373/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (115514734297/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 7, 10, 13, 19, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 57, 58, 59, 60, 61, 62, 64, 66, 67, 69, 70, 71, 72, 73] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 34, [20, 4, 19], ⟨169, true, (316021/1000000)⟩⟩, ⟨.polynomial 5, [3, 24, 34, 25, 18], ⟨356, true, (11909/62500)⟩⟩, ⟨.polynomial 35, [35, 10, 34, 23, 3], ⟨369, true, (161771/1000000)⟩⟩, ⟨.polynomial 36, [36, 2, 3, 26, 8], ⟨16, true, (141279/1000000)⟩⟩, ⟨.polynomial 37, [25, 16, 23, 6, 1, 35, 14], ⟨379, true, (164269/1000000)⟩⟩, ⟨.polynomial 38, [24, 12, 11, 28, 5, 27, 19], ⟨67, true, (101207/1000000)⟩⟩, ⟨.polynomial 39, [8, 25, 19, 0, 18, 27, 22], ⟨567, true, (113743/1000000)⟩⟩, ⟨.polynomial 22, [40, 3, 30], ⟨13, true, (327279/1000000)⟩⟩]
def state27 : List Endpoint := [⟨13, true, (327279/1000000)⟩, ⟨567, true, (113743/1000000)⟩, ⟨67, true, (101207/1000000)⟩, ⟨379, true, (164269/1000000)⟩, ⟨16, true, (141279/1000000)⟩, ⟨369, true, (161771/1000000)⟩, ⟨356, true, (11909/62500)⟩, ⟨169, true, (316021/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 40, [41, 2, 29], ⟨37, true, (287207/1000000)⟩⟩, ⟨.polynomial 41, [3, 15, 28], ⟨69, true, (61789/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [28, 13, 41, 1, 42, 22], ⟨79, true, (114741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [12, 32, 5, 44, 43, 6], ⟨369, true, (40443/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [28, 0, 2, 45, 28], ⟨369, false, (411349/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [28, 32, 2, 7, 15, 11, 26], ⟨357, true, (261973/1000000)⟩⟩, ⟨.polynomial 28, [35, 7], ⟨35, true, (713593/1000000)⟩⟩, ⟨.polynomial 0, [33, 46, 1], ⟨37, false, (2467/5000)⟩⟩]
def state28 : List Endpoint := [⟨37, false, (2467/5000)⟩, ⟨35, true, (713593/1000000)⟩, ⟨357, true, (261973/1000000)⟩, ⟨369, false, (411349/1000000)⟩, ⟨369, true, (40443/250000)⟩, ⟨79, true, (114741/1000000)⟩, ⟨69, true, (61789/200000)⟩, ⟨37, true, (287207/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 32, [10, 5, 35], ⟨69, true, (77237/250000)⟩⟩, ⟨.polynomial 5, [2, 40, 50, 41, 34], ⟨356, true, (38109/200000)⟩⟩, ⟨.polynomial 35, [51, 13, 50, 39, 2], ⟨369, true, (161773/1000000)⟩⟩, ⟨.polynomial 36, [52, 18, 2, 42, 6], ⟨16, true, (8831/62500)⟩⟩, ⟨.polynomial 38, [39, 12, 9, 43, 3, 42, 34], ⟨67, true, (101217/1000000)⟩⟩, ⟨.polynomial 22, [54, 1, 44], ⟨13, true, (5114/15625)⟩⟩, ⟨.polynomial 40, [55, 1, 43], ⟨37, true, (287217/1000000)⟩⟩, ⟨.polynomial 41, [2, 12, 42], ⟨69, true, (154479/500000)⟩⟩]
def state29 : List Endpoint := [⟨69, true, (154479/500000)⟩, ⟨37, true, (287217/1000000)⟩, ⟨13, true, (5114/15625)⟩, ⟨67, true, (101217/1000000)⟩, ⟨16, true, (8831/62500)⟩, ⟨369, true, (161773/1000000)⟩, ⟨356, true, (38109/200000)⟩, ⟨69, true, (77237/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 44, [52, 50, 6], ⟨235, true, (75309/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [43, 11, 56, 2, 57, 37], ⟨79, true, (114743/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [42, 7, 2, 59, 42], ⟨369, false, (51417/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [42, 46, 1, 6, 12, 9, 40], ⟨357, true, (130987/500000)⟩⟩, ⟨.polynomial 32, [7, 2, 47], ⟨69, true, (1931/6250)⟩⟩, ⟨.polynomial 36, [62, 28, 0, 52, 2], ⟨16, true, (141303/1000000)⟩⟩, ⟨.polynomial 38, [49, 8, 4, 53, 1, 52, 44], ⟨67, true, (101221/1000000)⟩⟩, ⟨.polynomial 22, [64, 1, 54], ⟨13, true, (327303/1000000)⟩⟩]
def state30 : List Endpoint := [⟨13, true, (327303/1000000)⟩, ⟨67, true, (101221/1000000)⟩, ⟨16, true, (141303/1000000)⟩, ⟨69, true, (1931/6250)⟩, ⟨357, true, (130987/500000)⟩, ⟨369, false, (51417/125000)⟩, ⟨79, true, (114743/1000000)⟩, ⟨235, true, (75309/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨13, true, (327303/1000000)⟩, ⟨67, true, (101221/1000000)⟩, ⟨357, true, (130987/500000)⟩, ⟨235, true, (75309/200000)⟩, ⟨169, true, (316021/1000000)⟩, ⟨38, true, (154689/500000)⟩, ⟨123, true, (85423/250000)⟩, ⟨35, false, (848373/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 4, 7, 31, 41, 43, 50, 51, 53, 55, 57, 59, 61, 62, 63, 64, 65, 66] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 40, [17, 1, 9], ⟨37, true, (287221/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [8, 3, 16, 0, 8], ⟨357, false, (58519/125000)⟩⟩]
def state31 : List Endpoint := [⟨357, false, (58519/125000)⟩, ⟨37, true, (287221/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-154689/500000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-327303/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-75309/200000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-85423/250000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-316021/1000000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((58519/125000),[])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
def factor16 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
def factor22 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (154689/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((154689/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (327303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((327303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (75309/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((75309/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (85423/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((85423/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (316021/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((316021/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (58519/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((58519/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((64429/500000),(120837/250000)), ((6281/50000),(227289/500000)), ((177877/250000),(33891/40000)), ((140243/250000),(33891/40000)), ((140243/250000),(33891/40000)), ((35377/62500),(869183/1000000)), ((29807/100000),(59629/100000)), ((1849/12500),(41529/100000)), ((128249/1000000),(481157/1000000)), ((394931/1000000),(761059/1000000)), ((180491/200000),1), ((238607/1000000),(65647/125000)), ((136361/1000000),(31657/55000)), ((215043/250000),1)]

def box0 : Box := [((128593/1000000),(485607/1000000)), ((125199/1000000),(228129/500000)), ((355737/500000),(847911/1000000)), ((69727/125000),(848373/1000000)), ((69727/125000),(848373/1000000)), ((35279/62500),(871407/1000000)), ((59119/200000),(299147/500000)), ((73751/500000),(418101/1000000)), ((125171/1000000),(241327/500000)), ((394513/1000000),(76447/100000)), ((901073/1000000),1), ((23689/100000),(105307/200000)), ((125199/1000000),(31657/55000)), ((171877/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(23689/100000)⟩, ⟨1,2,true,(355737/500000)⟩, ⟨1,13,true,(171877/200000)⟩, ⟨2,0,false,(485607/1000000)⟩, ⟨3,1,false,(117957/250000)⟩, ⟨4,1,false,(228129/500000)⟩, ⟨5,5,true,(35279/62500)⟩, ⟨6,2,false,(847911/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((128593/1000000),(485607/1000000)), ((125199/1000000),(228129/500000)), ((355737/500000),(847911/1000000)), ((559217/1000000),(848373/1000000)), ((69727/125000),(848373/1000000)), ((35279/62500),(871407/1000000)), ((59119/200000),(597663/1000000)), ((73751/500000),(418101/1000000)), ((125199/1000000),(241087/500000)), ((394513/1000000),(30541/40000)), ((45083/50000),1), ((23689/100000),(263023/500000)), ((132967/1000000),(31657/55000)), ((171877/200000),1)]
def cutGroup1 : List Cut := [⟨6,3,true,(559217/1000000)⟩, ⟨6,10,true,(45083/50000)⟩, ⟨6,11,false,(263023/500000)⟩, ⟨7,12,true,(132967/1000000)⟩, ⟨8,6,false,(597663/1000000)⟩, ⟨9,8,true,(125199/1000000)⟩, ⟨10,8,false,(241087/500000)⟩, ⟨11,9,false,(30541/40000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((128681/1000000),(485607/1000000)), ((25093/200000),(228129/500000)), ((355737/500000),(847911/1000000)), ((559217/1000000),(848373/1000000)), ((69727/125000),(847911/1000000)), ((35279/62500),(5437/6250)), ((59119/200000),(597663/1000000)), ((147633/1000000),(52097/125000)), ((63/500),(241087/500000)), ((98661/250000),(30541/40000)), ((45083/50000),1), ((23689/100000),(263023/500000)), ((132967/1000000),(31657/55000)), ((171877/200000),1)]
def cutGroup2 : List Cut := [⟨12,7,true,(147633/1000000)⟩, ⟨13,7,false,(52097/125000)⟩, ⟨14,8,true,(63/500)⟩, ⟨15,4,false,(847911/1000000)⟩, ⟨16,0,true,(128681/1000000)⟩, ⟨17,5,false,(5437/6250)⟩, ⟨18,1,true,(25093/200000)⟩, ⟨19,9,true,(98661/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((128729/1000000),(483909/1000000)), ((25093/200000),(228129/500000)), ((88937/125000),(847911/1000000)), ((559217/1000000),(847911/1000000)), ((559217/1000000),(847911/1000000)), ((35279/62500),(5437/6250)), ((37109/125000),(597663/1000000)), ((147633/1000000),(52097/125000)), ((63/500),(241087/500000)), ((98661/250000),(30541/40000)), ((45083/50000),1), ((237911/1000000),(263023/500000)), ((132967/1000000),(31657/55000)), ((429913/500000),1)]
def cutGroup3 : List Cut := [⟨20,3,false,(847911/1000000)⟩, ⟨20,4,true,(559217/1000000)⟩, ⟨21,6,true,(37109/125000)⟩, ⟨22,0,true,(128729/1000000)⟩, ⟨0,11,true,(237911/1000000)⟩, ⟨1,2,true,(88937/125000)⟩, ⟨1,13,true,(429913/500000)⟩, ⟨2,0,false,(483909/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((128729/1000000),(483909/1000000)), ((25093/200000),(227563/500000)), ((88937/125000),(847541/1000000)), ((560263/1000000),(847911/1000000)), ((559217/1000000),(847911/1000000)), ((1767/3125),(5437/6250)), ((37109/125000),(373/625)), ((147633/1000000),(52097/125000)), ((63/500),(241087/500000)), ((98661/250000),(30541/40000)), ((902127/1000000),1), ((237911/1000000),(525559/1000000)), ((4211/31250),(31657/55000)), ((429913/500000),1)]
def cutGroup4 : List Cut := [⟨4,1,false,(227563/500000)⟩, ⟨5,5,true,(1767/3125)⟩, ⟨6,2,false,(847541/1000000)⟩, ⟨6,3,true,(560263/1000000)⟩, ⟨6,10,true,(902127/1000000)⟩, ⟨6,11,false,(525559/1000000)⟩, ⟨7,12,true,(4211/31250)⟩, ⟨8,6,false,(373/625)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((25759/200000),(483909/1000000)), ((25093/200000),(227563/500000)), ((88937/125000),(847541/1000000)), ((560263/1000000),(847911/1000000)), ((559217/1000000),(847541/1000000)), ((1767/3125),(869527/1000000)), ((37109/125000),(373/625)), ((147813/1000000),(207883/500000)), ((25461/200000),(60193/125000)), ((98661/250000),(381007/500000)), ((902127/1000000),1), ((237911/1000000),(525559/1000000)), ((4211/31250),(31657/55000)), ((429913/500000),1)]
def cutGroup5 : List Cut := [⟨10,8,false,(60193/125000)⟩, ⟨11,9,false,(381007/500000)⟩, ⟨12,7,true,(147813/1000000)⟩, ⟨13,7,false,(207883/500000)⟩, ⟨14,8,true,(25461/200000)⟩, ⟨15,4,false,(847541/1000000)⟩, ⟨16,0,true,(25759/200000)⟩, ⟨17,5,false,(869527/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((12881/100000),(483909/1000000)), ((125551/1000000),(227563/500000)), ((177877/250000),(847541/1000000)), ((560263/1000000),(847541/1000000)), ((560263/1000000),(847541/1000000)), ((1767/3125),(869527/1000000)), ((148873/500000),(373/625)), ((147813/1000000),(207883/500000)), ((25461/200000),(60193/125000)), ((49353/125000),(381007/500000)), ((902127/1000000),1), ((238607/1000000),(525559/1000000)), ((4211/31250),(31657/55000)), ((429913/500000),1)]
def cutGroup6 : List Cut := [⟨18,1,true,(125551/1000000)⟩, ⟨19,9,true,(49353/125000)⟩, ⟨20,3,false,(847541/1000000)⟩, ⟨20,4,true,(560263/1000000)⟩, ⟨21,6,true,(148873/500000)⟩, ⟨22,0,true,(12881/100000)⟩, ⟨0,11,true,(238607/1000000)⟩, ⟨1,2,true,(177877/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((12881/100000),(120837/250000)), ((125551/1000000),(227289/500000)), ((177877/250000),(33891/40000)), ((140243/250000),(847541/1000000)), ((560263/1000000),(847541/1000000)), ((35377/62500),(869527/1000000)), ((148873/500000),(373/625)), ((147813/1000000),(207883/500000)), ((25461/200000),(60193/125000)), ((49353/125000),(381007/500000)), ((180491/200000),1), ((238607/1000000),(65647/125000)), ((4211/31250),(31657/55000)), ((215043/250000),1)]
def cutGroup7 : List Cut := [⟨1,13,true,(215043/250000)⟩, ⟨2,0,false,(120837/250000)⟩, ⟨4,1,false,(227289/500000)⟩, ⟨5,5,true,(35377/62500)⟩, ⟨6,2,false,(33891/40000)⟩, ⟨6,3,true,(140243/250000)⟩, ⟨6,10,true,(180491/200000)⟩, ⟨6,11,false,(65647/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((12881/100000),(120837/250000)), ((125551/1000000),(227289/500000)), ((177877/250000),(33891/40000)), ((140243/250000),(847541/1000000)), ((560263/1000000),(33891/40000)), ((35377/62500),(869527/1000000)), ((148873/500000),(59629/100000)), ((1849/12500),(41529/100000)), ((128249/1000000),(481157/1000000)), ((49353/125000),(761059/1000000)), ((180491/200000),1), ((238607/1000000),(65647/125000)), ((136361/1000000),(31657/55000)), ((215043/250000),1)]
def cutGroup8 : List Cut := [⟨7,12,true,(136361/1000000)⟩, ⟨8,6,false,(59629/100000)⟩, ⟨10,8,false,(481157/1000000)⟩, ⟨11,9,false,(761059/1000000)⟩, ⟨12,7,true,(1849/12500)⟩, ⟨13,7,false,(41529/100000)⟩, ⟨14,8,true,(128249/1000000)⟩, ⟨15,4,false,(33891/40000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨16,0,true,(64429/500000)⟩, ⟨17,5,false,(869183/1000000)⟩, ⟨18,1,true,(6281/50000)⟩, ⟨19,9,true,(394931/1000000)⟩, ⟨20,3,false,(33891/40000)⟩, ⟨20,4,true,(140243/250000)⟩, ⟨21,6,true,(29807/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  exact coordinate_bounds p hbox hs hstate31


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((12924616023/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-29214741949/550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-8816431221/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-120076723873/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-658773807/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-14473027797/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-738623863/5000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-5022053343/27500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((17565110993/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,7,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1892974993/12500000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-119492367063/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((1480059541/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (1,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-54945662023/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb18 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,9) true) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht13 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((19692491183/31250000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨149, false, (109220111/250000000)⟩, ⟨145, false, (876510423/2000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (5742967099/15625000000)⟩, ⟨249, false, (217088649937/250000000000)⟩, ⟨124, false, (10830386463/12500000000)⟩, ⟨245, false, (19692491183/31250000000)⟩, ⟨237, false, (109844406529/200000000000)⟩, ⟨123, false, (125450051573/200000000000)⟩, ⟨235, false, (144331/200000)⟩, ⟨69, false, (258426974899/500000000000)⟩, ⟨45, false, (78592268149/125000000000)⟩, ⟨39, false, (35739667039/44000000000)⟩, ⟨13, false, (1003614183/1600000000)⟩, ⟨35, false, (33891/40000)⟩, ⟨28, false, (62795261073/125000000000)⟩, ⟨25, false, (161096827389/250000000000)⟩, ⟨24, false, (324390603903/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (1892974993/12500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (5022053343/27500000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (1021052151/8000000000)⟩, ⟨145, true, (8944173411/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (72583083489/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1123489577/2000000000)⟩, ⟨345, true, (6109/40000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (2906587213/7812500000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (10770384049/25000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (109220111/250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((109220111/250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (876510423/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((876510423/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (5742967099/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((5742967099/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (217088649937/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((217088649937/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (10830386463/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((10830386463/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (19692491183/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((19692491183/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (109844406529/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((109844406529/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (125450051573/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((125450051573/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (144331/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((144331/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (258426974899/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((258426974899/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (78592268149/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((78592268149/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (35739667039/44000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((35739667039/44000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (1003614183/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((1003614183/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (33891/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((33891/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (62795261073/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((62795261073/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (161096827389/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((161096827389/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (324390603903/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((324390603903/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (1892974993/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1892974993/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (5022053343/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-5022053343/27500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (1021052151/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-1021052151/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (8944173411/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-8944173411/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (72583083489/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-72583083489/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (1123489577/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-1123489577/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (6109/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-6109/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (2906587213/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-2906587213/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (10770384049/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-10770384049/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(1,[35, 79]), (-1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,2,3,4,5⟩
def clause : Clause := [[(-1,[238, 458]), (1,[248, 358]), (-1,[258, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 3 5 1 9
def clause : Clause := [[(-1,[135, 679]), (-1,[159, 367]), (1,[139, 567]), (-1,[359, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨3,0,6,7,9⟩
def clause : Clause := [[(-1,[36, 379]), (1,[37, 369]), (-1,[39, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(-1,[367, 59]), (-1,[679, 35]), (1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 7 4 5 1 9
def clause : Clause := [[(-1,[145, 679]), (-1,[159, 467]), (1,[149, 567]), (-1,[459, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 30], ⟨567, false, (9897/40000)⟩⟩, ⟨.polynomial 1, [15, 61, 56], ⟨357, false, (19011/40000)⟩⟩, ⟨.polynomial 2, [46, 43, 30], ⟨245, true, (313631/1000000)⟩⟩, ⟨.polynomial 3, [44, 41, 25], ⟨258, true, (337437/1000000)⟩⟩, ⟨.polynomial 4, [64, 57, 62, 59, 18], ⟨79, true, (267/2500)⟩⟩, ⟨.polynomial 5, [50, 46, 49, 47, 11], ⟨126, true, (9833/62500)⟩⟩, ⟨.polynomial 6, [69, 39, 67, 40, 19], ⟨356, true, (188987/1000000)⟩⟩, ⟨.polynomial 7, [68, 38, 65, 40, 20], ⟨369, true, (144261/1000000)⟩⟩]
def state0 : List Endpoint := [⟨369, true, (144261/1000000)⟩, ⟨356, true, (188987/1000000)⟩, ⟨126, true, (9833/62500)⟩, ⟨79, true, (267/2500)⟩, ⟨258, true, (337437/1000000)⟩, ⟨245, true, (313631/1000000)⟩, ⟨357, false, (19011/40000)⟩, ⟨567, false, (9897/40000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [45, 31, 42, 34, 9], ⟨359, true, (155629/1000000)⟩⟩, ⟨.polynomial 9, [71, 32, 60, 43, 11], ⟨15, true, (115867/1000000)⟩⟩, ⟨.polynomial 10, [70, 50, 65, 57, 8], ⟨27, true, (109187/1000000)⟩⟩, ⟨.polynomial 11, [70, 38, 65, 46, 14], ⟨48, true, (89801/500000)⟩⟩, ⟨.polynomial 12, [58, 39, 8, 47, 15], ⟨248, true, (6807/62500)⟩⟩, ⟨.polynomial 13, [71, 36, 64, 4, 15], ⟨59, true, (22903/200000)⟩⟩, ⟨.polynomial 14, [72, 32, 9, 6, 24], ⟨379, true, (38671/250000)⟩⟩, ⟨.polynomial 15, [41, 35, 39, 38, 15], ⟨569, true, (49133/500000)⟩⟩]
def state1 : List Endpoint := [⟨569, true, (49133/500000)⟩, ⟨379, true, (38671/250000)⟩, ⟨59, true, (22903/200000)⟩, ⟨248, true, (6807/62500)⟩, ⟨48, true, (89801/500000)⟩, ⟨27, true, (109187/1000000)⟩, ⟨15, true, (115867/1000000)⟩, ⟨359, true, (155629/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [53, 65, 43, 77, 51, 72, 19], ⟨46, true, (132769/1000000)⟩⟩, ⟨.polynomial 17, [79, 58, 50, 83, 78, 59, 26], ⟨16, true, (23971/200000)⟩⟩, ⟨.polynomial 18, [15, 51, 59, 54, 62, 52, 26], ⟨456, true, (215881/1000000)⟩⟩, ⟨.polynomial 19, [63, 51, 58, 55, 62, 52, 27], ⟨467, true, (69221/500000)⟩⟩, ⟨.polynomial 20, [54, 38, 43, 50, 11, 41, 22], ⟨567, true, (55887/500000)⟩⟩, ⟨.polynomial 21, [84, 39, 76, 13, 81, 5, 31], ⟨357, true, (50969/250000)⟩⟩, ⟨.polynomial 22, [86, 5, 66], ⟨24, true, (318769/1000000)⟩⟩, ⟨.polynomial 23, [84, 5, 56], ⟨13, true, (61171/200000)⟩⟩]
def state2 : List Endpoint := [⟨13, true, (61171/200000)⟩, ⟨24, true, (318769/1000000)⟩, ⟨357, true, (50969/250000)⟩, ⟨567, true, (55887/500000)⟩, ⟨467, true, (69221/500000)⟩, ⟨456, true, (215881/1000000)⟩, ⟨16, true, (23971/200000)⟩, ⟨46, true, (132769/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [79, 74, 3], ⟨56, true, (148887/500000)⟩⟩, ⟨.polynomial 25, [73, 19, 58], ⟨123, true, (10729/31250)⟩⟩, ⟨.polynomial 26, [70, 67, 7], ⟨245, true, (401881/1000000)⟩⟩, ⟨.polynomial 27, [71, 66, 7], ⟨247, true, (162221/500000)⟩⟩, ⟨.polynomial 28, [60, 13, 47], ⟨139, true, (85171/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [46, 73, 12, 93, 45, 40], ⟨56, false, (274887/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [47, 74, 13, 94, 89, 76, 65], ⟨368, true, (59831/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [47, 71, 86, 20, 19, 18, 58], ⟨478, true, (21559/200000)⟩⟩]
def state3 : List Endpoint := [⟨478, true, (21559/200000)⟩, ⟨368, true, (59831/500000)⟩, ⟨56, false, (274887/500000)⟩, ⟨139, true, (85171/250000)⟩, ⟨247, true, (162221/500000)⟩, ⟨245, true, (401881/1000000)⟩, ⟨123, true, (10729/31250)⟩, ⟨56, true, (148887/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [47, 70, 81, 96, 89, 4, 0], ⟨467, true, (17323/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [47, 26, 8, 94, 9, 23], ⟨16, true, (12021/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [48, 27, 9, 95, 46, 25], ⟨369, false, (105139/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [49, 13, 90, 95, 93, 21], ⟨79, true, (28471/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [49, 69, 2, 97, 94, 7], ⟨369, true, (76703/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 16, 87, 92, 88, 60, 57], ⟨179, true, (124463/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [48, 56, 2, 88, 101, 31, 29], ⟨357, true, (5197/20000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [49, 57, 3, 89, 97, 2], ⟨379, true, (39669/250000)⟩⟩]
def state4 : List Endpoint := [⟨379, true, (39669/250000)⟩, ⟨357, true, (5197/20000)⟩, ⟨179, true, (124463/1000000)⟩, ⟨369, true, (76703/500000)⟩, ⟨79, true, (28471/250000)⟩, ⟨369, false, (105139/250000)⟩, ⟨16, true, (12021/100000)⟩, ⟨467, true, (17323/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨379, true, (39669/250000)⟩, ⟨357, true, (5197/20000)⟩, ⟨179, true, (124463/1000000)⟩, ⟨79, true, (28471/250000)⟩, ⟨369, false, (105139/250000)⟩, ⟨467, true, (17323/125000)⟩, ⟨368, true, (59831/500000)⟩, ⟨245, true, (401881/1000000)⟩, ⟨123, true, (10729/31250)⟩, ⟨56, true, (148887/500000)⟩, ⟨13, true, (61171/200000)⟩, ⟨24, true, (318769/1000000)⟩, ⟨567, true, (55887/500000)⟩, ⟨456, true, (215881/1000000)⟩, ⟨59, true, (22903/200000)⟩, ⟨359, true, (155629/1000000)⟩, ⟨567, false, (9897/40000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (5742967099/15625000000)⟩, ⟨249, false, (217088649937/250000000000)⟩, ⟨124, false, (10830386463/12500000000)⟩, ⟨245, false, (19692491183/31250000000)⟩, ⟨237, false, (109844406529/200000000000)⟩, ⟨123, false, (125450051573/200000000000)⟩, ⟨69, false, (258426974899/500000000000)⟩, ⟨45, false, (78592268149/125000000000)⟩, ⟨39, false, (35739667039/44000000000)⟩, ⟨13, false, (1003614183/1600000000)⟩, ⟨35, false, (33891/40000)⟩, ⟨25, false, (161096827389/250000000000)⟩, ⟨24, false, (324390603903/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (8944173411/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (72583083489/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1123489577/2000000000)⟩, ⟨345, true, (6109/40000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 7, 9, 13, 14, 15, 16, 17, 19, 21, 26, 31, 39, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56, 57, 58, 61, 63, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 79, 80, 81, 84, 85, 86, 88, 89, 90, 91, 92, 95, 98, 101, 104, 105, 107] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [22, 38, 45, 51, 60, 10, 55], ⟨16, true, (64521/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [22, 14, 48, 49, 30, 26], ⟨56, false, (546979/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [23, 15, 49, 50, 22, 39], ⟨146, false, (589573/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 35, 8, 37, 14, 63, 62], ⟨27, true, (128613/1000000)⟩⟩, ⟨.polynomial 0, [42, 16], ⟨35, true, (88953/125000)⟩⟩, ⟨.polynomial 29, [1, 61, 51], ⟨25, true, (314613/1000000)⟩⟩, ⟨.polynomial 1, [34, 62, 7], ⟨37, false, (19777/40000)⟩⟩, ⟨.polynomial 30, [65, 6, 47], ⟨13, true, (157521/500000)⟩⟩]
def state5 : List Endpoint := [⟨13, true, (157521/500000)⟩, ⟨37, false, (19777/40000)⟩, ⟨25, true, (314613/1000000)⟩, ⟨35, true, (88953/125000)⟩, ⟨27, true, (128613/1000000)⟩, ⟨146, false, (589573/1000000)⟩, ⟨56, false, (546979/1000000)⟩, ⟨16, true, (64521/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [66, 60, 14], ⟨38, true, (152831/500000)⟩⟩, ⟨.polynomial 32, [62, 12, 40], ⟨69, true, (74971/250000)⟩⟩, ⟨.polynomial 33, [58, 55, 15], ⟨247, true, (40573/125000)⟩⟩, ⟨.polynomial 34, [43, 13, 42], ⟨169, true, (310463/1000000)⟩⟩, ⟨.polynomial 35, [23, 59, 6, 60, 33], ⟨26, true, (3739/40000)⟩⟩, ⟨.polynomial 6, [8, 53, 71, 54, 40], ⟨356, true, (479/2500)⟩⟩, ⟨.polynomial 36, [72, 14, 71, 52, 7], ⟨369, true, (80193/500000)⟩⟩, ⟨.polynomial 37, [73, 3, 5, 55, 19], ⟨16, true, (134969/1000000)⟩⟩]
def state6 : List Endpoint := [⟨16, true, (134969/1000000)⟩, ⟨369, true, (80193/500000)⟩, ⟨356, true, (479/2500)⟩, ⟨26, true, (3739/40000)⟩, ⟨169, true, (310463/1000000)⟩, ⟨247, true, (40573/125000)⟩, ⟨69, true, (74971/250000)⟩, ⟨38, true, (152831/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [54, 30, 47, 11, 1, 72, 14], ⟨379, true, (167733/1000000)⟩⟩, ⟨.polynomial 16, [61, 69, 53, 75, 59, 26, 35], ⟨46, true, (137519/1000000)⟩⟩, ⟨.polynomial 39, [49, 10, 21, 58, 8, 57, 35], ⟨67, true, (9823/100000)⟩⟩, ⟨.polynomial 18, [26, 59, 66, 62, 67, 60, 42], ⟨456, true, (114483/500000)⟩⟩, ⟨.polynomial 19, [68, 59, 65, 63, 9, 60, 43], ⟨467, true, (145201/1000000)⟩⟩, ⟨.polynomial 40, [16, 52, 36, 2, 35, 59, 47], ⟨567, true, (113409/1000000)⟩⟩, ⟨.polynomial 22, [9, 4, 70], ⟨24, true, (161997/500000)⟩⟩, ⟨.polynomial 23, [81, 7, 63], ⟨13, true, (320969/1000000)⟩⟩]
def state7 : List Endpoint := [⟨13, true, (320969/1000000)⟩, ⟨24, true, (161997/500000)⟩, ⟨567, true, (113409/1000000)⟩, ⟨467, true, (145201/1000000)⟩, ⟨456, true, (114483/500000)⟩, ⟨67, true, (9823/100000)⟩, ⟨46, true, (137519/1000000)⟩, ⟨379, true, (167733/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [82, 5, 62], ⟨37, true, (28423/100000)⟩⟩, ⟨.polynomial 24, [81, 6, 3], ⟨56, true, (304639/1000000)⟩⟩, ⟨.polynomial 26, [74, 73, 6], ⟨245, true, (207483/500000)⟩⟩, ⟨.polynomial 27, [75, 72, 6], ⟨247, true, (331201/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [58, 76, 10, 15, 19, 78, 70], ⟨368, true, (30871/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [57, 15, 3, 87, 55, 44], ⟨369, false, (16559/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [58, 31, 86, 5, 87, 44], ⟨79, true, (114591/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [29, 9, 12, 87, 85, 64, 19], ⟨179, true, (64987/500000)⟩⟩]
def state8 : List Endpoint := [⟨179, true, (64987/500000)⟩, ⟨79, true, (114591/1000000)⟩, ⟨369, false, (16559/40000)⟩, ⟨368, true, (30871/250000)⟩, ⟨247, true, (331201/1000000)⟩, ⟨245, true, (207483/500000)⟩, ⟨56, true, (304639/1000000)⟩, ⟨37, true, (28423/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨179, true, (64987/500000)⟩, ⟨79, true, (114591/1000000)⟩, ⟨369, false, (16559/40000)⟩, ⟨368, true, (30871/250000)⟩, ⟨247, true, (331201/1000000)⟩, ⟨245, true, (207483/500000)⟩, ⟨56, true, (304639/1000000)⟩, ⟨13, true, (320969/1000000)⟩, ⟨24, true, (161997/500000)⟩, ⟨567, true, (113409/1000000)⟩, ⟨467, true, (145201/1000000)⟩, ⟨456, true, (114483/500000)⟩, ⟨67, true, (9823/100000)⟩, ⟨46, true, (137519/1000000)⟩, ⟨379, true, (167733/1000000)⟩, ⟨356, true, (479/2500)⟩, ⟨25, true, (314613/1000000)⟩, ⟨35, true, (88953/125000)⟩, ⟨146, false, (589573/1000000)⟩, ⟨56, false, (546979/1000000)⟩, ⟨123, true, (10729/31250)⟩, ⟨59, true, (22903/200000)⟩, ⟨359, true, (155629/1000000)⟩, ⟨567, false, (9897/40000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (5742967099/15625000000)⟩, ⟨249, false, (217088649937/250000000000)⟩, ⟨124, false, (10830386463/12500000000)⟩, ⟨245, false, (19692491183/31250000000)⟩, ⟨123, false, (125450051573/200000000000)⟩, ⟨69, false, (258426974899/500000000000)⟩, ⟨39, false, (35739667039/44000000000)⟩, ⟨13, false, (1003614183/1600000000)⟩, ⟨35, false, (33891/40000)⟩, ⟨24, false, (324390603903/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (8944173411/62500000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (72583083489/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1123489577/2000000000)⟩, ⟨345, true, (6109/40000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 18, 26, 27, 29, 30, 40, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 86, 88, 89, 90, 92, 93] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [30, 35, 1, 12, 17, 15, 22], ⟨357, true, (131823/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [29, 12, 52, 53, 9, 17], ⟨26, true, (47123/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [20, 38, 12, 40, 10, 62, 0], ⟨27, true, (129633/1000000)⟩⟩, ⟨.polynomial 0, [45, 12], ⟨35, true, (713259/1000000)⟩⟩, ⟨.polynomial 42, [2, 17, 56], ⟨24, true, (64953/200000)⟩⟩, ⟨.polynomial 29, [2, 62, 55], ⟨25, true, (315633/1000000)⟩⟩, ⟨.polynomial 1, [39, 63, 5], ⟨37, false, (490629/1000000)⟩⟩, ⟨.polynomial 31, [66, 62, 10], ⟨38, true, (77371/250000)⟩⟩]
def state9 : List Endpoint := [⟨38, true, (77371/250000)⟩, ⟨37, false, (490629/1000000)⟩, ⟨25, true, (315633/1000000)⟩, ⟨24, true, (64953/200000)⟩, ⟨35, true, (713259/1000000)⟩, ⟨27, true, (129633/1000000)⟩, ⟨26, true, (47123/500000)⟩, ⟨357, true, (131823/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 32, [20, 9, 43], ⟨69, true, (305821/1000000)⟩⟩, ⟨.polynomial 34, [45, 9, 44], ⟨169, true, (157987/500000)⟩⟩, ⟨.polynomial 35, [5, 61, 4, 62, 38], ⟨26, true, (9451/100000)⟩⟩, ⟨.polynomial 6, [7, 55, 70, 56, 43], ⟨356, true, (95921/500000)⟩⟩, ⟨.polynomial 36, [71, 26, 70, 54, 5], ⟨369, true, (163343/1000000)⟩⟩, ⟨.polynomial 37, [72, 3, 4, 57, 15], ⟨16, true, (139687/1000000)⟩⟩, ⟨.polynomial 38, [56, 35, 49, 10, 1, 71, 33], ⟨379, true, (84257/500000)⟩⟩, ⟨.polynomial 16, [63, 70, 55, 74, 61, 21, 40], ⟨46, true, (17407/125000)⟩⟩]
def state10 : List Endpoint := [⟨46, true, (17407/125000)⟩, ⟨379, true, (84257/500000)⟩, ⟨16, true, (139687/1000000)⟩, ⟨369, true, (163343/1000000)⟩, ⟨356, true, (95921/500000)⟩, ⟨26, true, (9451/100000)⟩, ⟨169, true, (157987/500000)⟩, ⟨69, true, (305821/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 39, [51, 23, 17, 60, 7, 59, 40], ⟨67, true, (3997/40000)⟩⟩, ⟨.polynomial 18, [22, 61, 68, 64, 69, 62, 46], ⟨456, true, (115453/500000)⟩⟩, ⟨.polynomial 19, [70, 61, 67, 65, 22, 62, 47], ⟨467, true, (73091/500000)⟩⟩, ⟨.polynomial 40, [15, 54, 41, 2, 40, 61, 50], ⟨567, true, (113921/1000000)⟩⟩, ⟨.polynomial 43, [61, 55, 57, 1, 59, 56, 43], ⟨149, true, (143691/1000000)⟩⟩, ⟨.polynomial 22, [10, 5, 73], ⟨24, true, (163383/500000)⟩⟩, ⟨.polynomial 23, [81, 8, 66], ⟨13, true, (325687/1000000)⟩⟩, ⟨.polynomial 41, [82, 6, 65], ⟨37, true, (11437/40000)⟩⟩]
def state11 : List Endpoint := [⟨37, true, (11437/40000)⟩, ⟨13, true, (325687/1000000)⟩, ⟨24, true, (163383/500000)⟩, ⟨149, true, (143691/1000000)⟩, ⟨567, true, (113921/1000000)⟩, ⟨467, true, (73091/500000)⟩, ⟨456, true, (115453/500000)⟩, ⟨67, true, (3997/40000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 24, [81, 7, 4], ⟨56, true, (153423/500000)⟩⟩, ⟨.polynomial 44, [8, 26, 60], ⟨69, true, (76879/250000)⟩⟩, ⟨.polynomial 26, [78, 77, 8], ⟨245, true, (208453/500000)⟩⟩, ⟨.polynomial 27, [79, 76, 8], ⟨247, true, (166091/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [62, 80, 12, 17, 20, 82, 74], ⟨368, true, (1938/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [62, 28, 86, 5, 87, 50], ⟨79, true, (5741/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [23, 72, 13, 89, 88, 15], ⟨369, true, (163491/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [62, 0, 5, 90, 62], ⟨369, false, (1647/4000)⟩⟩]
def state12 : List Endpoint := [⟨369, false, (1647/4000)⟩, ⟨369, true, (163491/1000000)⟩, ⟨79, true, (5741/50000)⟩, ⟨368, true, (1938/15625)⟩, ⟨247, true, (166091/500000)⟩, ⟨245, true, (208453/500000)⟩, ⟨69, true, (76879/250000)⟩, ⟨56, true, (153423/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨369, false, (1647/4000)⟩, ⟨79, true, (5741/50000)⟩, ⟨368, true, (1938/15625)⟩, ⟨247, true, (166091/500000)⟩, ⟨245, true, (208453/500000)⟩, ⟨56, true, (153423/500000)⟩, ⟨13, true, (325687/1000000)⟩, ⟨24, true, (163383/500000)⟩, ⟨149, true, (143691/1000000)⟩, ⟨567, true, (113921/1000000)⟩, ⟨467, true, (73091/500000)⟩, ⟨456, true, (115453/500000)⟩, ⟨67, true, (3997/40000)⟩, ⟨46, true, (17407/125000)⟩, ⟨379, true, (84257/500000)⟩, ⟨356, true, (95921/500000)⟩, ⟨169, true, (157987/500000)⟩, ⟨25, true, (315633/1000000)⟩, ⟨35, true, (713259/1000000)⟩, ⟨146, false, (589573/1000000)⟩, ⟨56, false, (546979/1000000)⟩, ⟨123, true, (10729/31250)⟩, ⟨59, true, (22903/200000)⟩, ⟨359, true, (155629/1000000)⟩, ⟨567, false, (9897/40000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (5742967099/15625000000)⟩, ⟨249, false, (217088649937/250000000000)⟩, ⟨124, false, (10830386463/12500000000)⟩, ⟨245, false, (19692491183/31250000000)⟩, ⟨123, false, (125450051573/200000000000)⟩, ⟨69, false, (258426974899/500000000000)⟩, ⟨39, false, (35739667039/44000000000)⟩, ⟨13, false, (1003614183/1600000000)⟩, ⟨35, false, (33891/40000)⟩, ⟨24, false, (324390603903/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (72583083489/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1123489577/2000000000)⟩, ⟨345, true, (6109/40000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 26, 28, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [20, 9, 12, 57, 56, 38, 16], ⟨179, true, (130911/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [32, 37, 2, 13, 19, 16, 24], ⟨357, true, (26401/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [31, 13, 53, 54, 9, 19], ⟨26, true, (47403/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [22, 40, 13, 42, 10, 63, 0], ⟨27, true, (130159/1000000)⟩⟩, ⟨.polynomial 0, [46, 13], ⟨35, true, (713771/1000000)⟩⟩, ⟨.polynomial 42, [2, 18, 57], ⟨24, true, (163531/500000)⟩⟩, ⟨.polynomial 29, [2, 63, 56], ⟨25, true, (316159/1000000)⟩⟩, ⟨.polynomial 1, [41, 64, 5], ⟨37, false, (98053/200000)⟩⟩]
def state13 : List Endpoint := [⟨37, false, (98053/200000)⟩, ⟨25, true, (316159/1000000)⟩, ⟨24, true, (163531/500000)⟩, ⟨35, true, (713771/1000000)⟩, ⟨27, true, (130159/1000000)⟩, ⟨26, true, (47403/500000)⟩, ⟨357, true, (26401/100000)⟩, ⟨179, true, (130911/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 31, [67, 63, 10], ⟨38, true, (19377/62500)⟩⟩, ⟨.polynomial 32, [21, 10, 45], ⟨69, true, (61549/200000)⟩⟩, ⟨.polynomial 34, [47, 9, 46], ⟨169, true, (316911/1000000)⟩⟩, ⟨.polynomial 35, [5, 62, 4, 63, 40], ⟨26, true, (94927/1000000)⟩⟩, ⟨.polynomial 6, [7, 56, 71, 57, 45], ⟨356, true, (95959/500000)⟩⟩, ⟨.polynomial 36, [72, 27, 71, 55, 5], ⟨369, true, (163613/1000000)⟩⟩, ⟨.polynomial 45, [18, 22, 67, 54, 41], ⟨145, true, (71657/500000)⟩⟩, ⟨.polynomial 37, [74, 4, 5, 59, 15], ⟨16, true, (4409/31250)⟩⟩]
def state14 : List Endpoint := [⟨16, true, (4409/31250)⟩, ⟨145, true, (71657/500000)⟩, ⟨369, true, (163613/1000000)⟩, ⟨356, true, (95959/500000)⟩, ⟨26, true, (94927/1000000)⟩, ⟨169, true, (316911/1000000)⟩, ⟨69, true, (61549/200000)⟩, ⟨38, true, (19377/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 38, [58, 38, 52, 11, 2, 73, 36], ⟨379, true, (168647/1000000)⟩⟩, ⟨.polynomial 16, [65, 72, 58, 76, 63, 22, 43], ⟨46, true, (27963/200000)⟩⟩, ⟨.polynomial 39, [54, 24, 19, 62, 8, 61, 43], ⟨67, true, (100851/1000000)⟩⟩, ⟨.polynomial 18, [23, 63, 70, 66, 71, 64, 49], ⟨456, true, (231193/1000000)⟩⟩, ⟨.polynomial 19, [72, 63, 69, 67, 23, 64, 50], ⟨467, true, (146327/1000000)⟩⟩, ⟨.polynomial 40, [16, 57, 44, 2, 43, 63, 53], ⟨567, true, (114157/1000000)⟩⟩, ⟨.polynomial 43, [7, 58, 60, 1, 62, 59, 46], ⟨149, true, (143823/1000000)⟩⟩, ⟨.polynomial 22, [11, 5, 75], ⟨24, true, (163871/500000)⟩⟩]
def state15 : List Endpoint := [⟨24, true, (163871/500000)⟩, ⟨149, true, (143823/1000000)⟩, ⟨567, true, (114157/1000000)⟩, ⟨467, true, (146327/1000000)⟩, ⟨456, true, (231193/1000000)⟩, ⟨67, true, (100851/1000000)⟩, ⟨46, true, (27963/200000)⟩, ⟨379, true, (168647/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [83, 8, 68], ⟨13, true, (20443/62500)⟩⟩, ⟨.polynomial 41, [84, 6, 67], ⟨37, true, (286851/1000000)⟩⟩, ⟨.polynomial 24, [83, 7, 4], ⟨56, true, (38501/125000)⟩⟩, ⟨.polynomial 44, [8, 28, 63], ⟨69, true, (308671/1000000)⟩⟩, ⟨.polynomial 26, [80, 79, 8], ⟨245, true, (417193/1000000)⟩⟩, ⟨.polynomial 27, [81, 78, 8], ⟨247, true, (332327/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [65, 82, 12, 18, 21, 84, 76], ⟨368, true, (12411/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [65, 29, 88, 5, 89, 53], ⟨79, true, (22989/200000)⟩⟩]
def state16 : List Endpoint := [⟨79, true, (22989/200000)⟩, ⟨368, true, (12411/100000)⟩, ⟨247, true, (332327/1000000)⟩, ⟨245, true, (417193/1000000)⟩, ⟨69, true, (308671/1000000)⟩, ⟨56, true, (38501/125000)⟩, ⟨37, true, (286851/1000000)⟩, ⟨13, true, (20443/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨79, true, (22989/200000)⟩, ⟨368, true, (12411/100000)⟩, ⟨247, true, (332327/1000000)⟩, ⟨245, true, (417193/1000000)⟩, ⟨69, true, (308671/1000000)⟩, ⟨56, true, (38501/125000)⟩, ⟨13, true, (20443/62500)⟩, ⟨24, true, (163871/500000)⟩, ⟨149, true, (143823/1000000)⟩, ⟨567, true, (114157/1000000)⟩, ⟨467, true, (146327/1000000)⟩, ⟨456, true, (231193/1000000)⟩, ⟨67, true, (100851/1000000)⟩, ⟨46, true, (27963/200000)⟩, ⟨379, true, (168647/1000000)⟩, ⟨145, true, (71657/500000)⟩, ⟨356, true, (95959/500000)⟩, ⟨169, true, (316911/1000000)⟩, ⟨37, false, (98053/200000)⟩, ⟨25, true, (316159/1000000)⟩, ⟨35, true, (713771/1000000)⟩, ⟨56, false, (546979/1000000)⟩, ⟨123, true, (10729/31250)⟩, ⟨59, true, (22903/200000)⟩, ⟨359, true, (155629/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (5742967099/15625000000)⟩, ⟨249, false, (217088649937/250000000000)⟩, ⟨124, false, (10830386463/12500000000)⟩, ⟨245, false, (19692491183/31250000000)⟩, ⟨123, false, (125450051573/200000000000)⟩, ⟨69, false, (258426974899/500000000000)⟩, ⟨39, false, (35739667039/44000000000)⟩, ⟨13, false, (1003614183/1600000000)⟩, ⟨35, false, (33891/40000)⟩, ⟨24, false, (324390603903/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (72583083489/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1123489577/2000000000)⟩, ⟨345, true, (6109/40000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 24, 25, 27, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [18, 42, 12, 59, 58, 14], ⟨369, true, (81819/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [33, 0, 5, 60, 33], ⟨369, false, (82119/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [23, 11, 14, 59, 58, 40, 19], ⟨179, true, (13107/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [34, 39, 3, 15, 23, 19, 27], ⟨357, true, (4127/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [33, 15, 55, 56, 11, 23], ⟨26, true, (95027/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [34, 16, 56, 57, 33, 20], ⟨146, false, (294771/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 43, 16, 45, 13, 66, 1], ⟨27, true, (2607/20000)⟩⟩, ⟨.polynomial 0, [49, 16], ⟨35, true, (714007/1000000)⟩⟩]
def state17 : List Endpoint := [⟨35, true, (714007/1000000)⟩, ⟨27, true, (2607/20000)⟩, ⟨146, false, (294771/500000)⟩, ⟨26, true, (95027/1000000)⟩, ⟨357, true, (4127/15625)⟩, ⟨179, true, (13107/100000)⟩, ⟨369, false, (82119/200000)⟩, ⟨369, true, (81819/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 42, [3, 21, 60], ⟨24, true, (163921/500000)⟩⟩, ⟨.polynomial 29, [2, 66, 59], ⟨25, true, (6327/20000)⟩⟩, ⟨.polynomial 1, [44, 67, 6], ⟨37, false, (490147/1000000)⟩⟩, ⟨.polynomial 31, [70, 66, 12], ⟨38, true, (31011/100000)⟩⟩, ⟨.polynomial 32, [24, 12, 48], ⟨69, true, (77199/250000)⟩⟩, ⟨.polynomial 34, [50, 10, 49], ⟨169, true, (31707/100000)⟩⟩, ⟨.polynomial 35, [5, 65, 4, 66, 43], ⟨26, true, (9507/100000)⟩⟩, ⟨.polynomial 6, [7, 59, 74, 60, 48], ⟨356, true, (191953/1000000)⟩⟩]
def state18 : List Endpoint := [⟨356, true, (191953/1000000)⟩, ⟨26, true, (9507/100000)⟩, ⟨169, true, (31707/100000)⟩, ⟨69, true, (77199/250000)⟩, ⟨38, true, (31011/100000)⟩, ⟨37, false, (490147/1000000)⟩, ⟨25, true, (6327/20000)⟩, ⟨24, true, (163921/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 36, [75, 30, 74, 58, 5], ⟨369, true, (163677/1000000)⟩⟩, ⟨.polynomial 45, [20, 25, 70, 57, 44], ⟨145, true, (5737/40000)⟩⟩, ⟨.polynomial 37, [77, 4, 5, 62, 16], ⟨16, true, (141759/1000000)⟩⟩, ⟨.polynomial 38, [61, 42, 55, 11, 2, 76, 40], ⟨379, true, (84349/500000)⟩⟩, ⟨.polynomial 16, [68, 75, 61, 79, 66, 25, 46], ⟨46, true, (140109/1000000)⟩⟩, ⟨.polynomial 39, [57, 27, 21, 65, 8, 64, 46], ⟨67, true, (50599/500000)⟩⟩, ⟨.polynomial 18, [25, 66, 73, 69, 74, 67, 52], ⟨456, true, (57809/250000)⟩⟩, ⟨.polynomial 19, [75, 66, 72, 70, 25, 67, 53], ⟨467, true, (146349/1000000)⟩⟩]
def state19 : List Endpoint := [⟨467, true, (146349/1000000)⟩, ⟨456, true, (57809/250000)⟩, ⟨67, true, (50599/500000)⟩, ⟨46, true, (140109/1000000)⟩, ⟨379, true, (84349/500000)⟩, ⟨16, true, (141759/1000000)⟩, ⟨145, true, (5737/40000)⟩, ⟨369, true, (163677/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨467, true, (146349/1000000)⟩, ⟨456, true, (57809/250000)⟩, ⟨67, true, (50599/500000)⟩, ⟨46, true, (140109/1000000)⟩, ⟨379, true, (84349/500000)⟩, ⟨16, true, (141759/1000000)⟩, ⟨145, true, (5737/40000)⟩, ⟨356, true, (191953/1000000)⟩, ⟨26, true, (9507/100000)⟩, ⟨169, true, (31707/100000)⟩, ⟨38, true, (31011/100000)⟩, ⟨37, false, (490147/1000000)⟩, ⟨25, true, (6327/20000)⟩, ⟨35, true, (714007/1000000)⟩, ⟨357, true, (4127/15625)⟩, ⟨79, true, (22989/200000)⟩, ⟨56, false, (546979/1000000)⟩, ⟨123, true, (10729/31250)⟩, ⟨59, true, (22903/200000)⟩, ⟨359, true, (155629/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (5742967099/15625000000)⟩, ⟨124, false, (10830386463/12500000000)⟩, ⟨245, false, (19692491183/31250000000)⟩, ⟨69, false, (258426974899/500000000000)⟩, ⟨39, false, (35739667039/44000000000)⟩, ⟨13, false, (1003614183/1600000000)⟩, ⟨35, false, (33891/40000)⟩, ⟨24, false, (324390603903/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (72583083489/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (6109/40000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 20, 24, 45, 46, 47, 48, 49, 50, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 40, [13, 29, 19, 2, 18, 34, 25], ⟨567, true, (457/4000)⟩⟩, ⟨.polynomial 22, [9, 4, 43], ⟨24, true, (328179/1000000)⟩⟩, ⟨.polynomial 23, [51, 7, 38], ⟨13, true, (327759/1000000)⟩⟩, ⟨.polynomial 41, [52, 5, 37], ⟨37, true, (143599/500000)⟩⟩, ⟨.polynomial 24, [51, 6, 3], ⟨56, true, (9639/31250)⟩⟩, ⟨.polynomial 44, [7, 20, 34], ⟨69, true, (309143/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [34, 48, 9, 14, 16, 50, 44], ⟨368, true, (124121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [34, 21, 54, 3, 55, 25], ⟨79, true, (7187/62500)⟩⟩]
def state20 : List Endpoint := [⟨79, true, (7187/62500)⟩, ⟨368, true, (124121/1000000)⟩, ⟨69, true, (309143/1000000)⟩, ⟨56, true, (9639/31250)⟩, ⟨37, true, (143599/500000)⟩, ⟨13, true, (327759/1000000)⟩, ⟨24, true, (328179/1000000)⟩, ⟨567, true, (457/4000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [19, 42, 10, 57, 56, 12], ⟨369, true, (163687/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [34, 0, 3, 58, 34], ⟨369, false, (410123/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [26, 9, 12, 57, 56, 41, 19], ⟨179, true, (131097/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [35, 40, 3, 13, 24, 18, 30], ⟨357, true, (132091/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [35, 13, 53, 54, 10, 24], ⟨26, true, (1189/12500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [36, 14, 54, 55, 35, 19], ⟨146, false, (294763/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [0, 44, 14, 46, 12, 64, 1], ⟨27, true, (65217/500000)⟩⟩, ⟨.polynomial 0, [49, 14], ⟨35, true, (7141/10000)⟩⟩]
def state21 : List Endpoint := [⟨35, true, (7141/10000)⟩, ⟨27, true, (65217/500000)⟩, ⟨146, false, (294763/500000)⟩, ⟨26, true, (1189/12500)⟩, ⟨357, true, (132091/500000)⟩, ⟨179, true, (131097/1000000)⟩, ⟨369, false, (410123/1000000)⟩, ⟨369, true, (163687/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 42, [3, 19, 58], ⟨24, true, (328229/1000000)⟩⟩, ⟨.polynomial 29, [2, 64, 57], ⟨25, true, (158217/500000)⟩⟩, ⟨.polynomial 1, [45, 65, 6], ⟨37, false, (490093/1000000)⟩⟩, ⟨.polynomial 31, [68, 64, 12], ⟨38, true, (310121/1000000)⟩⟩, ⟨.polynomial 32, [22, 12, 49], ⟨69, true, (30919/100000)⟩⟩, ⟨.polynomial 34, [51, 10, 50], ⟨169, true, (317097/1000000)⟩⟩, ⟨.polynomial 35, [5, 63, 4, 64, 45], ⟨26, true, (4757/50000)⟩⟩, ⟨.polynomial 6, [7, 59, 72, 60, 49], ⟨356, true, (191967/1000000)⟩⟩]
def state22 : List Endpoint := [⟨356, true, (191967/1000000)⟩, ⟨26, true, (4757/50000)⟩, ⟨169, true, (317097/1000000)⟩, ⟨69, true, (30919/100000)⟩, ⟨38, true, (310121/1000000)⟩, ⟨37, false, (490093/1000000)⟩, ⟨25, true, (158217/500000)⟩, ⟨24, true, (328229/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨356, true, (191967/1000000)⟩, ⟨26, true, (4757/50000)⟩, ⟨169, true, (317097/1000000)⟩, ⟨69, true, (30919/100000)⟩, ⟨38, true, (310121/1000000)⟩, ⟨37, false, (490093/1000000)⟩, ⟨35, true, (7141/10000)⟩, ⟨357, true, (132091/500000)⟩, ⟨369, false, (410123/1000000)⟩, ⟨79, true, (7187/62500)⟩, ⟨56, true, (9639/31250)⟩, ⟨13, true, (327759/1000000)⟩, ⟨379, true, (84349/500000)⟩, ⟨56, false, (546979/1000000)⟩, ⟨123, true, (10729/31250)⟩, ⟨59, true, (22903/200000)⟩, ⟨359, true, (155629/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (5742967099/15625000000)⟩, ⟨69, false, (258426974899/500000000000)⟩, ⟨39, false, (35739667039/44000000000)⟩, ⟨13, false, (1003614183/1600000000)⟩, ⟨35, false, (33891/40000)⟩, ⟨24, false, (324390603903/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (72583083489/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (6109/40000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 8, 12, 14, 16, 19, 21, 28, 40, 41, 42, 43, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 75] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 36, [41, 12, 40, 28, 5], ⟨369, true, (32741/200000)⟩⟩, ⟨.polynomial 37, [42, 3, 4, 31, 9], ⟨16, true, (142017/1000000)⟩⟩, ⟨.polynomial 38, [30, 17, 26, 8, 1, 41, 15], ⟨379, true, (168719/1000000)⟩⟩, ⟨.polynomial 16, [36, 40, 30, 44, 35, 13, 21], ⟨46, true, (7011/50000)⟩⟩, ⟨.polynomial 39, [28, 15, 13, 34, 7, 33, 21], ⟨67, true, (25337/250000)⟩⟩, ⟨.polynomial 40, [11, 29, 21, 0, 20, 33, 25], ⟨567, true, (11429/100000)⟩⟩, ⟨.polynomial 23, [47, 4, 36], ⟨13, true, (328017/1000000)⟩⟩, ⟨.polynomial 41, [48, 2, 35], ⟨37, true, (71837/250000)⟩⟩]
def state23 : List Endpoint := [⟨37, true, (71837/250000)⟩, ⟨13, true, (328017/1000000)⟩, ⟨567, true, (11429/100000)⟩, ⟨67, true, (25337/250000)⟩, ⟨46, true, (7011/50000)⟩, ⟨379, true, (168719/1000000)⟩, ⟨16, true, (142017/1000000)⟩, ⟨369, true, (32741/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 44, [3, 17, 32], ⟨69, true, (15467/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [32, 43, 5, 10, 13, 45, 41], ⟨368, true, (124123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [32, 17, 49, 2, 50, 25], ⟨79, true, (115013/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [16, 39, 6, 52, 51, 8], ⟨369, true, (163709/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [32, 0, 3, 53, 32], ⟨369, false, (204963/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [26, 7, 8, 52, 51, 39, 15], ⟨179, true, (65551/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [33, 38, 3, 9, 20, 14, 30], ⟨357, true, (264203/1000000)⟩⟩, ⟨.polynomial 0, [43, 9], ⟨35, true, (35707/50000)⟩⟩]
def state24 : List Endpoint := [⟨35, true, (35707/50000)⟩, ⟨357, true, (264203/1000000)⟩, ⟨179, true, (65551/500000)⟩, ⟨369, false, (204963/500000)⟩, ⟨369, true, (163709/1000000)⟩, ⟨79, true, (115013/1000000)⟩, ⟨368, true, (124123/1000000)⟩, ⟨69, true, (15467/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 1, [38, 55, 1], ⟨37, false, (61259/125000)⟩⟩, ⟨.polynomial 31, [58, 54, 7], ⟨38, true, (310123/1000000)⟩⟩, ⟨.polynomial 32, [13, 7, 42], ⟨69, true, (309361/1000000)⟩⟩, ⟨.polynomial 34, [44, 5, 43], ⟨169, true, (158551/500000)⟩⟩, ⟨.polynomial 6, [4, 50, 61, 51, 41], ⟨356, true, (191973/1000000)⟩⟩, ⟨.polynomial 36, [62, 18, 61, 49, 4], ⟨369, true, (40929/250000)⟩⟩, ⟨.polynomial 37, [63, 2, 3, 52, 9], ⟨16, true, (1137/8000)⟩⟩, ⟨.polynomial 38, [51, 38, 47, 7, 1, 62, 36], ⟨379, true, (168727/1000000)⟩⟩]
def state25 : List Endpoint := [⟨379, true, (168727/1000000)⟩, ⟨16, true, (1137/8000)⟩, ⟨369, true, (40929/250000)⟩, ⟨356, true, (191973/1000000)⟩, ⟨169, true, (158551/500000)⟩, ⟨69, true, (309361/1000000)⟩, ⟨38, true, (310123/1000000)⟩, ⟨37, false, (61259/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨379, true, (168727/1000000)⟩, ⟨16, true, (1137/8000)⟩, ⟨356, true, (191973/1000000)⟩, ⟨169, true, (158551/500000)⟩, ⟨69, true, (309361/1000000)⟩, ⟨38, true, (310123/1000000)⟩, ⟨37, false, (61259/125000)⟩, ⟨35, true, (35707/50000)⟩, ⟨357, true, (264203/1000000)⟩, ⟨79, true, (115013/1000000)⟩, ⟨13, true, (328017/1000000)⟩, ⟨56, false, (546979/1000000)⟩, ⟨123, true, (10729/31250)⟩, ⟨59, true, (22903/200000)⟩, ⟨359, true, (155629/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨69, false, (258426974899/500000000000)⟩, ⟨39, false, (35739667039/44000000000)⟩, ⟨13, false, (1003614183/1600000000)⟩, ⟨35, false, (33891/40000)⟩, ⟨679, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (72583083489/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 3, 4, 5, 6, 7, 8, 9, 13, 17, 37, 38, 39, 40, 41, 43, 44, 45, 46, 48, 52, 53, 54, 55, 56, 59, 61, 63, 64, 65, 66] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 39, [20, 10, 9, 23, 4, 22, 15], ⟨67, true, (101409/1000000)⟩⟩, ⟨.polynomial 40, [8, 21, 15, 0, 14, 22, 18], ⟨567, true, (57153/500000)⟩⟩, ⟨.polynomial 23, [32, 3, 25], ⟨13, true, (21/64)⟩⟩, ⟨.polynomial 41, [33, 2, 24], ⟨37, true, (287409/1000000)⟩⟩, ⟨.polynomial 44, [3, 13, 24], ⟨69, true, (154711/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [24, 13, 33, 1, 34, 18], ⟨79, true, (115021/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [12, 27, 5, 36, 35, 6], ⟨369, true, (81859/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [24, 0, 2, 37, 24], ⟨369, false, (102461/250000)⟩⟩]
def state26 : List Endpoint := [⟨369, false, (102461/250000)⟩, ⟨369, true, (81859/500000)⟩, ⟨79, true, (115021/1000000)⟩, ⟨69, true, (154711/500000)⟩, ⟨37, true, (287409/1000000)⟩, ⟨13, true, (21/64)⟩, ⟨567, true, (57153/500000)⟩, ⟨67, true, (101409/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [24, 28, 2, 7, 15, 10, 22], ⟨357, true, (66053/250000)⟩⟩, ⟨.polynomial 0, [30, 7], ⟨35, true, (178539/250000)⟩⟩, ⟨.polynomial 1, [29, 38, 1], ⟨37, false, (490063/1000000)⟩⟩, ⟨.polynomial 32, [10, 5, 31], ⟨69, true, (30943/100000)⟩⟩, ⟨.polynomial 6, [2, 35, 42, 36, 30], ⟨356, true, (7679/40000)⟩⟩, ⟨.polynomial 36, [43, 13, 42, 34, 2], ⟨369, true, (163721/1000000)⟩⟩, ⟨.polynomial 37, [44, 17, 2, 37, 6], ⟨16, true, (142169/1000000)⟩⟩, ⟨.polynomial 38, [36, 28, 35, 5, 1, 43, 26], ⟨379, true, (168731/1000000)⟩⟩]
def state27 : List Endpoint := [⟨379, true, (168731/1000000)⟩, ⟨16, true, (142169/1000000)⟩, ⟨369, true, (163721/1000000)⟩, ⟨356, true, (7679/40000)⟩, ⟨69, true, (30943/100000)⟩, ⟨37, false, (490063/1000000)⟩, ⟨35, true, (178539/250000)⟩, ⟨357, true, (66053/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 39, [36, 13, 10, 39, 4, 38, 31], ⟨67, true, (50717/500000)⟩⟩, ⟨.polynomial 40, [7, 37, 31, 0, 30, 38, 34], ⟨567, true, (114313/1000000)⟩⟩, ⟨.polynomial 23, [48, 3, 41], ⟨13, true, (328169/1000000)⟩⟩, ⟨.polynomial 41, [49, 2, 40], ⟨37, true, (143717/500000)⟩⟩, ⟨.polynomial 44, [3, 14, 40], ⟨69, true, (61891/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [40, 12, 49, 1, 50, 34], ⟨79, true, (7189/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [39, 8, 1, 52, 39], ⟨369, false, (409811/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [39, 43, 1, 6, 13, 10, 37], ⟨357, true, (33027/125000)⟩⟩]
def state28 : List Endpoint := [⟨357, true, (33027/125000)⟩, ⟨369, false, (409811/1000000)⟩, ⟨79, true, (7189/62500)⟩, ⟨69, true, (61891/200000)⟩, ⟨37, true, (143717/500000)⟩, ⟨13, true, (328169/1000000)⟩, ⟨567, true, (114313/1000000)⟩, ⟨67, true, (50717/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 0, [45, 6], ⟨35, true, (714163/1000000)⟩⟩, ⟨.polynomial 1, [44, 53, 1], ⟨37, false, (490059/1000000)⟩⟩, ⟨.polynomial 32, [9, 4, 46], ⟨69, true, (154729/500000)⟩⟩, ⟨.polynomial 6, [2, 50, 57, 51, 45], ⟨356, true, (23997/125000)⟩⟩, ⟨.polynomial 36, [58, 12, 57, 49, 2], ⟨369, true, (163723/1000000)⟩⟩, ⟨.polynomial 37, [59, 32, 2, 52, 6], ⟨16, true, (142187/1000000)⟩⟩, ⟨.polynomial 39, [50, 11, 8, 53, 3, 52, 45], ⟨67, true, (25361/250000)⟩⟩, ⟨.polynomial 23, [61, 1, 54], ⟨13, true, (328187/1000000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (328187/1000000)⟩, ⟨67, true, (25361/250000)⟩, ⟨16, true, (142187/1000000)⟩, ⟨369, true, (163723/1000000)⟩, ⟨356, true, (23997/125000)⟩, ⟨69, true, (154729/500000)⟩, ⟨37, false, (490059/1000000)⟩, ⟨35, true, (714163/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨13, true, (328187/1000000)⟩, ⟨67, true, (25361/250000)⟩, ⟨369, true, (163723/1000000)⟩, ⟨356, true, (23997/125000)⟩, ⟨35, true, (714163/1000000)⟩, ⟨357, true, (33027/125000)⟩, ⟨79, true, (7189/62500)⟩, ⟨169, true, (158551/500000)⟩, ⟨38, true, (310123/1000000)⟩, ⟨123, true, (10729/31250)⟩, ⟨59, true, (22903/200000)⟩, ⟨359, true, (155629/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨69, false, (258426974899/500000000000)⟩, ⟨39, false, (35739667039/44000000000)⟩, ⟨35, false, (33891/40000)⟩, ⟨679, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 3, 4, 7, 8, 10, 35, 37, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 41, [25, 1, 17], ⟨37, true, (71861/250000)⟩⟩, ⟨.polynomial 44, [2, 7, 17], ⟨69, true, (77367/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [17, 7, 25, 1, 26, 12], ⟨79, true, (4601/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [17, 5, 1, 28, 17], ⟨369, false, (204899/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [17, 20, 1, 5, 8, 7, 15], ⟨357, true, (264217/1000000)⟩⟩, ⟨.polynomial 32, [6, 2, 21], ⟨69, true, (309469/1000000)⟩⟩, ⟨.polynomial 37, [31, 13, 0, 25, 2], ⟨16, true, (71097/500000)⟩⟩, ⟨.polynomial 39, [23, 7, 4, 26, 1, 25, 19], ⟨67, true, (12681/125000)⟩⟩]
def state30 : List Endpoint := [⟨67, true, (12681/125000)⟩, ⟨16, true, (71097/500000)⟩, ⟨69, true, (309469/1000000)⟩, ⟨357, true, (264217/1000000)⟩, ⟨369, false, (204899/500000)⟩, ⟨79, true, (4601/40000)⟩, ⟨69, true, (77367/250000)⟩, ⟨37, true, (71861/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 23, [33, 1, 27], ⟨13, true, (164097/500000)⟩⟩, ⟨.polynomial 41, [34, 1, 26], ⟨37, true, (35931/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [25, 5, 33, 0, 25], ⟨357, false, (466827/1000000)⟩⟩]
def state31 : List Endpoint := [⟨357, false, (466827/1000000)⟩, ⟨37, true, (35931/125000)⟩, ⟨13, true, (164097/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-310123/1000000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-164097/500000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-10729/31250),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-158551/500000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-35931/125000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((466827/1000000),[])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
def factor16 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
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
  · have he := hb (⟨38, true, (310123/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((310123/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (164097/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((164097/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (10729/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((10729/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (158551/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((158551/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (35931/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((35931/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (466827/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((466827/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((6453/50000),(480293/1000000)), ((62953/500000),(225533/500000)), ((711533/1000000),(211613/250000)), ((112671/200000),(211613/250000)), ((112671/200000),(211613/250000)), ((28429/50000),(433851/500000)), ((299677/1000000),(594819/1000000)), ((148227/1000000),(413433/1000000)), ((65997/500000),(480063/1000000)), ((395441/1000000),(151661/200000)), ((903481/1000000),1), ((120481/500000),(524239/1000000)), ((71749/500000),(31657/55000)), ((430513/500000),1)]

def box0 : Box := [((12887/100000),(481831/1000000)), ((6281/50000),(18091/40000)), ((355759/500000),(423443/500000)), ((140243/250000),(33891/40000)), ((140243/250000),(33891/40000)), ((113487/200000),(869183/1000000)), ((29807/100000),(59629/100000)), ((1849/12500),(41529/100000)), ((128249/1000000),(481157/1000000)), ((394931/1000000),(761059/1000000)), ((180491/200000),1), ((119943/500000),(65647/125000)), ((136361/1000000),(31657/55000)), ((43021/50000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(12887/100000)⟩, ⟨1,11,true,(119943/500000)⟩, ⟨2,2,true,(355759/500000)⟩, ⟨2,13,true,(43021/50000)⟩, ⟨3,0,false,(481831/1000000)⟩, ⟨4,1,false,(18091/40000)⟩, ⟨5,5,true,(113487/200000)⟩, ⟨6,2,false,(423443/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((12887/100000),(481831/1000000)), ((6281/50000),(18091/40000)), ((355759/500000),(423443/500000)), ((562263/1000000),(33891/40000)), ((140243/250000),(33891/40000)), ((113487/200000),(869183/1000000)), ((29807/100000),(148941/250000)), ((148027/1000000),(41529/100000)), ((128249/1000000),(480769/1000000)), ((394931/1000000),(760133/1000000)), ((451479/500000),1), ((119943/500000),(262449/500000)), ((70519/500000),(31657/55000)), ((43021/50000),1)]
def cutGroup1 : List Cut := [⟨6,3,true,(562263/1000000)⟩, ⟨6,10,true,(451479/500000)⟩, ⟨6,11,false,(262449/500000)⟩, ⟨7,12,true,(70519/500000)⟩, ⟨8,6,false,(148941/250000)⟩, ⟨9,8,false,(480769/1000000)⟩, ⟨10,9,false,(760133/1000000)⟩, ⟨11,7,true,(148027/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((128939/1000000),(481831/1000000)), ((125793/1000000),(18091/40000)), ((355759/500000),(423443/500000)), ((562263/1000000),(423443/500000)), ((140243/250000),(423443/500000)), ((113487/200000),(217061/250000)), ((29807/100000),(148941/250000)), ((148027/1000000),(414489/1000000)), ((8141/62500),(480769/1000000)), ((395129/1000000),(760133/1000000)), ((451479/500000),1), ((119943/500000),(262449/500000)), ((70519/500000),(31657/55000)), ((43021/50000),1)]
def cutGroup2 : List Cut := [⟨12,7,false,(414489/1000000)⟩, ⟨13,9,true,(395129/1000000)⟩, ⟨14,8,true,(8141/62500)⟩, ⟨15,4,false,(423443/500000)⟩, ⟨16,0,true,(128939/1000000)⟩, ⟨17,5,false,(217061/250000)⟩, ⟨18,1,true,(125793/1000000)⟩, ⟨19,3,false,(423443/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((12897/100000),(240357/500000)), ((125793/1000000),(225729/500000)), ((711533/1000000),(423443/500000)), ((562263/1000000),(423443/500000)), ((562263/1000000),(423443/500000)), ((113487/200000),(217061/250000)), ((149429/500000),(148941/250000)), ((148027/1000000),(414489/1000000)), ((8141/62500),(480769/1000000)), ((395129/1000000),(760133/1000000)), ((451479/500000),1), ((30063/125000),(262449/500000)), ((70519/500000),(31657/55000)), ((215197/250000),1)]
def cutGroup3 : List Cut := [⟨19,4,true,(562263/1000000)⟩, ⟨20,6,true,(149429/500000)⟩, ⟨0,0,true,(12897/100000)⟩, ⟨1,11,true,(30063/125000)⟩, ⟨2,2,true,(711533/1000000)⟩, ⟨2,13,true,(215197/250000)⟩, ⟨3,0,false,(240357/500000)⟩, ⟨4,1,false,(225729/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((12897/100000),(240357/500000)), ((125793/1000000),(225729/500000)), ((711533/1000000),(105829/125000)), ((562897/1000000),(423443/500000)), ((562263/1000000),(423443/500000)), ((142043/250000),(217061/250000)), ((149429/500000),(595177/1000000)), ((148027/1000000),(414489/1000000)), ((8141/62500),(30021/62500)), ((395129/1000000),(760133/1000000)), ((903267/1000000),1), ((30063/125000),(524493/1000000)), ((142413/1000000),(31657/55000)), ((215197/250000),1)]
def cutGroup4 : List Cut := [⟨5,5,true,(142043/250000)⟩, ⟨6,2,false,(105829/125000)⟩, ⟨6,3,true,(562897/1000000)⟩, ⟨6,10,true,(903267/1000000)⟩, ⟨6,11,false,(524493/1000000)⟩, ⟨7,12,true,(142413/1000000)⟩, ⟨8,6,false,(595177/1000000)⟩, ⟨9,8,false,(30021/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((16127/125000),(240357/500000)), ((125793/1000000),(225729/500000)), ((711533/1000000),(105829/125000)), ((562897/1000000),(423443/500000)), ((562263/1000000),(105829/125000)), ((142043/250000),(867939/1000000)), ((149429/500000),(595177/1000000)), ((148151/1000000),(413771/1000000)), ((6571/50000),(30021/62500)), ((197659/500000),(758933/1000000)), ((903267/1000000),1), ((30063/125000),(524493/1000000)), ((142413/1000000),(31657/55000)), ((215197/250000),1)]
def cutGroup5 : List Cut := [⟨10,9,false,(758933/1000000)⟩, ⟨11,7,true,(148151/1000000)⟩, ⟨12,7,false,(413771/1000000)⟩, ⟨13,9,true,(197659/500000)⟩, ⟨14,8,true,(6571/50000)⟩, ⟨15,4,false,(105829/125000)⟩, ⟨16,0,true,(16127/125000)⟩, ⟨17,5,false,(867939/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((129027/1000000),(480293/1000000)), ((62929/500000),(225729/500000)), ((711533/1000000),(105829/125000)), ((562897/1000000),(105829/125000)), ((562897/1000000),(105829/125000)), ((142043/250000),(867939/1000000)), ((149719/500000),(595177/1000000)), ((148151/1000000),(413771/1000000)), ((6571/50000),(30021/62500)), ((197659/500000),(758933/1000000)), ((903267/1000000),1), ((120481/500000),(524493/1000000)), ((142413/1000000),(31657/55000)), ((430513/500000),1)]
def cutGroup6 : List Cut := [⟨18,1,true,(62929/500000)⟩, ⟨19,3,false,(105829/125000)⟩, ⟨19,4,true,(562897/1000000)⟩, ⟨20,6,true,(149719/500000)⟩, ⟨0,0,true,(129027/1000000)⟩, ⟨1,11,true,(120481/500000)⟩, ⟨2,13,true,(430513/500000)⟩, ⟨3,0,false,(480293/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((129027/1000000),(480293/1000000)), ((62929/500000),(225533/500000)), ((711533/1000000),(211613/250000)), ((112671/200000),(105829/125000)), ((562897/1000000),(105829/125000)), ((28429/50000),(867939/1000000)), ((149719/500000),(594819/1000000)), ((148151/1000000),(413771/1000000)), ((6571/50000),(30021/62500)), ((197659/500000),(758933/1000000)), ((903481/1000000),1), ((120481/500000),(524239/1000000)), ((71749/500000),(31657/55000)), ((430513/500000),1)]
def cutGroup7 : List Cut := [⟨4,1,false,(225533/500000)⟩, ⟨5,5,true,(28429/50000)⟩, ⟨6,2,false,(211613/250000)⟩, ⟨6,3,true,(112671/200000)⟩, ⟨6,10,true,(903481/1000000)⟩, ⟨6,11,false,(524239/1000000)⟩, ⟨7,12,true,(71749/500000)⟩, ⟨8,6,false,(594819/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((6453/50000),(480293/1000000)), ((62929/500000),(225533/500000)), ((711533/1000000),(211613/250000)), ((112671/200000),(105829/125000)), ((562897/1000000),(211613/250000)), ((28429/50000),(867939/1000000)), ((149719/500000),(594819/1000000)), ((148227/1000000),(413433/1000000)), ((65997/500000),(480063/1000000)), ((395441/1000000),(151661/200000)), ((903481/1000000),1), ((120481/500000),(524239/1000000)), ((71749/500000),(31657/55000)), ((430513/500000),1)]
def cutGroup8 : List Cut := [⟨9,8,false,(480063/1000000)⟩, ⟨10,9,false,(151661/200000)⟩, ⟨11,7,true,(148227/1000000)⟩, ⟨12,7,false,(413433/1000000)⟩, ⟨13,9,true,(395441/1000000)⟩, ⟨14,8,true,(65997/500000)⟩, ⟨15,4,false,(211613/250000)⟩, ⟨16,0,true,(6453/50000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨17,5,false,(433851/500000)⟩, ⟨18,1,true,(62953/500000)⟩, ⟨19,3,false,(211613/250000)⟩, ⟨19,4,true,(112671/200000)⟩, ⟨20,6,true,(299677/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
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
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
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
  exact coordinate_bounds p hbox hs hstate31


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmppp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.BoundsRpmmpmpppm
