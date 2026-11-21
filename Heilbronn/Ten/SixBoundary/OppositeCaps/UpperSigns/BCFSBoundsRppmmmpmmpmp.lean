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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmmpmmpm

/-! The scalar contradiction of the BC/FS route BoundsRppmmmpmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmpmmpmp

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (1,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (3,6,9) false, Bracket.fact (1,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (3,6,9) false :: Bracket.fact (1,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((974904305849/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-3276435659127/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-5275813847647/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((2135056049/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((23161347/393756250))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-11751048807/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1604874851699/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-15933770473/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-56883623027/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-4987871279/1568750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((2270441925171/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (1,8,7) false) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) false hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (3,1,8)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 3 1 8 false
          [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((7545190489141/12550000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (1,8,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((39910973078589/62750000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (9,3,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨149, false, (210913/500000)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2571052553/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1508291348147/2510000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (41718470109/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4063672551819/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (20886902671411/62750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (1134839959/3150050000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨245, true, (578997447/3150050000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (1615129069/12500000000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (2520319821319/6275000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (5659385947/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (210913/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((210913/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (39910973078589/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((39910973078589/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2571052553/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2571052553/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2571052553/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2571052553/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (1508291348147/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((1508291348147/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (41718470109/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((41718470109/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (4063672551819/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((4063672551819/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,9) true (20886902671411/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-20886902671411/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (1134839959/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-1134839959/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (289087/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-289087/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (578997447/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-578997447/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,1) true (1615129069/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-1615129069/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (2520319821319/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-2520319821319/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (5659385947/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5659385947/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (-1,[137, 245]), (1,[347, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨2,0,3,4,5⟩
def clause : Clause := [[(-1,[23, 245]), (1,[24, 235]), (-1,[25, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 41, 27], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [81, 68, 79, 73, 17], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [76, 65, 74, 71, 13], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [83, 47, 77, 61, 11], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 4, [53, 44, 51, 49, 8], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 5, [53, 41, 51, 47, 6], ⟨346, true, (75073/500000)⟩⟩, ⟨.polynomial 6, [51, 42, 49, 48, 7], ⟨356, true, (142271/1000000)⟩⟩, ⟨.polynomial 7, [81, 58, 75, 69, 24], ⟨357, true, (13973/100000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (13973/100000)⟩, ⟨356, true, (142271/1000000)⟩, ⟨346, true, (75073/500000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨347, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 35, 63, 49, 12], ⟨127, true, (791/4000)⟩⟩, ⟨.polynomial 9, [54, 36, 50, 42, 13], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 10, [58, 34, 49, 43, 12], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [84, 38, 81, 52, 10], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 12, [2, 92, 53, 90, 4, 89, 14], ⟨27, true, (5781/50000)⟩⟩, ⟨.polynomial 13, [69, 86, 44, 93, 64, 88, 29], ⟨247, true, (110991/1000000)⟩⟩, ⟨.polynomial 14, [69, 77, 42, 12, 68, 80, 27], ⟨126, true, (3603/25000)⟩⟩, ⟨.polynomial 15, [35, 94, 78, 70, 81, 69, 21], ⟨16, true, (146101/1000000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (146101/1000000)⟩, ⟨126, true, (3603/25000)⟩, ⟨247, true, (110991/1000000)⟩, ⟨27, true, (5781/50000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (791/4000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [58, 2, 54, 71, 57, 70, 25], ⟨167, true, (5457/40000)⟩⟩, ⟨.polynomial 17, [59, 69, 53, 72, 56, 71, 26], ⟨169, true, (3431/20000)⟩⟩, ⟨.polynomial 18, [66, 69, 45, 80, 59, 74, 23], ⟨347, true, (173697/1000000)⟩⟩, ⟨.polynomial 19, [90, 69, 49, 95, 86, 73, 32], ⟨256, true, (131659/1000000)⟩⟩, ⟨.polynomial 20, [95, 71, 69, 7, 91, 79, 36], ⟨247, true, (147717/1000000)⟩⟩, ⟨.polynomial 21, [90, 56, 84, 13, 88, 59, 36], ⟨568, true, (6251/40000)⟩⟩, ⟨.polynomial 22, [84, 49, 73, 70, 81, 55, 29], ⟨357, true, (142553/1000000)⟩⟩, ⟨.polynomial 23, [82, 12, 57, 78, 80, 50, 27], ⟨279, true, (126903/1000000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (126903/1000000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨568, true, (6251/40000)⟩, ⟨247, true, (147717/1000000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨347, true, (173697/1000000)⟩, ⟨169, true, (3431/20000)⟩, ⟨167, true, (5457/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [104, 56, 98, 78, 102, 18, 32], ⟨46, true, (152833/1000000)⟩⟩, ⟨.polynomial 25, [74, 8, 58, 63, 73, 48, 27], ⟨467, true, (26491/250000)⟩⟩, ⟨.polynomial 26, [13, 94, 77], ⟨25, true, (15081/50000)⟩⟩, ⟨.polynomial 27, [24, 91, 65], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 28, [98, 16, 55], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 29, [4, 92, 55], ⟨48, true, (338833/1000000)⟩⟩, ⟨.polynomial 30, [14, 93, 50], ⟨18, true, (332101/1000000)⟩⟩, ⟨.polynomial 31, [91, 85, 25], ⟨234, true, (168073/500000)⟩⟩]
def state3 : List Endpoint := [⟨234, true, (168073/500000)⟩, ⟨18, true, (332101/1000000)⟩, ⟨48, true, (338833/1000000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨25, true, (15081/50000)⟩, ⟨467, true, (26491/250000)⟩, ⟨46, true, (152833/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [92, 12, 25], ⟨235, true, (36693/100000)⟩⟩, ⟨.polynomial 33, [12, 9, 58], ⟨249, true, (18381/50000)⟩⟩, ⟨.polynomial 34, [14, 84, 12], ⟨258, true, (190467/500000)⟩⟩, ⟨.polynomial 35, [16, 69, 60], ⟨349, true, (359697/1000000)⟩⟩, ⟨.polynomial 36, [13, 70, 57], ⟨359, true, (328553/1000000)⟩⟩, ⟨.polynomial 37, [79, 75, 20], ⟨137, true, (12897/40000)⟩⟩, ⟨.polynomial 38, [80, 74, 20], ⟨139, true, (7151/20000)⟩⟩, ⟨.polynomial 39, [66, 13, 22], ⟨146, true, (335389/1000000)⟩⟩]
def state4 : List Endpoint := [⟨146, true, (335389/1000000)⟩, ⟨139, true, (7151/20000)⟩, ⟨137, true, (12897/40000)⟩, ⟨359, true, (328553/1000000)⟩, ⟨349, true, (359697/1000000)⟩, ⟨258, true, (190467/500000)⟩, ⟨249, true, (18381/50000)⟩, ⟨235, true, (36693/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨146, true, (335389/1000000)⟩, ⟨139, true, (7151/20000)⟩, ⟨137, true, (12897/40000)⟩, ⟨359, true, (328553/1000000)⟩, ⟨349, true, (359697/1000000)⟩, ⟨258, true, (190467/500000)⟩, ⟨249, true, (18381/50000)⟩, ⟨235, true, (36693/100000)⟩, ⟨234, true, (168073/500000)⟩, ⟨18, true, (332101/1000000)⟩, ⟨48, true, (338833/1000000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨25, true, (15081/50000)⟩, ⟨46, true, (152833/1000000)⟩, ⟨279, true, (126903/1000000)⟩, ⟨247, true, (147717/1000000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨167, true, (5457/40000)⟩, ⟨126, true, (3603/25000)⟩, ⟨27, true, (5781/50000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (791/4000)⟩, ⟨356, true, (142271/1000000)⟩, ⟨346, true, (75073/500000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨149, false, (210913/500000)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2571052553/3150050000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1508291348147/2510000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4063672551819/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨245, true, (578997447/3150050000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 23, 25, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 62, 64, 65, 67, 69, 70, 71, 73, 74, 76, 77, 78, 80, 82, 85, 87, 88, 89, 90, 91, 93, 94, 95, 96, 98, 103, 104, 105, 107, 108, 109, 110, 111, 114, 116, 117, 120] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [50, 42], ⟨59, true, (57557/500000)⟩⟩, ⟨.polynomial 41, [9], ⟨123, true, (168073/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [48, 71, 81, 22, 88, 47], ⟨37, false, (152849/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [49, 72, 82, 23, 86, 10], ⟨357, true, (152357/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [50, 73, 83, 24, 14, 74, 59], ⟨478, true, (77507/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [51, 74, 84, 25, 83, 10], ⟨578, true, (2412/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 31, 86, 35, 83, 7, 57], ⟨169, true, (177209/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 3, 86, 19, 84, 8, 58], ⟨179, true, (121069/1000000)⟩⟩]
def state5 : List Endpoint := [⟨179, true, (121069/1000000)⟩, ⟨169, true, (177209/1000000)⟩, ⟨578, true, (2412/15625)⟩, ⟨478, true, (77507/500000)⟩, ⟨357, true, (152357/1000000)⟩, ⟨37, false, (152849/250000)⟩, ⟨123, true, (168073/500000)⟩, ⟨59, true, (57557/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [5, 69, 84, 37, 90, 75, 64], ⟨456, true, (31483/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [6, 70, 85, 38, 19, 74, 4], ⟨468, true, (28173/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [7, 71, 86, 39, 88, 37, 4], ⟨568, true, (208327/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [55, 64, 32, 92, 95, 82, 30], ⟨267, true, (99313/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [55, 2, 87, 26, 98, 20, 86], ⟨236, true, (12303/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [54, 2, 88, 93, 54], ⟨56, false, (8987/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [53, 40, 85, 1, 27, 97, 96], ⟨56, true, (10707/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [54, 41, 86, 2, 35, 27, 96], ⟨67, true, (62899/500000)⟩⟩]
def state6 : List Endpoint := [⟨67, true, (62899/500000)⟩, ⟨56, true, (10707/31250)⟩, ⟨56, false, (8987/15625)⟩, ⟨236, true, (12303/100000)⟩, ⟨267, true, (99313/1000000)⟩, ⟨568, true, (208327/1000000)⟩, ⟨468, true, (28173/200000)⟩, ⟨456, true, (31483/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [52, 6, 84, 87, 101, 27, 25], ⟨16, true, (154291/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [53, 7, 85, 88, 86, 73, 11], ⟨567, true, (101647/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [53, 41, 42, 87, 26, 85, 84], ⟨347, true, (13621/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [54, 42, 43, 88, 90, 10, 19], ⟨467, true, (128597/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [54, 73, 22, 1, 18, 92], ⟨127, true, (7761/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [55, 74, 23, 2, 85, 78], ⟨157, true, (119069/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [54, 0, 24, 18, 108, 35, 107], ⟨27, true, (84871/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [54, 16, 82, 86, 89, 27], ⟨346, true, (15407/100000)⟩⟩]
def state7 : List Endpoint := [⟨346, true, (15407/100000)⟩, ⟨27, true, (84871/500000)⟩, ⟨157, true, (119069/1000000)⟩, ⟨127, true, (7761/31250)⟩, ⟨467, true, (128597/1000000)⟩, ⟨347, true, (13621/62500)⟩, ⟨567, true, (101647/1000000)⟩, ⟨16, true, (154291/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [55, 17, 83, 87, 88, 27], ⟨356, true, (37379/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [56, 18, 84, 88, 59, 47], ⟨146, false, (603659/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,9, true⟩, [57, 19, 85, 89, 59, 56], ⟨469, false, (639187/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [58, 20, 86, 90, 59, 78], ⟨156, false, (37911/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 46, 8, 81, 82, 79, 78], ⟨579, true, (24331/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 76, 81, 9, 40, 12, 106], ⟨17, true, (26083/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 48, 12, 8, 97, 96, 6], ⟨347, true, (112553/500000)⟩⟩, ⟨.polynomial 42, [8, 110, 100], ⟨25, true, (177871/500000)⟩⟩]
def state8 : List Endpoint := [⟨25, true, (177871/500000)⟩, ⟨347, true, (112553/500000)⟩, ⟨17, true, (26083/200000)⟩, ⟨579, true, (24331/200000)⟩, ⟨156, false, (37911/62500)⟩, ⟨469, false, (639187/1000000)⟩, ⟨146, false, (603659/1000000)⟩, ⟨356, true, (37379/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨25, true, (177871/500000)⟩, ⟨347, true, (112553/500000)⟩, ⟨17, true, (26083/200000)⟩, ⟨579, true, (24331/200000)⟩, ⟨156, false, (37911/62500)⟩, ⟨356, true, (37379/250000)⟩, ⟨346, true, (15407/100000)⟩, ⟨157, true, (119069/1000000)⟩, ⟨127, true, (7761/31250)⟩, ⟨467, true, (128597/1000000)⟩, ⟨567, true, (101647/1000000)⟩, ⟨16, true, (154291/1000000)⟩, ⟨67, true, (62899/500000)⟩, ⟨56, true, (10707/31250)⟩, ⟨56, false, (8987/15625)⟩, ⟨236, true, (12303/100000)⟩, ⟨267, true, (99313/1000000)⟩, ⟨568, true, (208327/1000000)⟩, ⟨468, true, (28173/200000)⟩, ⟨456, true, (31483/250000)⟩, ⟨179, true, (121069/1000000)⟩, ⟨169, true, (177209/1000000)⟩, ⟨578, true, (2412/15625)⟩, ⟨357, true, (152357/1000000)⟩, ⟨37, false, (152849/250000)⟩, ⟨123, true, (168073/500000)⟩, ⟨59, true, (57557/500000)⟩, ⟨137, true, (12897/40000)⟩, ⟨249, true, (18381/50000)⟩, ⟨279, true, (126903/1000000)⟩, ⟨247, true, (147717/1000000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4063672551819/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨245, true, (578997447/3150050000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 34, 38, 47, 48, 49, 59, 60, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106, 107, 109, 110, 111, 113, 114, 115, 117, 118] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [75, 2, 51], ⟨14, true, (63283/200000)⟩⟩, ⟨.polynomial 44, [12, 72, 49], ⟨18, true, (340291/1000000)⟩⟩, ⟨.polynomial 45, [17, 69, 8], ⟨234, true, (3701/10000)⟩⟩, ⟨.polynomial 46, [18, 34, 8], ⟨235, true, (80841/200000)⟩⟩, ⟨.polynomial 47, [19, 20, 63], ⟨237, true, (315343/1000000)⟩⟩, ⟨.polynomial 48, [71, 34, 8], ⟨259, true, (170779/500000)⟩⟩, ⟨.polynomial 49, [7, 62, 56], ⟨349, true, (205553/500000)⟩⟩, ⟨.polynomial 50, [30, 63, 10], ⟨359, true, (91753/250000)⟩⟩]
def state9 : List Endpoint := [⟨359, true, (91753/250000)⟩, ⟨349, true, (205553/500000)⟩, ⟨259, true, (170779/500000)⟩, ⟨237, true, (315343/1000000)⟩, ⟨235, true, (80841/200000)⟩, ⟨234, true, (3701/10000)⟩, ⟨18, true, (340291/1000000)⟩, ⟨14, true, (63283/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [69, 65, 29], ⟨139, true, (363209/1000000)⟩⟩, ⟨.polynomial 52, [16, 31, 56], ⟨158, true, (366437/1000000)⟩⟩, ⟨.polynomial 53, [20, 13, 56], ⟨569, true, (158151/500000)⟩⟩, ⟨.polynomial 2, [88, 82, 44, 24, 54], ⟨36, true, (6977/62500)⟩⟩, ⟨.polynomial 54, [85, 84, 38, 10, 54], ⟨15, true, (14791/125000)⟩⟩, ⟨.polynomial 55, [92, 82, 13, 10, 53], ⟨24, true, (197551/1000000)⟩⟩, ⟨.polynomial 3, [93, 46, 91, 84, 54], ⟨38, true, (6229/62500)⟩⟩, ⟨.polynomial 5, [79, 72, 8, 76, 49], ⟨346, true, (161587/1000000)⟩⟩]
def state10 : List Endpoint := [⟨346, true, (161587/1000000)⟩, ⟨38, true, (6229/62500)⟩, ⟨24, true, (197551/1000000)⟩, ⟨15, true, (14791/125000)⟩, ⟨36, true, (6977/62500)⟩, ⟨569, true, (158151/500000)⟩, ⟨158, true, (366437/1000000)⟩, ⟨139, true, (363209/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 6, [78, 73, 8, 77, 50], ⟨356, true, (7757/50000)⟩⟩, ⟨.polynomial 56, [94, 66, 4, 9, 52], ⟨59, true, (123183/1000000)⟩⟩, ⟨.polynomial 57, [96, 82, 17, 43, 57], ⟨13, true, (38997/200000)⟩⟩, ⟨.polynomial 58, [0, 70, 18, 46, 55], ⟨17, true, (34271/250000)⟩⟩, ⟨.polynomial 10, [84, 69, 11, 75, 55], ⟨149, true, (7801/62500)⟩⟩, ⟨.polynomial 15, [69, 7, 92, 89, 19, 88, 59], ⟨16, true, (157259/1000000)⟩⟩, ⟨.polynomial 16, [83, 52, 81, 90, 49, 89, 63], ⟨167, true, (147719/1000000)⟩⟩, ⟨.polynomial 17, [84, 51, 80, 91, 14, 90, 64], ⟨169, true, (184453/1000000)⟩⟩]
def state11 : List Endpoint := [⟨169, true, (184453/1000000)⟩, ⟨167, true, (147719/1000000)⟩, ⟨16, true, (157259/1000000)⟩, ⟨149, true, (7801/62500)⟩, ⟨17, true, (34271/250000)⟩, ⟨13, true, (38997/200000)⟩, ⟨59, true, (123183/1000000)⟩, ⟨356, true, (7757/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [24, 51, 90, 5, 98, 49, 59], ⟨27, true, (187217/1000000)⟩⟩, ⟨.polynomial 60, [38, 16, 14, 6, 7, 86, 60], ⟨69, true, (112707/500000)⟩⟩, ⟨.polynomial 61, [95, 87, 45, 51, 93, 88, 62], ⟨256, true, (28287/200000)⟩⟩, ⟨.polynomial 62, [96, 54, 81, 52, 93, 91, 62], ⟨247, true, (176917/1000000)⟩⟩, ⟨.polynomial 63, [1, 19, 17, 53, 22, 89, 63], ⟨269, true, (43231/200000)⟩⟩, ⟨.polynomial 22, [25, 80, 95, 93, 24, 84, 68], ⟨357, true, (160959/1000000)⟩⟩, ⟨.polynomial 24, [109, 49, 107, 97, 30, 14, 70], ⟨46, true, (22201/125000)⟩⟩, ⟨.polynomial 64, [80, 32, 22, 85, 23, 82, 66], ⟨479, true, (25341/250000)⟩⟩]
def state12 : List Endpoint := [⟨479, true, (25341/250000)⟩, ⟨46, true, (22201/125000)⟩, ⟨357, true, (160959/1000000)⟩, ⟨269, true, (43231/200000)⟩, ⟨247, true, (176917/1000000)⟩, ⟨256, true, (28287/200000)⟩, ⟨69, true, (112707/500000)⟩, ⟨27, true, (187217/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [111, 49, 28, 103, 32, 90, 76], ⟨268, true, (51369/500000)⟩⟩, ⟨.polynomial 66, [23, 90, 93, 22, 65, 9, 68], ⟨689, true, (163333/1000000)⟩⟩, ⟨.polynomial 67, [31, 54, 102, 90, 59, 2, 70], ⟨279, true, (75671/500000)⟩⟩, ⟨.polynomial 26, [10, 109, 101], ⟨25, true, (373217/1000000)⟩⟩, ⟨.polynomial 27, [24, 48, 95], ⟨37, true, (33043/100000)⟩⟩, ⟨.polynomial 28, [112, 17, 88], ⟨14, true, (80771/250000)⟩⟩, ⟨.polynomial 29, [7, 109, 56], ⟨48, true, (411473/1000000)⟩⟩, ⟨.polynomial 30, [17, 110, 87], ⟨18, true, (343259/1000000)⟩⟩]
def state13 : List Endpoint := [⟨18, true, (343259/1000000)⟩, ⟨48, true, (411473/1000000)⟩, ⟨14, true, (80771/250000)⟩, ⟨37, true, (33043/100000)⟩, ⟨25, true, (373217/1000000)⟩, ⟨279, true, (75671/500000)⟩, ⟨689, true, (163333/1000000)⟩, ⟨268, true, (51369/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨18, true, (343259/1000000)⟩, ⟨48, true, (411473/1000000)⟩, ⟨14, true, (80771/250000)⟩, ⟨37, true, (33043/100000)⟩, ⟨25, true, (373217/1000000)⟩, ⟨279, true, (75671/500000)⟩, ⟨689, true, (163333/1000000)⟩, ⟨268, true, (51369/500000)⟩, ⟨479, true, (25341/250000)⟩, ⟨357, true, (160959/1000000)⟩, ⟨269, true, (43231/200000)⟩, ⟨247, true, (176917/1000000)⟩, ⟨256, true, (28287/200000)⟩, ⟨69, true, (112707/500000)⟩, ⟨27, true, (187217/1000000)⟩, ⟨169, true, (184453/1000000)⟩, ⟨167, true, (147719/1000000)⟩, ⟨149, true, (7801/62500)⟩, ⟨13, true, (38997/200000)⟩, ⟨356, true, (7757/50000)⟩, ⟨346, true, (161587/1000000)⟩, ⟨38, true, (6229/62500)⟩, ⟨36, true, (6977/62500)⟩, ⟨569, true, (158151/500000)⟩, ⟨347, true, (112553/500000)⟩, ⟨579, true, (24331/200000)⟩, ⟨156, false, (37911/62500)⟩, ⟨157, true, (119069/1000000)⟩, ⟨127, true, (7761/31250)⟩, ⟨467, true, (128597/1000000)⟩, ⟨67, true, (62899/500000)⟩, ⟨56, true, (10707/31250)⟩, ⟨56, false, (8987/15625)⟩, ⟨236, true, (12303/100000)⟩, ⟨568, true, (208327/1000000)⟩, ⟨468, true, (28173/200000)⟩, ⟨37, false, (152849/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4063672551819/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 28, 29, 41, 43, 44, 47, 48, 49, 52, 53, 54, 55, 57, 58, 64, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 31, [33, 70, 20], ⟨234, true, (377617/1000000)⟩⟩, ⟨.polynomial 68, [34, 11, 61], ⟨239, true, (86437/200000)⟩⟩, ⟨.polynomial 69, [72, 9, 37], ⟨248, true, (336603/1000000)⟩⟩, ⟨.polynomial 34, [15, 10, 37], ⟨258, true, (181/400)⟩⟩, ⟨.polynomial 35, [28, 63, 12], ⟨349, true, (41947/100000)⟩⟩, ⟨.polynomial 36, [14, 64, 30], ⟨359, true, (187807/500000)⟩⟩, ⟨.polynomial 37, [70, 68, 22], ⟨137, true, (333719/1000000)⟩⟩, ⟨.polynomial 38, [71, 67, 22], ⟨139, true, (370453/1000000)⟩⟩]
def state14 : List Endpoint := [⟨139, true, (370453/1000000)⟩, ⟨137, true, (333719/1000000)⟩, ⟨359, true, (187807/500000)⟩, ⟨349, true, (41947/100000)⟩, ⟨258, true, (181/400)⟩, ⟨248, true, (336603/1000000)⟩, ⟨239, true, (86437/200000)⟩, ⟨234, true, (377617/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 39, [62, 37, 24], ⟨146, true, (92329/250000)⟩⟩, ⟨.polynomial 40, [32, 41], ⟨59, true, (27693/200000)⟩⟩, ⟨.polynomial 41, [9], ⟨123, true, (377617/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [60, 80, 87, 25, 12, 8, 67], ⟨478, true, (86859/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [61, 81, 88, 26, 87, 8], ⟨578, true, (82323/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 32, 44, 35, 87, 5, 66], ⟨169, true, (201457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 23, 90, 17, 88, 6, 67], ⟨179, true, (122439/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [51, 77, 45, 37, 16, 81, 3], ⟨468, true, (156181/1000000)⟩⟩]
def state15 : List Endpoint := [⟨468, true, (156181/1000000)⟩, ⟨179, true, (122439/1000000)⟩, ⟨169, true, (201457/1000000)⟩, ⟨578, true, (82323/500000)⟩, ⟨478, true, (86859/500000)⟩, ⟨123, true, (377617/1000000)⟩, ⟨59, true, (27693/200000)⟩, ⟨146, true, (92329/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [52, 78, 46, 38, 91, 53, 3], ⟨568, true, (52693/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [64, 0, 90, 48, 64], ⟨56, false, (572723/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [64, 24, 31, 91, 99, 90, 16], ⟨236, true, (128989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [65, 25, 32, 92, 97, 75, 74], ⟨456, true, (6383/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [65, 40, 90, 1, 24, 99, 98], ⟨56, true, (72109/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [66, 41, 91, 2, 35, 24, 98], ⟨67, true, (149523/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [64, 6, 29, 92, 102, 24, 22], ⟨16, true, (2051/12500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [65, 7, 30, 93, 92, 80, 10], ⟨567, true, (20619/200000)⟩⟩]
def state16 : List Endpoint := [⟨567, true, (20619/200000)⟩, ⟨16, true, (2051/12500)⟩, ⟨67, true, (149523/1000000)⟩, ⟨56, true, (72109/200000)⟩, ⟨456, true, (6383/50000)⟩, ⟨236, true, (128989/1000000)⟩, ⟨56, false, (572723/1000000)⟩, ⟨568, true, (52693/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [65, 51, 52, 93, 23, 92, 91], ⟨347, true, (11279/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [66, 52, 53, 94, 95, 5, 16], ⟨467, true, (13503/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [66, 80, 19, 1, 44, 28], ⟨17, true, (1437/10000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [67, 81, 20, 2, 16, 98], ⟨127, true, (130101/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [68, 82, 21, 3, 93, 86], ⟨157, true, (6033/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [68, 0, 22, 38, 110, 33, 109], ⟨27, true, (19969/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [68, 16, 90, 94, 97, 25], ⟨346, true, (16281/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [69, 17, 91, 95, 96, 25], ⟨356, true, (78199/500000)⟩⟩]
def state17 : List Endpoint := [⟨356, true, (78199/500000)⟩, ⟨346, true, (16281/100000)⟩, ⟨27, true, (19969/100000)⟩, ⟨157, true, (6033/50000)⟩, ⟨127, true, (130101/500000)⟩, ⟨17, true, (1437/10000)⟩, ⟨467, true, (13503/100000)⟩, ⟨347, true, (11279/50000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨356, true, (78199/500000)⟩, ⟨346, true, (16281/100000)⟩, ⟨27, true, (19969/100000)⟩, ⟨157, true, (6033/50000)⟩, ⟨127, true, (130101/500000)⟩, ⟨17, true, (1437/10000)⟩, ⟨467, true, (13503/100000)⟩, ⟨567, true, (20619/200000)⟩, ⟨16, true, (2051/12500)⟩, ⟨67, true, (149523/1000000)⟩, ⟨56, true, (72109/200000)⟩, ⟨456, true, (6383/50000)⟩, ⟨236, true, (128989/1000000)⟩, ⟨56, false, (572723/1000000)⟩, ⟨568, true, (52693/250000)⟩, ⟨468, true, (156181/1000000)⟩, ⟨179, true, (122439/1000000)⟩, ⟨169, true, (201457/1000000)⟩, ⟨578, true, (82323/500000)⟩, ⟨123, true, (377617/1000000)⟩, ⟨59, true, (27693/200000)⟩, ⟨137, true, (333719/1000000)⟩, ⟨279, true, (75671/500000)⟩, ⟨479, true, (25341/250000)⟩, ⟨357, true, (160959/1000000)⟩, ⟨247, true, (176917/1000000)⟩, ⟨256, true, (28287/200000)⟩, ⟨167, true, (147719/1000000)⟩, ⟨149, true, (7801/62500)⟩, ⟨38, true, (6229/62500)⟩, ⟨569, true, (158151/500000)⟩, ⟨156, false, (37911/62500)⟩, ⟨37, false, (152849/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4063672551819/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 37, 40, 41, 43, 44, 48, 49, 53, 55, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [34, 17, 56, 60, 36, 28], ⟨146, false, (150481/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 28, 7, 51, 52, 50, 31], ⟨579, true, (127501/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [33, 29, 9, 5, 66, 65, 3], ⟨347, true, (114143/500000)⟩⟩, ⟨.polynomial 42, [5, 75, 68], ⟨25, true, (38569/100000)⟩⟩, ⟨.polynomial 43, [77, 9, 54], ⟨14, true, (3297/10000)⟩⟩, ⟨.polynomial 44, [13, 74, 53], ⟨18, true, (1094/3125)⟩⟩, ⟨.polynomial 45, [18, 72, 7], ⟨234, true, (384799/1000000)⟩⟩, ⟨.polynomial 46, [19, 33, 7], ⟨235, true, (213411/500000)⟩⟩]
def state18 : List Endpoint := [⟨235, true, (213411/500000)⟩, ⟨234, true, (384799/1000000)⟩, ⟨18, true, (1094/3125)⟩, ⟨14, true, (3297/10000)⟩, ⟨25, true, (38569/100000)⟩, ⟨347, true, (114143/500000)⟩, ⟨579, true, (127501/1000000)⟩, ⟨146, false, (150481/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 70, [73, 12, 11], ⟨125, true, (236931/500000)⟩⟩, ⟨.polynomial 48, [74, 31, 7], ⟨259, true, (371843/1000000)⟩⟩, ⟨.polynomial 49, [7, 65, 33], ⟨349, true, (8453/20000)⟩⟩, ⟨.polynomial 50, [35, 66, 9], ⟨359, true, (19073/50000)⟩⟩, ⟨.polynomial 51, [72, 68, 29], ⟨139, true, (387457/1000000)⟩⟩, ⟨.polynomial 52, [16, 31, 60], ⟨158, true, (189153/500000)⟩⟩, ⟨.polynomial 53, [21, 12, 60], ⟨569, true, (80899/250000)⟩⟩, ⟨.polynomial 2, [90, 84, 44, 25, 58], ⟨36, true, (114633/1000000)⟩⟩]
def state19 : List Endpoint := [⟨36, true, (114633/1000000)⟩, ⟨569, true, (80899/250000)⟩, ⟨158, true, (189153/500000)⟩, ⟨139, true, (387457/1000000)⟩, ⟨359, true, (19073/50000)⟩, ⟨349, true, (8453/20000)⟩, ⟨259, true, (371843/1000000)⟩, ⟨125, true, (236931/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 5, [79, 72, 5, 76, 50], ⟨346, true, (6531/40000)⟩⟩, ⟨.polynomial 6, [78, 73, 5, 77, 51], ⟨356, true, (39313/250000)⟩⟩, ⟨.polynomial 71, [14, 82, 92, 10, 62], ⟨245, true, (19021/100000)⟩⟩, ⟨.polynomial 57, [95, 82, 14, 38, 58], ⟨13, true, (674/3125)⟩⟩, ⟨.polynomial 58, [0, 70, 15, 41, 56], ⟨17, true, (29683/200000)⟩⟩, ⟨.polynomial 10, [84, 70, 8, 75, 56], ⟨149, true, (16029/125000)⟩⟩, ⟨.polynomial 16, [82, 47, 80, 89, 43, 88, 63], ⟨167, true, (6137/40000)⟩⟩, ⟨.polynomial 59, [19, 44, 88, 3, 95, 42, 58], ⟨27, true, (1049/5000)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (1049/5000)⟩, ⟨167, true, (6137/40000)⟩, ⟨149, true, (16029/125000)⟩, ⟨17, true, (29683/200000)⟩, ⟨13, true, (674/3125)⟩, ⟨245, true, (19021/100000)⟩, ⟨356, true, (39313/250000)⟩, ⟨346, true, (6531/40000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 60, [34, 11, 9, 4, 44, 84, 59], ⟨69, true, (253699/1000000)⟩⟩, ⟨.polynomial 61, [6, 85, 36, 44, 91, 86, 61], ⟨256, true, (74409/500000)⟩⟩, ⟨.polynomial 62, [7, 47, 79, 45, 91, 89, 61], ⟨247, true, (46531/250000)⟩⟩, ⟨.polynomial 63, [1, 14, 12, 46, 17, 87, 62], ⟨269, true, (244653/1000000)⟩⟩, ⟨.polynomial 24, [105, 39, 103, 94, 24, 11, 68], ⟨46, true, (185113/1000000)⟩⟩, ⟨.polynomial 64, [78, 26, 16, 82, 17, 79, 64], ⟨479, true, (105807/1000000)⟩⟩, ⟨.polynomial 72, [23, 33, 93, 95, 49, 83, 69], ⟨357, true, (6667/40000)⟩⟩, ⟨.polynomial 65, [108, 45, 23, 100, 27, 88, 75], ⟨268, true, (4343/40000)⟩⟩]
def state21 : List Endpoint := [⟨268, true, (4343/40000)⟩, ⟨357, true, (6667/40000)⟩, ⟨479, true, (105807/1000000)⟩, ⟨46, true, (185113/1000000)⟩, ⟨269, true, (244653/1000000)⟩, ⟨247, true, (46531/250000)⟩, ⟨256, true, (74409/500000)⟩, ⟨69, true, (253699/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 66, [18, 88, 91, 17, 65, 49, 67], ⟨689, true, (33821/200000)⟩⟩, ⟨.polynomial 73, [25, 49, 24, 88, 52, 31, 68], ⟨279, true, (164833/1000000)⟩⟩, ⟨.polynomial 26, [10, 106, 99], ⟨25, true, (1979/5000)⟩⟩, ⟨.polynomial 27, [19, 44, 93], ⟨37, true, (89289/250000)⟩⟩, ⟨.polynomial 28, [109, 15, 86], ⟨14, true, (66883/200000)⟩⟩, ⟨.polynomial 29, [8, 106, 52], ⟨48, true, (217147/500000)⟩⟩, ⟨.polynomial 31, [50, 104, 21], ⟨234, true, (24079/62500)⟩⟩, ⟨.polynomial 68, [51, 11, 95], ⟨239, true, (233321/500000)⟩⟩]
def state22 : List Endpoint := [⟨239, true, (233321/500000)⟩, ⟨234, true, (24079/62500)⟩, ⟨48, true, (217147/500000)⟩, ⟨14, true, (66883/200000)⟩, ⟨37, true, (89289/250000)⟩, ⟨25, true, (1979/5000)⟩, ⟨279, true, (164833/1000000)⟩, ⟨689, true, (33821/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨239, true, (233321/500000)⟩, ⟨234, true, (24079/62500)⟩, ⟨48, true, (217147/500000)⟩, ⟨14, true, (66883/200000)⟩, ⟨37, true, (89289/250000)⟩, ⟨25, true, (1979/5000)⟩, ⟨279, true, (164833/1000000)⟩, ⟨689, true, (33821/200000)⟩, ⟨268, true, (4343/40000)⟩, ⟨357, true, (6667/40000)⟩, ⟨479, true, (105807/1000000)⟩, ⟨247, true, (46531/250000)⟩, ⟨256, true, (74409/500000)⟩, ⟨69, true, (253699/1000000)⟩, ⟨27, true, (1049/5000)⟩, ⟨167, true, (6137/40000)⟩, ⟨149, true, (16029/125000)⟩, ⟨13, true, (674/3125)⟩, ⟨356, true, (39313/250000)⟩, ⟨346, true, (6531/40000)⟩, ⟨36, true, (114633/1000000)⟩, ⟨569, true, (80899/250000)⟩, ⟨139, true, (387457/1000000)⟩, ⟨18, true, (1094/3125)⟩, ⟨347, true, (114143/500000)⟩, ⟨579, true, (127501/1000000)⟩, ⟨157, true, (6033/50000)⟩, ⟨127, true, (130101/500000)⟩, ⟨467, true, (13503/100000)⟩, ⟨67, true, (149523/1000000)⟩, ⟨56, true, (72109/200000)⟩, ⟨56, false, (572723/1000000)⟩, ⟨568, true, (52693/250000)⟩, ⟨468, true, (156181/1000000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (37911/62500)⟩, ⟨37, false, (152849/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4063672551819/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 27, 34, 37, 38, 43, 44, 46, 49, 50, 53, 54, 55, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 69, [70, 8, 33], ⟨248, true, (89439/250000)⟩⟩, ⟨.polynomial 34, [13, 9, 33], ⟨258, true, (93633/200000)⟩⟩, ⟨.polynomial 35, [26, 61, 12], ⟨349, true, (427093/1000000)⟩⟩, ⟨.polynomial 36, [12, 62, 28], ⟨359, true, (48397/125000)⟩⟩, ⟨.polynomial 37, [68, 66, 19], ⟨137, true, (13577/40000)⟩⟩, ⟨.polynomial 39, [59, 33, 20], ⟨146, true, (76291/200000)⟩⟩, ⟨.polynomial 40, [27, 37], ⟨59, true, (142431/1000000)⟩⟩, ⟨.polynomial 41, [8], ⟨123, true, (24079/62500)⟩⟩]
def state23 : List Endpoint := [⟨123, true, (24079/62500)⟩, ⟨59, true, (142431/1000000)⟩, ⟨146, true, (76291/200000)⟩, ⟨137, true, (13577/40000)⟩, ⟨359, true, (48397/125000)⟩, ⟨349, true, (427093/1000000)⟩, ⟨258, true, (93633/200000)⟩, ⟨248, true, (89439/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [57, 77, 84, 22, 10, 7, 64], ⟨478, true, (180033/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [58, 78, 85, 23, 84, 7], ⟨578, true, (33379/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 28, 40, 30, 84, 32, 63], ⟨169, true, (53531/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 20, 87, 15, 85, 33, 64], ⟨179, true, (124243/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [48, 74, 41, 32, 14, 78, 3], ⟨468, true, (10077/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [59, 20, 26, 86, 94, 85, 13], ⟨236, true, (26529/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [60, 21, 27, 87, 92, 70, 69], ⟨456, true, (25777/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [60, 34, 85, 1, 20, 94, 93], ⟨56, true, (366373/1000000)⟩⟩]
def state24 : List Endpoint := [⟨56, true, (366373/1000000)⟩, ⟨456, true, (25777/200000)⟩, ⟨236, true, (26529/200000)⟩, ⟨468, true, (10077/62500)⟩, ⟨179, true, (124243/1000000)⟩, ⟨169, true, (53531/250000)⟩, ⟨578, true, (33379/200000)⟩, ⟨478, true, (180033/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [61, 35, 86, 2, 30, 20, 93], ⟨67, true, (159117/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [59, 4, 25, 87, 97, 20, 40], ⟨16, true, (8447/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [60, 5, 26, 88, 87, 75, 8], ⟨567, true, (25853/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [60, 45, 46, 88, 89, 4, 13], ⟨467, true, (137307/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [60, 74, 15, 44, 37, 23], ⟨17, true, (152387/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [61, 75, 16, 45, 13, 92], ⟨127, true, (264777/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [62, 76, 17, 46, 87, 80], ⟨157, true, (15183/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [62, 0, 18, 32, 104, 28, 103], ⟨27, true, (10513/50000)⟩⟩]
def state25 : List Endpoint := [⟨27, true, (10513/50000)⟩, ⟨157, true, (15183/125000)⟩, ⟨127, true, (264777/1000000)⟩, ⟨17, true, (152387/1000000)⟩, ⟨467, true, (137307/1000000)⟩, ⟨567, true, (25853/250000)⟩, ⟨16, true, (8447/50000)⟩, ⟨67, true, (159117/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [62, 13, 84, 88, 91, 21], ⟨346, true, (6557/40000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [63, 14, 85, 89, 90, 21], ⟨356, true, (19761/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [64, 15, 86, 90, 66, 42], ⟨146, false, (37589/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [0, 42, 7, 81, 93, 90, 88], ⟨378, true, (16933/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 43, 8, 82, 83, 81, 49], ⟨579, true, (128657/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [64, 44, 10, 6, 97, 96, 4], ⟨347, true, (11443/50000)⟩⟩, ⟨.polynomial 42, [6, 106, 99], ⟨25, true, (19813/50000)⟩⟩, ⟨.polynomial 43, [108, 10, 85], ⟨14, true, (338387/1000000)⟩⟩]
def state26 : List Endpoint := [⟨14, true, (338387/1000000)⟩, ⟨25, true, (19813/50000)⟩, ⟨347, true, (11443/50000)⟩, ⟨579, true, (128657/1000000)⟩, ⟨378, true, (16933/125000)⟩, ⟨146, false, (37589/62500)⟩, ⟨356, true, (19761/125000)⟩, ⟨346, true, (6557/40000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨14, true, (338387/1000000)⟩, ⟨25, true, (19813/50000)⟩, ⟨347, true, (11443/50000)⟩, ⟨579, true, (128657/1000000)⟩, ⟨378, true, (16933/125000)⟩, ⟨356, true, (19761/125000)⟩, ⟨346, true, (6557/40000)⟩, ⟨157, true, (15183/125000)⟩, ⟨127, true, (264777/1000000)⟩, ⟨467, true, (137307/1000000)⟩, ⟨567, true, (25853/250000)⟩, ⟨16, true, (8447/50000)⟩, ⟨67, true, (159117/1000000)⟩, ⟨56, true, (366373/1000000)⟩, ⟨456, true, (25777/200000)⟩, ⟨236, true, (26529/200000)⟩, ⟨468, true, (10077/62500)⟩, ⟨179, true, (124243/1000000)⟩, ⟨169, true, (53531/250000)⟩, ⟨578, true, (33379/200000)⟩, ⟨123, true, (24079/62500)⟩, ⟨59, true, (142431/1000000)⟩, ⟨137, true, (13577/40000)⟩, ⟨279, true, (164833/1000000)⟩, ⟨357, true, (6667/40000)⟩, ⟨479, true, (105807/1000000)⟩, ⟨247, true, (46531/250000)⟩, ⟨256, true, (74409/500000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (37911/62500)⟩, ⟨37, false, (152849/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4063672551819/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 38, 41, 42, 43, 44, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 74, [41, 13, 67], ⟨568, false, (208561/500000)⟩⟩, ⟨.polynomial 44, [12, 68, 47], ⟨18, true, (17747/50000)⟩⟩, ⟨.polynomial 45, [17, 66, 8], ⟨234, true, (38957/100000)⟩⟩, ⟨.polynomial 46, [18, 30, 8], ⟨235, true, (439551/1000000)⟩⟩, ⟨.polynomial 70, [67, 12, 11], ⟨125, true, (479241/1000000)⟩⟩, ⟨.polynomial 48, [68, 28, 8], ⟨259, true, (38649/100000)⟩⟩, ⟨.polynomial 49, [8, 59, 31], ⟨349, true, (427667/1000000)⟩⟩, ⟨.polynomial 50, [31, 60, 10], ⟨359, true, (97083/250000)⟩⟩]
def state27 : List Endpoint := [⟨359, true, (97083/250000)⟩, ⟨349, true, (427667/1000000)⟩, ⟨259, true, (38649/100000)⟩, ⟨125, true, (479241/1000000)⟩, ⟨235, true, (439551/1000000)⟩, ⟨234, true, (38957/100000)⟩, ⟨18, true, (17747/50000)⟩, ⟨568, false, (208561/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 51, [66, 62, 26], ⟨139, true, (100031/250000)⟩⟩, ⟨.polynomial 52, [16, 28, 54], ⟨158, true, (381359/1000000)⟩⟩, ⟨.polynomial 53, [20, 13, 54], ⟨569, true, (325069/1000000)⟩⟩, ⟨.polynomial 5, [72, 65, 4, 69, 43], ⟨346, true, (164009/1000000)⟩⟩, ⟨.polynomial 6, [71, 66, 4, 70, 44], ⟨356, true, (158257/1000000)⟩⟩, ⟨.polynomial 71, [14, 75, 85, 9, 55], ⟨245, true, (195751/1000000)⟩⟩, ⟨.polynomial 57, [88, 75, 14, 34, 51], ⟨13, true, (111187/500000)⟩⟩, ⟨.polynomial 58, [0, 63, 15, 37, 49], ⟨17, true, (38659/250000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (38659/250000)⟩, ⟨13, true, (111187/500000)⟩, ⟨245, true, (195751/1000000)⟩, ⟨356, true, (158257/1000000)⟩, ⟨346, true, (164009/1000000)⟩, ⟨569, true, (325069/1000000)⟩, ⟨158, true, (381359/1000000)⟩, ⟨139, true, (100031/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 10, [77, 63, 7, 68, 49], ⟨149, true, (130017/1000000)⟩⟩, ⟨.polynomial 75, [30, 72, 84, 4, 16], ⟨36, true, (116969/1000000)⟩⟩, ⟨.polynomial 16, [76, 44, 74, 83, 40, 82, 57], ⟨167, true, (155527/1000000)⟩⟩, ⟨.polynomial 59, [20, 41, 82, 4, 89, 39, 52], ⟨27, true, (108963/500000)⟩⟩, ⟨.polynomial 60, [33, 11, 9, 5, 41, 78, 53], ⟨69, true, (66209/250000)⟩⟩, ⟨.polynomial 61, [7, 79, 35, 41, 85, 80, 55], ⟨256, true, (75529/500000)⟩⟩, ⟨.polynomial 62, [8, 44, 73, 42, 85, 83, 55], ⟨247, true, (190319/1000000)⟩⟩, ⟨.polynomial 63, [1, 14, 12, 43, 17, 81, 56], ⟨269, true, (252851/1000000)⟩⟩]
def state29 : List Endpoint := [⟨269, true, (252851/1000000)⟩, ⟨247, true, (190319/1000000)⟩, ⟨256, true, (75529/500000)⟩, ⟨69, true, (66209/250000)⟩, ⟨27, true, (108963/500000)⟩, ⟨167, true, (155527/1000000)⟩, ⟨36, true, (116969/1000000)⟩, ⟨149, true, (130017/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 21, [37, 28, 91, 48, 93, 80, 54], ⟨568, true, (212093/1000000)⟩⟩, ⟨.polynomial 24, [100, 39, 98, 89, 26, 13, 63], ⟨46, true, (93971/500000)⟩⟩, ⟨.polynomial 64, [73, 28, 17, 77, 18, 74, 59], ⟨479, true, (107941/1000000)⟩⟩, ⟨.polynomial 72, [24, 34, 88, 90, 47, 78, 64], ⟨357, true, (168501/1000000)⟩⟩, ⟨.polynomial 65, [103, 3, 24, 95, 29, 83, 70], ⟨268, true, (111187/1000000)⟩⟩, ⟨.polynomial 66, [19, 83, 86, 18, 60, 47, 62], ⟨689, true, (171531/1000000)⟩⟩, ⟨.polynomial 73, [26, 47, 25, 83, 50, 33, 63], ⟨279, true, (169707/1000000)⟩⟩, ⟨.polynomial 26, [11, 101, 94], ⟨25, true, (201963/500000)⟩⟩]
def state30 : List Endpoint := [⟨25, true, (201963/500000)⟩, ⟨279, true, (169707/1000000)⟩, ⟨689, true, (171531/1000000)⟩, ⟨268, true, (111187/1000000)⟩, ⟨357, true, (168501/1000000)⟩, ⟨479, true, (107941/1000000)⟩, ⟨46, true, (93971/500000)⟩, ⟨568, true, (212093/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 27, [14, 44, 88], ⟨37, true, (184543/500000)⟩⟩, ⟨.polynomial 28, [104, 17, 81], ⟨14, true, (85159/250000)⟩⟩, ⟨.polynomial 29, [8, 101, 50], ⟨48, true, (221087/500000)⟩⟩, ⟨.polynomial 31, [50, 99, 23], ⟨234, true, (194827/500000)⟩⟩, ⟨.polynomial 68, [51, 12, 90], ⟨239, true, (14953/31250)⟩⟩, ⟨.polynomial 69, [101, 8, 53], ⟨248, true, (365419/1000000)⟩⟩, ⟨.polynomial 34, [16, 9, 13], ⟨258, true, (237169/500000)⟩⟩, ⟨.polynomial 76, [102, 8, 42], ⟨259, true, (97841/250000)⟩⟩]
def state31 : List Endpoint := [⟨259, true, (97841/250000)⟩, ⟨258, true, (237169/500000)⟩, ⟨248, true, (365419/1000000)⟩, ⟨239, true, (14953/31250)⟩, ⟨234, true, (194827/500000)⟩, ⟨48, true, (221087/500000)⟩, ⟨14, true, (85159/250000)⟩, ⟨37, true, (184543/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨259, true, (97841/250000)⟩, ⟨258, true, (237169/500000)⟩, ⟨248, true, (365419/1000000)⟩, ⟨239, true, (14953/31250)⟩, ⟨234, true, (194827/500000)⟩, ⟨48, true, (221087/500000)⟩, ⟨14, true, (85159/250000)⟩, ⟨37, true, (184543/500000)⟩, ⟨25, true, (201963/500000)⟩, ⟨279, true, (169707/1000000)⟩, ⟨689, true, (171531/1000000)⟩, ⟨268, true, (111187/1000000)⟩, ⟨357, true, (168501/1000000)⟩, ⟨479, true, (107941/1000000)⟩, ⟨247, true, (190319/1000000)⟩, ⟨256, true, (75529/500000)⟩, ⟨69, true, (66209/250000)⟩, ⟨27, true, (108963/500000)⟩, ⟨167, true, (155527/1000000)⟩, ⟨36, true, (116969/1000000)⟩, ⟨149, true, (130017/1000000)⟩, ⟨13, true, (111187/500000)⟩, ⟨356, true, (158257/1000000)⟩, ⟨346, true, (164009/1000000)⟩, ⟨569, true, (325069/1000000)⟩, ⟨139, true, (100031/250000)⟩, ⟨18, true, (17747/50000)⟩, ⟨347, true, (11443/50000)⟩, ⟨579, true, (128657/1000000)⟩, ⟨157, true, (15183/125000)⟩, ⟨127, true, (264777/1000000)⟩, ⟨467, true, (137307/1000000)⟩, ⟨67, true, (159117/1000000)⟩, ⟨56, true, (366373/1000000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (37911/62500)⟩, ⟨37, false, (152849/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4063672551819/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 38, 42, 43, 47, 48, 49, 52, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 35, [27, 59, 13], ⟨349, true, (429801/1000000)⟩⟩, ⟨.polynomial 36, [13, 60, 29], ⟨359, true, (195079/500000)⟩⟩, ⟨.polynomial 37, [66, 64, 20], ⟨137, true, (341527/1000000)⟩⟩, ⟨.polynomial 39, [57, 34, 21], ⟨146, true, (192917/500000)⟩⟩, ⟨.polynomial 77, [4, 53], ⟨59, true, (28723/200000)⟩⟩, ⟨.polynomial 41, [9], ⟨123, true, (194827/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [55, 75, 82, 23, 11, 8, 62], ⟨478, true, (36453/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [56, 76, 83, 24, 82, 8], ⟨578, true, (83891/500000)⟩⟩]
def state32 : List Endpoint := [⟨578, true, (83891/500000)⟩, ⟨478, true, (36453/200000)⟩, ⟨123, true, (194827/500000)⟩, ⟨59, true, (28723/200000)⟩, ⟨146, true, (192917/500000)⟩, ⟨137, true, (341527/1000000)⟩, ⟨359, true, (195079/500000)⟩, ⟨349, true, (429801/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 30, 41, 27, 82, 33, 61], ⟨169, true, (221377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 21, 85, 16, 83, 34, 62], ⟨179, true, (125587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [46, 72, 42, 29, 15, 76, 3], ⟨468, true, (16319/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [57, 21, 27, 84, 92, 83, 14], ⟨236, true, (66951/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [58, 22, 28, 85, 90, 68, 67], ⟨456, true, (647/5000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [58, 36, 83, 1, 21, 92, 91], ⟨56, true, (184261/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [59, 37, 84, 2, 31, 21, 91], ⟨67, true, (40737/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 38, 85, 3, 84, 27, 72], ⟨567, true, (51819/500000)⟩⟩]
def state33 : List Endpoint := [⟨567, true, (51819/500000)⟩, ⟨67, true, (40737/250000)⟩, ⟨56, true, (184261/500000)⟩, ⟨456, true, (647/5000)⟩, ⟨236, true, (66951/500000)⟩, ⟨468, true, (16319/100000)⟩, ⟨179, true, (125587/1000000)⟩, ⟨169, true, (221377/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [58, 5, 27, 86, 96, 22, 42], ⟨16, true, (171629/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [58, 46, 47, 86, 87, 4, 13], ⟨467, true, (69087/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [58, 72, 15, 45, 39, 24], ⟨17, true, (39081/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [59, 73, 16, 46, 13, 90], ⟨127, true, (26663/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [60, 74, 17, 47, 85, 78], ⟨157, true, (761/6250)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [59, 12, 81, 85, 88, 20], ⟨346, true, (164321/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [60, 13, 82, 86, 87, 20], ⟨356, true, (39631/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [61, 14, 83, 87, 63, 43], ⟨146, false, (601163/1000000)⟩⟩]
def state34 : List Endpoint := [⟨146, false, (601163/1000000)⟩, ⟨356, true, (39631/250000)⟩, ⟨346, true, (164321/1000000)⟩, ⟨157, true, (761/6250)⟩, ⟨127, true, (26663/100000)⟩, ⟨17, true, (39081/250000)⟩, ⟨467, true, (69087/500000)⟩, ⟨16, true, (171629/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [0, 42, 6, 78, 90, 87, 85], ⟨378, true, (135751/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 43, 7, 79, 80, 78, 49], ⟨579, true, (128901/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [61, 44, 10, 5, 94, 93, 4], ⟨347, true, (57293/250000)⟩⟩, ⟨.polynomial 43, [104, 8, 81], ⟨14, true, (85581/250000)⟩⟩, ⟨.polynomial 74, [75, 14, 101], ⟨568, false, (414973/1000000)⟩⟩, ⟨.polynomial 44, [12, 102, 81], ⟨18, true, (357629/1000000)⟩⟩, ⟨.polynomial 45, [18, 100, 8], ⟨234, true, (391223/1000000)⟩⟩, ⟨.polynomial 46, [19, 46, 8], ⟨235, true, (110871/250000)⟩⟩]
def state35 : List Endpoint := [⟨235, true, (110871/250000)⟩, ⟨234, true, (391223/1000000)⟩, ⟨18, true, (357629/1000000)⟩, ⟨568, false, (414973/1000000)⟩, ⟨14, true, (85581/250000)⟩, ⟨347, true, (57293/250000)⟩, ⟨579, true, (128901/1000000)⟩, ⟨378, true, (135751/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨235, true, (110871/250000)⟩, ⟨234, true, (391223/1000000)⟩, ⟨18, true, (357629/1000000)⟩, ⟨568, false, (414973/1000000)⟩, ⟨14, true, (85581/250000)⟩, ⟨347, true, (57293/250000)⟩, ⟨579, true, (128901/1000000)⟩, ⟨378, true, (135751/1000000)⟩, ⟨157, true, (761/6250)⟩, ⟨127, true, (26663/100000)⟩, ⟨467, true, (69087/500000)⟩, ⟨567, true, (51819/500000)⟩, ⟨67, true, (40737/250000)⟩, ⟨56, true, (184261/500000)⟩, ⟨456, true, (647/5000)⟩, ⟨236, true, (66951/500000)⟩, ⟨468, true, (16319/100000)⟩, ⟨179, true, (125587/1000000)⟩, ⟨169, true, (221377/1000000)⟩, ⟨578, true, (83891/500000)⟩, ⟨123, true, (194827/500000)⟩, ⟨59, true, (28723/200000)⟩, ⟨137, true, (341527/1000000)⟩, ⟨25, true, (201963/500000)⟩, ⟨279, true, (169707/1000000)⟩, ⟨357, true, (168501/1000000)⟩, ⟨479, true, (107941/1000000)⟩, ⟨247, true, (190319/1000000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (37911/62500)⟩, ⟨37, false, (152849/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4063672551819/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 40, 41, 44, 45, 46, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 70, [63, 9, 8], ⟨125, true, (48139/100000)⟩⟩, ⟨.polynomial 48, [64, 25, 7], ⟨259, true, (48951/125000)⟩⟩, ⟨.polynomial 49, [7, 55, 28], ⟨349, true, (430113/1000000)⟩⟩, ⟨.polynomial 50, [28, 56, 9], ⟨359, true, (195201/500000)⟩⟩, ⟨.polynomial 51, [62, 58, 22], ⟨139, true, (407377/1000000)⟩⟩, ⟨.polynomial 52, [13, 24, 50], ⟨158, true, (191271/500000)⟩⟩, ⟨.polynomial 53, [17, 12, 50], ⟨569, true, (325539/1000000)⟩⟩, ⟨.polynomial 5, [68, 61, 4, 65, 39], ⟨346, true, (82183/500000)⟩⟩]
def state36 : List Endpoint := [⟨346, true, (82183/500000)⟩, ⟨569, true, (325539/1000000)⟩, ⟨158, true, (191271/500000)⟩, ⟨139, true, (407377/1000000)⟩, ⟨359, true, (195201/500000)⟩, ⟨349, true, (430113/1000000)⟩, ⟨259, true, (48951/125000)⟩, ⟨125, true, (48139/100000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 6, [67, 62, 4, 66, 40], ⟨356, true, (991/6250)⟩⟩, ⟨.polynomial 71, [32, 71, 81, 9, 51], ⟨245, true, (198083/1000000)⟩⟩, ⟨.polynomial 57, [84, 71, 14, 30, 47], ⟨13, true, (11291/50000)⟩⟩, ⟨.polynomial 58, [0, 59, 15, 33, 45], ⟨17, true, (157347/1000000)⟩⟩, ⟨.polynomial 10, [73, 59, 7, 64, 45], ⟨149, true, (131039/1000000)⟩⟩, ⟨.polynomial 75, [26, 68, 80, 4, 16], ⟨36, true, (29531/250000)⟩⟩, ⟨.polynomial 16, [72, 41, 70, 79, 36, 78, 53], ⟨167, true, (78207/500000)⟩⟩, ⟨.polynomial 59, [38, 37, 78, 4, 85, 35, 48], ⟨27, true, (111347/500000)⟩⟩]
def state37 : List Endpoint := [⟨27, true, (111347/500000)⟩, ⟨167, true, (78207/500000)⟩, ⟨36, true, (29531/250000)⟩, ⟨149, true, (131039/1000000)⟩, ⟨17, true, (157347/1000000)⟩, ⟨13, true, (11291/50000)⟩, ⟨245, true, (198083/1000000)⟩, ⟨356, true, (991/6250)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 60, [29, 11, 9, 5, 37, 74, 49], ⟨69, true, (270391/1000000)⟩⟩, ⟨.polynomial 61, [7, 75, 31, 37, 81, 76, 51], ⟨256, true, (7609/50000)⟩⟩, ⟨.polynomial 62, [8, 40, 69, 38, 81, 79, 51], ⟨247, true, (192163/1000000)⟩⟩, ⟨.polynomial 63, [1, 14, 12, 39, 17, 77, 52], ⟨269, true, (257003/1000000)⟩⟩, ⟨.polynomial 21, [33, 27, 87, 45, 89, 76, 50], ⟨568, true, (10651/50000)⟩⟩, ⟨.polynomial 24, [96, 35, 94, 85, 44, 13, 59], ⟨46, true, (189867/1000000)⟩⟩, ⟨.polynomial 64, [69, 27, 17, 73, 18, 70, 55], ⟨479, true, (27241/250000)⟩⟩, ⟨.polynomial 72, [24, 31, 84, 86, 43, 74, 60], ⟨357, true, (10583/62500)⟩⟩]
def state38 : List Endpoint := [⟨357, true, (10583/62500)⟩, ⟨479, true, (27241/250000)⟩, ⟨46, true, (189867/1000000)⟩, ⟨568, true, (10651/50000)⟩, ⟨269, true, (257003/1000000)⟩, ⟨247, true, (192163/1000000)⟩, ⟨256, true, (7609/50000)⟩, ⟨69, true, (270391/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 65, [99, 3, 24, 91, 47, 79, 66], ⟨268, true, (28129/250000)⟩⟩, ⟨.polynomial 66, [19, 79, 82, 18, 56, 43, 58], ⟨689, true, (8637/50000)⟩⟩, ⟨.polynomial 73, [26, 43, 25, 79, 46, 32, 59], ⟨279, true, (6877/40000)⟩⟩, ⟨.polynomial 26, [11, 97, 90], ⟨25, true, (204347/500000)⟩⟩, ⟨.polynomial 27, [14, 40, 84], ⟨37, true, (46759/125000)⟩⟩, ⟨.polynomial 28, [100, 17, 77], ⟨14, true, (343347/1000000)⟩⟩, ⟨.polynomial 29, [8, 97, 46], ⟨48, true, (446057/1000000)⟩⟩, ⟨.polynomial 31, [46, 95, 23], ⟨234, true, (97817/250000)⟩⟩]
def state39 : List Endpoint := [⟨234, true, (97817/250000)⟩, ⟨48, true, (446057/1000000)⟩, ⟨14, true, (343347/1000000)⟩, ⟨37, true, (46759/125000)⟩, ⟨25, true, (204347/500000)⟩, ⟨279, true, (6877/40000)⟩, ⟨689, true, (8637/50000)⟩, ⟨268, true, (28129/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 68, [47, 12, 86], ⟨239, true, (96781/200000)⟩⟩, ⟨.polynomial 69, [97, 8, 49], ⟨248, true, (184353/500000)⟩⟩, ⟨.polynomial 34, [16, 9, 13], ⟨258, true, (119429/250000)⟩⟩, ⟨.polynomial 76, [98, 8, 41], ⟨259, true, (196913/500000)⟩⟩, ⟨.polynomial 35, [41, 89, 13], ⟨349, true, (13473/31250)⟩⟩, ⟨.polynomial 36, [13, 90, 43], ⟨359, true, (391229/1000000)⟩⟩, ⟨.polynomial 37, [96, 94, 23], ⟨137, true, (171207/500000)⟩⟩, ⟨.polynomial 39, [87, 49, 24], ⟨146, true, (96897/250000)⟩⟩]
def state40 : List Endpoint := [⟨146, true, (96897/250000)⟩, ⟨137, true, (171207/500000)⟩, ⟨359, true, (391229/1000000)⟩, ⟨349, true, (13473/31250)⟩, ⟨259, true, (196913/500000)⟩, ⟨258, true, (119429/250000)⟩, ⟨248, true, (184353/500000)⟩, ⟨239, true, (96781/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨146, true, (96897/250000)⟩, ⟨137, true, (171207/500000)⟩, ⟨359, true, (391229/1000000)⟩, ⟨349, true, (13473/31250)⟩, ⟨259, true, (196913/500000)⟩, ⟨258, true, (119429/250000)⟩, ⟨248, true, (184353/500000)⟩, ⟨239, true, (96781/200000)⟩, ⟨234, true, (97817/250000)⟩, ⟨48, true, (446057/1000000)⟩, ⟨14, true, (343347/1000000)⟩, ⟨37, true, (46759/125000)⟩, ⟨25, true, (204347/500000)⟩, ⟨279, true, (6877/40000)⟩, ⟨689, true, (8637/50000)⟩, ⟨268, true, (28129/250000)⟩, ⟨357, true, (10583/62500)⟩, ⟨479, true, (27241/250000)⟩, ⟨247, true, (192163/1000000)⟩, ⟨256, true, (7609/50000)⟩, ⟨69, true, (270391/1000000)⟩, ⟨27, true, (111347/500000)⟩, ⟨167, true, (78207/500000)⟩, ⟨36, true, (29531/250000)⟩, ⟨149, true, (131039/1000000)⟩, ⟨13, true, (11291/50000)⟩, ⟨356, true, (991/6250)⟩, ⟨346, true, (82183/500000)⟩, ⟨569, true, (325539/1000000)⟩, ⟨139, true, (407377/1000000)⟩, ⟨18, true, (357629/1000000)⟩, ⟨347, true, (57293/250000)⟩, ⟨157, true, (761/6250)⟩, ⟨127, true, (26663/100000)⟩, ⟨67, true, (40737/250000)⟩, ⟨56, true, (184261/500000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (37911/62500)⟩, ⟨37, false, (152849/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4063672551819/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 35, 42, 45, 48, 49, 52, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 77, [4, 51], ⟨59, true, (144519/1000000)⟩⟩, ⟨.polynomial 41, [9], ⟨123, true, (97817/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [53, 73, 80, 23, 11, 8, 60], ⟨478, true, (36659/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [54, 74, 81, 24, 80, 8], ⟨578, true, (168267/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [54, 30, 39, 27, 80, 33, 59], ⟨169, true, (225179/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 21, 83, 16, 81, 34, 60], ⟨179, true, (31589/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [44, 70, 40, 29, 15, 74, 3], ⟨468, true, (164149/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [55, 21, 27, 82, 90, 81, 14], ⟨236, true, (33619/250000)⟩⟩]
def state41 : List Endpoint := [⟨236, true, (33619/250000)⟩, ⟨468, true, (164149/1000000)⟩, ⟨179, true, (31589/250000)⟩, ⟨169, true, (225179/1000000)⟩, ⟨578, true, (168267/1000000)⟩, ⟨478, true, (36659/200000)⟩, ⟨123, true, (97817/250000)⟩, ⟨59, true, (144519/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [56, 22, 28, 83, 88, 66, 65], ⟨456, true, (16207/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [56, 36, 81, 1, 21, 90, 89], ⟨56, true, (369777/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [57, 37, 82, 2, 31, 21, 89], ⟨67, true, (32981/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [58, 38, 83, 3, 82, 27, 70], ⟨567, true, (20751/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [56, 5, 27, 84, 94, 22, 42], ⟨16, true, (21621/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [56, 45, 46, 84, 85, 4, 13], ⟨467, true, (6927/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [56, 70, 15, 45, 39, 24], ⟨17, true, (158093/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [57, 71, 16, 46, 13, 88], ⟨127, true, (133693/500000)⟩⟩]
def state42 : List Endpoint := [⟨127, true, (133693/500000)⟩, ⟨17, true, (158093/1000000)⟩, ⟨467, true, (6927/50000)⟩, ⟨16, true, (21621/125000)⟩, ⟨567, true, (20751/200000)⟩, ⟨67, true, (32981/200000)⟩, ⟨56, true, (369777/1000000)⟩, ⟨456, true, (16207/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [58, 72, 17, 47, 83, 76], ⟨157, true, (24377/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [57, 12, 79, 83, 86, 20], ⟨346, true, (41129/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [58, 13, 80, 84, 85, 20], ⟨356, true, (158681/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [59, 14, 81, 85, 61, 43], ⟨146, false, (300507/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [0, 42, 6, 76, 88, 85, 83], ⟨378, true, (67937/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 43, 7, 77, 78, 76, 49], ⟨579, true, (64491/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [59, 44, 10, 5, 92, 91, 4], ⟨347, true, (229329/1000000)⟩⟩, ⟨.polynomial 43, [102, 8, 79], ⟨14, true, (344093/1000000)⟩⟩]
def state43 : List Endpoint := [⟨14, true, (344093/1000000)⟩, ⟨347, true, (229329/1000000)⟩, ⟨579, true, (64491/500000)⟩, ⟨378, true, (67937/500000)⟩, ⟨146, false, (300507/500000)⟩, ⟨356, true, (158681/1000000)⟩, ⟨346, true, (41129/250000)⟩, ⟨157, true, (24377/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨14, true, (344093/1000000)⟩, ⟨347, true, (229329/1000000)⟩, ⟨579, true, (64491/500000)⟩, ⟨378, true, (67937/500000)⟩, ⟨356, true, (158681/1000000)⟩, ⟨346, true, (41129/250000)⟩, ⟨157, true, (24377/200000)⟩, ⟨127, true, (133693/500000)⟩, ⟨467, true, (6927/50000)⟩, ⟨16, true, (21621/125000)⟩, ⟨567, true, (20751/200000)⟩, ⟨67, true, (32981/200000)⟩, ⟨56, true, (369777/1000000)⟩, ⟨456, true, (16207/125000)⟩, ⟨236, true, (33619/250000)⟩, ⟨468, true, (164149/1000000)⟩, ⟨179, true, (31589/250000)⟩, ⟨169, true, (225179/1000000)⟩, ⟨578, true, (168267/1000000)⟩, ⟨123, true, (97817/250000)⟩, ⟨59, true, (144519/1000000)⟩, ⟨137, true, (171207/500000)⟩, ⟨25, true, (204347/500000)⟩, ⟨279, true, (6877/40000)⟩, ⟨357, true, (10583/62500)⟩, ⟨479, true, (27241/250000)⟩, ⟨247, true, (192163/1000000)⟩, ⟨256, true, (7609/50000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (37911/62500)⟩, ⟨37, false, (152849/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4063672551819/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 36, 37, 40, 41, 42, 43, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 74, [41, 12, 67], ⟨568, false, (206859/500000)⟩⟩, ⟨.polynomial 44, [10, 68, 47], ⟨18, true, (44871/125000)⟩⟩, ⟨.polynomial 45, [16, 66, 7], ⟨234, true, (48999/125000)⟩⟩, ⟨.polynomial 46, [17, 30, 7], ⟨235, true, (445337/1000000)⟩⟩, ⟨.polynomial 70, [67, 11, 10], ⟨125, true, (482271/1000000)⟩⟩, ⟨.polynomial 48, [68, 28, 7], ⟨259, true, (393907/1000000)⟩⟩, ⟨.polynomial 49, [7, 59, 31], ⟨349, true, (431293/1000000)⟩⟩, ⟨.polynomial 50, [31, 60, 9], ⟨359, true, (39131/100000)⟩⟩]
def state44 : List Endpoint := [⟨359, true, (39131/100000)⟩, ⟨349, true, (431293/1000000)⟩, ⟨259, true, (393907/1000000)⟩, ⟨125, true, (482271/1000000)⟩, ⟨235, true, (445337/1000000)⟩, ⟨234, true, (48999/125000)⟩, ⟨18, true, (44871/125000)⟩, ⟨568, false, (206859/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 51, [66, 62, 25], ⟨139, true, (411179/1000000)⟩⟩, ⟨.polynomial 52, [15, 27, 54], ⟨158, true, (23947/62500)⟩⟩, ⟨.polynomial 53, [20, 12, 54], ⟨569, true, (325737/1000000)⟩⟩, ⟨.polynomial 5, [72, 65, 4, 69, 43], ⟨346, true, (164539/1000000)⟩⟩, ⟨.polynomial 6, [71, 66, 4, 70, 44], ⟨356, true, (158693/1000000)⟩⟩, ⟨.polynomial 71, [35, 75, 85, 9, 55], ⟨245, true, (39869/200000)⟩⟩, ⟨.polynomial 57, [88, 75, 14, 33, 51], ⟨13, true, (5681/25000)⟩⟩, ⟨.polynomial 58, [0, 63, 15, 36, 49], ⟨17, true, (31707/200000)⟩⟩]
def state45 : List Endpoint := [⟨17, true, (31707/200000)⟩, ⟨13, true, (5681/25000)⟩, ⟨245, true, (39869/200000)⟩, ⟨356, true, (158693/1000000)⟩, ⟨346, true, (164539/1000000)⟩, ⟨569, true, (325737/1000000)⟩, ⟨158, true, (23947/62500)⟩, ⟨139, true, (411179/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 10, [77, 63, 7, 68, 49], ⟨149, true, (5263/40000)⟩⟩, ⟨.polynomial 75, [29, 72, 84, 4, 16], ⟨36, true, (23759/200000)⟩⟩, ⟨.polynomial 16, [76, 44, 74, 83, 39, 82, 57], ⟨167, true, (156799/1000000)⟩⟩, ⟨.polynomial 59, [41, 40, 82, 4, 89, 38, 52], ⟨27, true, (28161/125000)⟩⟩, ⟨.polynomial 60, [32, 11, 9, 5, 40, 78, 53], ⟨69, true, (273253/1000000)⟩⟩, ⟨.polynomial 61, [7, 79, 34, 40, 85, 80, 55], ⟨256, true, (76333/500000)⟩⟩, ⟨.polynomial 62, [8, 43, 73, 41, 85, 83, 55], ⟨247, true, (48257/250000)⟩⟩, ⟨.polynomial 63, [1, 14, 12, 42, 17, 81, 56], ⟨269, true, (258823/1000000)⟩⟩]
def state46 : List Endpoint := [⟨269, true, (258823/1000000)⟩, ⟨247, true, (48257/250000)⟩, ⟨256, true, (76333/500000)⟩, ⟨69, true, (273253/1000000)⟩, ⟨27, true, (28161/125000)⟩, ⟨167, true, (156799/1000000)⟩, ⟨36, true, (23759/200000)⟩, ⟨149, true, (5263/40000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 21, [36, 27, 91, 48, 93, 80, 54], ⟨568, true, (213499/1000000)⟩⟩, ⟨.polynomial 24, [100, 38, 98, 89, 47, 13, 63], ⟨46, true, (191033/1000000)⟩⟩, ⟨.polynomial 64, [73, 27, 17, 77, 18, 74, 59], ⟨479, true, (2737/25000)⟩⟩, ⟨.polynomial 72, [24, 33, 88, 90, 46, 78, 64], ⟨357, true, (84831/500000)⟩⟩, ⟨.polynomial 65, [103, 3, 24, 95, 50, 83, 70], ⟨268, true, (113269/1000000)⟩⟩, ⟨.polynomial 66, [19, 83, 86, 18, 60, 46, 62], ⟨689, true, (86679/500000)⟩⟩, ⟨.polynomial 73, [26, 46, 25, 83, 49, 32, 63], ⟨279, true, (43237/250000)⟩⟩, ⟨.polynomial 26, [11, 101, 94], ⟨25, true, (51411/125000)⟩⟩]
def state47 : List Endpoint := [⟨25, true, (51411/125000)⟩, ⟨279, true, (43237/250000)⟩, ⟨689, true, (86679/500000)⟩, ⟨268, true, (113269/1000000)⟩, ⟨357, true, (84831/500000)⟩, ⟨479, true, (2737/25000)⟩, ⟨46, true, (191033/1000000)⟩, ⟨568, true, (213499/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 27, [14, 43, 88], ⟨37, true, (3767/10000)⟩⟩, ⟨.polynomial 28, [104, 17, 81], ⟨14, true, (68907/200000)⟩⟩, ⟨.polynomial 29, [8, 101, 49], ⟨48, true, (224091/500000)⟩⟩, ⟨.polynomial 31, [49, 99, 23], ⟨234, true, (78403/200000)⟩⟩, ⟨.polynomial 68, [50, 12, 90], ⟨239, true, (486299/1000000)⟩⟩, ⟨.polynomial 69, [101, 8, 52], ⟨248, true, (185209/500000)⟩⟩, ⟨.polynomial 34, [16, 9, 13], ⟨258, true, (239717/500000)⟩⟩, ⟨.polynomial 76, [102, 8, 41], ⟨259, true, (39493/100000)⟩⟩]
def state48 : List Endpoint := [⟨259, true, (39493/100000)⟩, ⟨258, true, (239717/500000)⟩, ⟨248, true, (185209/500000)⟩, ⟨239, true, (486299/1000000)⟩, ⟨234, true, (78403/200000)⟩, ⟨48, true, (224091/500000)⟩, ⟨14, true, (68907/200000)⟩, ⟨37, true, (3767/10000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨259, true, (39493/100000)⟩, ⟨258, true, (239717/500000)⟩, ⟨248, true, (185209/500000)⟩, ⟨239, true, (486299/1000000)⟩, ⟨234, true, (78403/200000)⟩, ⟨48, true, (224091/500000)⟩, ⟨14, true, (68907/200000)⟩, ⟨37, true, (3767/10000)⟩, ⟨25, true, (51411/125000)⟩, ⟨279, true, (43237/250000)⟩, ⟨689, true, (86679/500000)⟩, ⟨268, true, (113269/1000000)⟩, ⟨357, true, (84831/500000)⟩, ⟨479, true, (2737/25000)⟩, ⟨247, true, (48257/250000)⟩, ⟨256, true, (76333/500000)⟩, ⟨69, true, (273253/1000000)⟩, ⟨27, true, (28161/125000)⟩, ⟨167, true, (156799/1000000)⟩, ⟨36, true, (23759/200000)⟩, ⟨149, true, (5263/40000)⟩, ⟨13, true, (5681/25000)⟩, ⟨356, true, (158693/1000000)⟩, ⟨346, true, (164539/1000000)⟩, ⟨569, true, (325737/1000000)⟩, ⟨139, true, (411179/1000000)⟩, ⟨18, true, (44871/125000)⟩, ⟨347, true, (229329/1000000)⟩, ⟨579, true, (64491/500000)⟩, ⟨157, true, (24377/200000)⟩, ⟨127, true, (133693/500000)⟩, ⟨467, true, (6927/50000)⟩, ⟨67, true, (32981/200000)⟩, ⟨56, true, (369777/1000000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (37911/62500)⟩, ⟨37, false, (152849/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4063672551819/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 38, 41, 42, 46, 47, 48, 51, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 35, [27, 59, 13], ⟨349, true, (431809/1000000)⟩⟩, ⟨.polynomial 36, [13, 60, 29], ⟨359, true, (97911/250000)⟩⟩, ⟨.polynomial 37, [66, 64, 20], ⟨137, true, (342799/1000000)⟩⟩, ⟨.polynomial 39, [57, 34, 21], ⟨146, true, (388339/1000000)⟩⟩, ⟨.polynomial 77, [4, 53], ⟨59, true, (36231/250000)⟩⟩, ⟨.polynomial 41, [9], ⟨123, true, (78403/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [55, 75, 82, 23, 11, 8, 62], ⟨478, true, (91923/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [56, 76, 83, 24, 82, 8], ⟨578, true, (84257/500000)⟩⟩]
def state49 : List Endpoint := [⟨578, true, (84257/500000)⟩, ⟨478, true, (91923/500000)⟩, ⟨123, true, (78403/200000)⟩, ⟨59, true, (36231/250000)⟩, ⟨146, true, (388339/1000000)⟩, ⟨137, true, (342799/1000000)⟩, ⟨359, true, (97911/250000)⟩, ⟨349, true, (431809/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 30, 41, 27, 82, 33, 61], ⟨169, true, (227233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 21, 85, 16, 83, 34, 62], ⟨179, true, (3169/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [46, 72, 42, 29, 15, 76, 3], ⟨468, true, (82339/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [57, 21, 27, 84, 92, 83, 14], ⟨236, true, (13473/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [58, 22, 28, 85, 90, 68, 67], ⟨456, true, (32447/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 36, 83, 1, 30, 20, 90], ⟨67, true, (41489/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [59, 37, 84, 2, 83, 26, 71], ⟨567, true, (51901/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [57, 4, 26, 85, 23, 93, 90], ⟨56, true, (185243/500000)⟩⟩]
def state50 : List Endpoint := [⟨56, true, (185243/500000)⟩, ⟨567, true, (51901/500000)⟩, ⟨67, true, (41489/250000)⟩, ⟨456, true, (32447/250000)⟩, ⟨236, true, (13473/100000)⟩, ⟨468, true, (82339/500000)⟩, ⟨179, true, (3169/25000)⟩, ⟨169, true, (227233/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [58, 5, 27, 86, 96, 22, 42], ⟨16, true, (86823/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [58, 46, 47, 86, 87, 4, 13], ⟨467, true, (138703/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [58, 72, 15, 45, 39, 24], ⟨17, true, (158859/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [59, 73, 16, 46, 13, 90], ⟨127, true, (267719/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [60, 74, 17, 47, 85, 78], ⟨157, true, (6097/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [59, 12, 81, 85, 88, 20], ⟨346, true, (82307/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [60, 13, 82, 86, 87, 20], ⟨356, true, (158741/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [61, 14, 83, 87, 63, 43], ⟨146, false, (120187/200000)⟩⟩]
def state51 : List Endpoint := [⟨146, false, (120187/200000)⟩, ⟨356, true, (158741/1000000)⟩, ⟨346, true, (82307/500000)⟩, ⟨157, true, (6097/50000)⟩, ⟨127, true, (267719/1000000)⟩, ⟨17, true, (158859/1000000)⟩, ⟨467, true, (138703/1000000)⟩, ⟨16, true, (86823/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [0, 42, 6, 78, 90, 87, 85], ⟨378, true, (135931/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 43, 7, 79, 80, 78, 49], ⟨579, true, (64509/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [61, 44, 11, 5, 94, 93, 4], ⟨347, true, (229397/1000000)⟩⟩, ⟨.polynomial 43, [104, 8, 81], ⟨14, true, (344859/1000000)⟩⟩, ⟨.polynomial 74, [75, 12, 101], ⟨568, false, (413009/1000000)⟩⟩, ⟨.polynomial 44, [12, 102, 81], ⟨18, true, (179823/500000)⟩⟩, ⟨.polynomial 45, [18, 100, 8], ⟨234, true, (49043/125000)⟩⟩, ⟨.polynomial 46, [19, 46, 8], ⟨235, true, (446137/1000000)⟩⟩]
def state52 : List Endpoint := [⟨235, true, (446137/1000000)⟩, ⟨234, true, (49043/125000)⟩, ⟨18, true, (179823/500000)⟩, ⟨568, false, (413009/1000000)⟩, ⟨14, true, (344859/1000000)⟩, ⟨347, true, (229397/1000000)⟩, ⟨579, true, (64509/500000)⟩, ⟨378, true, (135931/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨235, true, (446137/1000000)⟩, ⟨234, true, (49043/125000)⟩, ⟨18, true, (179823/500000)⟩, ⟨568, false, (413009/1000000)⟩, ⟨14, true, (344859/1000000)⟩, ⟨347, true, (229397/1000000)⟩, ⟨579, true, (64509/500000)⟩, ⟨378, true, (135931/1000000)⟩, ⟨157, true, (6097/50000)⟩, ⟨127, true, (267719/1000000)⟩, ⟨467, true, (138703/1000000)⟩, ⟨56, true, (185243/500000)⟩, ⟨567, true, (51901/500000)⟩, ⟨67, true, (41489/250000)⟩, ⟨456, true, (32447/250000)⟩, ⟨236, true, (13473/100000)⟩, ⟨468, true, (82339/500000)⟩, ⟨179, true, (3169/25000)⟩, ⟨169, true, (227233/1000000)⟩, ⟨578, true, (84257/500000)⟩, ⟨123, true, (78403/200000)⟩, ⟨59, true, (36231/250000)⟩, ⟨137, true, (342799/1000000)⟩, ⟨25, true, (51411/125000)⟩, ⟨279, true, (43237/250000)⟩, ⟨357, true, (84831/500000)⟩, ⟨479, true, (2737/25000)⟩, ⟨247, true, (48257/250000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (37911/62500)⟩, ⟨37, false, (152849/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4063672551819/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 40, 41, 44, 45, 46, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 70, [63, 9, 8], ⟨125, true, (482659/1000000)⟩⟩, ⟨.polynomial 48, [64, 25, 7], ⟨259, true, (197483/500000)⟩⟩, ⟨.polynomial 49, [7, 55, 28], ⟨349, true, (431877/1000000)⟩⟩, ⟨.polynomial 50, [28, 56, 9], ⟨359, true, (1224/3125)⟩⟩, ⟨.polynomial 51, [62, 58, 22], ⟨139, true, (413233/1000000)⟩⟩, ⟨.polynomial 52, [13, 24, 50], ⟨158, true, (191727/500000)⟩⟩, ⟨.polynomial 53, [18, 12, 50], ⟨569, true, (16291/50000)⟩⟩, ⟨.polynomial 5, [68, 61, 4, 65, 39], ⟨346, true, (10289/62500)⟩⟩]
def state53 : List Endpoint := [⟨346, true, (10289/62500)⟩, ⟨569, true, (16291/50000)⟩, ⟨158, true, (191727/500000)⟩, ⟨139, true, (413233/1000000)⟩, ⟨359, true, (1224/3125)⟩, ⟨349, true, (431877/1000000)⟩, ⟨259, true, (197483/500000)⟩, ⟨125, true, (482659/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 6, [67, 62, 4, 66, 40], ⟨356, true, (158747/1000000)⟩⟩, ⟨.polynomial 71, [32, 71, 81, 9, 51], ⟨245, true, (39993/200000)⟩⟩, ⟨.polynomial 57, [84, 71, 14, 30, 47], ⟨13, true, (1823/8000)⟩⟩, ⟨.polynomial 58, [0, 59, 15, 33, 45], ⟨17, true, (159053/1000000)⟩⟩, ⟨.polynomial 10, [73, 59, 7, 64, 45], ⟨149, true, (16483/125000)⟩⟩, ⟨.polynomial 75, [24, 68, 80, 4, 16], ⟨36, true, (11917/100000)⟩⟩, ⟨.polynomial 16, [72, 41, 70, 79, 36, 78, 53], ⟨167, true, (6279/40000)⟩⟩, ⟨.polynomial 59, [38, 37, 78, 4, 85, 35, 48], ⟨27, true, (56657/250000)⟩⟩]
def state54 : List Endpoint := [⟨27, true, (56657/250000)⟩, ⟨167, true, (6279/40000)⟩, ⟨36, true, (11917/100000)⟩, ⟨149, true, (16483/125000)⟩, ⟨17, true, (159053/1000000)⟩, ⟨13, true, (1823/8000)⟩, ⟨245, true, (39993/200000)⟩, ⟨356, true, (158747/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 60, [27, 11, 9, 5, 37, 74, 49], ⟨69, true, (54951/200000)⟩⟩, ⟨.polynomial 61, [7, 75, 31, 37, 81, 76, 51], ⟨256, true, (152901/1000000)⟩⟩, ⟨.polynomial 62, [8, 40, 69, 38, 81, 79, 51], ⟨247, true, (193437/1000000)⟩⟩, ⟨.polynomial 63, [1, 14, 12, 39, 17, 77, 52], ⟨269, true, (129859/500000)⟩⟩, ⟨.polynomial 21, [31, 27, 87, 45, 89, 76, 50], ⟨568, true, (106871/500000)⟩⟩, ⟨.polynomial 24, [96, 35, 94, 85, 44, 13, 59], ⟨46, true, (191663/1000000)⟩⟩, ⟨.polynomial 64, [69, 27, 17, 73, 18, 70, 55], ⟨479, true, (6859/62500)⟩⟩, ⟨.polynomial 72, [24, 31, 84, 86, 43, 74, 60], ⟨357, true, (84907/500000)⟩⟩]
def state55 : List Endpoint := [⟨357, true, (84907/500000)⟩, ⟨479, true, (6859/62500)⟩, ⟨46, true, (191663/1000000)⟩, ⟨568, true, (106871/500000)⟩, ⟨269, true, (129859/500000)⟩, ⟨247, true, (193437/1000000)⟩, ⟨256, true, (152901/1000000)⟩, ⟨69, true, (54951/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 65, [99, 3, 24, 91, 47, 79, 66], ⟨268, true, (22731/200000)⟩⟩, ⟨.polynomial 66, [19, 79, 82, 18, 56, 43, 58], ⟨689, true, (173681/1000000)⟩⟩, ⟨.polynomial 73, [26, 43, 25, 79, 46, 32, 59], ⟨279, true, (173437/1000000)⟩⟩, ⟨.polynomial 26, [11, 97, 90], ⟨25, true, (103157/250000)⟩⟩, ⟨.polynomial 27, [14, 41, 84], ⟨37, true, (189063/500000)⟩⟩, ⟨.polynomial 28, [100, 17, 77], ⟨14, true, (345053/1000000)⟩⟩, ⟨.polynomial 29, [8, 97, 46], ⟨48, true, (449341/1000000)⟩⟩, ⟨.polynomial 31, [46, 95, 23], ⟨234, true, (196177/500000)⟩⟩]
def state56 : List Endpoint := [⟨234, true, (196177/500000)⟩, ⟨48, true, (449341/1000000)⟩, ⟨14, true, (345053/1000000)⟩, ⟨37, true, (189063/500000)⟩, ⟨25, true, (103157/250000)⟩, ⟨279, true, (173437/1000000)⟩, ⟨689, true, (173681/1000000)⟩, ⟨268, true, (22731/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 68, [47, 12, 86], ⟨239, true, (60931/125000)⟩⟩, ⟨.polynomial 69, [97, 8, 49], ⟨248, true, (371333/1000000)⟩⟩, ⟨.polynomial 34, [16, 9, 13], ⟨258, true, (240149/500000)⟩⟩, ⟨.polynomial 76, [98, 8, 41], ⟨259, true, (79091/200000)⟩⟩, ⟨.polynomial 35, [41, 89, 13], ⟨349, true, (432141/1000000)⟩⟩, ⟨.polynomial 36, [13, 90, 43], ⟨359, true, (48979/125000)⟩⟩, ⟨.polynomial 37, [96, 94, 23], ⟨137, true, (13719/40000)⟩⟩, ⟨.polynomial 39, [87, 49, 24], ⟨146, true, (194339/500000)⟩⟩]
def state57 : List Endpoint := [⟨146, true, (194339/500000)⟩, ⟨137, true, (13719/40000)⟩, ⟨359, true, (48979/125000)⟩, ⟨349, true, (432141/1000000)⟩, ⟨259, true, (79091/200000)⟩, ⟨258, true, (240149/500000)⟩, ⟨248, true, (371333/1000000)⟩, ⟨239, true, (60931/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨146, true, (194339/500000)⟩, ⟨137, true, (13719/40000)⟩, ⟨359, true, (48979/125000)⟩, ⟨349, true, (432141/1000000)⟩, ⟨259, true, (79091/200000)⟩, ⟨258, true, (240149/500000)⟩, ⟨248, true, (371333/1000000)⟩, ⟨239, true, (60931/125000)⟩, ⟨234, true, (196177/500000)⟩, ⟨48, true, (449341/1000000)⟩, ⟨14, true, (345053/1000000)⟩, ⟨37, true, (189063/500000)⟩, ⟨25, true, (103157/250000)⟩, ⟨279, true, (173437/1000000)⟩, ⟨689, true, (173681/1000000)⟩, ⟨268, true, (22731/200000)⟩, ⟨357, true, (84907/500000)⟩, ⟨479, true, (6859/62500)⟩, ⟨247, true, (193437/1000000)⟩, ⟨256, true, (152901/1000000)⟩, ⟨69, true, (54951/200000)⟩, ⟨27, true, (56657/250000)⟩, ⟨167, true, (6279/40000)⟩, ⟨36, true, (11917/100000)⟩, ⟨149, true, (16483/125000)⟩, ⟨13, true, (1823/8000)⟩, ⟨356, true, (158747/1000000)⟩, ⟨346, true, (10289/62500)⟩, ⟨569, true, (16291/50000)⟩, ⟨139, true, (413233/1000000)⟩, ⟨18, true, (179823/500000)⟩, ⟨347, true, (229397/1000000)⟩, ⟨157, true, (6097/50000)⟩, ⟨127, true, (267719/1000000)⟩, ⟨56, true, (185243/500000)⟩, ⟨67, true, (41489/250000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (37911/62500)⟩, ⟨37, false, (152849/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4063672551819/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 35, 42, 45, 48, 49, 51, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 77, [4, 51], ⟨59, true, (145117/1000000)⟩⟩, ⟨.polynomial 41, [9], ⟨123, true, (196177/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [53, 73, 80, 23, 11, 8, 60], ⟨478, true, (11509/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [54, 74, 81, 24, 80, 8], ⟨578, true, (84319/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [54, 30, 38, 27, 80, 33, 59], ⟨169, true, (228359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 21, 83, 16, 81, 34, 60], ⟨179, true, (63489/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [44, 70, 41, 29, 15, 74, 3], ⟨468, true, (20621/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [55, 21, 27, 82, 90, 81, 14], ⟨236, true, (33713/250000)⟩⟩]
def state58 : List Endpoint := [⟨236, true, (33713/250000)⟩, ⟨468, true, (20621/125000)⟩, ⟨179, true, (63489/500000)⟩, ⟨169, true, (228359/1000000)⟩, ⟨578, true, (84319/500000)⟩, ⟨478, true, (11509/62500)⟩, ⟨123, true, (196177/500000)⟩, ⟨59, true, (145117/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [56, 22, 28, 83, 88, 66, 65], ⟨456, true, (2029/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 36, 81, 1, 30, 20, 88], ⟨67, true, (41627/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [57, 37, 82, 2, 81, 26, 69], ⟨567, true, (103823/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [55, 4, 26, 83, 23, 91, 88], ⟨56, true, (370879/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [56, 5, 27, 84, 94, 22, 42], ⟨16, true, (86989/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [56, 45, 46, 84, 85, 4, 13], ⟨467, true, (138779/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [56, 70, 15, 45, 39, 24], ⟨17, true, (79599/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [57, 71, 16, 46, 13, 88], ⟨127, true, (267871/1000000)⟩⟩]
def state59 : List Endpoint := [⟨127, true, (267871/1000000)⟩, ⟨17, true, (79599/500000)⟩, ⟨467, true, (138779/1000000)⟩, ⟨16, true, (86989/500000)⟩, ⟨56, true, (370879/1000000)⟩, ⟨567, true, (103823/1000000)⟩, ⟨67, true, (41627/250000)⟩, ⟨456, true, (2029/15625)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [58, 72, 17, 47, 83, 76], ⟨157, true, (30491/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [57, 12, 79, 83, 86, 20], ⟨346, true, (164663/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [58, 13, 80, 84, 85, 20], ⟨356, true, (158769/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [59, 14, 81, 85, 61, 43], ⟨146, false, (600893/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [0, 42, 6, 76, 88, 85, 83], ⟨378, true, (135957/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 43, 7, 77, 78, 76, 49], ⟨579, true, (129033/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [59, 44, 11, 5, 92, 91, 4], ⟨347, true, (57357/250000)⟩⟩, ⟨.polynomial 43, [102, 8, 79], ⟨14, true, (172599/500000)⟩⟩]
def state60 : List Endpoint := [⟨14, true, (172599/500000)⟩, ⟨347, true, (57357/250000)⟩, ⟨579, true, (129033/1000000)⟩, ⟨378, true, (135957/1000000)⟩, ⟨146, false, (600893/1000000)⟩, ⟨356, true, (158769/1000000)⟩, ⟨346, true, (164663/1000000)⟩, ⟨157, true, (30491/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨14, true, (172599/500000)⟩, ⟨347, true, (57357/250000)⟩, ⟨579, true, (129033/1000000)⟩, ⟨378, true, (135957/1000000)⟩, ⟨356, true, (158769/1000000)⟩, ⟨346, true, (164663/1000000)⟩, ⟨157, true, (30491/250000)⟩, ⟨127, true, (267871/1000000)⟩, ⟨467, true, (138779/1000000)⟩, ⟨16, true, (86989/500000)⟩, ⟨56, true, (370879/1000000)⟩, ⟨567, true, (103823/1000000)⟩, ⟨67, true, (41627/250000)⟩, ⟨456, true, (2029/15625)⟩, ⟨236, true, (33713/250000)⟩, ⟨468, true, (20621/125000)⟩, ⟨179, true, (63489/500000)⟩, ⟨169, true, (228359/1000000)⟩, ⟨578, true, (84319/500000)⟩, ⟨123, true, (196177/500000)⟩, ⟨59, true, (145117/1000000)⟩, ⟨137, true, (13719/40000)⟩, ⟨25, true, (103157/250000)⟩, ⟨279, true, (173437/1000000)⟩, ⟨357, true, (84907/500000)⟩, ⟨479, true, (6859/62500)⟩, ⟨247, true, (193437/1000000)⟩, ⟨256, true, (152901/1000000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (37911/62500)⟩, ⟨37, false, (152849/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4063672551819/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 36, 37, 40, 41, 42, 43, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 74, [41, 10, 67], ⟨568, false, (51577/125000)⟩⟩, ⟨.polynomial 44, [10, 68, 47], ⟨18, true, (179989/500000)⟩⟩, ⟨.polynomial 45, [16, 66, 7], ⟨234, true, (78503/200000)⟩⟩, ⟨.polynomial 46, [17, 30, 7], ⟨235, true, (223261/500000)⟩⟩, ⟨.polynomial 70, [67, 11, 10], ⟨125, true, (96567/200000)⟩⟩, ⟨.polynomial 48, [68, 28, 7], ⟨259, true, (39547/100000)⟩⟩, ⟨.polynomial 49, [7, 59, 31], ⟨349, true, (108043/250000)⟩⟩, ⟨.polynomial 50, [31, 60, 9], ⟨359, true, (391847/1000000)⟩⟩]
def state61 : List Endpoint := [⟨359, true, (391847/1000000)⟩, ⟨349, true, (108043/250000)⟩, ⟨259, true, (39547/100000)⟩, ⟨125, true, (96567/200000)⟩, ⟨235, true, (223261/500000)⟩, ⟨234, true, (78503/200000)⟩, ⟨18, true, (179989/500000)⟩, ⟨568, false, (51577/125000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 51, [66, 62, 25], ⟨139, true, (414359/1000000)⟩⟩, ⟨.polynomial 52, [15, 27, 54], ⟨158, true, (191801/500000)⟩⟩, ⟨.polynomial 53, [21, 12, 54], ⟨569, true, (10183/31250)⟩⟩, ⟨.polynomial 5, [72, 65, 4, 69, 43], ⟨346, true, (164667/1000000)⟩⟩, ⟨.polynomial 6, [71, 66, 4, 70, 44], ⟨356, true, (158771/1000000)⟩⟩, ⟨.polynomial 71, [35, 75, 85, 9, 55], ⟨245, true, (200277/1000000)⟩⟩, ⟨.polynomial 57, [88, 75, 14, 33, 51], ⟨13, true, (228161/1000000)⟩⟩, ⟨.polynomial 58, [0, 63, 15, 36, 49], ⟨17, true, (79643/500000)⟩⟩]
def state62 : List Endpoint := [⟨17, true, (79643/500000)⟩, ⟨13, true, (228161/1000000)⟩, ⟨245, true, (200277/1000000)⟩, ⟨356, true, (158771/1000000)⟩, ⟨346, true, (164667/1000000)⟩, ⟨569, true, (10183/31250)⟩, ⟨158, true, (191801/500000)⟩, ⟨139, true, (414359/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 10, [77, 63, 7, 68, 49], ⟨149, true, (132023/1000000)⟩⟩, ⟨.polynomial 75, [27, 72, 84, 4, 16], ⟨36, true, (59689/500000)⟩⟩, ⟨.polynomial 16, [76, 44, 74, 83, 39, 82, 57], ⟨167, true, (157057/1000000)⟩⟩, ⟨.polynomial 59, [41, 40, 82, 4, 89, 38, 52], ⟨27, true, (113651/500000)⟩⟩, ⟨.polynomial 60, [30, 11, 9, 5, 40, 78, 53], ⟨69, true, (275553/1000000)⟩⟩, ⟨.polynomial 61, [7, 79, 34, 40, 85, 80, 55], ⟨256, true, (30603/200000)⟩⟩, ⟨.polynomial 62, [8, 43, 73, 41, 85, 83, 55], ⟨247, true, (48409/250000)⟩⟩, ⟨.polynomial 78, [87, 44, 31, 42, 0, 81, 57], ⟨267, true, (119059/1000000)⟩⟩]
def state63 : List Endpoint := [⟨267, true, (119059/1000000)⟩, ⟨247, true, (48409/250000)⟩, ⟨256, true, (30603/200000)⟩, ⟨69, true, (275553/1000000)⟩, ⟨27, true, (113651/500000)⟩, ⟨167, true, (157057/1000000)⟩, ⟨36, true, (59689/500000)⟩, ⟨149, true, (132023/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 63, [2, 15, 13, 43, 18, 82, 57], ⟨269, true, (65041/250000)⟩⟩, ⟨.polynomial 21, [35, 28, 92, 49, 94, 81, 55], ⟨568, true, (53467/250000)⟩⟩, ⟨.polynomial 24, [101, 39, 99, 90, 48, 14, 64], ⟨46, true, (47997/250000)⟩⟩, ⟨.polynomial 64, [74, 28, 18, 78, 19, 75, 60], ⟨479, true, (21977/200000)⟩⟩, ⟨.polynomial 72, [25, 34, 89, 91, 47, 79, 65], ⟨357, true, (33977/200000)⟩⟩, ⟨.polynomial 65, [104, 3, 25, 96, 51, 84, 71], ⟨268, true, (28463/250000)⟩⟩, ⟨.polynomial 66, [20, 84, 87, 19, 61, 47, 63], ⟨689, true, (173853/1000000)⟩⟩, ⟨.polynomial 73, [27, 47, 26, 84, 50, 33, 64], ⟨279, true, (173679/1000000)⟩⟩]
def state64 : List Endpoint := [⟨279, true, (173679/1000000)⟩, ⟨689, true, (173853/1000000)⟩, ⟨268, true, (28463/250000)⟩, ⟨357, true, (33977/200000)⟩, ⟨479, true, (21977/200000)⟩, ⟨46, true, (47997/250000)⟩, ⟨568, true, (53467/250000)⟩, ⟨269, true, (65041/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 26, [12, 102, 95], ⟨25, true, (206651/500000)⟩⟩, ⟨.polynomial 27, [15, 45, 89], ⟨37, true, (189443/500000)⟩⟩, ⟨.polynomial 28, [105, 18, 82], ⟨14, true, (172643/500000)⟩⟩, ⟨.polynomial 29, [8, 102, 50], ⟨48, true, (112489/250000)⟩⟩, ⟨.polynomial 31, [50, 100, 24], ⟨234, true, (392519/1000000)⟩⟩, ⟨.polynomial 68, [51, 12, 91], ⟨239, true, (30501/62500)⟩⟩, ⟨.polynomial 69, [102, 8, 53], ⟨248, true, (18591/50000)⟩⟩, ⟨.polynomial 34, [17, 9, 13], ⟨258, true, (96147/200000)⟩⟩]
def state65 : List Endpoint := [⟨258, true, (96147/200000)⟩, ⟨248, true, (18591/50000)⟩, ⟨239, true, (30501/62500)⟩, ⟨234, true, (392519/1000000)⟩, ⟨48, true, (112489/250000)⟩, ⟨14, true, (172643/500000)⟩, ⟨37, true, (189443/500000)⟩, ⟨25, true, (206651/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨258, true, (96147/200000)⟩, ⟨248, true, (18591/50000)⟩, ⟨239, true, (30501/62500)⟩, ⟨234, true, (392519/1000000)⟩, ⟨48, true, (112489/250000)⟩, ⟨14, true, (172643/500000)⟩, ⟨37, true, (189443/500000)⟩, ⟨25, true, (206651/500000)⟩, ⟨279, true, (173679/1000000)⟩, ⟨689, true, (173853/1000000)⟩, ⟨268, true, (28463/250000)⟩, ⟨357, true, (33977/200000)⟩, ⟨479, true, (21977/200000)⟩, ⟨267, true, (119059/1000000)⟩, ⟨247, true, (48409/250000)⟩, ⟨256, true, (30603/200000)⟩, ⟨69, true, (275553/1000000)⟩, ⟨27, true, (113651/500000)⟩, ⟨167, true, (157057/1000000)⟩, ⟨36, true, (59689/500000)⟩, ⟨149, true, (132023/1000000)⟩, ⟨13, true, (228161/1000000)⟩, ⟨356, true, (158771/1000000)⟩, ⟨346, true, (164667/1000000)⟩, ⟨569, true, (10183/31250)⟩, ⟨139, true, (414359/1000000)⟩, ⟨18, true, (179989/500000)⟩, ⟨347, true, (57357/250000)⟩, ⟨579, true, (129033/1000000)⟩, ⟨157, true, (30491/250000)⟩, ⟨127, true, (267871/1000000)⟩, ⟨467, true, (138779/1000000)⟩, ⟨56, true, (370879/1000000)⟩, ⟨67, true, (41627/250000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (37911/62500)⟩, ⟨37, false, (152849/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4063672551819/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 38, 41, 42, 46, 47, 48, 50, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 76, [69, 8, 28], ⟨259, true, (6183/15625)⟩⟩, ⟨.polynomial 35, [28, 60, 13], ⟨349, true, (432313/1000000)⟩⟩, ⟨.polynomial 36, [13, 61, 30], ⟨359, true, (195959/500000)⟩⟩, ⟨.polynomial 37, [67, 65, 21], ⟨137, true, (343057/1000000)⟩⟩, ⟨.polynomial 39, [58, 35, 22], ⟨146, true, (97209/250000)⟩⟩, ⟨.polynomial 77, [4, 54], ⟨59, true, (145211/1000000)⟩⟩, ⟨.polynomial 41, [9], ⟨123, true, (392519/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [56, 76, 83, 24, 11, 8, 63], ⟨478, true, (92151/500000)⟩⟩]
def state66 : List Endpoint := [⟨478, true, (92151/500000)⟩, ⟨123, true, (392519/1000000)⟩, ⟨59, true, (145211/1000000)⟩, ⟨146, true, (97209/250000)⟩, ⟨137, true, (343057/1000000)⟩, ⟨359, true, (195959/500000)⟩, ⟨349, true, (432313/1000000)⟩, ⟨259, true, (6183/15625)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [57, 77, 84, 25, 83, 8], ⟨578, true, (168701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 31, 41, 28, 83, 34, 62], ⟨169, true, (228979/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 21, 86, 16, 84, 35, 63], ⟨179, true, (127097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [47, 73, 44, 30, 15, 77, 3], ⟨468, true, (41281/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [58, 21, 28, 85, 93, 84, 14], ⟨236, true, (2108/15625)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [59, 22, 29, 86, 91, 69, 68], ⟨456, true, (129893/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [59, 37, 84, 1, 31, 20, 91], ⟨67, true, (20849/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 38, 85, 2, 84, 26, 72], ⟨567, true, (103833/1000000)⟩⟩]
def state67 : List Endpoint := [⟨567, true, (103833/1000000)⟩, ⟨67, true, (20849/125000)⟩, ⟨456, true, (129893/1000000)⟩, ⟨236, true, (2108/15625)⟩, ⟨468, true, (41281/250000)⟩, ⟨179, true, (127097/1000000)⟩, ⟨169, true, (228979/1000000)⟩, ⟨578, true, (168701/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [58, 4, 26, 86, 23, 94, 91], ⟨56, true, (371079/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [59, 5, 27, 87, 97, 22, 43], ⟨16, true, (174141/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [59, 47, 48, 87, 88, 4, 13], ⟨467, true, (2169/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [59, 73, 15, 46, 40, 24], ⟨17, true, (19919/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [60, 74, 16, 47, 13, 91], ⟨127, true, (267943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [61, 75, 17, 48, 86, 79], ⟨157, true, (15247/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [60, 12, 82, 86, 89, 20], ⟨346, true, (10293/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [61, 13, 83, 87, 88, 20], ⟨356, true, (79391/500000)⟩⟩]
def state68 : List Endpoint := [⟨356, true, (79391/500000)⟩, ⟨346, true, (10293/62500)⟩, ⟨157, true, (15247/125000)⟩, ⟨127, true, (267943/1000000)⟩, ⟨17, true, (19919/125000)⟩, ⟨467, true, (2169/15625)⟩, ⟨16, true, (174141/1000000)⟩, ⟨56, true, (371079/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [62, 14, 84, 88, 64, 44], ⟨146, false, (60087/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [0, 43, 6, 79, 91, 88, 86], ⟨378, true, (13597/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 44, 7, 80, 81, 79, 50], ⟨579, true, (1613/12500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [62, 45, 11, 5, 95, 94, 4], ⟨347, true, (229443/1000000)⟩⟩, ⟨.polynomial 43, [105, 8, 82], ⟨14, true, (43169/125000)⟩⟩, ⟨.polynomial 74, [76, 12, 102], ⟨568, false, (6444/15625)⟩⟩, ⟨.polynomial 44, [12, 103, 82], ⟨18, true, (360141/1000000)⟩⟩, ⟨.polynomial 46, [18, 46, 7], ⟨235, true, (446709/1000000)⟩⟩]
def state69 : List Endpoint := [⟨235, true, (446709/1000000)⟩, ⟨18, true, (360141/1000000)⟩, ⟨568, false, (6444/15625)⟩, ⟨14, true, (43169/125000)⟩, ⟨347, true, (229443/1000000)⟩, ⟨579, true, (1613/12500)⟩, ⟨378, true, (13597/100000)⟩, ⟨146, false, (60087/100000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨235, true, (446709/1000000)⟩, ⟨18, true, (360141/1000000)⟩, ⟨568, false, (6444/15625)⟩, ⟨14, true, (43169/125000)⟩, ⟨347, true, (229443/1000000)⟩, ⟨579, true, (1613/12500)⟩, ⟨378, true, (13597/100000)⟩, ⟨157, true, (15247/125000)⟩, ⟨127, true, (267943/1000000)⟩, ⟨467, true, (2169/15625)⟩, ⟨56, true, (371079/1000000)⟩, ⟨567, true, (103833/1000000)⟩, ⟨67, true, (20849/125000)⟩, ⟨456, true, (129893/1000000)⟩, ⟨236, true, (2108/15625)⟩, ⟨468, true, (41281/250000)⟩, ⟨179, true, (127097/1000000)⟩, ⟨169, true, (228979/1000000)⟩, ⟨578, true, (168701/1000000)⟩, ⟨123, true, (392519/1000000)⟩, ⟨59, true, (145211/1000000)⟩, ⟨137, true, (343057/1000000)⟩, ⟨25, true, (206651/500000)⟩, ⟨279, true, (173679/1000000)⟩, ⟨357, true, (33977/200000)⟩, ⟨479, true, (21977/200000)⟩, ⟨267, true, (119059/1000000)⟩, ⟨247, true, (48409/250000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (37911/62500)⟩, ⟨37, false, (152849/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4063672551819/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 39, 40, 43, 44, 45, 46, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 47, [14, 26, 55], ⟨237, true, (346971/1000000)⟩⟩, ⟨.polynomial 70, [63, 9, 8], ⟨125, true, (482919/1000000)⟩⟩, ⟨.polynomial 48, [64, 25, 7], ⟨259, true, (395719/1000000)⟩⟩, ⟨.polynomial 49, [7, 55, 28], ⟨349, true, (54041/125000)⟩⟩, ⟨.polynomial 50, [28, 56, 9], ⟨359, true, (15677/40000)⟩⟩, ⟨.polynomial 51, [62, 58, 22], ⟨139, true, (414979/1000000)⟩⟩, ⟨.polynomial 52, [13, 24, 50], ⟨158, true, (383677/1000000)⟩⟩, ⟨.polynomial 53, [18, 12, 50], ⟨569, true, (325873/1000000)⟩⟩]
def state70 : List Endpoint := [⟨569, true, (325873/1000000)⟩, ⟨158, true, (383677/1000000)⟩, ⟨139, true, (414979/1000000)⟩, ⟨359, true, (15677/40000)⟩, ⟨349, true, (54041/125000)⟩, ⟨259, true, (395719/1000000)⟩, ⟨125, true, (482919/1000000)⟩, ⟨237, true, (346971/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 5, [68, 61, 4, 65, 40], ⟨346, true, (16469/100000)⟩⟩, ⟨.polynomial 6, [67, 62, 4, 66, 41], ⟨356, true, (158783/1000000)⟩⟩, ⟨.polynomial 71, [32, 71, 81, 10, 51], ⟨245, true, (200431/1000000)⟩⟩, ⟨.polynomial 57, [84, 71, 14, 30, 48], ⟨13, true, (45659/200000)⟩⟩, ⟨.polynomial 58, [0, 59, 15, 33, 46], ⟨17, true, (4981/31250)⟩⟩, ⟨.polynomial 10, [73, 59, 7, 64, 46], ⟨149, true, (13211/100000)⟩⟩, ⟨.polynomial 75, [24, 68, 80, 4, 16], ⟨36, true, (29871/250000)⟩⟩, ⟨.polynomial 16, [72, 42, 70, 79, 36, 78, 54], ⟨167, true, (157097/1000000)⟩⟩]
def state71 : List Endpoint := [⟨167, true, (157097/1000000)⟩, ⟨36, true, (29871/250000)⟩, ⟨149, true, (13211/100000)⟩, ⟨17, true, (4981/31250)⟩, ⟨13, true, (45659/200000)⟩, ⟨245, true, (200431/1000000)⟩, ⟨356, true, (158783/1000000)⟩, ⟨346, true, (16469/100000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 59, [38, 37, 78, 4, 85, 35, 49], ⟨27, true, (56909/250000)⟩⟩, ⟨.polynomial 60, [27, 11, 9, 5, 37, 74, 50], ⟨69, true, (137987/500000)⟩⟩, ⟨.polynomial 61, [7, 75, 31, 37, 81, 76, 52], ⟨256, true, (9567/62500)⟩⟩, ⟨.polynomial 62, [8, 40, 69, 38, 81, 79, 52], ⟨247, true, (48433/250000)⟩⟩, ⟨.polynomial 63, [1, 14, 12, 39, 17, 77, 53], ⟨269, true, (52079/200000)⟩⟩, ⟨.polynomial 21, [31, 27, 87, 45, 89, 76, 51], ⟨568, true, (213931/1000000)⟩⟩, ⟨.polynomial 22, [22, 69, 84, 82, 21, 73, 59], ⟨357, true, (6797/40000)⟩⟩, ⟨.polynomial 24, [97, 36, 95, 86, 45, 14, 61], ⟨46, true, (24019/125000)⟩⟩]
def state72 : List Endpoint := [⟨46, true, (24019/125000)⟩, ⟨357, true, (6797/40000)⟩, ⟨568, true, (213931/1000000)⟩, ⟨269, true, (52079/200000)⟩, ⟨247, true, (48433/250000)⟩, ⟨256, true, (9567/62500)⟩, ⟨69, true, (137987/500000)⟩, ⟨27, true, (56909/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 64, [70, 28, 18, 74, 19, 71, 57], ⟨479, true, (109961/1000000)⟩⟩, ⟨.polynomial 65, [99, 3, 25, 91, 47, 79, 66], ⟨268, true, (2279/20000)⟩⟩, ⟨.polynomial 66, [19, 79, 82, 18, 57, 43, 59], ⟨689, true, (173947/1000000)⟩⟩, ⟨.polynomial 73, [27, 43, 25, 79, 46, 32, 60], ⟨279, true, (173803/1000000)⟩⟩, ⟨.polynomial 26, [11, 97, 90], ⟨25, true, (103409/250000)⟩⟩, ⟨.polynomial 27, [14, 41, 84], ⟨37, true, (94819/250000)⟩⟩, ⟨.polynomial 28, [100, 17, 77], ⟨14, true, (21587/62500)⟩⟩, ⟨.polynomial 29, [7, 97, 46], ⟨48, true, (112569/250000)⟩⟩]
def state73 : List Endpoint := [⟨48, true, (112569/250000)⟩, ⟨14, true, (21587/62500)⟩, ⟨37, true, (94819/250000)⟩, ⟨25, true, (103409/250000)⟩, ⟨279, true, (173803/1000000)⟩, ⟨689, true, (173947/1000000)⟩, ⟨268, true, (2279/20000)⟩, ⟨479, true, (109961/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨48, true, (112569/250000)⟩, ⟨14, true, (21587/62500)⟩, ⟨37, true, (94819/250000)⟩, ⟨25, true, (103409/250000)⟩, ⟨279, true, (173803/1000000)⟩, ⟨689, true, (173947/1000000)⟩, ⟨268, true, (2279/20000)⟩, ⟨479, true, (109961/1000000)⟩, ⟨357, true, (6797/40000)⟩, ⟨269, true, (52079/200000)⟩, ⟨247, true, (48433/250000)⟩, ⟨256, true, (9567/62500)⟩, ⟨69, true, (137987/500000)⟩, ⟨27, true, (56909/250000)⟩, ⟨167, true, (157097/1000000)⟩, ⟨36, true, (29871/250000)⟩, ⟨149, true, (13211/100000)⟩, ⟨356, true, (158783/1000000)⟩, ⟨346, true, (16469/100000)⟩, ⟨569, true, (325873/1000000)⟩, ⟨139, true, (414979/1000000)⟩, ⟨18, true, (360141/1000000)⟩, ⟨347, true, (229443/1000000)⟩, ⟨579, true, (1613/12500)⟩, ⟨157, true, (15247/125000)⟩, ⟨127, true, (267943/1000000)⟩, ⟨467, true, (2169/15625)⟩, ⟨56, true, (371079/1000000)⟩, ⟨67, true, (20849/125000)⟩, ⟨236, true, (2108/15625)⟩, ⟨468, true, (41281/250000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (37911/62500)⟩, ⟨37, false, (152849/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4063672551819/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 26, 33, 36, 37, 39, 40, 41, 42, 44, 46, 47, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 31, [29, 62, 18], ⟨234, true, (196301/500000)⟩⟩, ⟨.polynomial 68, [30, 10, 55], ⟨239, true, (488307/1000000)⟩⟩, ⟨.polynomial 69, [64, 8, 32], ⟨248, true, (186037/500000)⟩⟩, ⟨.polynomial 35, [25, 56, 10], ⟨349, true, (108101/250000)⟩⟩, ⟨.polynomial 36, [12, 57, 27], ⟨359, true, (78393/200000)⟩⟩, ⟨.polynomial 37, [61, 60, 19], ⟨137, true, (343097/1000000)⟩⟩, ⟨.polynomial 39, [54, 32, 20], ⟨146, true, (388913/1000000)⟩⟩, ⟨.polynomial 41, [6], ⟨123, true, (196301/500000)⟩⟩]
def state74 : List Endpoint := [⟨123, true, (196301/500000)⟩, ⟨146, true, (388913/1000000)⟩, ⟨137, true, (343097/1000000)⟩, ⟨359, true, (78393/200000)⟩, ⟨349, true, (108101/250000)⟩, ⟨248, true, (186037/500000)⟩, ⟨239, true, (488307/1000000)⟩, ⟨234, true, (196301/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [52, 69, 76, 21, 8, 5, 58], ⟨478, true, (2881/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 26, 36, 24, 75, 29, 56], ⟨169, true, (45863/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [43, 65, 38, 25, 10, 68, 1], ⟨468, true, (41301/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [53, 16, 23, 76, 84, 75, 9], ⟨236, true, (134943/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [54, 17, 24, 77, 82, 62, 61], ⟨456, true, (129913/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [54, 31, 75, 1, 26, 15, 82], ⟨67, true, (33387/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [55, 32, 76, 2, 75, 22, 65], ⟨567, true, (103839/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [54, 4, 21, 77, 87, 16, 36], ⟨16, true, (174219/1000000)⟩⟩]
def state75 : List Endpoint := [⟨16, true, (174219/1000000)⟩, ⟨567, true, (103839/1000000)⟩, ⟨67, true, (33387/200000)⟩, ⟨456, true, (129913/1000000)⟩, ⟨236, true, (134943/1000000)⟩, ⟨468, true, (41301/250000)⟩, ⟨169, true, (45863/200000)⟩, ⟨478, true, (2881/15625)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨16, true, (174219/1000000)⟩, ⟨567, true, (103839/1000000)⟩, ⟨67, true, (33387/200000)⟩, ⟨456, true, (129913/1000000)⟩, ⟨236, true, (134943/1000000)⟩, ⟨468, true, (41301/250000)⟩, ⟨169, true, (45863/200000)⟩, ⟨123, true, (196301/500000)⟩, ⟨146, true, (388913/1000000)⟩, ⟨137, true, (343097/1000000)⟩, ⟨359, true, (78393/200000)⟩, ⟨349, true, (108101/250000)⟩, ⟨25, true, (103409/250000)⟩, ⟨279, true, (173803/1000000)⟩, ⟨479, true, (109961/1000000)⟩, ⟨247, true, (48433/250000)⟩, ⟨256, true, (9567/62500)⟩, ⟨167, true, (157097/1000000)⟩, ⟨149, true, (13211/100000)⟩, ⟨569, true, (325873/1000000)⟩, ⟨347, true, (229443/1000000)⟩, ⟨157, true, (15247/125000)⟩, ⟨127, true, (267943/1000000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (37911/62500)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (39910973078589/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2571052553/3150050000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 19, 20, 23, 26, 27, 30, 32, 35, 38, 40, 41, 47, 48, 50, 51, 52, 53, 54, 56, 57, 59, 61, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83, 86, 87, 89] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [29, 21, 22, 47, 48, 3, 8], ⟨467, true, (27767/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [29, 37, 10, 21, 44, 39], ⟨157, true, (60991/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [28, 8, 42, 44, 47, 13], ⟨346, true, (164701/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [29, 9, 43, 45, 46, 13], ⟨356, true, (39697/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [30, 10, 44, 46, 32, 22], ⟨146, false, (600857/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 22, 4, 41, 42, 40, 24], ⟨579, true, (129043/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [30, 23, 7, 4, 52, 51, 3], ⟨347, true, (57363/250000)⟩⟩, ⟨.polynomial 44, [7, 57, 41], ⟨18, true, (360219/1000000)⟩⟩]
def state76 : List Endpoint := [⟨18, true, (360219/1000000)⟩, ⟨347, true, (57363/250000)⟩, ⟨579, true, (129043/1000000)⟩, ⟨146, false, (600857/1000000)⟩, ⟨356, true, (39697/250000)⟩, ⟨346, true, (164701/1000000)⟩, ⟨157, true, (60991/500000)⟩, ⟨467, true, (27767/200000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 46, [12, 24, 4], ⟨235, true, (446803/1000000)⟩⟩, ⟨.polynomial 48, [56, 22, 3], ⟨259, true, (197923/500000)⟩⟩, ⟨.polynomial 49, [3, 49, 24], ⟨349, true, (432413/1000000)⟩⟩, ⟨.polynomial 51, [53, 51, 17], ⟨139, true, (83063/200000)⟩⟩, ⟨.polynomial 53, [13, 6, 45], ⟨569, true, (162941/500000)⟩⟩, ⟨.polynomial 5, [58, 53, 2, 55, 39], ⟨346, true, (164703/1000000)⟩⟩, ⟨.polynomial 71, [26, 60, 66, 5, 46], ⟨245, true, (50127/250000)⟩⟩, ⟨.polynomial 16, [57, 30, 56, 64, 24, 63, 46], ⟨167, true, (39279/250000)⟩⟩]
def state77 : List Endpoint := [⟨167, true, (39279/250000)⟩, ⟨245, true, (50127/250000)⟩, ⟨346, true, (164703/1000000)⟩, ⟨569, true, (162941/500000)⟩, ⟨139, true, (83063/200000)⟩, ⟨349, true, (432413/1000000)⟩, ⟨259, true, (197923/500000)⟩, ⟨235, true, (446803/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨167, true, (39279/250000)⟩, ⟨245, true, (50127/250000)⟩, ⟨346, true, (164703/1000000)⟩, ⟨569, true, (162941/500000)⟩, ⟨139, true, (83063/200000)⟩, ⟨259, true, (197923/500000)⟩, ⟨18, true, (360219/1000000)⟩, ⟨347, true, (57363/250000)⟩, ⟨567, true, (103839/1000000)⟩, ⟨67, true, (33387/200000)⟩, ⟨456, true, (129913/1000000)⟩, ⟨236, true, (134943/1000000)⟩, ⟨468, true, (41301/250000)⟩, ⟨123, true, (196301/500000)⟩, ⟨25, true, (103409/250000)⟩, ⟨38, true, (6229/62500)⟩, ⟨358, true, (2259/20000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (289087/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 6, 8, 9, 17, 18, 19, 20, 21, 23, 28, 39, 41, 43, 44, 46, 48, 52, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 69, 70] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 61, [1, 24, 10, 13, 29, 25, 18], ⟨256, true, (76551/500000)⟩⟩, ⟨.polynomial 63, [0, 5, 4, 14, 6, 25, 18], ⟨269, true, (65129/250000)⟩⟩, ⟨.polynomial 24, [36, 12, 35, 31, 16, 4, 21], ⟨46, true, (38447/200000)⟩⟩, ⟨.polynomial 79, [19, 12, 35, 26, 18, 11, 23], ⟨678, true, (26739/250000)⟩⟩, ⟨.polynomial 29, [1, 35, 16], ⟨48, true, (450439/1000000)⟩⟩, ⟨.polynomial 80, [14, 36, 1], ⟨78, true, (366891/1000000)⟩⟩, ⟨.polynomial 31, [17, 35, 8], ⟨234, true, (196323/500000)⟩⟩, ⟨.polynomial 68, [18, 5, 29], ⟨239, true, (488459/1000000)⟩⟩]
def state78 : List Endpoint := [⟨239, true, (488459/1000000)⟩, ⟨234, true, (196323/500000)⟩, ⟨78, true, (366891/1000000)⟩, ⟨48, true, (450439/1000000)⟩, ⟨678, true, (26739/250000)⟩, ⟨46, true, (38447/200000)⟩, ⟨269, true, (65129/250000)⟩, ⟨256, true, (76551/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 37, [32, 31, 8], ⟨137, true, (85779/250000)⟩⟩, ⟨.polynomial 41, [2], ⟨123, true, (196323/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [28, 31, 1, 17, 0, 40], ⟨127, true, (53599/200000)⟩⟩]
def state79 : List Endpoint := [⟨127, true, (53599/200000)⟩, ⟨123, true, (196323/500000)⟩, ⟨137, true, (85779/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-450439/1000000),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-360219/1000000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-488459/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-83063/200000),[])]
def factor6 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-162941/500000),[])]
def factor7 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-366891/1000000),[])]
def factor9 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-53599/200000),[])]
def factor10 : Polynomial := [(1,[5]),(-1,[3])]
def factor11 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (450439/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((450439/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (360219/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((360219/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (488459/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((488459/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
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
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (83063/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((83063/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (162941/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((162941/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (366891/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((366891/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (53599/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((53599/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(129069/250000)), ((31/251),(97009/250000)), ((152991/250000),(220/251)), ((578283/1000000),(220/251)), ((578283/1000000),(220/251)), ((578283/1000000),(220/251)), ((89223/200000),(13869/20000)), ((43301/200000),(2899/6250)), ((159431/500000),(677741/1000000)), ((122599/250000),(156699/200000)), ((386373/500000),1), ((31/251),(53257/125000)), ((31/251),(460561/1000000)), ((23383/31250),1)]

def box0 : Box := [((31/251),(129069/250000)), ((31/251),(97009/250000)), ((152991/250000),(220/251)), ((578283/1000000),(220/251)), ((289087/500000),(220/251)), ((289087/500000),(220/251)), ((89223/200000),(13869/20000)), ((43301/200000),(2899/6250)), ((63671/200000),(677789/1000000)), ((487173/1000000),(156699/200000)), ((386373/500000),1), ((31/251),(53257/125000)), ((31/251),(460561/1000000)), ((374091/500000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(53257/125000)⟩, ⟨1,0,false,(129069/250000)⟩, ⟨2,1,false,(97009/250000)⟩, ⟨2,2,true,(152991/250000)⟩, ⟨3,10,true,(386373/500000)⟩, ⟨4,3,true,(578283/1000000)⟩, ⟨5,13,true,(374091/500000)⟩, ⟨6,12,false,(460561/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨7,8,false,(677741/1000000)⟩, ⟨8,9,true,(122599/250000)⟩, ⟨9,8,true,(159431/500000)⟩, ⟨10,5,true,(578283/1000000)⟩, ⟨11,4,true,(578283/1000000)⟩, ⟨5,13,true,(23383/31250)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hCPS hHPR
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
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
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
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  exact coordinate_bounds p hbox hs hstate79


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (1,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (3,6,9) false, Bracket.fact (1,6,8) true] ++ base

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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (3,6,9) false :: Bracket.fact (1,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((406984229863/12550000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-4453277534489/31375000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-276014451827/2510000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-72193241/25000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((35251909/630010000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-117597832537/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-2034052304141/15687500000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-407685573/6250000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-113840240627/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5208398763/1568750000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((2262620966887/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (1,8,7) false) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) false hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (3,1,8)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
          [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((4712855763437/7843750000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (1,8,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((159627723787513/251000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (9,3,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨149, false, (421717/1000000)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (12854827029/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12854827029/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (41718096621/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (10043375240129/15687500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (83568212212487/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (227065179/630010000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨245, true, (2895422971/15750250000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (16186719453/125000000000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (25213774707703/62750000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (11319620023/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (421717/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((421717/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (159627723787513/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((159627723787513/251000000000000))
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
    cap_seed hs (3,4,9) true (12854827029/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((12854827029/15750250000))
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
    cap_seed hs (2,5,1) true (12854827029/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((12854827029/15750250000))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,3,7) true (41718096621/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((41718096621/63001000000))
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
    cap_seed hs (0,2,5) true (10043375240129/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((10043375240129/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,9) true (83568212212487/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-83568212212487/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (2,4,9) true (227065179/630010000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-227065179/630010000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (578283/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-578283/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (2895422971/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-2895422971/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,1) true (16186719453/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-16186719453/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (25213774707703/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-25213774707703/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (11319620023/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-11319620023/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (-1,[137, 245]), (1,[347, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨2,0,3,4,5⟩
def clause : Clause := [[(-1,[23, 245]), (1,[24, 235]), (-1,[25, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 40, 26], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [80, 67, 78, 72, 16], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [75, 64, 73, 70, 13], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [82, 46, 76, 60, 11], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 4, [52, 43, 50, 48, 8], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 5, [52, 40, 50, 46, 6], ⟨346, true, (150173/1000000)⟩⟩, ⟨.polynomial 6, [50, 41, 48, 47, 7], ⟨356, true, (28457/200000)⟩⟩, ⟨.polynomial 7, [80, 57, 74, 68, 23], ⟨357, true, (141341/1000000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (141341/1000000)⟩, ⟨356, true, (28457/200000)⟩, ⟨346, true, (150173/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨347, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [68, 34, 62, 48, 12], ⟨127, true, (39563/200000)⟩⟩, ⟨.polynomial 9, [53, 35, 49, 41, 13], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 10, [57, 33, 48, 42, 12], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [83, 37, 80, 51, 10], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 12, [2, 91, 52, 89, 4, 88, 14], ⟨27, true, (11579/100000)⟩⟩, ⟨.polynomial 13, [68, 85, 43, 92, 63, 87, 28], ⟨247, true, (55509/500000)⟩⟩, ⟨.polynomial 14, [68, 76, 41, 12, 67, 79, 26], ⟨126, true, (144133/1000000)⟩⟩, ⟨.polynomial 15, [34, 93, 77, 69, 80, 68, 21], ⟨16, true, (73059/500000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (73059/500000)⟩, ⟨126, true, (144133/1000000)⟩, ⟨247, true, (55509/500000)⟩, ⟨27, true, (11579/100000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (39563/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [57, 2, 53, 70, 56, 69, 25], ⟨167, true, (34111/250000)⟩⟩, ⟨.polynomial 17, [58, 68, 52, 71, 55, 70, 26], ⟨169, true, (171587/1000000)⟩⟩, ⟨.polynomial 18, [65, 68, 44, 79, 58, 73, 23], ⟨347, true, (10857/62500)⟩⟩, ⟨.polynomial 19, [89, 68, 48, 94, 85, 72, 31], ⟨256, true, (131659/1000000)⟩⟩, ⟨.polynomial 20, [94, 70, 68, 7, 90, 78, 35], ⟨247, true, (147759/1000000)⟩⟩, ⟨.polynomial 21, [89, 55, 83, 13, 87, 58, 35], ⟨568, true, (156503/1000000)⟩⟩, ⟨.polynomial 22, [83, 48, 72, 69, 80, 54, 29], ⟨357, true, (142553/1000000)⟩⟩, ⟨.polynomial 23, [81, 12, 56, 77, 79, 49, 27], ⟨279, true, (25383/200000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (25383/200000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨568, true, (156503/1000000)⟩, ⟨247, true, (147759/1000000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨347, true, (10857/62500)⟩, ⟨169, true, (171587/1000000)⟩, ⟨167, true, (34111/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [103, 55, 97, 77, 101, 18, 32], ⟨46, true, (152843/1000000)⟩⟩, ⟨.polynomial 25, [73, 8, 57, 62, 72, 47, 27], ⟨467, true, (105967/1000000)⟩⟩, ⟨.polynomial 26, [13, 93, 76], ⟨25, true, (30179/100000)⟩⟩, ⟨.polynomial 27, [24, 90, 64], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 28, [97, 16, 54], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 29, [4, 91, 54], ⟨48, true, (338843/1000000)⟩⟩, ⟨.polynomial 30, [14, 92, 49], ⟨18, true, (166059/500000)⟩⟩, ⟨.polynomial 31, [90, 84, 25], ⟨234, true, (336173/1000000)⟩⟩]
def state3 : List Endpoint := [⟨234, true, (336173/1000000)⟩, ⟨18, true, (166059/500000)⟩, ⟨48, true, (338843/1000000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨25, true, (30179/100000)⟩, ⟨467, true, (105967/1000000)⟩, ⟨46, true, (152843/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [91, 12, 25], ⟨235, true, (11467/31250)⟩⟩, ⟨.polynomial 33, [12, 9, 57], ⟨249, true, (183837/500000)⟩⟩, ⟨.polynomial 34, [14, 83, 12], ⟨258, true, (190581/500000)⟩⟩, ⟨.polynomial 35, [85, 11, 55], ⟨259, true, (62583/200000)⟩⟩, ⟨.polynomial 36, [17, 69, 60], ⟨349, true, (11241/31250)⟩⟩, ⟨.polynomial 37, [14, 70, 57], ⟨359, true, (328553/1000000)⟩⟩, ⟨.polynomial 38, [79, 75, 21], ⟨137, true, (80611/250000)⟩⟩, ⟨.polynomial 39, [80, 74, 21], ⟨139, true, (357587/1000000)⟩⟩]
def state4 : List Endpoint := [⟨139, true, (357587/1000000)⟩, ⟨137, true, (80611/250000)⟩, ⟨359, true, (328553/1000000)⟩, ⟨349, true, (11241/31250)⟩, ⟨259, true, (62583/200000)⟩, ⟨258, true, (190581/500000)⟩, ⟨249, true, (183837/500000)⟩, ⟨235, true, (11467/31250)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨139, true, (357587/1000000)⟩, ⟨137, true, (80611/250000)⟩, ⟨359, true, (328553/1000000)⟩, ⟨349, true, (11241/31250)⟩, ⟨259, true, (62583/200000)⟩, ⟨258, true, (190581/500000)⟩, ⟨249, true, (183837/500000)⟩, ⟨235, true, (11467/31250)⟩, ⟨234, true, (336173/1000000)⟩, ⟨18, true, (166059/500000)⟩, ⟨48, true, (338843/1000000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨25, true, (30179/100000)⟩, ⟨467, true, (105967/1000000)⟩, ⟨46, true, (152843/1000000)⟩, ⟨279, true, (25383/200000)⟩, ⟨247, true, (147759/1000000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨167, true, (34111/250000)⟩, ⟨126, true, (144133/1000000)⟩, ⟨27, true, (11579/100000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (39563/200000)⟩, ⟨356, true, (28457/200000)⟩, ⟨346, true, (150173/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨149, false, (421717/1000000)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (12854827029/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12854827029/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (10043375240129/15687500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨245, true, (2895422971/15750250000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 23, 25, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 61, 63, 64, 66, 68, 69, 70, 72, 73, 75, 76, 77, 79, 81, 84, 86, 87, 88, 89, 90, 92, 93, 94, 95, 97, 102, 103, 104, 106, 107, 108, 109, 110, 113, 115, 116, 119] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [53, 14, 19], ⟨146, true, (335411/1000000)⟩⟩, ⟨.polynomial 41, [5, 47], ⟨59, true, (58543/500000)⟩⟩, ⟨.polynomial 42, [10], ⟨123, true, (336173/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [49, 72, 82, 24, 89, 48], ⟨37, false, (30417/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [50, 73, 83, 25, 87, 11], ⟨357, true, (38529/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [51, 74, 84, 26, 15, 75, 60], ⟨478, true, (155731/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [52, 75, 85, 27, 84, 11], ⟨578, true, (156181/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 33, 87, 37, 84, 7, 58], ⟨169, true, (177221/1000000)⟩⟩]
def state5 : List Endpoint := [⟨169, true, (177221/1000000)⟩, ⟨578, true, (156181/1000000)⟩, ⟨478, true, (155731/1000000)⟩, ⟨357, true, (38529/250000)⟩, ⟨37, false, (30417/50000)⟩, ⟨123, true, (336173/1000000)⟩, ⟨59, true, (58543/500000)⟩, ⟨146, true, (335411/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 3, 87, 20, 85, 8, 59], ⟨179, true, (121073/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [5, 70, 85, 39, 91, 76, 65], ⟨456, true, (63049/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [6, 71, 86, 40, 20, 75, 4], ⟨468, true, (141229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [7, 72, 87, 41, 89, 39, 4], ⟨568, true, (104557/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [56, 65, 34, 93, 96, 83, 32], ⟨267, true, (19863/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [56, 2, 88, 28, 99, 21, 87], ⟨236, true, (123033/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [56, 2, 89, 94, 56], ⟨56, false, (574381/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 42, 86, 1, 28, 98, 97], ⟨56, true, (342663/1000000)⟩⟩]
def state6 : List Endpoint := [⟨56, true, (342663/1000000)⟩, ⟨56, false, (574381/1000000)⟩, ⟨236, true, (123033/1000000)⟩, ⟨267, true, (19863/200000)⟩, ⟨568, true, (104557/500000)⟩, ⟨468, true, (141229/1000000)⟩, ⟨456, true, (63049/500000)⟩, ⟨179, true, (121073/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 43, 87, 2, 37, 28, 97], ⟨67, true, (125837/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [54, 6, 85, 88, 102, 28, 26], ⟨16, true, (154293/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [55, 7, 86, 89, 87, 74, 11], ⟨567, true, (50951/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [55, 43, 44, 88, 27, 86, 85], ⟨347, true, (217943/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [56, 44, 45, 89, 91, 10, 19], ⟨467, true, (32161/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [56, 74, 22, 1, 18, 93], ⟨127, true, (248407/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [57, 75, 23, 2, 86, 79], ⟨157, true, (119071/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [56, 0, 24, 18, 109, 36, 108], ⟨27, true, (169809/1000000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (169809/1000000)⟩, ⟨157, true, (119071/1000000)⟩, ⟨127, true, (248407/1000000)⟩, ⟨467, true, (32161/250000)⟩, ⟨347, true, (217943/1000000)⟩, ⟨567, true, (50951/500000)⟩, ⟨16, true, (154293/1000000)⟩, ⟨67, true, (125837/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [56, 16, 83, 87, 90, 27], ⟨346, true, (19261/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [57, 17, 84, 88, 89, 27], ⟨356, true, (37383/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [58, 18, 85, 89, 61, 49], ⟨146, false, (603631/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,9, true⟩, [59, 19, 86, 90, 61, 58], ⟨469, false, (319567/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [60, 20, 87, 91, 61, 79], ⟨156, false, (151637/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 48, 8, 82, 83, 80, 79], ⟨579, true, (15207/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 77, 82, 9, 41, 12, 107], ⟨17, true, (65209/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 50, 12, 8, 98, 97, 6], ⟨347, true, (112677/500000)⟩⟩]
def state8 : List Endpoint := [⟨347, true, (112677/500000)⟩, ⟨17, true, (65209/500000)⟩, ⟨579, true, (15207/125000)⟩, ⟨156, false, (151637/250000)⟩, ⟨469, false, (319567/500000)⟩, ⟨146, false, (603631/1000000)⟩, ⟨356, true, (37383/250000)⟩, ⟨346, true, (19261/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨347, true, (112677/500000)⟩, ⟨17, true, (65209/500000)⟩, ⟨579, true, (15207/125000)⟩, ⟨156, false, (151637/250000)⟩, ⟨356, true, (37383/250000)⟩, ⟨346, true, (19261/125000)⟩, ⟨27, true, (169809/1000000)⟩, ⟨157, true, (119071/1000000)⟩, ⟨127, true, (248407/1000000)⟩, ⟨467, true, (32161/250000)⟩, ⟨567, true, (50951/500000)⟩, ⟨16, true, (154293/1000000)⟩, ⟨67, true, (125837/1000000)⟩, ⟨56, true, (342663/1000000)⟩, ⟨56, false, (574381/1000000)⟩, ⟨236, true, (123033/1000000)⟩, ⟨267, true, (19863/200000)⟩, ⟨568, true, (104557/500000)⟩, ⟨468, true, (141229/1000000)⟩, ⟨456, true, (63049/500000)⟩, ⟨179, true, (121073/1000000)⟩, ⟨169, true, (177221/1000000)⟩, ⟨578, true, (156181/1000000)⟩, ⟨357, true, (38529/250000)⟩, ⟨37, false, (30417/50000)⟩, ⟨123, true, (336173/1000000)⟩, ⟨59, true, (58543/500000)⟩, ⟨137, true, (80611/250000)⟩, ⟨249, true, (183837/500000)⟩, ⟨279, true, (25383/200000)⟩, ⟨247, true, (147759/1000000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12854827029/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (10043375240129/15687500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨245, true, (2895422971/15750250000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 33, 38, 48, 49, 50, 60, 61, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106, 107, 109, 110, 111, 113, 114, 115, 117, 118] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [6, 74, 66], ⟨25, true, (355809/1000000)⟩⟩, ⟨.polynomial 44, [76, 2, 52], ⟨14, true, (158209/500000)⟩⟩, ⟨.polynomial 45, [13, 73, 50], ⟨18, true, (340293/1000000)⟩⟩, ⟨.polynomial 46, [18, 70, 8], ⟨234, true, (370121/1000000)⟩⟩, ⟨.polynomial 47, [19, 35, 8], ⟨235, true, (6316/15625)⟩⟩, ⟨.polynomial 48, [20, 21, 64], ⟨237, true, (78837/250000)⟩⟩, ⟨.polynomial 49, [72, 35, 8], ⟨259, true, (341571/1000000)⟩⟩, ⟨.polynomial 50, [7, 63, 57], ⟨349, true, (205677/500000)⟩⟩]
def state9 : List Endpoint := [⟨349, true, (205677/500000)⟩, ⟨259, true, (341571/1000000)⟩, ⟨237, true, (78837/250000)⟩, ⟨235, true, (6316/15625)⟩, ⟨234, true, (370121/1000000)⟩, ⟨18, true, (340293/1000000)⟩, ⟨14, true, (158209/500000)⟩, ⟨25, true, (355809/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [31, 64, 10], ⟨359, true, (92193/250000)⟩⟩, ⟨.polynomial 52, [70, 66, 30], ⟨139, true, (363221/1000000)⟩⟩, ⟨.polynomial 53, [17, 32, 57], ⟨158, true, (92063/250000)⟩⟩, ⟨.polynomial 54, [21, 13, 57], ⟨569, true, (158279/500000)⟩⟩, ⟨.polynomial 2, [89, 83, 45, 25, 55], ⟨36, true, (27909/250000)⟩⟩, ⟨.polynomial 55, [86, 85, 39, 10, 55], ⟨15, true, (59547/500000)⟩⟩, ⟨.polynomial 56, [93, 83, 13, 10, 54], ⟨24, true, (197597/1000000)⟩⟩, ⟨.polynomial 3, [94, 47, 92, 85, 55], ⟨38, true, (6229/62500)⟩⟩]
def state10 : List Endpoint := [⟨38, true, (6229/62500)⟩, ⟨24, true, (197597/1000000)⟩, ⟨15, true, (59547/500000)⟩, ⟨36, true, (27909/250000)⟩, ⟨569, true, (158279/500000)⟩, ⟨158, true, (92063/250000)⟩, ⟨139, true, (363221/1000000)⟩, ⟨359, true, (92193/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [80, 73, 8, 77, 50], ⟨346, true, (4041/25000)⟩⟩, ⟨.polynomial 6, [79, 74, 8, 78, 51], ⟨356, true, (155413/1000000)⟩⟩, ⟨.polynomial 57, [95, 67, 4, 9, 53], ⟨59, true, (123743/1000000)⟩⟩, ⟨.polynomial 58, [97, 83, 17, 44, 58], ⟨13, true, (48749/250000)⟩⟩, ⟨.polynomial 59, [0, 71, 18, 47, 56], ⟨17, true, (137093/1000000)⟩⟩, ⟨.polynomial 10, [85, 70, 11, 76, 56], ⟨149, true, (124817/1000000)⟩⟩, ⟨.polynomial 15, [70, 7, 93, 90, 19, 89, 60], ⟨16, true, (157281/1000000)⟩⟩, ⟨.polynomial 16, [84, 53, 82, 91, 50, 90, 64], ⟨167, true, (147743/1000000)⟩⟩]
def state11 : List Endpoint := [⟨167, true, (147743/1000000)⟩, ⟨16, true, (157281/1000000)⟩, ⟨149, true, (124817/1000000)⟩, ⟨17, true, (137093/1000000)⟩, ⟨13, true, (48749/250000)⟩, ⟨59, true, (123743/1000000)⟩, ⟨356, true, (155413/1000000)⟩, ⟨346, true, (4041/25000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 17, [85, 52, 81, 92, 14, 91, 65], ⟨169, true, (92239/500000)⟩⟩, ⟨.polynomial 60, [24, 52, 91, 5, 99, 50, 60], ⟨27, true, (93627/500000)⟩⟩, ⟨.polynomial 61, [39, 16, 14, 6, 7, 87, 61], ⟨69, true, (45111/200000)⟩⟩, ⟨.polynomial 62, [96, 88, 46, 52, 94, 89, 63], ⟨256, true, (70753/500000)⟩⟩, ⟨.polynomial 63, [97, 55, 82, 53, 94, 92, 63], ⟨247, true, (88467/500000)⟩⟩, ⟨.polynomial 64, [1, 19, 17, 54, 22, 90, 64], ⟨269, true, (27037/125000)⟩⟩, ⟨.polynomial 22, [25, 81, 96, 94, 24, 85, 69], ⟨357, true, (160961/1000000)⟩⟩, ⟨.polynomial 24, [110, 50, 108, 98, 30, 14, 71], ⟨46, true, (44417/250000)⟩⟩]
def state12 : List Endpoint := [⟨46, true, (44417/250000)⟩, ⟨357, true, (160961/1000000)⟩, ⟨269, true, (27037/125000)⟩, ⟨247, true, (88467/500000)⟩, ⟨256, true, (70753/500000)⟩, ⟨69, true, (45111/200000)⟩, ⟨27, true, (93627/500000)⟩, ⟨169, true, (92239/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [81, 32, 22, 86, 23, 83, 67], ⟨479, true, (50789/500000)⟩⟩, ⟨.polynomial 66, [112, 50, 28, 104, 32, 91, 77], ⟨268, true, (10283/100000)⟩⟩, ⟨.polynomial 67, [23, 91, 94, 22, 66, 9, 69], ⟨689, true, (16361/100000)⟩⟩, ⟨.polynomial 68, [31, 55, 103, 91, 60, 2, 71], ⟨279, true, (151443/1000000)⟩⟩, ⟨.polynomial 26, [10, 110, 102], ⟨25, true, (186627/500000)⟩⟩, ⟨.polynomial 27, [24, 49, 96], ⟨37, true, (330473/1000000)⟩⟩, ⟨.polynomial 28, [113, 17, 89], ⟨14, true, (323093/1000000)⟩⟩, ⟨.polynomial 29, [7, 110, 57], ⟨48, true, (411897/1000000)⟩⟩]
def state13 : List Endpoint := [⟨48, true, (411897/1000000)⟩, ⟨14, true, (323093/1000000)⟩, ⟨37, true, (330473/1000000)⟩, ⟨25, true, (186627/500000)⟩, ⟨279, true, (151443/1000000)⟩, ⟨689, true, (16361/100000)⟩, ⟨268, true, (10283/100000)⟩, ⟨479, true, (50789/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨48, true, (411897/1000000)⟩, ⟨14, true, (323093/1000000)⟩, ⟨37, true, (330473/1000000)⟩, ⟨25, true, (186627/500000)⟩, ⟨279, true, (151443/1000000)⟩, ⟨689, true, (16361/100000)⟩, ⟨268, true, (10283/100000)⟩, ⟨479, true, (50789/500000)⟩, ⟨357, true, (160961/1000000)⟩, ⟨269, true, (27037/125000)⟩, ⟨247, true, (88467/500000)⟩, ⟨256, true, (70753/500000)⟩, ⟨69, true, (45111/200000)⟩, ⟨27, true, (93627/500000)⟩, ⟨169, true, (92239/500000)⟩, ⟨167, true, (147743/1000000)⟩, ⟨16, true, (157281/1000000)⟩, ⟨149, true, (124817/1000000)⟩, ⟨13, true, (48749/250000)⟩, ⟨356, true, (155413/1000000)⟩, ⟨346, true, (4041/25000)⟩, ⟨38, true, (6229/62500)⟩, ⟨36, true, (27909/250000)⟩, ⟨569, true, (158279/500000)⟩, ⟨347, true, (112677/500000)⟩, ⟨579, true, (15207/125000)⟩, ⟨156, false, (151637/250000)⟩, ⟨157, true, (119071/1000000)⟩, ⟨127, true, (248407/1000000)⟩, ⟨467, true, (32161/250000)⟩, ⟨67, true, (125837/1000000)⟩, ⟨56, true, (342663/1000000)⟩, ⟨56, false, (574381/1000000)⟩, ⟨236, true, (123033/1000000)⟩, ⟨568, true, (104557/500000)⟩, ⟨468, true, (141229/1000000)⟩, ⟨37, false, (30417/50000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12854827029/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (10043375240129/15687500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 27, 28, 40, 42, 43, 47, 48, 49, 52, 53, 54, 55, 57, 58, 64, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 30, [16, 73, 52], ⟨18, true, (343281/1000000)⟩⟩, ⟨.polynomial 31, [34, 71, 21], ⟨234, true, (377673/1000000)⟩⟩, ⟨.polynomial 32, [35, 13, 21], ⟨235, true, (26247/62500)⟩⟩, ⟨.polynomial 69, [36, 12, 63], ⟨239, true, (432329/1000000)⟩⟩, ⟨.polynomial 70, [74, 10, 39], ⟨248, true, (337059/1000000)⟩⟩, ⟨.polynomial 34, [16, 11, 39], ⟨258, true, (9069/20000)⟩⟩, ⟨.polynomial 36, [30, 65, 13], ⟨349, true, (104983/250000)⟩⟩, ⟨.polynomial 37, [15, 66, 32], ⟨359, true, (375617/1000000)⟩⟩]
def state14 : List Endpoint := [⟨359, true, (375617/1000000)⟩, ⟨349, true, (104983/250000)⟩, ⟨258, true, (9069/20000)⟩, ⟨248, true, (337059/1000000)⟩, ⟨239, true, (432329/1000000)⟩, ⟨235, true, (26247/62500)⟩, ⟨234, true, (377673/1000000)⟩, ⟨18, true, (343281/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 38, [72, 70, 23], ⟨137, true, (333743/1000000)⟩⟩, ⟨.polynomial 39, [73, 69, 23], ⟨139, true, (185239/500000)⟩⟩, ⟨.polynomial 40, [64, 39, 25], ⟨146, true, (369387/1000000)⟩⟩, ⟨.polynomial 71, [34, 43], ⟨59, true, (138821/1000000)⟩⟩, ⟨.polynomial 42, [10], ⟨123, true, (377673/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [62, 82, 89, 26, 92, 10], ⟨357, true, (20227/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [63, 83, 90, 27, 14, 9, 70], ⟨478, true, (174777/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [64, 84, 91, 28, 90, 9], ⟨578, true, (83341/500000)⟩⟩]
def state15 : List Endpoint := [⟨578, true, (83341/500000)⟩, ⟨478, true, (174777/1000000)⟩, ⟨357, true, (20227/125000)⟩, ⟨123, true, (377673/1000000)⟩, ⟨59, true, (138821/1000000)⟩, ⟨146, true, (369387/1000000)⟩, ⟨139, true, (185239/500000)⟩, ⟨137, true, (333743/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 35, 47, 38, 90, 6, 69], ⟨169, true, (201479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 3, 93, 19, 91, 7, 70], ⟨179, true, (122441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [54, 80, 48, 40, 96, 86, 75], ⟨456, true, (25549/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [55, 81, 49, 41, 19, 85, 4], ⟨468, true, (78379/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [56, 82, 50, 42, 95, 57, 4], ⟨568, true, (105819/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [67, 26, 33, 94, 102, 93, 17], ⟨236, true, (32251/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [67, 42, 92, 0, 25, 101, 100], ⟨56, true, (180281/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [68, 43, 93, 1, 36, 25, 100], ⟨67, true, (74773/500000)⟩⟩]
def state16 : List Endpoint := [⟨67, true, (74773/500000)⟩, ⟨56, true, (180281/500000)⟩, ⟨236, true, (32251/250000)⟩, ⟨568, true, (105819/500000)⟩, ⟨468, true, (78379/500000)⟩, ⟨456, true, (25549/200000)⟩, ⟨179, true, (122441/1000000)⟩, ⟨169, true, (201479/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [66, 4, 30, 94, 104, 25, 23], ⟨16, true, (164117/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [67, 5, 31, 95, 94, 82, 9], ⟨567, true, (51691/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [67, 53, 54, 95, 24, 94, 93], ⟨347, true, (28199/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [68, 54, 55, 96, 97, 8, 16], ⟨467, true, (33767/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [68, 82, 19, 1, 46, 29], ⟨17, true, (71857/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [69, 83, 20, 2, 16, 100], ⟨127, true, (52053/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [70, 84, 21, 3, 95, 88], ⟨157, true, (120663/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [70, 0, 22, 17, 112, 34, 111], ⟨27, true, (6241/31250)⟩⟩]
def state17 : List Endpoint := [⟨27, true, (6241/31250)⟩, ⟨157, true, (120663/1000000)⟩, ⟨127, true, (52053/200000)⟩, ⟨17, true, (71857/500000)⟩, ⟨467, true, (33767/250000)⟩, ⟨347, true, (28199/125000)⟩, ⟨567, true, (51691/500000)⟩, ⟨16, true, (164117/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨27, true, (6241/31250)⟩, ⟨157, true, (120663/1000000)⟩, ⟨127, true, (52053/200000)⟩, ⟨17, true, (71857/500000)⟩, ⟨467, true, (33767/250000)⟩, ⟨567, true, (51691/500000)⟩, ⟨16, true, (164117/1000000)⟩, ⟨67, true, (74773/500000)⟩, ⟨56, true, (180281/500000)⟩, ⟨236, true, (32251/250000)⟩, ⟨568, true, (105819/500000)⟩, ⟨468, true, (78379/500000)⟩, ⟨456, true, (25549/200000)⟩, ⟨179, true, (122441/1000000)⟩, ⟨169, true, (201479/1000000)⟩, ⟨578, true, (83341/500000)⟩, ⟨357, true, (20227/125000)⟩, ⟨123, true, (377673/1000000)⟩, ⟨59, true, (138821/1000000)⟩, ⟨137, true, (333743/1000000)⟩, ⟨359, true, (375617/1000000)⟩, ⟨349, true, (104983/250000)⟩, ⟨279, true, (151443/1000000)⟩, ⟨479, true, (50789/500000)⟩, ⟨247, true, (88467/500000)⟩, ⟨256, true, (70753/500000)⟩, ⟨167, true, (147743/1000000)⟩, ⟨149, true, (124817/1000000)⟩, ⟨38, true, (6229/62500)⟩, ⟨569, true, (158279/500000)⟩, ⟨156, false, (151637/250000)⟩, ⟨37, false, (30417/50000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12854827029/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (10043375240129/15687500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 23, 24, 25, 36, 39, 42, 43, 47, 49, 53, 55, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [33, 14, 55, 59, 62, 21], ⟨346, true, (81447/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [34, 15, 56, 60, 61, 21], ⟨356, true, (78207/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [35, 16, 57, 61, 37, 29], ⟨146, false, (75237/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 29, 7, 52, 53, 51, 32], ⟨579, true, (63771/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [34, 30, 9, 5, 67, 66, 3], ⟨347, true, (114289/500000)⟩⟩, ⟨.polynomial 43, [5, 76, 69], ⟨25, true, (24107/62500)⟩⟩, ⟨.polynomial 44, [78, 9, 55], ⟨14, true, (164857/500000)⟩⟩, ⟨.polynomial 45, [13, 75, 54], ⟨18, true, (350117/1000000)⟩⟩]
def state18 : List Endpoint := [⟨18, true, (350117/1000000)⟩, ⟨14, true, (164857/500000)⟩, ⟨25, true, (24107/62500)⟩, ⟨347, true, (114289/500000)⟩, ⟨579, true, (63771/500000)⟩, ⟨146, false, (75237/125000)⟩, ⟨356, true, (78207/500000)⟩, ⟨346, true, (81447/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 46, [17, 73, 7], ⟨234, true, (192449/500000)⟩⟩, ⟨.polynomial 47, [18, 34, 7], ⟨235, true, (106731/250000)⟩⟩, ⟨.polynomial 72, [74, 12, 11], ⟨125, true, (59241/125000)⟩⟩, ⟨.polynomial 49, [75, 33, 7], ⟨259, true, (74397/200000)⟩⟩, ⟨.polynomial 50, [7, 66, 35], ⟨349, true, (105789/250000)⟩⟩, ⟨.polynomial 51, [29, 67, 9], ⟨359, true, (191179/500000)⟩⟩, ⟨.polynomial 52, [73, 69, 28], ⟨139, true, (387479/1000000)⟩⟩, ⟨.polynomial 53, [16, 30, 61], ⟨158, true, (76069/200000)⟩⟩]
def state19 : List Endpoint := [⟨158, true, (76069/200000)⟩, ⟨139, true, (387479/1000000)⟩, ⟨359, true, (191179/500000)⟩, ⟨349, true, (105789/250000)⟩, ⟨259, true, (74397/200000)⟩, ⟨125, true, (59241/125000)⟩, ⟨235, true, (106731/250000)⟩, ⟨234, true, (192449/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [21, 12, 61], ⟨569, true, (80981/250000)⟩⟩, ⟨.polynomial 2, [91, 85, 45, 25, 59], ⟨36, true, (22927/200000)⟩⟩, ⟨.polynomial 5, [80, 73, 5, 77, 51], ⟨346, true, (81683/500000)⟩⟩, ⟨.polynomial 6, [79, 74, 5, 78, 52], ⟨356, true, (787/5000)⟩⟩, ⟨.polynomial 73, [14, 83, 93, 10, 63], ⟨245, true, (95123/500000)⟩⟩, ⟨.polynomial 58, [96, 83, 14, 38, 59], ⟨13, true, (215707/1000000)⟩⟩, ⟨.polynomial 59, [0, 71, 15, 41, 57], ⟨17, true, (9277/62500)⟩⟩, ⟨.polynomial 10, [85, 71, 8, 76, 57], ⟨149, true, (25647/200000)⟩⟩]
def state20 : List Endpoint := [⟨149, true, (25647/200000)⟩, ⟨17, true, (9277/62500)⟩, ⟨13, true, (215707/1000000)⟩, ⟨245, true, (95123/500000)⟩, ⟨356, true, (787/5000)⟩, ⟨346, true, (81683/500000)⟩, ⟨36, true, (22927/200000)⟩, ⟨569, true, (80981/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 16, [83, 48, 81, 90, 43, 89, 64], ⟨167, true, (76723/500000)⟩⟩, ⟨.polynomial 60, [19, 44, 89, 3, 96, 42, 59], ⟨27, true, (52457/250000)⟩⟩, ⟨.polynomial 61, [34, 11, 9, 4, 44, 85, 60], ⟨69, true, (63461/250000)⟩⟩, ⟨.polynomial 62, [6, 86, 39, 44, 92, 87, 62], ⟨256, true, (74433/500000)⟩⟩, ⟨.polynomial 63, [7, 47, 80, 45, 92, 90, 62], ⟨247, true, (186149/1000000)⟩⟩, ⟨.polynomial 64, [1, 14, 12, 46, 17, 88, 63], ⟨269, true, (48971/200000)⟩⟩, ⟨.polynomial 24, [106, 42, 104, 95, 24, 11, 69], ⟨46, true, (92587/500000)⟩⟩, ⟨.polynomial 65, [79, 26, 16, 83, 17, 80, 65], ⟨479, true, (6621/62500)⟩⟩]
def state21 : List Endpoint := [⟨479, true, (6621/62500)⟩, ⟨46, true, (92587/500000)⟩, ⟨269, true, (48971/200000)⟩, ⟨247, true, (186149/1000000)⟩, ⟨256, true, (74433/500000)⟩, ⟨69, true, (63461/250000)⟩, ⟨27, true, (52457/250000)⟩, ⟨167, true, (76723/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 74, [23, 33, 94, 96, 49, 84, 70], ⟨357, true, (20837/125000)⟩⟩, ⟨.polynomial 66, [109, 43, 23, 101, 27, 89, 76], ⟨268, true, (2717/25000)⟩⟩, ⟨.polynomial 67, [18, 89, 92, 17, 66, 48, 68], ⟨689, true, (169429/1000000)⟩⟩, ⟨.polynomial 75, [25, 48, 24, 89, 52, 31, 69], ⟨279, true, (164881/1000000)⟩⟩, ⟨.polynomial 26, [10, 107, 100], ⟨25, true, (98957/250000)⟩⟩, ⟨.polynomial 27, [19, 44, 94], ⟨37, true, (357181/1000000)⟩⟩, ⟨.polynomial 28, [110, 15, 87], ⟨14, true, (10451/31250)⟩⟩, ⟨.polynomial 29, [8, 107, 50], ⟨48, true, (108733/250000)⟩⟩]
def state22 : List Endpoint := [⟨48, true, (108733/250000)⟩, ⟨14, true, (10451/31250)⟩, ⟨37, true, (357181/1000000)⟩, ⟨25, true, (98957/250000)⟩, ⟨279, true, (164881/1000000)⟩, ⟨689, true, (169429/1000000)⟩, ⟨268, true, (2717/25000)⟩, ⟨357, true, (20837/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨48, true, (108733/250000)⟩, ⟨14, true, (10451/31250)⟩, ⟨37, true, (357181/1000000)⟩, ⟨25, true, (98957/250000)⟩, ⟨279, true, (164881/1000000)⟩, ⟨689, true, (169429/1000000)⟩, ⟨268, true, (2717/25000)⟩, ⟨357, true, (20837/125000)⟩, ⟨479, true, (6621/62500)⟩, ⟨269, true, (48971/200000)⟩, ⟨247, true, (186149/1000000)⟩, ⟨256, true, (74433/500000)⟩, ⟨69, true, (63461/250000)⟩, ⟨27, true, (52457/250000)⟩, ⟨167, true, (76723/500000)⟩, ⟨149, true, (25647/200000)⟩, ⟨13, true, (215707/1000000)⟩, ⟨356, true, (787/5000)⟩, ⟨346, true, (81683/500000)⟩, ⟨36, true, (22927/200000)⟩, ⟨569, true, (80981/250000)⟩, ⟨139, true, (387479/1000000)⟩, ⟨18, true, (350117/1000000)⟩, ⟨347, true, (114289/500000)⟩, ⟨579, true, (63771/500000)⟩, ⟨157, true, (120663/1000000)⟩, ⟨127, true, (52053/200000)⟩, ⟨467, true, (33767/250000)⟩, ⟨67, true, (74773/500000)⟩, ⟨56, true, (180281/500000)⟩, ⟨236, true, (32251/250000)⟩, ⟨568, true, (105819/500000)⟩, ⟨468, true, (78379/500000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (151637/250000)⟩, ⟨37, false, (30417/50000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12854827029/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (10043375240129/15687500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 25, 32, 35, 36, 41, 42, 44, 47, 48, 49, 50, 51, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [30, 69, 18], ⟨234, true, (38537/100000)⟩⟩, ⟨.polynomial 69, [31, 10, 60], ⟨239, true, (466859/1000000)⟩⟩, ⟨.polynomial 70, [71, 8, 34], ⟨248, true, (179219/500000)⟩⟩, ⟨.polynomial 34, [14, 9, 34], ⟨258, true, (7331/15625)⟩⟩, ⟨.polynomial 35, [72, 8, 28], ⟨259, true, (385423/1000000)⟩⟩, ⟨.polynomial 36, [28, 63, 13], ⟨349, true, (213757/500000)⟩⟩, ⟨.polynomial 37, [13, 64, 30], ⟨359, true, (193619/500000)⟩⟩, ⟨.polynomial 38, [70, 68, 21], ⟨137, true, (169723/500000)⟩⟩]
def state23 : List Endpoint := [⟨137, true, (169723/500000)⟩, ⟨359, true, (193619/500000)⟩, ⟨349, true, (213757/500000)⟩, ⟨259, true, (385423/1000000)⟩, ⟨258, true, (7331/15625)⟩, ⟨248, true, (179219/500000)⟩, ⟨239, true, (466859/1000000)⟩, ⟨234, true, (38537/100000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 40, [61, 35, 22], ⟨146, true, (190757/500000)⟩⟩, ⟨.polynomial 41, [4, 57], ⟨59, true, (144217/1000000)⟩⟩, ⟨.polynomial 42, [9], ⟨123, true, (38537/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [59, 79, 86, 24, 11, 8, 66], ⟨478, true, (45307/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [60, 80, 87, 25, 86, 8], ⟨578, true, (21121/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 30, 42, 32, 86, 34, 65], ⟨169, true, (214139/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 21, 89, 16, 87, 35, 66], ⟨179, true, (24849/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [50, 76, 43, 34, 15, 80, 3], ⟨468, true, (80949/500000)⟩⟩]
def state24 : List Endpoint := [⟨468, true, (80949/500000)⟩, ⟨179, true, (24849/200000)⟩, ⟨169, true, (214139/1000000)⟩, ⟨578, true, (21121/125000)⟩, ⟨478, true, (45307/250000)⟩, ⟨123, true, (38537/100000)⟩, ⟨59, true, (144217/1000000)⟩, ⟨146, true, (190757/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [61, 21, 28, 88, 96, 87, 14], ⟨236, true, (33167/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [62, 22, 29, 89, 94, 72, 71], ⟨456, true, (64477/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [62, 36, 87, 1, 21, 96, 95], ⟨56, true, (91599/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [63, 37, 88, 2, 32, 21, 95], ⟨67, true, (19893/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [61, 4, 26, 89, 99, 21, 42], ⟨16, true, (168987/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [62, 5, 27, 90, 89, 77, 8], ⟨567, true, (12963/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [62, 47, 48, 90, 91, 4, 13], ⟨467, true, (6867/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [62, 76, 15, 46, 39, 24], ⟨17, true, (30481/200000)⟩⟩]
def state25 : List Endpoint := [⟨17, true, (30481/200000)⟩, ⟨467, true, (6867/50000)⟩, ⟨567, true, (12963/125000)⟩, ⟨16, true, (168987/1000000)⟩, ⟨67, true, (19893/125000)⟩, ⟨56, true, (91599/250000)⟩, ⟨456, true, (64477/500000)⟩, ⟨236, true, (33167/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [63, 77, 16, 47, 13, 94], ⟨127, true, (52969/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [64, 78, 17, 48, 89, 82], ⟨157, true, (121467/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [64, 0, 18, 33, 106, 29, 105], ⟨27, true, (105139/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [64, 13, 86, 90, 93, 21], ⟨346, true, (164003/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [65, 14, 87, 91, 92, 21], ⟨356, true, (158113/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [66, 15, 88, 92, 68, 44], ⟨146, false, (150349/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [0, 44, 7, 83, 95, 92, 90], ⟨378, true, (33869/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 45, 8, 84, 85, 83, 51], ⟨579, true, (12871/100000)⟩⟩]
def state26 : List Endpoint := [⟨579, true, (12871/100000)⟩, ⟨378, true, (33869/250000)⟩, ⟨146, false, (150349/250000)⟩, ⟨356, true, (158113/1000000)⟩, ⟨346, true, (164003/1000000)⟩, ⟨27, true, (105139/500000)⟩, ⟨157, true, (121467/1000000)⟩, ⟨127, true, (52969/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨579, true, (12871/100000)⟩, ⟨378, true, (33869/250000)⟩, ⟨356, true, (158113/1000000)⟩, ⟨346, true, (164003/1000000)⟩, ⟨27, true, (105139/500000)⟩, ⟨157, true, (121467/1000000)⟩, ⟨127, true, (52969/200000)⟩, ⟨17, true, (30481/200000)⟩, ⟨467, true, (6867/50000)⟩, ⟨567, true, (12963/125000)⟩, ⟨16, true, (168987/1000000)⟩, ⟨67, true, (19893/125000)⟩, ⟨56, true, (91599/250000)⟩, ⟨456, true, (64477/500000)⟩, ⟨236, true, (33167/250000)⟩, ⟨468, true, (80949/500000)⟩, ⟨179, true, (24849/200000)⟩, ⟨169, true, (214139/1000000)⟩, ⟨578, true, (21121/125000)⟩, ⟨123, true, (38537/100000)⟩, ⟨59, true, (144217/1000000)⟩, ⟨137, true, (169723/500000)⟩, ⟨279, true, (164881/1000000)⟩, ⟨357, true, (20837/125000)⟩, ⟨479, true, (6621/62500)⟩, ⟨247, true, (186149/1000000)⟩, ⟨256, true, (74433/500000)⟩, ⟨167, true, (76723/500000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (151637/250000)⟩, ⟨37, false, (30417/50000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12854827029/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (10043375240129/15687500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 36, 39, 40, 42, 43, 46, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [29, 27, 9, 5, 62, 61, 3], ⟨347, true, (45831/200000)⟩⟩, ⟨.polynomial 43, [5, 71, 64], ⟨25, true, (198139/500000)⟩⟩, ⟨.polynomial 44, [73, 9, 50], ⟨14, true, (67681/200000)⟩⟩, ⟨.polynomial 76, [44, 15, 70], ⟨568, false, (417099/1000000)⟩⟩, ⟨.polynomial 45, [14, 71, 50], ⟨18, true, (354987/1000000)⟩⟩, ⟨.polynomial 46, [19, 69, 8], ⟨234, true, (389671/1000000)⟩⟩, ⟨.polynomial 47, [20, 32, 8], ⟨235, true, (439647/1000000)⟩⟩, ⟨.polynomial 72, [70, 13, 12], ⟨125, true, (29957/62500)⟩⟩]
def state27 : List Endpoint := [⟨125, true, (29957/62500)⟩, ⟨235, true, (439647/1000000)⟩, ⟨234, true, (389671/1000000)⟩, ⟨18, true, (354987/1000000)⟩, ⟨568, false, (417099/1000000)⟩, ⟨14, true, (67681/200000)⟩, ⟨25, true, (198139/500000)⟩, ⟨347, true, (45831/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 49, [71, 30, 8], ⟨259, true, (386591/1000000)⟩⟩, ⟨.polynomial 50, [8, 62, 33], ⟨349, true, (428091/1000000)⟩⟩, ⟨.polynomial 51, [33, 63, 10], ⟨359, true, (194203/500000)⟩⟩, ⟨.polynomial 52, [69, 65, 28], ⟨139, true, (400139/1000000)⟩⟩, ⟨.polynomial 53, [17, 30, 57], ⟨158, true, (76687/200000)⟩⟩, ⟨.polynomial 54, [22, 13, 57], ⟨569, true, (162707/500000)⟩⟩, ⟨.polynomial 5, [75, 68, 4, 72, 46], ⟨346, true, (164087/1000000)⟩⟩, ⟨.polynomial 6, [74, 69, 4, 73, 47], ⟨356, true, (39571/250000)⟩⟩]
def state28 : List Endpoint := [⟨356, true, (39571/250000)⟩, ⟨346, true, (164087/1000000)⟩, ⟨569, true, (162707/500000)⟩, ⟨158, true, (76687/200000)⟩, ⟨139, true, (400139/1000000)⟩, ⟨359, true, (194203/500000)⟩, ⟨349, true, (428091/1000000)⟩, ⟨259, true, (386591/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 73, [14, 78, 88, 9, 58], ⟨245, true, (24473/125000)⟩⟩, ⟨.polynomial 58, [91, 78, 14, 36, 54], ⟨13, true, (222423/1000000)⟩⟩, ⟨.polynomial 59, [0, 66, 15, 39, 52], ⟨17, true, (4833/31250)⟩⟩, ⟨.polynomial 10, [80, 66, 7, 71, 52], ⟨149, true, (130019/1000000)⟩⟩, ⟨.polynomial 77, [32, 75, 87, 4, 16], ⟨36, true, (116987/1000000)⟩⟩, ⟨.polynomial 16, [79, 46, 77, 86, 42, 85, 60], ⟨167, true, (38887/250000)⟩⟩, ⟨.polynomial 60, [20, 43, 85, 4, 92, 41, 55], ⟨27, true, (108979/500000)⟩⟩, ⟨.polynomial 61, [35, 11, 9, 5, 43, 81, 56], ⟨69, true, (66287/250000)⟩⟩]
def state29 : List Endpoint := [⟨69, true, (66287/250000)⟩, ⟨27, true, (108979/500000)⟩, ⟨167, true, (38887/250000)⟩, ⟨36, true, (116987/1000000)⟩, ⟨149, true, (130019/1000000)⟩, ⟨17, true, (4833/31250)⟩, ⟨13, true, (222423/1000000)⟩, ⟨245, true, (24473/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 62, [7, 82, 37, 43, 88, 83, 58], ⟨256, true, (151107/1000000)⟩⟩, ⟨.polynomial 63, [8, 46, 76, 44, 88, 86, 58], ⟨247, true, (47587/250000)⟩⟩, ⟨.polynomial 64, [1, 14, 12, 45, 17, 84, 59], ⟨269, true, (126539/500000)⟩⟩, ⟨.polynomial 21, [39, 28, 94, 50, 96, 83, 57], ⟨568, true, (106587/500000)⟩⟩, ⟨.polynomial 24, [103, 41, 101, 92, 26, 13, 66], ⟨46, true, (46999/250000)⟩⟩, ⟨.polynomial 65, [76, 28, 17, 80, 18, 77, 62], ⟨479, true, (53991/500000)⟩⟩, ⟨.polynomial 74, [24, 35, 91, 93, 49, 81, 67], ⟨357, true, (168527/1000000)⟩⟩, ⟨.polynomial 66, [106, 3, 24, 98, 29, 86, 73], ⟨268, true, (55657/500000)⟩⟩]
def state30 : List Endpoint := [⟨268, true, (55657/500000)⟩, ⟨357, true, (168527/1000000)⟩, ⟨479, true, (53991/500000)⟩, ⟨46, true, (46999/250000)⟩, ⟨568, true, (106587/500000)⟩, ⟨269, true, (126539/500000)⟩, ⟨247, true, (47587/250000)⟩, ⟨256, true, (151107/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 67, [19, 86, 89, 18, 63, 49, 65], ⟨689, true, (171863/1000000)⟩⟩, ⟨.polynomial 75, [26, 49, 25, 86, 52, 33, 66], ⟨279, true, (21221/125000)⟩⟩, ⟨.polynomial 26, [11, 104, 97], ⟨25, true, (201979/500000)⟩⟩, ⟨.polynomial 27, [14, 46, 91], ⟨37, true, (369131/1000000)⟩⟩, ⟨.polynomial 28, [107, 17, 84], ⟨14, true, (21291/62500)⟩⟩, ⟨.polynomial 29, [8, 104, 52], ⟨48, true, (221447/500000)⟩⟩, ⟨.polynomial 31, [52, 102, 23], ⟨234, true, (77951/200000)⟩⟩, ⟨.polynomial 69, [53, 12, 93], ⟨239, true, (239373/500000)⟩⟩]
def state31 : List Endpoint := [⟨239, true, (239373/500000)⟩, ⟨234, true, (77951/200000)⟩, ⟨48, true, (221447/500000)⟩, ⟨14, true, (21291/62500)⟩, ⟨37, true, (369131/1000000)⟩, ⟨25, true, (201979/500000)⟩, ⟨279, true, (21221/125000)⟩, ⟨689, true, (171863/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨239, true, (239373/500000)⟩, ⟨234, true, (77951/200000)⟩, ⟨48, true, (221447/500000)⟩, ⟨14, true, (21291/62500)⟩, ⟨37, true, (369131/1000000)⟩, ⟨25, true, (201979/500000)⟩, ⟨279, true, (21221/125000)⟩, ⟨689, true, (171863/1000000)⟩, ⟨268, true, (55657/500000)⟩, ⟨357, true, (168527/1000000)⟩, ⟨479, true, (53991/500000)⟩, ⟨568, true, (106587/500000)⟩, ⟨247, true, (47587/250000)⟩, ⟨256, true, (151107/1000000)⟩, ⟨69, true, (66287/250000)⟩, ⟨27, true, (108979/500000)⟩, ⟨167, true, (38887/250000)⟩, ⟨36, true, (116987/1000000)⟩, ⟨149, true, (130019/1000000)⟩, ⟨13, true, (222423/1000000)⟩, ⟨356, true, (39571/250000)⟩, ⟨346, true, (164087/1000000)⟩, ⟨569, true, (162707/500000)⟩, ⟨139, true, (400139/1000000)⟩, ⟨18, true, (354987/1000000)⟩, ⟨347, true, (45831/200000)⟩, ⟨579, true, (12871/100000)⟩, ⟨157, true, (121467/1000000)⟩, ⟨127, true, (52969/200000)⟩, ⟨467, true, (6867/50000)⟩, ⟨67, true, (19893/125000)⟩, ⟨56, true, (91599/250000)⟩, ⟨468, true, (80949/500000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (151637/250000)⟩, ⟨37, false, (30417/50000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12854827029/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (10043375240129/15687500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 28, 35, 39, 40, 45, 46, 48, 51, 52, 55, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 70, [69, 8, 32], ⟨248, true, (91553/250000)⟩⟩, ⟨.polynomial 34, [14, 9, 12], ⟨258, true, (95119/200000)⟩⟩, ⟨.polynomial 35, [70, 8, 28], ⟨259, true, (195739/500000)⟩⟩, ⟨.polynomial 36, [28, 61, 13], ⟨349, true, (430137/1000000)⟩⟩, ⟨.polynomial 37, [13, 62, 30], ⟨359, true, (390237/1000000)⟩⟩, ⟨.polynomial 38, [68, 66, 21], ⟨137, true, (85387/250000)⟩⟩, ⟨.polynomial 40, [59, 35, 22], ⟨146, true, (12059/31250)⟩⟩, ⟨.polynomial 41, [4, 55], ⟨59, true, (73241/500000)⟩⟩]
def state32 : List Endpoint := [⟨59, true, (73241/500000)⟩, ⟨146, true, (12059/31250)⟩, ⟨137, true, (85387/250000)⟩, ⟨359, true, (390237/1000000)⟩, ⟨349, true, (430137/1000000)⟩, ⟨259, true, (195739/500000)⟩, ⟨258, true, (95119/200000)⟩, ⟨248, true, (91553/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 42, [9], ⟨123, true, (77951/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [57, 77, 84, 24, 11, 8, 64], ⟨478, true, (91757/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [58, 78, 85, 25, 84, 8], ⟨578, true, (169899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 31, 42, 28, 84, 34, 63], ⟨169, true, (221391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 21, 87, 16, 85, 35, 64], ⟨179, true, (31397/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [48, 74, 43, 30, 15, 78, 3], ⟨468, true, (20487/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [59, 21, 28, 86, 94, 85, 14], ⟨236, true, (133929/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [60, 22, 29, 87, 92, 70, 69], ⟨456, true, (12947/100000)⟩⟩]
def state33 : List Endpoint := [⟨456, true, (12947/100000)⟩, ⟨236, true, (133929/1000000)⟩, ⟨468, true, (20487/125000)⟩, ⟨179, true, (31397/250000)⟩, ⟨169, true, (221391/1000000)⟩, ⟨578, true, (169899/1000000)⟩, ⟨478, true, (91757/500000)⟩, ⟨123, true, (77951/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [60, 37, 85, 1, 21, 94, 93], ⟨56, true, (73709/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [61, 38, 86, 2, 32, 21, 93], ⟨67, true, (162977/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [59, 4, 26, 87, 97, 21, 42], ⟨16, true, (85843/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [60, 5, 27, 88, 87, 75, 8], ⟨567, true, (20767/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [60, 47, 48, 88, 89, 4, 13], ⟨467, true, (4319/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [60, 74, 15, 46, 40, 24], ⟨17, true, (31269/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [61, 75, 16, 47, 13, 92], ⟨127, true, (266697/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [62, 76, 17, 48, 87, 80], ⟨157, true, (121763/1000000)⟩⟩]
def state34 : List Endpoint := [⟨157, true, (121763/1000000)⟩, ⟨127, true, (266697/1000000)⟩, ⟨17, true, (31269/200000)⟩, ⟨467, true, (4319/31250)⟩, ⟨567, true, (20767/200000)⟩, ⟨16, true, (85843/500000)⟩, ⟨67, true, (162977/1000000)⟩, ⟨56, true, (73709/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [61, 12, 83, 87, 90, 20], ⟨346, true, (164387/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [62, 13, 84, 88, 89, 20], ⟨356, true, (19819/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [63, 14, 85, 89, 65, 44], ⟨146, false, (120227/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [0, 43, 6, 80, 92, 89, 87], ⟨378, true, (135763/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 44, 7, 81, 82, 80, 50], ⟨579, true, (32239/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [63, 45, 9, 5, 96, 95, 4], ⟨347, true, (367/1600)⟩⟩, ⟨.polynomial 44, [106, 8, 83], ⟨14, true, (68469/200000)⟩⟩, ⟨.polynomial 76, [77, 14, 103], ⟨568, false, (8299/20000)⟩⟩]
def state35 : List Endpoint := [⟨568, false, (8299/20000)⟩, ⟨14, true, (68469/200000)⟩, ⟨347, true, (367/1600)⟩, ⟨579, true, (32239/250000)⟩, ⟨378, true, (135763/1000000)⟩, ⟨146, false, (120227/200000)⟩, ⟨356, true, (19819/125000)⟩, ⟨346, true, (164387/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨568, false, (8299/20000)⟩, ⟨14, true, (68469/200000)⟩, ⟨347, true, (367/1600)⟩, ⟨579, true, (32239/250000)⟩, ⟨378, true, (135763/1000000)⟩, ⟨356, true, (19819/125000)⟩, ⟨346, true, (164387/1000000)⟩, ⟨157, true, (121763/1000000)⟩, ⟨127, true, (266697/1000000)⟩, ⟨467, true, (4319/31250)⟩, ⟨567, true, (20767/200000)⟩, ⟨16, true, (85843/500000)⟩, ⟨67, true, (162977/1000000)⟩, ⟨56, true, (73709/200000)⟩, ⟨456, true, (12947/100000)⟩, ⟨236, true, (133929/1000000)⟩, ⟨468, true, (20487/125000)⟩, ⟨179, true, (31397/250000)⟩, ⟨169, true, (221391/1000000)⟩, ⟨578, true, (169899/1000000)⟩, ⟨123, true, (77951/200000)⟩, ⟨59, true, (73241/500000)⟩, ⟨137, true, (85387/250000)⟩, ⟨25, true, (201979/500000)⟩, ⟨279, true, (21221/125000)⟩, ⟨357, true, (168527/1000000)⟩, ⟨479, true, (53991/500000)⟩, ⟨247, true, (47587/250000)⟩, ⟨256, true, (151107/1000000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (151637/250000)⟩, ⟨37, false, (30417/50000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12854827029/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (10043375240129/15687500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 37, 38, 41, 42, 44, 45, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 45, [11, 68, 47], ⟨18, true, (178843/500000)⟩⟩, ⟨.polynomial 46, [16, 66, 7], ⟨234, true, (97829/250000)⟩⟩, ⟨.polynomial 47, [17, 30, 7], ⟨235, true, (110897/250000)⟩⟩, ⟨.polynomial 72, [67, 11, 10], ⟨125, true, (24073/50000)⟩⟩, ⟨.polynomial 49, [68, 28, 7], ⟨259, true, (97931/250000)⟩⟩, ⟨.polynomial 50, [7, 59, 31], ⟨349, true, (430357/1000000)⟩⟩, ⟨.polynomial 51, [31, 60, 9], ⟨359, true, (390483/1000000)⟩⟩, ⟨.polynomial 52, [66, 62, 25], ⟨139, true, (407391/1000000)⟩⟩]
def state36 : List Endpoint := [⟨139, true, (407391/1000000)⟩, ⟨359, true, (390483/1000000)⟩, ⟨349, true, (430357/1000000)⟩, ⟨259, true, (97931/250000)⟩, ⟨125, true, (24073/50000)⟩, ⟨235, true, (110897/250000)⟩, ⟨234, true, (97829/250000)⟩, ⟨18, true, (178843/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 53, [15, 27, 54], ⟨158, true, (192331/500000)⟩⟩, ⟨.polynomial 54, [19, 12, 54], ⟨569, true, (325791/1000000)⟩⟩, ⟨.polynomial 5, [72, 65, 4, 69, 43], ⟨346, true, (164419/1000000)⟩⟩, ⟨.polynomial 6, [71, 66, 4, 70, 44], ⟨356, true, (39647/250000)⟩⟩, ⟨.polynomial 73, [35, 75, 85, 9, 55], ⟨245, true, (198121/1000000)⟩⟩, ⟨.polynomial 58, [88, 75, 14, 33, 51], ⟨13, true, (56467/250000)⟩⟩, ⟨.polynomial 59, [0, 63, 15, 36, 49], ⟨17, true, (19671/125000)⟩⟩, ⟨.polynomial 10, [77, 63, 7, 68, 49], ⟨149, true, (131041/1000000)⟩⟩]
def state37 : List Endpoint := [⟨149, true, (131041/1000000)⟩, ⟨17, true, (19671/125000)⟩, ⟨13, true, (56467/250000)⟩, ⟨245, true, (198121/1000000)⟩, ⟨356, true, (39647/250000)⟩, ⟨346, true, (164419/1000000)⟩, ⟨569, true, (325791/1000000)⟩, ⟨158, true, (192331/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 77, [29, 72, 84, 4, 16], ⟨36, true, (59071/500000)⟩⟩, ⟨.polynomial 16, [76, 44, 74, 83, 39, 82, 57], ⟨167, true, (39109/250000)⟩⟩, ⟨.polynomial 60, [41, 40, 82, 4, 89, 38, 52], ⟨27, true, (55683/250000)⟩⟩, ⟨.polynomial 61, [32, 11, 9, 5, 40, 78, 53], ⟨69, true, (54159/200000)⟩⟩, ⟨.polynomial 62, [7, 79, 34, 40, 85, 80, 55], ⟨256, true, (15223/100000)⟩⟩, ⟨.polynomial 63, [8, 43, 73, 41, 85, 83, 55], ⟨247, true, (96097/500000)⟩⟩, ⟨.polynomial 64, [1, 14, 12, 42, 17, 81, 56], ⟨269, true, (25719/100000)⟩⟩, ⟨.polynomial 21, [36, 27, 91, 48, 93, 80, 54], ⟨568, true, (107053/500000)⟩⟩]
def state38 : List Endpoint := [⟨568, true, (107053/500000)⟩, ⟨269, true, (25719/100000)⟩, ⟨247, true, (96097/500000)⟩, ⟨256, true, (15223/100000)⟩, ⟨69, true, (54159/200000)⟩, ⟨27, true, (55683/250000)⟩, ⟨167, true, (39109/250000)⟩, ⟨36, true, (59071/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 24, [100, 38, 98, 89, 47, 13, 63], ⟨46, true, (189911/1000000)⟩⟩, ⟨.polynomial 65, [73, 27, 17, 77, 18, 74, 59], ⟨479, true, (21799/200000)⟩⟩, ⟨.polynomial 74, [24, 33, 88, 90, 46, 78, 64], ⟨357, true, (169353/1000000)⟩⟩, ⟨.polynomial 66, [103, 3, 24, 95, 50, 83, 70], ⟨268, true, (56323/500000)⟩⟩, ⟨.polynomial 67, [19, 83, 86, 18, 60, 46, 62], ⟨689, true, (173047/1000000)⟩⟩, ⟨.polynomial 75, [26, 46, 25, 83, 49, 32, 63], ⟨279, true, (171987/1000000)⟩⟩, ⟨.polynomial 26, [11, 101, 94], ⟨25, true, (102183/250000)⟩⟩, ⟨.polynomial 27, [14, 43, 88], ⟨37, true, (374119/1000000)⟩⟩]
def state39 : List Endpoint := [⟨37, true, (374119/1000000)⟩, ⟨25, true, (102183/250000)⟩, ⟨279, true, (171987/1000000)⟩, ⟨689, true, (173047/1000000)⟩, ⟨268, true, (56323/500000)⟩, ⟨357, true, (169353/1000000)⟩, ⟨479, true, (21799/200000)⟩, ⟨46, true, (189911/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 28, [104, 17, 81], ⟨14, true, (42921/125000)⟩⟩, ⟨.polynomial 29, [8, 101, 49], ⟨48, true, (446807/1000000)⟩⟩, ⟨.polynomial 31, [49, 99, 23], ⟨234, true, (97837/250000)⟩⟩, ⟨.polynomial 69, [50, 12, 90], ⟨239, true, (484119/1000000)⟩⟩, ⟨.polynomial 70, [101, 8, 52], ⟨248, true, (184771/500000)⟩⟩, ⟨.polynomial 34, [16, 9, 13], ⟨258, true, (239491/500000)⟩⟩, ⟨.polynomial 35, [102, 8, 41], ⟨259, true, (393943/1000000)⟩⟩, ⟨.polynomial 36, [41, 93, 13], ⟨349, true, (43137/100000)⟩⟩]
def state40 : List Endpoint := [⟨349, true, (43137/100000)⟩, ⟨259, true, (393943/1000000)⟩, ⟨258, true, (239491/500000)⟩, ⟨248, true, (184771/500000)⟩, ⟨239, true, (484119/1000000)⟩, ⟨234, true, (97837/250000)⟩, ⟨48, true, (446807/1000000)⟩, ⟨14, true, (42921/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨349, true, (43137/100000)⟩, ⟨259, true, (393943/1000000)⟩, ⟨258, true, (239491/500000)⟩, ⟨248, true, (184771/500000)⟩, ⟨239, true, (484119/1000000)⟩, ⟨234, true, (97837/250000)⟩, ⟨48, true, (446807/1000000)⟩, ⟨14, true, (42921/125000)⟩, ⟨37, true, (374119/1000000)⟩, ⟨25, true, (102183/250000)⟩, ⟨279, true, (171987/1000000)⟩, ⟨689, true, (173047/1000000)⟩, ⟨268, true, (56323/500000)⟩, ⟨357, true, (169353/1000000)⟩, ⟨479, true, (21799/200000)⟩, ⟨247, true, (96097/500000)⟩, ⟨256, true, (15223/100000)⟩, ⟨69, true, (54159/200000)⟩, ⟨27, true, (55683/250000)⟩, ⟨167, true, (39109/250000)⟩, ⟨36, true, (59071/500000)⟩, ⟨149, true, (131041/1000000)⟩, ⟨13, true, (56467/250000)⟩, ⟨356, true, (39647/250000)⟩, ⟨346, true, (164419/1000000)⟩, ⟨569, true, (325791/1000000)⟩, ⟨139, true, (407391/1000000)⟩, ⟨18, true, (178843/500000)⟩, ⟨347, true, (367/1600)⟩, ⟨579, true, (32239/250000)⟩, ⟨157, true, (121763/1000000)⟩, ⟨127, true, (266697/1000000)⟩, ⟨467, true, (4319/31250)⟩, ⟨67, true, (162977/1000000)⟩, ⟨56, true, (73709/200000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (151637/250000)⟩, ⟨37, false, (30417/50000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12854827029/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (10043375240129/15687500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 32, 39, 42, 43, 47, 48, 49, 52, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 37, [13, 60, 29], ⟨359, true, (391309/1000000)⟩⟩, ⟨.polynomial 38, [66, 64, 20], ⟨137, true, (85609/250000)⟩⟩, ⟨.polynomial 40, [57, 34, 21], ⟨146, true, (96911/250000)⟩⟩, ⟨.polynomial 41, [4, 53], ⟨59, true, (29481/200000)⟩⟩, ⟨.polynomial 42, [9], ⟨123, true, (97837/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [55, 75, 82, 23, 11, 8, 62], ⟨478, true, (92283/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [56, 76, 83, 24, 82, 8], ⟨578, true, (170391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 30, 41, 27, 82, 33, 61], ⟨169, true, (225193/1000000)⟩⟩]
def state41 : List Endpoint := [⟨169, true, (225193/1000000)⟩, ⟨578, true, (170391/1000000)⟩, ⟨478, true, (92283/500000)⟩, ⟨123, true, (97837/250000)⟩, ⟨59, true, (29481/200000)⟩, ⟨146, true, (96911/250000)⟩, ⟨137, true, (85609/250000)⟩, ⟨359, true, (391309/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 21, 85, 16, 83, 34, 62], ⟨179, true, (63179/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [46, 72, 42, 29, 15, 76, 3], ⟨468, true, (16487/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [57, 21, 27, 84, 92, 83, 14], ⟨236, true, (134499/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [58, 22, 28, 85, 90, 68, 67], ⟨456, true, (64861/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 36, 83, 1, 30, 20, 90], ⟨67, true, (41233/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [56, 3, 25, 84, 22, 92, 89], ⟨56, true, (184943/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [57, 4, 26, 85, 95, 21, 41], ⟨16, true, (173029/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [58, 5, 27, 86, 85, 73, 8], ⟨567, true, (20781/200000)⟩⟩]
def state42 : List Endpoint := [⟨567, true, (20781/200000)⟩, ⟨16, true, (173029/1000000)⟩, ⟨56, true, (184943/500000)⟩, ⟨67, true, (41233/250000)⟩, ⟨456, true, (64861/500000)⟩, ⟨236, true, (134499/1000000)⟩, ⟨468, true, (16487/100000)⟩, ⟨179, true, (63179/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [58, 46, 47, 86, 87, 4, 13], ⟨467, true, (138573/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [58, 72, 15, 45, 39, 24], ⟨17, true, (31623/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [59, 73, 16, 46, 13, 90], ⟨127, true, (66863/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [60, 74, 17, 47, 85, 78], ⟨157, true, (3809/31250)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [59, 12, 81, 85, 88, 20], ⟨346, true, (164567/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [60, 13, 82, 86, 87, 20], ⟨356, true, (158709/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [61, 14, 83, 87, 63, 43], ⟨146, false, (120197/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [0, 42, 6, 78, 90, 87, 85], ⟨378, true, (135887/1000000)⟩⟩]
def state43 : List Endpoint := [⟨378, true, (135887/1000000)⟩, ⟨146, false, (120197/200000)⟩, ⟨356, true, (158709/1000000)⟩, ⟨346, true, (164567/1000000)⟩, ⟨157, true, (3809/31250)⟩, ⟨127, true, (66863/250000)⟩, ⟨17, true, (31623/200000)⟩, ⟨467, true, (138573/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 43, 7, 79, 80, 78, 49], ⟨579, true, (129023/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [61, 44, 9, 5, 94, 93, 4], ⟨347, true, (114743/500000)⟩⟩, ⟨.polynomial 44, [104, 8, 81], ⟨14, true, (68823/200000)⟩⟩, ⟨.polynomial 76, [75, 13, 101], ⟨568, false, (413609/1000000)⟩⟩, ⟨.polynomial 45, [13, 102, 81], ⟨18, true, (359029/1000000)⟩⟩, ⟨.polynomial 46, [18, 100, 8], ⟨234, true, (196033/500000)⟩⟩, ⟨.polynomial 47, [19, 46, 8], ⟨235, true, (222719/500000)⟩⟩, ⟨.polynomial 72, [101, 12, 11], ⟨125, true, (24117/50000)⟩⟩]
def state44 : List Endpoint := [⟨125, true, (24117/50000)⟩, ⟨235, true, (222719/500000)⟩, ⟨234, true, (196033/500000)⟩, ⟨18, true, (359029/1000000)⟩, ⟨568, false, (413609/1000000)⟩, ⟨14, true, (68823/200000)⟩, ⟨347, true, (114743/500000)⟩, ⟨579, true, (129023/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨125, true, (24117/50000)⟩, ⟨235, true, (222719/500000)⟩, ⟨234, true, (196033/500000)⟩, ⟨18, true, (359029/1000000)⟩, ⟨568, false, (413609/1000000)⟩, ⟨14, true, (68823/200000)⟩, ⟨347, true, (114743/500000)⟩, ⟨579, true, (129023/1000000)⟩, ⟨378, true, (135887/1000000)⟩, ⟨157, true, (3809/31250)⟩, ⟨127, true, (66863/250000)⟩, ⟨467, true, (138573/1000000)⟩, ⟨567, true, (20781/200000)⟩, ⟨56, true, (184943/500000)⟩, ⟨67, true, (41233/250000)⟩, ⟨456, true, (64861/500000)⟩, ⟨236, true, (134499/1000000)⟩, ⟨468, true, (16487/100000)⟩, ⟨179, true, (63179/500000)⟩, ⟨169, true, (225193/1000000)⟩, ⟨578, true, (170391/1000000)⟩, ⟨123, true, (97837/250000)⟩, ⟨59, true, (29481/200000)⟩, ⟨137, true, (85609/250000)⟩, ⟨25, true, (102183/250000)⟩, ⟨279, true, (171987/1000000)⟩, ⟨357, true, (169353/1000000)⟩, ⟨479, true, (21799/200000)⟩, ⟨247, true, (96097/500000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (151637/250000)⟩, ⟨37, false, (30417/50000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12854827029/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (10043375240129/15687500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 41, 42, 45, 46, 47, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 49, [64, 25, 7], ⟨259, true, (39401/100000)⟩⟩, ⟨.polynomial 50, [7, 55, 28], ⟨349, true, (431481/1000000)⟩⟩, ⟨.polynomial 51, [28, 56, 9], ⟨359, true, (24461/62500)⟩⟩, ⟨.polynomial 52, [62, 58, 22], ⟨139, true, (411193/1000000)⟩⟩, ⟨.polynomial 53, [13, 24, 50], ⟨158, true, (385279/1000000)⟩⟩, ⟨.polynomial 54, [17, 12, 50], ⟨569, true, (40741/125000)⟩⟩, ⟨.polynomial 5, [68, 61, 4, 65, 39], ⟨346, true, (164583/1000000)⟩⟩, ⟨.polynomial 6, [67, 62, 4, 66, 40], ⟨356, true, (79359/500000)⟩⟩]
def state45 : List Endpoint := [⟨356, true, (79359/500000)⟩, ⟨346, true, (164583/1000000)⟩, ⟨569, true, (40741/125000)⟩, ⟨158, true, (385279/1000000)⟩, ⟨139, true, (411193/1000000)⟩, ⟨359, true, (24461/62500)⟩, ⟨349, true, (431481/1000000)⟩, ⟨259, true, (39401/100000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 73, [32, 71, 81, 9, 51], ⟨245, true, (199383/1000000)⟩⟩, ⟨.polynomial 58, [84, 71, 14, 30, 47], ⟨13, true, (227281/1000000)⟩⟩, ⟨.polynomial 59, [0, 59, 15, 33, 45], ⟨17, true, (158557/1000000)⟩⟩, ⟨.polynomial 10, [73, 59, 7, 64, 45], ⟨149, true, (131577/1000000)⟩⟩, ⟨.polynomial 77, [25, 68, 80, 4, 16], ⟨36, true, (14857/125000)⟩⟩, ⟨.polynomial 16, [72, 41, 70, 79, 36, 78, 53], ⟨167, true, (78411/500000)⟩⟩, ⟨.polynomial 60, [38, 37, 78, 4, 85, 35, 48], ⟨27, true, (112663/500000)⟩⟩, ⟨.polynomial 61, [28, 11, 9, 5, 37, 74, 49], ⟨69, true, (273681/1000000)⟩⟩]
def state46 : List Endpoint := [⟨69, true, (273681/1000000)⟩, ⟨27, true, (112663/500000)⟩, ⟨167, true, (78411/500000)⟩, ⟨36, true, (14857/125000)⟩, ⟨149, true, (131577/1000000)⟩, ⟨17, true, (158557/1000000)⟩, ⟨13, true, (227281/1000000)⟩, ⟨245, true, (199383/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 62, [7, 75, 31, 37, 81, 76, 51], ⟨256, true, (152711/1000000)⟩⟩, ⟨.polynomial 63, [8, 40, 69, 38, 81, 79, 51], ⟨247, true, (6033/31250)⟩⟩, ⟨.polynomial 64, [1, 14, 12, 39, 17, 77, 52], ⟨269, true, (64743/250000)⟩⟩, ⟨.polynomial 21, [32, 27, 87, 45, 89, 76, 50], ⟨568, true, (214607/1000000)⟩⟩, ⟨.polynomial 24, [96, 35, 94, 85, 44, 13, 59], ⟨46, true, (95537/500000)⟩⟩, ⟨.polynomial 65, [69, 27, 17, 73, 18, 70, 55], ⟨479, true, (21901/200000)⟩⟩, ⟨.polynomial 74, [24, 31, 84, 86, 43, 74, 60], ⟨357, true, (84841/500000)⟩⟩, ⟨.polynomial 66, [99, 3, 24, 91, 47, 79, 66], ⟨268, true, (56701/500000)⟩⟩]
def state47 : List Endpoint := [⟨268, true, (56701/500000)⟩, ⟨357, true, (84841/500000)⟩, ⟨479, true, (21901/200000)⟩, ⟨46, true, (95537/500000)⟩, ⟨568, true, (214607/1000000)⟩, ⟨269, true, (64743/250000)⟩, ⟨247, true, (6033/31250)⟩, ⟨256, true, (152711/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 67, [19, 79, 82, 18, 56, 43, 58], ⟨689, true, (86823/500000)⟩⟩, ⟨.polynomial 75, [26, 43, 25, 79, 46, 32, 59], ⟨279, true, (173001/1000000)⟩⟩, ⟨.polynomial 26, [11, 97, 90], ⟨25, true, (205663/500000)⟩⟩, ⟨.polynomial 27, [14, 41, 84], ⟨37, true, (94197/250000)⟩⟩, ⟨.polynomial 28, [100, 17, 77], ⟨14, true, (344557/1000000)⟩⟩, ⟨.polynomial 29, [8, 97, 46], ⟨48, true, (28059/62500)⟩⟩, ⟨.polynomial 31, [46, 95, 23], ⟨234, true, (196041/500000)⟩⟩, ⟨.polynomial 69, [47, 12, 86], ⟨239, true, (486471/1000000)⟩⟩]
def state48 : List Endpoint := [⟨239, true, (486471/1000000)⟩, ⟨234, true, (196041/500000)⟩, ⟨48, true, (28059/62500)⟩, ⟨14, true, (344557/1000000)⟩, ⟨37, true, (94197/250000)⟩, ⟨25, true, (205663/500000)⟩, ⟨279, true, (173001/1000000)⟩, ⟨689, true, (86823/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 70, [97, 8, 49], ⟨248, true, (46409/125000)⟩⟩, ⟨.polynomial 34, [16, 9, 13], ⟨258, true, (6009/12500)⟩⟩, ⟨.polynomial 35, [98, 8, 41], ⟨259, true, (24689/62500)⟩⟩, ⟨.polynomial 36, [41, 89, 13], ⟨349, true, (431991/1000000)⟩⟩, ⟨.polynomial 37, [13, 90, 43], ⟨359, true, (78341/200000)⟩⟩, ⟨.polynomial 38, [96, 94, 23], ⟨137, true, (171411/500000)⟩⟩, ⟨.polynomial 40, [87, 49, 24], ⟨146, true, (77679/200000)⟩⟩, ⟨.polynomial 41, [4, 83], ⟨59, true, (147809/1000000)⟩⟩]
def state49 : List Endpoint := [⟨59, true, (147809/1000000)⟩, ⟨146, true, (77679/200000)⟩, ⟨137, true, (171411/500000)⟩, ⟨359, true, (78341/200000)⟩, ⟨349, true, (431991/1000000)⟩, ⟨259, true, (24689/62500)⟩, ⟨258, true, (6009/12500)⟩, ⟨248, true, (46409/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨59, true, (147809/1000000)⟩, ⟨146, true, (77679/200000)⟩, ⟨137, true, (171411/500000)⟩, ⟨359, true, (78341/200000)⟩, ⟨349, true, (431991/1000000)⟩, ⟨258, true, (6009/12500)⟩, ⟨248, true, (46409/125000)⟩, ⟨239, true, (486471/1000000)⟩, ⟨234, true, (196041/500000)⟩, ⟨48, true, (28059/62500)⟩, ⟨14, true, (344557/1000000)⟩, ⟨37, true, (94197/250000)⟩, ⟨25, true, (205663/500000)⟩, ⟨279, true, (173001/1000000)⟩, ⟨689, true, (86823/500000)⟩, ⟨268, true, (56701/500000)⟩, ⟨357, true, (84841/500000)⟩, ⟨479, true, (21901/200000)⟩, ⟨247, true, (6033/31250)⟩, ⟨256, true, (152711/1000000)⟩, ⟨69, true, (273681/1000000)⟩, ⟨27, true, (112663/500000)⟩, ⟨167, true, (78411/500000)⟩, ⟨36, true, (14857/125000)⟩, ⟨149, true, (131577/1000000)⟩, ⟨13, true, (227281/1000000)⟩, ⟨356, true, (79359/500000)⟩, ⟨346, true, (164583/1000000)⟩, ⟨569, true, (40741/125000)⟩, ⟨139, true, (411193/1000000)⟩, ⟨18, true, (359029/1000000)⟩, ⟨347, true, (114743/500000)⟩, ⟨157, true, (3809/31250)⟩, ⟨127, true, (66863/250000)⟩, ⟨56, true, (184943/500000)⟩, ⟨67, true, (41233/250000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (151637/250000)⟩, ⟨37, false, (30417/50000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12854827029/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (10043375240129/15687500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 34, 36, 43, 46, 49, 50, 53, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 42, [8], ⟨123, true, (196041/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [52, 72, 79, 22, 10, 7, 59], ⟨478, true, (23141/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [53, 73, 80, 23, 79, 7], ⟨578, true, (42661/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 29, 37, 26, 79, 32, 58], ⟨169, true, (227279/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [54, 20, 82, 15, 80, 33, 59], ⟨179, true, (126761/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [43, 69, 40, 28, 14, 73, 3], ⟨468, true, (82707/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [54, 20, 26, 81, 89, 80, 13], ⟨236, true, (134749/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [55, 21, 27, 82, 87, 65, 64], ⟨456, true, (129849/1000000)⟩⟩]
def state50 : List Endpoint := [⟨456, true, (129849/1000000)⟩, ⟨236, true, (134749/1000000)⟩, ⟨468, true, (82707/500000)⟩, ⟨179, true, (126761/1000000)⟩, ⟨169, true, (227279/1000000)⟩, ⟨578, true, (42661/250000)⟩, ⟨478, true, (23141/125000)⟩, ⟨123, true, (196041/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [55, 35, 80, 1, 29, 19, 87], ⟨67, true, (165987/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [53, 3, 24, 81, 21, 89, 86], ⟨56, true, (370643/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [54, 4, 25, 82, 92, 20, 40], ⟨16, true, (17371/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [55, 5, 26, 83, 82, 70, 8], ⟨567, true, (5197/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [55, 44, 45, 83, 84, 4, 13], ⟨467, true, (69367/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [55, 69, 15, 44, 38, 23], ⟨17, true, (158881/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [56, 70, 16, 45, 13, 87], ⟨127, true, (33473/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [57, 71, 17, 46, 82, 75], ⟨157, true, (121943/1000000)⟩⟩]
def state51 : List Endpoint := [⟨157, true, (121943/1000000)⟩, ⟨127, true, (33473/125000)⟩, ⟨17, true, (158881/1000000)⟩, ⟨467, true, (69367/500000)⟩, ⟨567, true, (5197/50000)⟩, ⟨16, true, (17371/100000)⟩, ⟨56, true, (370643/1000000)⟩, ⟨67, true, (165987/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [56, 12, 78, 82, 85, 20], ⟨346, true, (82329/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [57, 13, 79, 83, 84, 20], ⟨356, true, (79383/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [58, 14, 80, 84, 60, 42], ⟨146, false, (600907/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [0, 41, 6, 75, 87, 84, 82], ⟨378, true, (67971/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 42, 7, 76, 77, 75, 48], ⟨579, true, (129049/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [58, 43, 9, 5, 91, 90, 4], ⟨347, true, (229541/1000000)⟩⟩, ⟨.polynomial 44, [101, 8, 78], ⟨14, true, (344881/1000000)⟩⟩, ⟨.polynomial 76, [72, 13, 98], ⟨568, false, (103213/250000)⟩⟩]
def state52 : List Endpoint := [⟨568, false, (103213/250000)⟩, ⟨14, true, (344881/1000000)⟩, ⟨347, true, (229541/1000000)⟩, ⟨579, true, (129049/1000000)⟩, ⟨378, true, (67971/500000)⟩, ⟨146, false, (600907/1000000)⟩, ⟨356, true, (79383/500000)⟩, ⟨346, true, (82329/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 45, [13, 99, 78], ⟨18, true, (35971/100000)⟩⟩, ⟨.polynomial 46, [18, 97, 8], ⟨234, true, (392407/1000000)⟩⟩, ⟨.polynomial 47, [19, 45, 8], ⟨235, true, (223113/500000)⟩⟩, ⟨.polynomial 72, [98, 12, 11], ⟨125, true, (482727/1000000)⟩⟩, ⟨.polynomial 49, [99, 41, 7], ⟨259, true, (7901/20000)⟩⟩, ⟨.polynomial 50, [7, 90, 46], ⟨349, true, (216023/500000)⟩⟩, ⟨.polynomial 51, [46, 91, 9], ⟨359, true, (391731/1000000)⟩⟩, ⟨.polynomial 52, [97, 93, 27], ⟨139, true, (413279/1000000)⟩⟩]
def state53 : List Endpoint := [⟨139, true, (413279/1000000)⟩, ⟨359, true, (391731/1000000)⟩, ⟨349, true, (216023/500000)⟩, ⟨259, true, (7901/20000)⟩, ⟨125, true, (482727/1000000)⟩, ⟨235, true, (223113/500000)⟩, ⟨234, true, (392407/1000000)⟩, ⟨18, true, (35971/100000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨139, true, (413279/1000000)⟩, ⟨359, true, (391731/1000000)⟩, ⟨349, true, (216023/500000)⟩, ⟨259, true, (7901/20000)⟩, ⟨125, true, (482727/1000000)⟩, ⟨235, true, (223113/500000)⟩, ⟨234, true, (392407/1000000)⟩, ⟨18, true, (35971/100000)⟩, ⟨568, false, (103213/250000)⟩, ⟨14, true, (344881/1000000)⟩, ⟨347, true, (229541/1000000)⟩, ⟨579, true, (129049/1000000)⟩, ⟨378, true, (67971/500000)⟩, ⟨157, true, (121943/1000000)⟩, ⟨127, true, (33473/125000)⟩, ⟨467, true, (69367/500000)⟩, ⟨567, true, (5197/50000)⟩, ⟨56, true, (370643/1000000)⟩, ⟨67, true, (165987/1000000)⟩, ⟨456, true, (129849/1000000)⟩, ⟨236, true, (134749/1000000)⟩, ⟨468, true, (82707/500000)⟩, ⟨179, true, (126761/1000000)⟩, ⟨169, true, (227279/1000000)⟩, ⟨578, true, (42661/250000)⟩, ⟨123, true, (196041/500000)⟩, ⟨59, true, (147809/1000000)⟩, ⟨137, true, (171411/500000)⟩, ⟨25, true, (205663/500000)⟩, ⟨357, true, (84841/500000)⟩, ⟨247, true, (6033/31250)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (151637/250000)⟩, ⟨37, false, (30417/50000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12854827029/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (10043375240129/15687500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 44, 48, 50, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 53, [13, 24, 48], ⟨158, true, (385587/1000000)⟩⟩, ⟨.polynomial 54, [17, 12, 48], ⟨569, true, (325989/1000000)⟩⟩, ⟨.polynomial 5, [66, 59, 4, 63, 37], ⟨346, true, (82333/500000)⟩⟩, ⟨.polynomial 6, [65, 60, 4, 64, 38], ⟨356, true, (15877/100000)⟩⟩, ⟨.polynomial 73, [32, 69, 79, 9, 49], ⟨245, true, (199999/1000000)⟩⟩, ⟨.polynomial 58, [82, 69, 14, 30, 45], ⟨13, true, (28489/125000)⟩⟩, ⟨.polynomial 59, [0, 57, 15, 33, 43], ⟨17, true, (6363/40000)⟩⟩, ⟨.polynomial 10, [71, 57, 7, 62, 43], ⟨149, true, (131871/1000000)⟩⟩]
def state54 : List Endpoint := [⟨149, true, (131871/1000000)⟩, ⟨17, true, (6363/40000)⟩, ⟨13, true, (28489/125000)⟩, ⟨245, true, (199999/1000000)⟩, ⟨356, true, (15877/100000)⟩, ⟨346, true, (82333/500000)⟩, ⟨569, true, (325989/1000000)⟩, ⟨158, true, (385587/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 77, [25, 66, 78, 4, 16], ⟨36, true, (14907/125000)⟩⟩, ⟨.polynomial 16, [70, 39, 68, 77, 36, 76, 51], ⟨167, true, (156997/1000000)⟩⟩, ⟨.polynomial 60, [38, 37, 76, 4, 83, 35, 46], ⟨27, true, (45333/200000)⟩⟩, ⟨.polynomial 61, [28, 11, 9, 5, 37, 72, 47], ⟨69, true, (68803/250000)⟩⟩, ⟨.polynomial 62, [7, 73, 31, 37, 79, 74, 49], ⟨256, true, (76471/500000)⟩⟩, ⟨.polynomial 63, [8, 40, 67, 38, 79, 77, 49], ⟨247, true, (193463/1000000)⟩⟩, ⟨.polynomial 64, [1, 14, 12, 39, 17, 75, 50], ⟨269, true, (51971/200000)⟩⟩, ⟨.polynomial 21, [32, 27, 85, 44, 87, 74, 48], ⟨568, true, (10743/50000)⟩⟩]
def state55 : List Endpoint := [⟨568, true, (10743/50000)⟩, ⟨269, true, (51971/200000)⟩, ⟨247, true, (193463/1000000)⟩, ⟨256, true, (76471/500000)⟩, ⟨69, true, (68803/250000)⟩, ⟨27, true, (45333/200000)⟩, ⟨167, true, (156997/1000000)⟩, ⟨36, true, (14907/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 24, [94, 35, 92, 83, 44, 13, 57], ⟨46, true, (95851/500000)⟩⟩, ⟨.polynomial 65, [67, 27, 17, 71, 18, 68, 53], ⟨479, true, (10977/100000)⟩⟩, ⟨.polynomial 74, [24, 31, 82, 84, 43, 72, 58], ⟨357, true, (21229/125000)⟩⟩, ⟨.polynomial 66, [97, 3, 24, 89, 47, 77, 64], ⟨268, true, (113787/1000000)⟩⟩, ⟨.polynomial 67, [19, 77, 80, 18, 54, 43, 56], ⟨689, true, (173967/1000000)⟩⟩, ⟨.polynomial 75, [26, 43, 25, 77, 46, 32, 57], ⟨279, true, (173481/1000000)⟩⟩, ⟨.polynomial 26, [11, 95, 88], ⟨25, true, (82533/200000)⟩⟩, ⟨.polynomial 27, [14, 41, 82], ⟨37, true, (378243/1000000)⟩⟩]
def state56 : List Endpoint := [⟨37, true, (378243/1000000)⟩, ⟨25, true, (82533/200000)⟩, ⟨279, true, (173481/1000000)⟩, ⟨689, true, (173967/1000000)⟩, ⟨268, true, (113787/1000000)⟩, ⟨357, true, (21229/125000)⟩, ⟨479, true, (10977/100000)⟩, ⟨46, true, (95851/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 28, [98, 17, 75], ⟨14, true, (13803/40000)⟩⟩, ⟨.polynomial 29, [8, 95, 46], ⟨48, true, (112529/250000)⟩⟩, ⟨.polynomial 31, [46, 93, 23], ⟨234, true, (78483/200000)⟩⟩, ⟨.polynomial 69, [47, 12, 84], ⟨239, true, (121901/250000)⟩⟩, ⟨.polynomial 70, [95, 8, 49], ⟨248, true, (372201/1000000)⟩⟩, ⟨.polynomial 34, [16, 9, 13], ⟨258, true, (481589/1000000)⟩⟩, ⟨.polynomial 35, [96, 8, 41], ⟨259, true, (39553/100000)⟩⟩, ⟨.polynomial 36, [41, 87, 13], ⟨349, true, (432311/1000000)⟩⟩]
def state57 : List Endpoint := [⟨349, true, (432311/1000000)⟩, ⟨259, true, (39553/100000)⟩, ⟨258, true, (481589/1000000)⟩, ⟨248, true, (372201/1000000)⟩, ⟨239, true, (121901/250000)⟩, ⟨234, true, (78483/200000)⟩, ⟨48, true, (112529/250000)⟩, ⟨14, true, (13803/40000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 37, [13, 88, 43], ⟨359, true, (391881/1000000)⟩⟩, ⟨.polynomial 38, [94, 92, 23], ⟨137, true, (342997/1000000)⟩⟩, ⟨.polynomial 40, [85, 49, 24], ⟨146, true, (388731/1000000)⟩⟩, ⟨.polynomial 41, [4, 81], ⟨59, true, (73999/500000)⟩⟩, ⟨.polynomial 42, [9], ⟨123, true, (78483/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [83, 103, 110, 26, 11, 8, 90], ⟨478, true, (185433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [84, 104, 111, 27, 110, 8], ⟨578, true, (17077/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 35, 56, 30, 110, 39, 89], ⟨169, true, (57109/250000)⟩⟩]
def state58 : List Endpoint := [⟨169, true, (57109/250000)⟩, ⟨578, true, (17077/100000)⟩, ⟨478, true, (185433/1000000)⟩, ⟨123, true, (78483/200000)⟩, ⟨59, true, (73999/500000)⟩, ⟨146, true, (388731/1000000)⟩, ⟨137, true, (342997/1000000)⟩, ⟨359, true, (391881/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨169, true, (57109/250000)⟩, ⟨578, true, (17077/100000)⟩, ⟨478, true, (185433/1000000)⟩, ⟨123, true, (78483/200000)⟩, ⟨59, true, (73999/500000)⟩, ⟨146, true, (388731/1000000)⟩, ⟨137, true, (342997/1000000)⟩, ⟨359, true, (391881/1000000)⟩, ⟨349, true, (432311/1000000)⟩, ⟨239, true, (121901/250000)⟩, ⟨48, true, (112529/250000)⟩, ⟨14, true, (13803/40000)⟩, ⟨37, true, (378243/1000000)⟩, ⟨25, true, (82533/200000)⟩, ⟨279, true, (173481/1000000)⟩, ⟨689, true, (173967/1000000)⟩, ⟨268, true, (113787/1000000)⟩, ⟨357, true, (21229/125000)⟩, ⟨479, true, (10977/100000)⟩, ⟨247, true, (193463/1000000)⟩, ⟨256, true, (76471/500000)⟩, ⟨69, true, (68803/250000)⟩, ⟨27, true, (45333/200000)⟩, ⟨167, true, (156997/1000000)⟩, ⟨36, true, (14907/125000)⟩, ⟨149, true, (131871/1000000)⟩, ⟨13, true, (28489/125000)⟩, ⟨346, true, (82333/500000)⟩, ⟨569, true, (325989/1000000)⟩, ⟨139, true, (413279/1000000)⟩, ⟨18, true, (35971/100000)⟩, ⟨347, true, (229541/1000000)⟩, ⟨157, true, (121943/1000000)⟩, ⟨127, true, (33473/125000)⟩, ⟨67, true, (165987/1000000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (151637/250000)⟩, ⟨37, false, (30417/50000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12854827029/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (10043375240129/15687500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 34, 37, 38, 40, 47, 50, 53, 54, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [49, 17, 77, 12, 75, 29, 54], ⟨179, true, (126983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [38, 64, 35, 25, 11, 68, 3], ⟨468, true, (82857/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [49, 17, 23, 76, 84, 75, 11], ⟨236, true, (134869/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [50, 18, 24, 77, 82, 60, 59], ⟨456, true, (129917/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [50, 31, 75, 1, 26, 16, 82], ⟨67, true, (166543/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [48, 3, 21, 76, 18, 84, 81], ⟨56, true, (371039/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [49, 4, 22, 77, 87, 17, 36], ⟨16, true, (87021/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [50, 5, 23, 78, 77, 65, 8], ⟨567, true, (51979/500000)⟩⟩]
def state59 : List Endpoint := [⟨567, true, (51979/500000)⟩, ⟨16, true, (87021/500000)⟩, ⟨56, true, (371039/1000000)⟩, ⟨67, true, (166543/1000000)⟩, ⟨456, true, (129917/1000000)⟩, ⟨236, true, (134869/1000000)⟩, ⟨468, true, (82857/500000)⟩, ⟨179, true, (126983/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [50, 40, 41, 78, 79, 4, 13], ⟨467, true, (13881/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [50, 64, 15, 40, 35, 20], ⟨17, true, (7961/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [51, 65, 16, 41, 13, 82], ⟨127, true, (53587/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [52, 66, 17, 42, 77, 70], ⟨157, true, (121967/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [51, 12, 73, 77, 80, 20], ⟨346, true, (5147/31250)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [52, 13, 74, 78, 79, 20], ⟨356, true, (19849/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [53, 14, 75, 79, 55, 39], ⟨146, false, (18777/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [0, 38, 6, 70, 82, 79, 77], ⟨378, true, (135969/1000000)⟩⟩]
def state60 : List Endpoint := [⟨378, true, (135969/1000000)⟩, ⟨146, false, (18777/31250)⟩, ⟨356, true, (19849/125000)⟩, ⟨346, true, (5147/31250)⟩, ⟨157, true, (121967/1000000)⟩, ⟨127, true, (53587/200000)⟩, ⟨17, true, (7961/50000)⟩, ⟨467, true, (13881/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 39, 7, 71, 72, 70, 44], ⟨579, true, (129061/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [53, 40, 9, 5, 86, 85, 4], ⟨347, true, (3587/15625)⟩⟩, ⟨.polynomial 44, [96, 8, 73], ⟨14, true, (17261/50000)⟩⟩, ⟨.polynomial 76, [67, 13, 93], ⟨568, false, (51557/125000)⟩⟩, ⟨.polynomial 45, [13, 94, 73], ⟨18, true, (180021/500000)⟩⟩, ⟨.polynomial 46, [18, 92, 8], ⟨234, true, (392573/1000000)⟩⟩, ⟨.polynomial 47, [19, 42, 8], ⟨235, true, (446603/1000000)⟩⟩, ⟨.polynomial 72, [93, 12, 11], ⟨125, true, (241451/500000)⟩⟩]
def state61 : List Endpoint := [⟨125, true, (241451/500000)⟩, ⟨235, true, (446603/1000000)⟩, ⟨234, true, (392573/1000000)⟩, ⟨18, true, (180021/500000)⟩, ⟨568, false, (51557/125000)⟩, ⟨14, true, (17261/50000)⟩, ⟨347, true, (3587/15625)⟩, ⟨579, true, (129061/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 49, [94, 38, 7], ⟨259, true, (197771/500000)⟩⟩, ⟨.polynomial 50, [7, 85, 43], ⟨349, true, (216169/500000)⟩⟩, ⟨.polynomial 51, [43, 86, 9], ⟨359, true, (391893/1000000)⟩⟩, ⟨.polynomial 52, [92, 88, 27], ⟨139, true, (103609/250000)⟩⟩, ⟨.polynomial 53, [16, 29, 80], ⟨158, true, (385737/1000000)⟩⟩, ⟨.polynomial 54, [21, 12, 80], ⟨569, true, (326019/1000000)⟩⟩, ⟨.polynomial 5, [98, 91, 4, 95, 69], ⟨346, true, (41177/250000)⟩⟩, ⟨.polynomial 6, [97, 92, 4, 96, 70], ⟨356, true, (79397/500000)⟩⟩]
def state62 : List Endpoint := [⟨356, true, (79397/500000)⟩, ⟨346, true, (41177/250000)⟩, ⟨569, true, (326019/1000000)⟩, ⟨158, true, (385737/1000000)⟩, ⟨139, true, (103609/250000)⟩, ⟨359, true, (391893/1000000)⟩, ⟨349, true, (216169/500000)⟩, ⟨259, true, (197771/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨356, true, (79397/500000)⟩, ⟨346, true, (41177/250000)⟩, ⟨569, true, (326019/1000000)⟩, ⟨158, true, (385737/1000000)⟩, ⟨139, true, (103609/250000)⟩, ⟨359, true, (391893/1000000)⟩, ⟨259, true, (197771/500000)⟩, ⟨125, true, (241451/500000)⟩, ⟨235, true, (446603/1000000)⟩, ⟨234, true, (392573/1000000)⟩, ⟨18, true, (180021/500000)⟩, ⟨568, false, (51557/125000)⟩, ⟨14, true, (17261/50000)⟩, ⟨347, true, (3587/15625)⟩, ⟨579, true, (129061/1000000)⟩, ⟨378, true, (135969/1000000)⟩, ⟨157, true, (121967/1000000)⟩, ⟨127, true, (53587/200000)⟩, ⟨467, true, (13881/100000)⟩, ⟨56, true, (371039/1000000)⟩, ⟨67, true, (166543/1000000)⟩, ⟨456, true, (129917/1000000)⟩, ⟨236, true, (134869/1000000)⟩, ⟨468, true, (82857/500000)⟩, ⟨179, true, (126983/1000000)⟩, ⟨169, true, (57109/250000)⟩, ⟨123, true, (78483/200000)⟩, ⟨59, true, (73999/500000)⟩, ⟨137, true, (342997/1000000)⟩, ⟨25, true, (82533/200000)⟩, ⟨357, true, (21229/125000)⟩, ⟨247, true, (193463/1000000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (151637/250000)⟩, ⟨37, false, (30417/50000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12854827029/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (10043375240129/15687500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 23, 26, 27, 28, 29, 30, 31, 32, 35, 36, 38, 45, 49, 51, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 73, [29, 66, 76, 8, 46], ⟨245, true, (50077/250000)⟩⟩, ⟨.polynomial 58, [79, 66, 13, 27, 42], ⟨13, true, (114097/500000)⟩⟩, ⟨.polynomial 59, [0, 54, 14, 30, 40], ⟨17, true, (79653/500000)⟩⟩, ⟨.polynomial 10, [68, 54, 7, 59, 40], ⟨149, true, (66017/500000)⟩⟩, ⟨.polynomial 77, [23, 63, 75, 4, 15], ⟨36, true, (59733/500000)⟩⟩, ⟨.polynomial 16, [67, 36, 65, 74, 33, 73, 48], ⟨167, true, (157079/1000000)⟩⟩, ⟨.polynomial 60, [35, 34, 73, 4, 80, 32, 43], ⟨27, true, (28417/125000)⟩⟩, ⟨.polynomial 61, [26, 11, 9, 5, 34, 69, 44], ⟨69, true, (276021/1000000)⟩⟩]
def state63 : List Endpoint := [⟨69, true, (276021/1000000)⟩, ⟨27, true, (28417/125000)⟩, ⟨167, true, (157079/1000000)⟩, ⟨36, true, (59733/500000)⟩, ⟨149, true, (66017/500000)⟩, ⟨17, true, (79653/500000)⟩, ⟨13, true, (114097/500000)⟩, ⟨245, true, (50077/250000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 62, [7, 70, 29, 34, 76, 71, 46], ⟨256, true, (30611/200000)⟩⟩, ⟨.polynomial 63, [8, 37, 64, 35, 76, 74, 46], ⟨247, true, (193659/1000000)⟩⟩, ⟨.polynomial 78, [78, 38, 28, 36, 0, 72, 48], ⟨267, true, (7443/62500)⟩⟩, ⟨.polynomial 64, [2, 15, 13, 37, 17, 73, 48], ⟨269, true, (2603/10000)⟩⟩, ⟨.polynomial 21, [31, 27, 83, 42, 85, 72, 46], ⟨568, true, (53747/250000)⟩⟩, ⟨.polynomial 24, [92, 34, 90, 81, 42, 14, 55], ⟨46, true, (96013/500000)⟩⟩, ⟨.polynomial 65, [65, 27, 18, 69, 19, 66, 51], ⟨479, true, (109913/1000000)⟩⟩, ⟨.polynomial 74, [24, 31, 80, 82, 41, 70, 56], ⟨357, true, (169901/1000000)⟩⟩]
def state64 : List Endpoint := [⟨357, true, (169901/1000000)⟩, ⟨479, true, (109913/1000000)⟩, ⟨46, true, (96013/500000)⟩, ⟨568, true, (53747/250000)⟩, ⟨269, true, (2603/10000)⟩, ⟨267, true, (7443/62500)⟩, ⟨247, true, (193659/1000000)⟩, ⟨256, true, (30611/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 66, [95, 3, 24, 87, 45, 75, 62], ⟨268, true, (113983/1000000)⟩⟩, ⟨.polynomial 67, [20, 75, 78, 19, 52, 42, 54], ⟨689, true, (87071/500000)⟩⟩, ⟨.polynomial 75, [26, 42, 25, 75, 44, 32, 55], ⟨279, true, (86861/500000)⟩⟩, ⟨.polynomial 26, [12, 93, 86], ⟨25, true, (51667/125000)⟩⟩, ⟨.polynomial 27, [15, 40, 80], ⟨37, true, (379009/1000000)⟩⟩, ⟨.polynomial 28, [96, 18, 73], ⟨14, true, (172653/500000)⟩⟩, ⟨.polynomial 29, [8, 93, 45], ⟨48, true, (22537/50000)⟩⟩, ⟨.polynomial 31, [45, 91, 24], ⟨234, true, (392577/1000000)⟩⟩]
def state65 : List Endpoint := [⟨234, true, (392577/1000000)⟩, ⟨48, true, (22537/50000)⟩, ⟨14, true, (172653/500000)⟩, ⟨37, true, (379009/1000000)⟩, ⟨25, true, (51667/125000)⟩, ⟨279, true, (86861/500000)⟩, ⟨689, true, (87071/500000)⟩, ⟨268, true, (113983/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 69, [46, 12, 82], ⟨239, true, (488169/1000000)⟩⟩, ⟨.polynomial 70, [93, 8, 48], ⟨248, true, (372697/1000000)⟩⟩, ⟨.polynomial 34, [17, 9, 13], ⟨258, true, (241013/500000)⟩⟩, ⟨.polynomial 35, [94, 8, 41], ⟨259, true, (395783/1000000)⟩⟩, ⟨.polynomial 36, [41, 85, 13], ⟨349, true, (432481/1000000)⟩⟩, ⟨.polynomial 37, [13, 86, 43], ⟨359, true, (195981/500000)⟩⟩, ⟨.polynomial 38, [92, 90, 24], ⟨137, true, (343079/1000000)⟩⟩, ⟨.polynomial 40, [83, 49, 25], ⟨146, true, (388889/1000000)⟩⟩]
def state66 : List Endpoint := [⟨146, true, (388889/1000000)⟩, ⟨137, true, (343079/1000000)⟩, ⟨359, true, (195981/500000)⟩, ⟨349, true, (432481/1000000)⟩, ⟨259, true, (395783/1000000)⟩, ⟨258, true, (241013/500000)⟩, ⟨248, true, (372697/1000000)⟩, ⟨239, true, (488169/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 41, [4, 79], ⟨59, true, (148093/1000000)⟩⟩, ⟨.polynomial 42, [9], ⟨123, true, (392577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [81, 101, 108, 27, 11, 8, 88], ⟨478, true, (46399/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [82, 102, 109, 28, 108, 8], ⟨578, true, (170833/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 36, 55, 31, 108, 40, 87], ⟨169, true, (22907/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 21, 111, 16, 109, 41, 88], ⟨179, true, (25421/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [72, 98, 58, 33, 15, 102, 3], ⟨468, true, (165873/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [83, 21, 31, 110, 118, 109, 14], ⟨236, true, (134929/1000000)⟩⟩]
def state67 : List Endpoint := [⟨236, true, (134929/1000000)⟩, ⟨468, true, (165873/1000000)⟩, ⟨179, true, (25421/200000)⟩, ⟨169, true, (22907/100000)⟩, ⟨578, true, (170833/1000000)⟩, ⟨478, true, (46399/250000)⟩, ⟨123, true, (392577/1000000)⟩, ⟨59, true, (148093/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨236, true, (134929/1000000)⟩, ⟨468, true, (165873/1000000)⟩, ⟨179, true, (25421/200000)⟩, ⟨169, true, (22907/100000)⟩, ⟨578, true, (170833/1000000)⟩, ⟨123, true, (392577/1000000)⟩, ⟨59, true, (148093/1000000)⟩, ⟨146, true, (388889/1000000)⟩, ⟨137, true, (343079/1000000)⟩, ⟨359, true, (195981/500000)⟩, ⟨349, true, (432481/1000000)⟩, ⟨14, true, (172653/500000)⟩, ⟨37, true, (379009/1000000)⟩, ⟨25, true, (51667/125000)⟩, ⟨279, true, (86861/500000)⟩, ⟨689, true, (87071/500000)⟩, ⟨268, true, (113983/1000000)⟩, ⟨357, true, (169901/1000000)⟩, ⟨479, true, (109913/1000000)⟩, ⟨267, true, (7443/62500)⟩, ⟨247, true, (193659/1000000)⟩, ⟨256, true, (30611/200000)⟩, ⟨69, true, (276021/1000000)⟩, ⟨27, true, (28417/125000)⟩, ⟨167, true, (157079/1000000)⟩, ⟨149, true, (66017/500000)⟩, ⟨13, true, (114097/500000)⟩, ⟨346, true, (41177/250000)⟩, ⟨569, true, (326019/1000000)⟩, ⟨18, true, (180021/500000)⟩, ⟨347, true, (3587/15625)⟩, ⟨157, true, (121967/1000000)⟩, ⟨127, true, (53587/200000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (151637/250000)⟩, ⟨37, false, (30417/50000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12854827029/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (10043375240129/15687500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32, 33, 34, 36, 38, 41, 42, 50, 53, 56, 57, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [45, 15, 22, 72, 77, 55, 54], ⟨456, true, (64977/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [45, 28, 70, 1, 24, 13, 77], ⟨67, true, (166827/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [43, 3, 18, 71, 15, 79, 76], ⟨56, true, (9281/25000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [44, 4, 19, 72, 82, 14, 32], ⟨16, true, (174203/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [45, 5, 20, 73, 72, 60, 8], ⟨567, true, (103967/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [45, 36, 37, 73, 74, 4, 12], ⟨467, true, (138847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [45, 59, 14, 36, 32, 17], ⟨17, true, (39843/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [46, 60, 15, 37, 12, 77], ⟨127, true, (134003/500000)⟩⟩]
def state68 : List Endpoint := [⟨127, true, (134003/500000)⟩, ⟨17, true, (39843/250000)⟩, ⟨467, true, (138847/1000000)⟩, ⟨567, true, (103967/1000000)⟩, ⟨16, true, (174203/1000000)⟩, ⟨56, true, (9281/25000)⟩, ⟨67, true, (166827/1000000)⟩, ⟨456, true, (64977/500000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [47, 61, 16, 38, 72, 65], ⟨157, true, (121979/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [46, 12, 68, 72, 75, 19], ⟨346, true, (164729/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [47, 13, 69, 73, 74, 19], ⟨356, true, (39701/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [48, 14, 70, 74, 50, 36], ⟨146, false, (15021/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [0, 36, 6, 65, 77, 74, 72], ⟨378, true, (67991/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 37, 7, 66, 67, 65, 41], ⟨579, true, (129067/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [48, 38, 9, 5, 81, 80, 4], ⟨347, true, (229583/1000000)⟩⟩, ⟨.polynomial 44, [91, 8, 68], ⟨14, true, (86343/250000)⟩⟩]
def state69 : List Endpoint := [⟨14, true, (86343/250000)⟩, ⟨347, true, (229583/1000000)⟩, ⟨579, true, (129067/1000000)⟩, ⟨378, true, (67991/500000)⟩, ⟨146, false, (15021/25000)⟩, ⟨356, true, (39701/250000)⟩, ⟨346, true, (164729/1000000)⟩, ⟨157, true, (121979/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 76, [62, 13, 88], ⟨568, false, (82451/200000)⟩⟩, ⟨.polynomial 45, [13, 89, 68], ⟨18, true, (360203/1000000)⟩⟩, ⟨.polynomial 47, [18, 39, 7], ⟨235, true, (111697/250000)⟩⟩, ⟨.polynomial 48, [19, 38, 80], ⟨237, true, (347017/1000000)⟩⟩, ⟨.polynomial 72, [88, 12, 11], ⟨125, true, (96597/200000)⟩⟩, ⟨.polynomial 49, [89, 35, 7], ⟨259, true, (395789/1000000)⟩⟩, ⟨.polynomial 50, [7, 80, 40], ⟨349, true, (27031/62500)⟩⟩, ⟨.polynomial 51, [40, 81, 9], ⟨359, true, (12249/31250)⟩⟩]
def state70 : List Endpoint := [⟨359, true, (12249/31250)⟩, ⟨349, true, (27031/62500)⟩, ⟨259, true, (395789/1000000)⟩, ⟨125, true, (96597/200000)⟩, ⟨237, true, (347017/1000000)⟩, ⟨235, true, (111697/250000)⟩, ⟨18, true, (360203/1000000)⟩, ⟨568, false, (82451/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 52, [87, 83, 27], ⟨139, true, (41507/100000)⟩⟩, ⟨.polynomial 53, [16, 29, 75], ⟨158, true, (96453/250000)⟩⟩, ⟨.polynomial 54, [21, 12, 75], ⟨569, true, (163017/500000)⟩⟩, ⟨.polynomial 5, [93, 86, 4, 90, 64], ⟨346, true, (41183/250000)⟩⟩, ⟨.polynomial 6, [92, 87, 4, 91, 65], ⟨356, true, (31761/200000)⟩⟩, ⟨.polynomial 73, [42, 96, 106, 10, 76], ⟨245, true, (200461/1000000)⟩⟩, ⟨.polynomial 58, [109, 96, 14, 35, 72], ⟨13, true, (114163/500000)⟩⟩, ⟨.polynomial 59, [0, 84, 15, 39, 70], ⟨17, true, (39853/250000)⟩⟩]
def state71 : List Endpoint := [⟨17, true, (39853/250000)⟩, ⟨13, true, (114163/500000)⟩, ⟨245, true, (200461/1000000)⟩, ⟨356, true, (31761/200000)⟩, ⟨346, true, (41183/250000)⟩, ⟨569, true, (163017/500000)⟩, ⟨158, true, (96453/250000)⟩, ⟨139, true, (41507/100000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨17, true, (39853/250000)⟩, ⟨13, true, (114163/500000)⟩, ⟨245, true, (200461/1000000)⟩, ⟨356, true, (31761/200000)⟩, ⟨346, true, (41183/250000)⟩, ⟨569, true, (163017/500000)⟩, ⟨158, true, (96453/250000)⟩, ⟨139, true, (41507/100000)⟩, ⟨359, true, (12249/31250)⟩, ⟨259, true, (395789/1000000)⟩, ⟨125, true, (96597/200000)⟩, ⟨237, true, (347017/1000000)⟩, ⟨235, true, (111697/250000)⟩, ⟨18, true, (360203/1000000)⟩, ⟨568, false, (82451/200000)⟩, ⟨347, true, (229583/1000000)⟩, ⟨579, true, (129067/1000000)⟩, ⟨378, true, (67991/500000)⟩, ⟨157, true, (121979/1000000)⟩, ⟨127, true, (134003/500000)⟩, ⟨467, true, (138847/1000000)⟩, ⟨56, true, (9281/25000)⟩, ⟨67, true, (166827/1000000)⟩, ⟨456, true, (64977/500000)⟩, ⟨236, true, (134929/1000000)⟩, ⟨468, true, (165873/1000000)⟩, ⟨179, true, (25421/200000)⟩, ⟨169, true, (22907/100000)⟩, ⟨123, true, (392577/1000000)⟩, ⟨59, true, (148093/1000000)⟩, ⟨137, true, (343079/1000000)⟩, ⟨25, true, (51667/125000)⟩, ⟨357, true, (169901/1000000)⟩, ⟨247, true, (193659/1000000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (151637/250000)⟩, ⟨37, false, (30417/50000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12854827029/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (10043375240129/15687500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 23, 24, 26, 29, 30, 31, 32, 33, 34, 35, 37, 38, 40, 45, 49, 52, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 10, [65, 51, 7, 56, 39], ⟨149, true, (132123/1000000)⟩⟩, ⟨.polynomial 77, [22, 60, 72, 4, 15], ⟨36, true, (29893/250000)⟩⟩, ⟨.polynomial 16, [64, 35, 62, 71, 32, 70, 47], ⟨167, true, (157119/1000000)⟩⟩, ⟨.polynomial 60, [34, 33, 70, 4, 77, 31, 42], ⟨27, true, (227669/1000000)⟩⟩, ⟨.polynomial 61, [25, 11, 9, 5, 33, 66, 43], ⟨69, true, (8639/31250)⟩⟩, ⟨.polynomial 62, [7, 67, 28, 33, 73, 68, 45], ⟨256, true, (19139/125000)⟩⟩, ⟨.polynomial 63, [8, 36, 61, 34, 73, 71, 45], ⟨247, true, (38751/200000)⟩⟩, ⟨.polynomial 64, [1, 14, 12, 35, 16, 69, 46], ⟨269, true, (260531/1000000)⟩⟩]
def state72 : List Endpoint := [⟨269, true, (260531/1000000)⟩, ⟨247, true, (38751/200000)⟩, ⟨256, true, (19139/125000)⟩, ⟨69, true, (8639/31250)⟩, ⟨27, true, (227669/1000000)⟩, ⟨167, true, (157119/1000000)⟩, ⟨36, true, (29893/250000)⟩, ⟨149, true, (132123/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 21, [29, 25, 79, 40, 81, 68, 44], ⟨568, true, (53763/250000)⟩⟩, ⟨.polynomial 22, [21, 61, 76, 74, 20, 65, 52], ⟨357, true, (8497/50000)⟩⟩, ⟨.polynomial 24, [89, 33, 87, 78, 41, 14, 54], ⟨46, true, (19219/100000)⟩⟩, ⟨.polynomial 65, [62, 26, 18, 66, 19, 63, 50], ⟨479, true, (10999/100000)⟩⟩, ⟨.polynomial 66, [91, 3, 24, 83, 43, 71, 59], ⟨268, true, (114081/1000000)⟩⟩, ⟨.polynomial 67, [19, 71, 74, 18, 50, 40, 52], ⟨689, true, (43559/250000)⟩⟩, ⟨.polynomial 75, [26, 40, 24, 71, 42, 30, 53], ⟨279, true, (86923/500000)⟩⟩, ⟨.polynomial 26, [11, 89, 82], ⟨25, true, (413669/1000000)⟩⟩]
def state73 : List Endpoint := [⟨25, true, (413669/1000000)⟩, ⟨279, true, (86923/500000)⟩, ⟨689, true, (43559/250000)⟩, ⟨268, true, (114081/1000000)⟩, ⟨479, true, (10999/100000)⟩, ⟨46, true, (19219/100000)⟩, ⟨357, true, (8497/50000)⟩, ⟨568, true, (53763/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 27, [14, 38, 76], ⟨37, true, (379399/1000000)⟩⟩, ⟨.polynomial 28, [92, 17, 69], ⟨14, true, (86353/250000)⟩⟩, ⟨.polynomial 29, [7, 89, 43], ⟨48, true, (451063/1000000)⟩⟩, ⟨.polynomial 31, [43, 87, 23], ⟨234, true, (392661/1000000)⟩⟩, ⟨.polynomial 69, [44, 12, 78], ⟨239, true, (24423/50000)⟩⟩, ⟨.polynomial 70, [89, 8, 46], ⟨248, true, (186477/500000)⟩⟩, ⟨.polynomial 34, [16, 9, 13], ⟨258, true, (96449/200000)⟩⟩, ⟨.polynomial 36, [38, 80, 11], ⟨349, true, (432573/1000000)⟩⟩]
def state74 : List Endpoint := [⟨349, true, (432573/1000000)⟩, ⟨258, true, (96449/200000)⟩, ⟨248, true, (186477/500000)⟩, ⟨239, true, (24423/50000)⟩, ⟨234, true, (392661/1000000)⟩, ⟨48, true, (451063/1000000)⟩, ⟨14, true, (86353/250000)⟩, ⟨37, true, (379399/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 37, [14, 81, 40], ⟨359, true, (392007/1000000)⟩⟩, ⟨.polynomial 38, [87, 85, 22], ⟨137, true, (343119/1000000)⟩⟩, ⟨.polynomial 40, [78, 46, 23], ⟨146, true, (194483/500000)⟩⟩, ⟨.polynomial 42, [7], ⟨123, true, (392661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [76, 95, 102, 24, 9, 6, 82], ⟨478, true, (2321/12500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [77, 96, 103, 25, 102, 6], ⟨578, true, (34173/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [77, 33, 51, 28, 102, 37, 81], ⟨169, true, (229413/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [67, 91, 53, 29, 12, 95, 2], ⟨468, true, (33191/200000)⟩⟩]
def state75 : List Endpoint := [⟨468, true, (33191/200000)⟩, ⟨169, true, (229413/1000000)⟩, ⟨578, true, (34173/200000)⟩, ⟨478, true, (2321/12500)⟩, ⟨123, true, (392661/1000000)⟩, ⟨146, true, (194483/500000)⟩, ⟨137, true, (343119/1000000)⟩, ⟨359, true, (392007/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨468, true, (33191/200000)⟩, ⟨169, true, (229413/1000000)⟩, ⟨578, true, (34173/200000)⟩, ⟨123, true, (392661/1000000)⟩, ⟨146, true, (194483/500000)⟩, ⟨137, true, (343119/1000000)⟩, ⟨359, true, (392007/1000000)⟩, ⟨349, true, (432573/1000000)⟩, ⟨239, true, (24423/50000)⟩, ⟨14, true, (86353/250000)⟩, ⟨37, true, (379399/1000000)⟩, ⟨25, true, (413669/1000000)⟩, ⟨279, true, (86923/500000)⟩, ⟨689, true, (43559/250000)⟩, ⟨268, true, (114081/1000000)⟩, ⟨479, true, (10999/100000)⟩, ⟨247, true, (38751/200000)⟩, ⟨256, true, (19139/125000)⟩, ⟨69, true, (8639/31250)⟩, ⟨27, true, (227669/1000000)⟩, ⟨167, true, (157119/1000000)⟩, ⟨149, true, (132123/1000000)⟩, ⟨346, true, (41183/250000)⟩, ⟨569, true, (163017/500000)⟩, ⟨18, true, (360203/1000000)⟩, ⟨347, true, (229583/1000000)⟩, ⟨157, true, (121979/1000000)⟩, ⟨127, true, (134003/500000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, false, (151637/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12854827029/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 4, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 19, 20, 25, 26, 27, 28, 29, 31, 36, 37, 45, 47, 50, 51, 66, 67, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [38, 13, 18, 60, 66, 59, 8], ⟨236, true, (1687/12500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [39, 14, 19, 61, 64, 46, 45], ⟨456, true, (64987/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [39, 24, 59, 1, 21, 12, 64], ⟨67, true, (166969/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [38, 3, 17, 60, 68, 12, 27], ⟨16, true, (87141/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [39, 4, 18, 61, 60, 50, 6], ⟨567, true, (25993/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [39, 31, 32, 61, 62, 3, 9], ⟨467, true, (27773/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [39, 49, 11, 31, 58, 53], ⟨157, true, (24397/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [38, 8, 56, 58, 61, 14], ⟨346, true, (164743/1000000)⟩⟩]
def state76 : List Endpoint := [⟨346, true, (164743/1000000)⟩, ⟨157, true, (24397/200000)⟩, ⟨467, true, (27773/200000)⟩, ⟨567, true, (25993/250000)⟩, ⟨16, true, (87141/500000)⟩, ⟨67, true, (166969/1000000)⟩, ⟨456, true, (64987/500000)⟩, ⟨236, true, (1687/12500)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [39, 9, 57, 59, 60, 14], ⟨356, true, (158811/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [40, 10, 58, 60, 42, 30], ⟨146, false, (600827/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 30, 4, 53, 54, 52, 33], ⟨579, true, (12907/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [40, 31, 6, 4, 66, 65, 3], ⟨347, true, (229591/1000000)⟩⟩, ⟨.polynomial 45, [8, 72, 53], ⟨18, true, (180141/500000)⟩⟩, ⟨.polynomial 47, [12, 30, 4], ⟨235, true, (446883/1000000)⟩⟩, ⟨.polynomial 49, [70, 26, 3], ⟨259, true, (98979/250000)⟩⟩, ⟨.polynomial 50, [3, 63, 30], ⟨349, true, (432581/1000000)⟩⟩]
def state77 : List Endpoint := [⟨349, true, (432581/1000000)⟩, ⟨259, true, (98979/250000)⟩, ⟨235, true, (446883/1000000)⟩, ⟨18, true, (180141/500000)⟩, ⟨347, true, (229591/1000000)⟩, ⟨579, true, (12907/100000)⟩, ⟨146, false, (600827/1000000)⟩, ⟨356, true, (158811/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨349, true, (432581/1000000)⟩, ⟨259, true, (98979/250000)⟩, ⟨235, true, (446883/1000000)⟩, ⟨18, true, (180141/500000)⟩, ⟨347, true, (229591/1000000)⟩, ⟨579, true, (12907/100000)⟩, ⟨567, true, (25993/250000)⟩, ⟨67, true, (166969/1000000)⟩, ⟨456, true, (64987/500000)⟩, ⟨236, true, (1687/12500)⟩, ⟨468, true, (33191/200000)⟩, ⟨169, true, (229413/1000000)⟩, ⟨123, true, (392661/1000000)⟩, ⟨137, true, (343119/1000000)⟩, ⟨25, true, (413669/1000000)⟩, ⟨247, true, (38751/200000)⟩, ⟨38, true, (6229/62500)⟩, ⟨358, true, (2259/20000)⟩, ⟨139, false, (159627723787513/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (578283/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 11, 13, 14, 15, 16, 17, 19, 21, 27, 32, 44, 46, 47, 48, 49, 52, 53, 55, 56, 59, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 79, 80, 82] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 52, [28, 26, 11], ⟨139, true, (415413/1000000)⟩⟩, ⟨.polynomial 54, [7, 6, 25], ⟨569, true, (163021/500000)⟩⟩, ⟨.polynomial 5, [33, 28, 2, 30, 20], ⟨346, true, (20593/125000)⟩⟩, ⟨.polynomial 73, [17, 35, 41, 5, 26], ⟨245, true, (100269/500000)⟩⟩, ⟨.polynomial 16, [32, 19, 31, 39, 17, 38, 26], ⟨167, true, (78569/500000)⟩⟩, ⟨.polynomial 62, [1, 33, 13, 17, 39, 34, 25], ⟨256, true, (153141/1000000)⟩⟩, ⟨.polynomial 64, [0, 5, 4, 18, 7, 34, 25], ⟨269, true, (260653/1000000)⟩⟩, ⟨.polynomial 24, [47, 15, 46, 41, 21, 4, 28], ⟨46, true, (12017/62500)⟩⟩]
def state78 : List Endpoint := [⟨46, true, (12017/62500)⟩, ⟨269, true, (260653/1000000)⟩, ⟨256, true, (153141/1000000)⟩, ⟨167, true, (78569/500000)⟩, ⟨245, true, (100269/500000)⟩, ⟨346, true, (20593/125000)⟩, ⟨569, true, (163021/500000)⟩, ⟨139, true, (415413/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 79, [25, 15, 45, 35, 24, 14, 31], ⟨678, true, (4279/40000)⟩⟩, ⟨.polynomial 29, [1, 45, 19], ⟨48, true, (451227/1000000)⟩⟩, ⟨.polynomial 80, [17, 46, 1], ⟨78, true, (11467/31250)⟩⟩, ⟨.polynomial 31, [20, 45, 8], ⟨234, true, (6136/15625)⟩⟩, ⟨.polynomial 69, [21, 5, 38], ⟨239, true, (488613/1000000)⟩⟩, ⟨.polynomial 38, [41, 40, 8], ⟨137, true, (171569/500000)⟩⟩, ⟨.polynomial 42, [2], ⟨123, true, (6136/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [35, 40, 1, 19, 0, 50], ⟨127, true, (268059/1000000)⟩⟩]
def state79 : List Endpoint := [⟨127, true, (268059/1000000)⟩, ⟨123, true, (6136/15625)⟩, ⟨137, true, (171569/500000)⟩, ⟨239, true, (488613/1000000)⟩, ⟨234, true, (6136/15625)⟩, ⟨78, true, (11467/31250)⟩, ⟨48, true, (451227/1000000)⟩, ⟨678, true, (4279/40000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-451227/1000000),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-180141/500000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-488613/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-415413/1000000),[])]
def factor6 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-163021/500000),[])]
def factor7 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-11467/31250),[])]
def factor10 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-268059/1000000),[])]
def factor11 : Polynomial := [(1,[5]),(-1,[3])]
def factor12 : Polynomial := [(1,[4]),(-1,[3])]
def factor13 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (451227/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((451227/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (180141/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((180141/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (488613/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((488613/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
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
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (415413/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((415413/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (163021/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((163021/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (11467/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((11467/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (268059/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((268059/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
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
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(516213/1000000)), ((31/251),(193941/500000)), ((306059/500000),(220/251)), ((289179/500000),(220/251)), ((289179/500000),(220/251)), ((289179/500000),(220/251)), ((89223/200000),(693399/1000000)), ((43301/200000),(463789/1000000)), ((63787/200000),(169427/250000)), ((490449/1000000),(156699/200000)), ((386439/500000),1), ((31/251),(106317/250000)), ((31/251),(460357/1000000)), ((374269/500000),1)]

def box0 : Box := [((31/251),(516213/1000000)), ((31/251),(193941/500000)), ((306059/500000),(220/251)), ((289179/500000),(220/251)), ((578283/1000000),(220/251)), ((578283/1000000),(220/251)), ((89223/200000),(13869/20000)), ((43301/200000),(2899/6250)), ((159431/500000),(677741/1000000)), ((122599/250000),(156699/200000)), ((386439/500000),1), ((31/251),(106317/250000)), ((31/251),(460357/1000000)), ((748367/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(106317/250000)⟩, ⟨1,0,false,(516213/1000000)⟩, ⟨2,1,false,(193941/500000)⟩, ⟨2,2,true,(306059/500000)⟩, ⟨3,10,true,(386439/500000)⟩, ⟨4,3,true,(289179/500000)⟩, ⟨5,13,true,(748367/1000000)⟩, ⟨6,12,false,(460357/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨7,8,false,(169427/250000)⟩, ⟨8,6,false,(693399/1000000)⟩, ⟨9,9,true,(490449/1000000)⟩, ⟨10,8,true,(63787/200000)⟩, ⟨11,5,true,(289179/500000)⟩, ⟨12,4,true,(289179/500000)⟩, ⟨5,13,true,(374269/500000)⟩, ⟨13,7,false,(463789/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hCPS hHPR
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
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  exact coordinate_bounds p hbox hs hstate79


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
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmmpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hCPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hCPS hHPR
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hCPS hHPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmpmmpmp
