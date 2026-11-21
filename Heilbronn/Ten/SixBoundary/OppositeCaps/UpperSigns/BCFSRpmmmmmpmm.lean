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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmmmpm

/-! The scalar contradiction of the BC/FS route Rpmmmmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmmpmm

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (1,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((5289949559/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-8676597711/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-4842751797/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-26153693367/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-36742246589/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-123162794253/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-87811521291/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((91366802339/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-22212852729/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-114602531591/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((5327274529/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((22359652729/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (1,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,4) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht12 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((166449821401/250000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (9,3,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨158, false, (819598565777/1000000000000)⟩, ⟨469, false, (31448562243/50000000000)⟩, ⟨149, false, (225467/500000)⟩, ⟨146, false, (159623701247/250000000000)⟩, ⟨145, false, (225467/500000)⟩, ⟨139, false, (166449821401/250000000000)⟩, ⟨135, false, (868957/1000000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨125, false, (101260483881/125000000000)⟩, ⟨249, false, (219017/250000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨234, false, (24868725893/40000000000)⟩, ⟨89, false, (875191492657/1000000000000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨48, false, (88711/125000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (20430423999/200000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (164504859323/1000000000000)⟩, ⟨134, true, (274533/500000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (87811521291/500000000000)⟩, ⟨126, true, (123162794253/1000000000000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (339980997897/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (12790649957/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (819598565777/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((819598565777/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (31448562243/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((31448562243/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (225467/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((225467/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (159623701247/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((159623701247/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (225467/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((225467/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (166449821401/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((166449821401/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (868957/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((868957/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (30391561251/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((30391561251/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (29801/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((29801/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (32914520179/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((32914520179/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (101260483881/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((101260483881/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (219017/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((219017/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (19429217087/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((19429217087/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (29801/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((29801/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (24868725893/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((24868725893/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (875191492657/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((875191492657/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (875194082699/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((875194082699/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (88711/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((88711/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (868957/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((868957/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (333525478117/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((333525478117/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (20430423999/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-20430423999/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (164504859323/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-164504859323/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (274533/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-274533/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (131043/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-131043/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (87811521291/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-87811521291/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (123162794253/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-123162794253/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (339980997897/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-339980997897/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (274533/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-274533/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (12790649957/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmmpm.Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-12790649957/125000000000))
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
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (1,[146, 279]), (-1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (1,[689, 35]), (-1,[389, 56]), (-1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (-1,[469, 123]), (1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (3,4,1,9)
def clause : Clause := [[(1,[134]), (-1,[139]), (-1,[349]), (1,[149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C44.terms (by simpa [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.1
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.2
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [72, 66, 54], ⟨25, true, (11533/40000)⟩⟩, ⟨.polynomial 1, [19, 67, 45], ⟨37, false, (682957/1000000)⟩⟩, ⟨.polynomial 2, [56, 53, 27], ⟨125, true, (361623/1000000)⟩⟩, ⟨.polynomial 3, [50, 37, 29], ⟨349, true, (43813/125000)⟩⟩, ⟨.polynomial 4, [79, 72, 78, 75, 23], ⟨13, true, (109723/1000000)⟩⟩, ⟨.polynomial 5, [80, 70, 4, 75, 23], ⟨28, true, (105133/1000000)⟩⟩, ⟨.polynomial 6, [77, 68, 76, 73, 22], ⟨36, true, (103393/1000000)⟩⟩, ⟨.polynomial 7, [82, 50, 78, 66, 20], ⟨38, true, (98239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (98239/1000000)⟩, ⟨36, true, (103393/1000000)⟩, ⟨28, true, (105133/1000000)⟩, ⟨13, true, (109723/1000000)⟩, ⟨349, true, (43813/125000)⟩, ⟨125, true, (361623/1000000)⟩, ⟨37, false, (682957/1000000)⟩, ⟨25, true, (11533/40000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 44, 4, 49, 13], ⟨346, true, (125653/1000000)⟩⟩, ⟨.polynomial 9, [54, 45, 51, 50, 14], ⟨356, true, (13591/100000)⟩⟩, ⟨.polynomial 10, [68, 36, 65, 39, 12], ⟨247, true, (36671/200000)⟩⟩, ⟨.polynomial 11, [59, 37, 7, 40, 13], ⟨347, true, (92763/500000)⟩⟩, ⟨.polynomial 12, [83, 66, 78, 73, 31], ⟨357, true, (27131/200000)⟩⟩, ⟨.polynomial 13, [79, 66, 78, 67, 32], ⟨578, true, (27131/200000)⟩⟩, ⟨.polynomial 14, [88, 42, 77, 72, 21], ⟨14, true, (15837/100000)⟩⟩, ⟨.polynomial 15, [10, 39, 78, 60, 20], ⟨15, true, (22453/200000)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (22453/200000)⟩, ⟨14, true, (15837/100000)⟩, ⟨578, true, (27131/200000)⟩, ⟨357, true, (27131/200000)⟩, ⟨347, true, (92763/500000)⟩, ⟨247, true, (36671/200000)⟩, ⟨356, true, (13591/100000)⟩, ⟨346, true, (125653/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [74, 41, 13, 45, 20], ⟨127, true, (187819/1000000)⟩⟩, ⟨.polynomial 17, [9, 47, 82, 63, 34], ⟨358, true, (103817/1000000)⟩⟩, ⟨.polynomial 18, [59, 7, 56, 76, 58, 75, 32], ⟨167, true, (151293/1000000)⟩⟩, ⟨.polynomial 19, [60, 74, 55, 77, 58, 76, 33], ⟨169, true, (87361/500000)⟩⟩, ⟨.polynomial 20, [89, 70, 50, 93, 85, 77, 37], ⟨256, true, (34923/250000)⟩⟩, ⟨.polynomial 21, [79, 11, 73, 70, 78, 66, 34], ⟨146, true, (26057/125000)⟩⟩, ⟨.polynomial 22, [89, 57, 84, 9, 87, 60, 20], ⟨568, true, (18871/125000)⟩⟩, ⟨.polynomial 23, [22, 52, 77, 8, 89, 81, 27], ⟨27, true, (51341/250000)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (51341/250000)⟩, ⟨568, true, (18871/125000)⟩, ⟨146, true, (26057/125000)⟩, ⟨256, true, (34923/250000)⟩, ⟨169, true, (87361/500000)⟩, ⟨167, true, (151293/1000000)⟩, ⟨358, true, (103817/1000000)⟩, ⟨127, true, (187819/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [91, 53, 47, 9, 90, 2, 28], ⟨67, true, (66597/500000)⟩⟩, ⟨.polynomial 25, [100, 57, 96, 82, 24, 16, 38], ⟨46, true, (148009/1000000)⟩⟩, ⟨.polynomial 26, [11, 12, 55, 91, 90, 56, 26], ⟨47, true, (115513/1000000)⟩⟩, ⟨.polynomial 27, [76, 8, 60, 65, 75, 50, 33], ⟨467, true, (111439/1000000)⟩⟩, ⟨.polynomial 28, [86, 48, 80, 54, 85, 49, 31], ⟨279, true, (111459/1000000)⟩⟩, ⟨.polynomial 29, [5, 95, 83], ⟨25, true, (97841/250000)⟩⟩, ⟨.polynomial 30, [23, 5, 68], ⟨37, true, (329587/1000000)⟩⟩, ⟨.polynomial 31, [4, 97, 62], ⟨45, true, (301513/1000000)⟩⟩]
def state3 : List Endpoint := [⟨45, true, (301513/1000000)⟩, ⟨37, true, (329587/1000000)⟩, ⟨25, true, (97841/250000)⟩, ⟨279, true, (111459/1000000)⟩, ⟨467, true, (111439/1000000)⟩, ⟨47, true, (115513/1000000)⟩, ⟨46, true, (148009/1000000)⟩, ⟨67, true, (66597/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨45, true, (301513/1000000)⟩, ⟨37, true, (329587/1000000)⟩, ⟨25, true, (97841/250000)⟩, ⟨279, true, (111459/1000000)⟩, ⟨467, true, (111439/1000000)⟩, ⟨46, true, (148009/1000000)⟩, ⟨67, true, (66597/500000)⟩, ⟨27, true, (51341/250000)⟩, ⟨568, true, (18871/125000)⟩, ⟨256, true, (34923/250000)⟩, ⟨169, true, (87361/500000)⟩, ⟨167, true, (151293/1000000)⟩, ⟨358, true, (103817/1000000)⟩, ⟨127, true, (187819/1000000)⟩, ⟨15, true, (22453/200000)⟩, ⟨14, true, (15837/100000)⟩, ⟨357, true, (27131/200000)⟩, ⟨347, true, (92763/500000)⟩, ⟨356, true, (13591/100000)⟩, ⟨346, true, (125653/1000000)⟩, ⟨36, true, (103393/1000000)⟩, ⟨28, true, (105133/1000000)⟩, ⟨158, false, (819598565777/1000000000000)⟩, ⟨469, false, (31448562243/50000000000)⟩, ⟨149, false, (225467/500000)⟩, ⟨145, false, (225467/500000)⟩, ⟨139, false, (166449821401/250000000000)⟩, ⟨135, false, (868957/1000000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨125, false, (101260483881/125000000000)⟩, ⟨249, false, (219017/250000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨234, false, (24868725893/40000000000)⟩, ⟨89, false, (875191492657/1000000000000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274533/500000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 25, 26, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 54, 55, 56, 57, 58, 59, 61, 62, 63, 65, 66, 68, 69, 70, 73, 77, 78, 80, 81, 82, 86, 88, 89, 90, 91, 92, 94, 95, 97, 98, 103, 106, 107] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [5, 67, 46], ⟨48, true, (334009/1000000)⟩⟩, ⟨.polynomial 33, [71, 7, 43], ⟨56, true, (159597/500000)⟩⟩, ⟨.polynomial 34, [68, 65, 21], ⟨234, true, (311653/1000000)⟩⟩, ⟨.polynomial 35, [69, 12, 21], ⟨235, true, (184301/500000)⟩⟩, ⟨.polynomial 36, [65, 17, 48], ⟨125, true, (373819/1000000)⟩⟩, ⟨.polynomial 37, [14, 65, 13], ⟨258, true, (19183/50000)⟩⟩, ⟨.polynomial 38, [23, 57, 51], ⟨349, true, (185763/500000)⟩⟩, ⟨.polynomial 39, [23, 58, 48], ⟨359, true, (64331/200000)⟩⟩]
def state4 : List Endpoint := [⟨359, true, (64331/200000)⟩, ⟨349, true, (185763/500000)⟩, ⟨258, true, (19183/50000)⟩, ⟨125, true, (373819/1000000)⟩, ⟨235, true, (184301/500000)⟩, ⟨234, true, (311653/1000000)⟩, ⟨56, true, (159597/500000)⟩, ⟨48, true, (334009/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [63, 62, 19], ⟨137, true, (337293/1000000)⟩⟩, ⟨.polynomial 41, [64, 61, 19], ⟨139, true, (180361/500000)⟩⟩, ⟨.polynomial 42, [14, 55, 50], ⟨469, true, (297439/1000000)⟩⟩, ⟨.polynomial 43, [8], ⟨123, true, (311653/1000000)⟩⟩, ⟨.polynomial 44, [26], ⟨13, true, (22453/200000)⟩⟩, ⟨.polynomial 45, [63], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 46, [70], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [54, 76, 85, 22, 88, 53], ⟨37, false, (153423/250000)⟩⟩]
def state5 : List Endpoint := [⟨37, false, (153423/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (22453/200000)⟩, ⟨123, true, (311653/1000000)⟩, ⟨469, true, (297439/1000000)⟩, ⟨139, true, (180361/500000)⟩, ⟨137, true, (337293/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [55, 77, 86, 23, 37, 53], ⟨78, false, (616499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [56, 78, 87, 24, 88, 13], ⟨357, true, (148147/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [57, 79, 88, 25, 5, 6, 45], ⟨137, false, (141889/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [58, 80, 89, 26, 18, 81, 67], ⟨478, true, (152533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [59, 81, 90, 27, 89, 14], ⟨578, true, (75123/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 39, 19, 41, 89, 11, 64], ⟨169, true, (95671/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [60, 4, 92, 23, 36, 78], ⟨157, true, (18683/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 5, 93, 24, 91, 13, 66], ⟨179, true, (30413/250000)⟩⟩]
def state6 : List Endpoint := [⟨179, true, (30413/250000)⟩, ⟨157, true, (18683/200000)⟩, ⟨169, true, (95671/500000)⟩, ⟨578, true, (75123/500000)⟩, ⟨478, true, (152533/1000000)⟩, ⟨137, false, (141889/250000)⟩, ⟨357, true, (148147/1000000)⟩, ⟨78, false, (616499/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [8, 78, 30, 44, 24, 83, 73], ⟨456, true, (26571/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [9, 79, 31, 45, 24, 82, 5], ⟨468, true, (4361/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [10, 80, 32, 46, 95, 38, 5], ⟨568, true, (50269/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [64, 0, 94, 25, 100, 23, 92], ⟨236, true, (61143/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [63, 47, 91, 0, 100, 15, 43], ⟨16, true, (108739/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [64, 48, 92, 1, 24, 85, 79], ⟨156, true, (360241/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [63, 4, 90, 93, 32, 30, 99], ⟨56, true, (380389/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [64, 5, 91, 94, 92, 80, 10], ⟨567, true, (50781/500000)⟩⟩]
def state7 : List Endpoint := [⟨567, true, (50781/500000)⟩, ⟨56, true, (380389/1000000)⟩, ⟨156, true, (360241/1000000)⟩, ⟨16, true, (108739/1000000)⟩, ⟨236, true, (61143/500000)⟩, ⟨568, true, (50269/250000)⟩, ⟨468, true, (4361/31250)⟩, ⟨456, true, (26571/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [63, 9, 45, 93, 29, 91, 90], ⟨347, true, (9993/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [62, 74, 36, 94, 96, 8, 22], ⟨467, true, (62241/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [61, 4, 89, 52, 22, 29], ⟨126, true, (169209/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [62, 12, 26, 17, 108, 37, 107], ⟨27, true, (52203/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [17, 47, 90, 91, 95, 86, 85], ⟨456, true, (133619/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [18, 48, 91, 92, 23, 84], ⟨146, false, (18779/40000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [64, 16, 90, 93, 96, 31], ⟨346, true, (128589/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [65, 17, 91, 94, 95, 31], ⟨356, true, (35467/250000)⟩⟩]
def state8 : List Endpoint := [⟨356, true, (35467/250000)⟩, ⟨346, true, (128589/1000000)⟩, ⟨146, false, (18779/40000)⟩, ⟨456, true, (133619/1000000)⟩, ⟨27, true, (52203/250000)⟩, ⟨126, true, (169209/1000000)⟩, ⟨467, true, (62241/500000)⟩, ⟨347, true, (9993/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨356, true, (35467/250000)⟩, ⟨346, true, (128589/1000000)⟩, ⟨146, false, (18779/40000)⟩, ⟨456, true, (133619/1000000)⟩, ⟨27, true, (52203/250000)⟩, ⟨126, true, (169209/1000000)⟩, ⟨467, true, (62241/500000)⟩, ⟨347, true, (9993/50000)⟩, ⟨567, true, (50781/500000)⟩, ⟨56, true, (380389/1000000)⟩, ⟨16, true, (108739/1000000)⟩, ⟨236, true, (61143/500000)⟩, ⟨568, true, (50269/250000)⟩, ⟨468, true, (4361/31250)⟩, ⟨179, true, (30413/250000)⟩, ⟨157, true, (18683/200000)⟩, ⟨169, true, (95671/500000)⟩, ⟨357, true, (148147/1000000)⟩, ⟨78, false, (616499/1000000)⟩, ⟨37, false, (153423/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (311653/1000000)⟩, ⟨137, true, (337293/1000000)⟩, ⟨46, true, (148009/1000000)⟩, ⟨256, true, (34923/250000)⟩, ⟨358, true, (103817/1000000)⟩, ⟨15, true, (22453/200000)⟩, ⟨14, true, (15837/100000)⟩, ⟨158, false, (819598565777/1000000000000)⟩, ⟨469, false, (31448562243/50000000000)⟩, ⟨149, false, (225467/500000)⟩, ⟨145, false, (225467/500000)⟩, ⟨139, false, (166449821401/250000000000)⟩, ⟨135, false, (868957/1000000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨125, false, (101260483881/125000000000)⟩, ⟨249, false, (219017/250000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨234, false, (24868725893/40000000000)⟩, ⟨89, false, (875191492657/1000000000000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274533/500000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 22, 23, 24, 25, 26, 28, 31, 45, 49, 52, 54, 55, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [32, 15, 51, 53, 24, 9, 10], ⟨67, true, (86449/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [33, 16, 52, 54, 66, 26, 6], ⟨267, true, (59173/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [32, 49, 52, 8, 30, 12, 71], ⟨17, true, (3281/31250)⟩⟩, ⟨.polynomial 0, [7, 74, 67], ⟨25, true, (98703/250000)⟩⟩, ⟨.polynomial 47, [48, 13, 72], ⟨568, false, (200903/500000)⟩⟩, ⟨.polynomial 48, [16, 70, 6], ⟨234, true, (2751/8000)⟩⟩, ⟨.polynomial 49, [17, 31, 6], ⟨235, true, (201923/500000)⟩⟩, ⟨.polynomial 50, [18, 5, 64], ⟨237, true, (5213/15625)⟩⟩]
def state9 : List Endpoint := [⟨237, true, (5213/15625)⟩, ⟨235, true, (201923/500000)⟩, ⟨234, true, (2751/8000)⟩, ⟨568, false, (200903/500000)⟩, ⟨25, true, (98703/250000)⟩, ⟨17, true, (3281/31250)⟩, ⟨267, true, (59173/500000)⟩, ⟨67, true, (86449/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [33, 71, 20], ⟨258, true, (54221/125000)⟩⟩, ⟨.polynomial 3, [16, 63, 59], ⟨349, true, (19293/50000)⟩⟩, ⟨.polynomial 52, [27, 64, 58], ⟨359, true, (334147/1000000)⟩⟩, ⟨.polynomial 53, [69, 66, 27], ⟨139, true, (188671/500000)⟩⟩, ⟨.polynomial 54, [65, 63, 27], ⟨145, true, (55883/200000)⟩⟩, ⟨.polynomial 55, [64, 63, 27], ⟨149, true, (76913/250000)⟩⟩, ⟨.polynomial 56, [20, 64, 61], ⟨469, true, (155241/500000)⟩⟩, ⟨.polynomial 57, [23, 63, 62], ⟨569, true, (143781/500000)⟩⟩]
def state10 : List Endpoint := [⟨569, true, (143781/500000)⟩, ⟨469, true, (155241/500000)⟩, ⟨149, true, (76913/250000)⟩, ⟨145, true, (55883/200000)⟩, ⟨139, true, (188671/500000)⟩, ⟨359, true, (334147/1000000)⟩, ⟨349, true, (19293/50000)⟩, ⟨258, true, (54221/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 7, [90, 42, 88, 83, 57], ⟨38, true, (99589/1000000)⟩⟩, ⟨.polynomial 58, [39, 43, 84, 76, 58], ⟨138, true, (65029/500000)⟩⟩, ⟨.polynomial 59, [80, 0, 78, 77, 39], ⟨358, true, (22631/200000)⟩⟩, ⟨.polynomial 8, [80, 74, 9, 77, 52], ⟨346, true, (4081/31250)⟩⟩, ⟨.polynomial 60, [80, 8, 10, 2, 41], ⟨389, true, (4731/40000)⟩⟩, ⟨.polynomial 9, [80, 76, 10, 79, 54], ⟨356, true, (143613/1000000)⟩⟩, ⟨.polynomial 61, [16, 9, 88, 84, 43], ⟨245, true, (116529/500000)⟩⟩, ⟨.polynomial 62, [17, 9, 89, 13, 44], ⟨249, true, (440577/1000000)⟩⟩]
def state11 : List Endpoint := [⟨249, true, (440577/1000000)⟩, ⟨245, true, (116529/500000)⟩, ⟨356, true, (143613/1000000)⟩, ⟨389, true, (4731/40000)⟩, ⟨346, true, (4081/31250)⟩, ⟨358, true, (22631/200000)⟩, ⟨138, true, (65029/500000)⟩, ⟨38, true, (99589/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 10, [90, 74, 0, 75, 55], ⟨247, true, (102051/500000)⟩⟩, ⟨.polynomial 12, [97, 89, 96, 18, 71], ⟨357, true, (153061/1000000)⟩⟩, ⟨.polynomial 13, [97, 17, 96, 90, 72], ⟨578, true, (157233/1000000)⟩⟩, ⟨.polynomial 63, [54, 1, 98, 86, 72], ⟨157, true, (94049/1000000)⟩⟩, ⟨.polynomial 64, [100, 77, 55, 17, 62], ⟨59, true, (23489/200000)⟩⟩, ⟨.polynomial 65, [102, 17, 98, 51, 64], ⟨13, true, (32943/250000)⟩⟩, ⟨.polynomial 14, [103, 16, 99, 96, 65], ⟨14, true, (3277/20000)⟩⟩, ⟨.polynomial 15, [1, 80, 100, 90, 64], ⟨15, true, (23069/200000)⟩⟩]
def state12 : List Endpoint := [⟨15, true, (23069/200000)⟩, ⟨14, true, (3277/20000)⟩, ⟨13, true, (32943/250000)⟩, ⟨59, true, (23489/200000)⟩, ⟨157, true, (94049/1000000)⟩, ⟨578, true, (157233/1000000)⟩, ⟨357, true, (153061/1000000)⟩, ⟨247, true, (102051/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [41, 88, 100, 10, 27], ⟨36, true, (60641/500000)⟩⟩, ⟨.polynomial 67, [55, 42, 91, 29, 44, 1, 78], ⟨126, true, (97457/500000)⟩⟩, ⟨.polynomial 68, [56, 105, 57, 30, 26, 2, 79], ⟨127, true, (23089/100000)⟩⟩, ⟨.polynomial 69, [91, 6, 14, 44, 90, 105, 80], ⟨689, true, (6931/50000)⟩⟩, ⟨.polynomial 70, [44, 19, 93, 106, 10, 104, 54], ⟨356, true, (72093/500000)⟩⟩, ⟨.polynomial 18, [95, 12, 94, 103, 60, 102, 79], ⟨167, true, (163117/1000000)⟩⟩, ⟨.polynomial 19, [96, 14, 93, 104, 26, 103, 80], ⟨169, true, (204481/1000000)⟩⟩, ⟨.polynomial 71, [48, 27, 23, 9, 10, 97, 73], ⟨69, true, (221359/1000000)⟩⟩]
def state13 : List Endpoint := [⟨69, true, (221359/1000000)⟩, ⟨169, true, (204481/1000000)⟩, ⟨167, true, (163117/1000000)⟩, ⟨356, true, (72093/500000)⟩, ⟨689, true, (6931/50000)⟩, ⟨127, true, (23089/100000)⟩, ⟨126, true, (97457/500000)⟩, ⟨36, true, (60641/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨69, true, (221359/1000000)⟩, ⟨169, true, (204481/1000000)⟩, ⟨167, true, (163117/1000000)⟩, ⟨356, true, (72093/500000)⟩, ⟨689, true, (6931/50000)⟩, ⟨127, true, (23089/100000)⟩, ⟨126, true, (97457/500000)⟩, ⟨36, true, (60641/500000)⟩, ⟨15, true, (23069/200000)⟩, ⟨14, true, (3277/20000)⟩, ⟨13, true, (32943/250000)⟩, ⟨157, true, (94049/1000000)⟩, ⟨578, true, (157233/1000000)⟩, ⟨357, true, (153061/1000000)⟩, ⟨247, true, (102051/500000)⟩, ⟨249, true, (440577/1000000)⟩, ⟨245, true, (116529/500000)⟩, ⟨346, true, (4081/31250)⟩, ⟨358, true, (22631/200000)⟩, ⟨38, true, (99589/1000000)⟩, ⟨469, true, (155241/500000)⟩, ⟨139, true, (188671/500000)⟩, ⟨235, true, (201923/500000)⟩, ⟨25, true, (98703/250000)⟩, ⟨17, true, (3281/31250)⟩, ⟨67, true, (86449/500000)⟩, ⟨146, false, (18779/40000)⟩, ⟨456, true, (133619/1000000)⟩, ⟨567, true, (50781/500000)⟩, ⟨56, true, (380389/1000000)⟩, ⟨236, true, (61143/500000)⟩, ⟨568, true, (50269/250000)⟩, ⟨468, true, (4361/31250)⟩, ⟨179, true, (30413/250000)⟩, ⟨37, false, (153423/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (311653/1000000)⟩, ⟨158, false, (819598565777/1000000000000)⟩, ⟨149, false, (225467/500000)⟩, ⟨145, false, (225467/500000)⟩, ⟨139, false, (166449821401/250000000000)⟩, ⟨135, false, (868957/1000000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨125, false, (101260483881/125000000000)⟩, ⟨249, false, (219017/250000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨234, false, (24868725893/40000000000)⟩, ⟨89, false, (875191492657/1000000000000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274533/500000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 20, 21, 23, 25, 28, 33, 36, 37, 39, 42, 43, 48, 49, 51, 52, 53, 54, 59, 60, 61, 62, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [16, 66, 27, 37, 72, 67, 36], ⟨256, true, (35467/200000)⟩⟩, ⟨.polynomial 73, [73, 22, 21, 38, 16, 67, 37], ⟨269, true, (239707/1000000)⟩⟩, ⟨.polynomial 23, [25, 61, 73, 11, 80, 75, 42], ⟨27, true, (28557/125000)⟩⟩, ⟨.polynomial 25, [84, 30, 82, 75, 26, 20, 52], ⟨46, true, (86257/500000)⟩⟩, ⟨.polynomial 26, [13, 16, 63, 81, 28, 64, 42], ⟨47, true, (61047/500000)⟩⟩, ⟨.polynomial 74, [23, 30, 82, 70, 24, 33, 58], ⟨678, true, (108429/1000000)⟩⟩, ⟨.polynomial 75, [87, 37, 28, 81, 29, 70, 59], ⟨268, true, (26749/250000)⟩⟩, ⟨.polynomial 28, [80, 62, 13, 65, 79, 40, 33], ⟨279, true, (42869/250000)⟩⟩]
def state14 : List Endpoint := [⟨279, true, (42869/250000)⟩, ⟨268, true, (26749/250000)⟩, ⟨678, true, (108429/1000000)⟩, ⟨47, true, (61047/500000)⟩, ⟨46, true, (86257/500000)⟩, ⟨27, true, (28557/125000)⟩, ⟨269, true, (239707/1000000)⟩, ⟨256, true, (35467/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 29, [5, 86, 79], ⟨25, true, (51807/125000)⟩⟩, ⟨.polynomial 30, [16, 34, 74], ⟨37, true, (19359/50000)⟩⟩, ⟨.polynomial 31, [5, 88, 71], ⟨45, true, (154047/500000)⟩⟩, ⟨.polynomial 32, [7, 86, 43], ⟨48, true, (202533/500000)⟩⟩, ⟨.polynomial 76, [37, 87, 6], ⟨78, true, (374327/1000000)⟩⟩, ⟨.polynomial 34, [43, 85, 30], ⟨234, true, (172939/500000)⟩⟩, ⟨.polynomial 35, [44, 13, 17], ⟨235, true, (443807/1000000)⟩⟩, ⟨.polynomial 77, [45, 13, 78], ⟨239, true, (454993/1000000)⟩⟩]
def state15 : List Endpoint := [⟨239, true, (454993/1000000)⟩, ⟨235, true, (443807/1000000)⟩, ⟨234, true, (172939/500000)⟩, ⟨78, true, (374327/1000000)⟩, ⟨48, true, (202533/500000)⟩, ⟨45, true, (154047/500000)⟩, ⟨37, true, (19359/50000)⟩, ⟨25, true, (51807/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 78, [88, 9, 48], ⟨248, true, (84887/250000)⟩⟩, ⟨.polynomial 79, [31, 9, 75], ⟨249, true, (234289/500000)⟩⟩, ⟨.polynomial 37, [17, 11, 49], ⟨258, true, (485407/1000000)⟩⟩, ⟨.polynomial 80, [90, 11, 75], ⟨259, true, (89369/250000)⟩⟩, ⟨.polynomial 39, [33, 82, 76], ⟨359, true, (339061/1000000)⟩⟩, ⟨.polynomial 40, [87, 86, 23], ⟨137, true, (349117/1000000)⟩⟩, ⟨.polynomial 41, [88, 85, 23], ⟨139, true, (390481/1000000)⟩⟩, ⟨.polynomial 81, [84, 82, 34], ⟨145, true, (280049/1000000)⟩⟩]
def state16 : List Endpoint := [⟨145, true, (280049/1000000)⟩, ⟨139, true, (390481/1000000)⟩, ⟨137, true, (349117/1000000)⟩, ⟨359, true, (339061/1000000)⟩, ⟨259, true, (89369/250000)⟩, ⟨258, true, (485407/1000000)⟩, ⟨249, true, (234289/500000)⟩, ⟨248, true, (84887/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 82, [4, 78], ⟨59, true, (62191/500000)⟩⟩, ⟨.polynomial 43, [11], ⟨123, true, (172939/500000)⟩⟩, ⟨.polynomial 45, [2], ⟨134, false, (719951/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [81, 98, 105, 24, 106, 12], ⟨357, true, (19829/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [82, 99, 106, 25, 38, 2, 70], ⟨137, false, (8751/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [83, 100, 107, 26, 17, 12, 89], ⟨478, true, (170881/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [84, 101, 108, 27, 107, 11], ⟨578, true, (10277/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 34, 60, 38, 107, 8, 88], ⟨169, true, (223223/1000000)⟩⟩]
def state17 : List Endpoint := [⟨169, true, (223223/1000000)⟩, ⟨578, true, (10277/62500)⟩, ⟨478, true, (170881/1000000)⟩, ⟨137, false, (8751/15625)⟩, ⟨357, true, (19829/125000)⟩, ⟨134, false, (719951/1000000)⟩, ⟨123, true, (172939/500000)⟩, ⟨59, true, (62191/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [85, 4, 110, 22, 51, 84], ⟨78, false, (305549/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [86, 5, 111, 23, 41, 100], ⟨157, true, (95331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [87, 6, 112, 24, 110, 11, 91], ⟨179, true, (124837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [69, 100, 60, 42, 24, 105, 96], ⟨456, true, (136313/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [70, 101, 61, 43, 24, 104, 6], ⟨468, true, (77841/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [71, 102, 62, 44, 114, 55, 6], ⟨568, true, (211311/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [89, 42, 38, 113, 119, 112, 22], ⟨236, true, (65733/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [87, 2, 32, 111, 30, 28, 116], ⟨56, true, (392451/1000000)⟩⟩]
def state18 : List Endpoint := [⟨56, true, (392451/1000000)⟩, ⟨236, true, (65733/500000)⟩, ⟨568, true, (211311/1000000)⟩, ⟨468, true, (77841/500000)⟩, ⟨456, true, (136313/1000000)⟩, ⟨179, true, (124837/1000000)⟩, ⟨157, true, (95331/1000000)⟩, ⟨78, false, (305549/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨56, true, (392451/1000000)⟩, ⟨236, true, (65733/500000)⟩, ⟨568, true, (211311/1000000)⟩, ⟨468, true, (77841/500000)⟩, ⟨456, true, (136313/1000000)⟩, ⟨179, true, (124837/1000000)⟩, ⟨157, true, (95331/1000000)⟩, ⟨78, false, (305549/500000)⟩, ⟨169, true, (223223/1000000)⟩, ⟨578, true, (10277/62500)⟩, ⟨137, false, (8751/15625)⟩, ⟨357, true, (19829/125000)⟩, ⟨134, false, (719951/1000000)⟩, ⟨123, true, (172939/500000)⟩, ⟨59, true, (62191/500000)⟩, ⟨137, true, (349117/1000000)⟩, ⟨359, true, (339061/1000000)⟩, ⟨249, true, (234289/500000)⟩, ⟨234, true, (172939/500000)⟩, ⟨78, true, (374327/1000000)⟩, ⟨25, true, (51807/125000)⟩, ⟨279, true, (42869/250000)⟩, ⟨268, true, (26749/250000)⟩, ⟨47, true, (61047/500000)⟩, ⟨27, true, (28557/125000)⟩, ⟨269, true, (239707/1000000)⟩, ⟨256, true, (35467/200000)⟩, ⟨167, true, (163117/1000000)⟩, ⟨127, true, (23089/100000)⟩, ⟨126, true, (97457/500000)⟩, ⟨15, true, (23069/200000)⟩, ⟨14, true, (3277/20000)⟩, ⟨247, true, (102051/500000)⟩, ⟨346, true, (4081/31250)⟩, ⟨358, true, (22631/200000)⟩, ⟨38, true, (99589/1000000)⟩, ⟨469, true, (155241/500000)⟩, ⟨37, false, (153423/250000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (819598565777/1000000000000)⟩, ⟨149, false, (225467/500000)⟩, ⟨145, false, (225467/500000)⟩, ⟨139, false, (166449821401/250000000000)⟩, ⟨135, false, (868957/1000000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨125, false, (101260483881/125000000000)⟩, ⟨249, false, (219017/250000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨234, false, (24868725893/40000000000)⟩, ⟨89, false, (875191492657/1000000000000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274533/500000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 18, 19, 22, 26, 27, 31, 32, 33, 35, 37, 38, 39, 42, 45, 46, 48, 49, 54, 57, 58, 59, 60, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [49, 3, 22, 73, 24, 23, 19], ⟨67, true, (23307/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [50, 4, 23, 74, 73, 63, 10], ⟨567, true, (25921/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [50, 61, 23, 34, 82, 33, 79], ⟨17, true, (106867/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [50, 9, 31, 75, 21, 74, 73], ⟨347, true, (40863/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [49, 61, 25, 76, 77, 8, 40], ⟨467, true, (32529/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [15, 32, 71, 72, 17, 65], ⟨146, false, (465409/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [48, 14, 70, 73, 74, 22], ⟨356, true, (144299/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [47, 12, 66, 67, 81, 24], ⟨247, true, (209877/1000000)⟩⟩]
def state19 : List Endpoint := [⟨247, true, (209877/1000000)⟩, ⟨356, true, (144299/1000000)⟩, ⟨146, false, (465409/1000000)⟩, ⟨467, true, (32529/250000)⟩, ⟨347, true, (40863/200000)⟩, ⟨17, true, (106867/1000000)⟩, ⟨567, true, (25921/250000)⟩, ⟨67, true, (23307/125000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [48, 13, 67, 68, 81, 37, 33], ⟨267, true, (5771/40000)⟩⟩, ⟨.polynomial 47, [9, 85, 11], ⟨58, true, (348381/500000)⟩⟩, ⟨.polynomial 47, [63, 10, 86], ⟨568, false, (24359/62500)⟩⟩, ⟨.polynomial 48, [12, 84, 44], ⟨234, true, (177529/500000)⟩⟩, ⟨.polynomial 49, [13, 38, 5], ⟨235, true, (4531/10000)⟩⟩, ⟨.polynomial 50, [14, 4, 79], ⟨237, true, (368741/1000000)⟩⟩, ⟨.polynomial 83, [6, 35, 73], ⟨249, true, (474353/1000000)⟩⟩, ⟨.polynomial 51, [41, 37, 17], ⟨258, true, (247821/500000)⟩⟩]
def state20 : List Endpoint := [⟨258, true, (247821/500000)⟩, ⟨249, true, (474353/1000000)⟩, ⟨237, true, (368741/1000000)⟩, ⟨235, true, (4531/10000)⟩, ⟨234, true, (177529/500000)⟩, ⟨568, false, (24359/62500)⟩, ⟨58, true, (348381/500000)⟩, ⟨267, true, (5771/40000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 3, [12, 79, 75], ⟨349, true, (78063/200000)⟩⟩, ⟨.polynomial 52, [28, 80, 74], ⟨359, true, (43079/125000)⟩⟩, ⟨.polynomial 53, [85, 82, 26], ⟨139, true, (409223/1000000)⟩⟩, ⟨.polynomial 54, [81, 79, 25], ⟨145, true, (281331/1000000)⟩⟩, ⟨.polynomial 55, [80, 79, 25], ⟨149, true, (310837/1000000)⟩⟩, ⟨.polynomial 56, [16, 80, 77], ⟨469, true, (79029/250000)⟩⟩, ⟨.polynomial 57, [20, 79, 78], ⟨569, true, (72421/250000)⟩⟩, ⟨.polynomial 5, [104, 13, 43, 58, 77], ⟨28, true, (12207/100000)⟩⟩]
def state21 : List Endpoint := [⟨28, true, (12207/100000)⟩, ⟨569, true, (72421/250000)⟩, ⟨469, true, (79029/250000)⟩, ⟨149, true, (310837/1000000)⟩, ⟨145, true, (281331/1000000)⟩, ⟨139, true, (409223/1000000)⟩, ⟨359, true, (43079/125000)⟩, ⟨349, true, (78063/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 7, [105, 58, 103, 99, 74], ⟨38, true, (20151/200000)⟩⟩, ⟨.polynomial 58, [38, 59, 100, 93, 75], ⟨138, true, (69581/500000)⟩⟩, ⟨.polynomial 59, [97, 0, 95, 94, 38], ⟨358, true, (114977/1000000)⟩⟩, ⟨.polynomial 8, [97, 91, 10, 94, 69], ⟨346, true, (65607/500000)⟩⟩, ⟨.polynomial 60, [97, 9, 11, 2, 40], ⟨389, true, (128307/1000000)⟩⟩, ⟨.polynomial 9, [97, 93, 11, 96, 71], ⟨356, true, (145077/1000000)⟩⟩, ⟨.polynomial 61, [18, 10, 104, 101, 42], ⟨245, true, (238683/1000000)⟩⟩, ⟨.polynomial 10, [105, 90, 16, 91, 71], ⟨247, true, (52767/250000)⟩⟩]
def state22 : List Endpoint := [⟨247, true, (52767/250000)⟩, ⟨245, true, (238683/1000000)⟩, ⟨356, true, (145077/1000000)⟩, ⟨389, true, (128307/1000000)⟩, ⟨346, true, (65607/500000)⟩, ⟨358, true, (114977/1000000)⟩, ⟨138, true, (69581/500000)⟩, ⟨38, true, (20151/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨247, true, (52767/250000)⟩, ⟨245, true, (238683/1000000)⟩, ⟨356, true, (145077/1000000)⟩, ⟨389, true, (128307/1000000)⟩, ⟨346, true, (65607/500000)⟩, ⟨358, true, (114977/1000000)⟩, ⟨38, true, (20151/200000)⟩, ⟨28, true, (12207/100000)⟩, ⟨569, true, (72421/250000)⟩, ⟨469, true, (79029/250000)⟩, ⟨149, true, (310837/1000000)⟩, ⟨145, true, (281331/1000000)⟩, ⟨139, true, (409223/1000000)⟩, ⟨258, true, (247821/500000)⟩, ⟨249, true, (474353/1000000)⟩, ⟨237, true, (368741/1000000)⟩, ⟨235, true, (4531/10000)⟩, ⟨568, false, (24359/62500)⟩, ⟨58, true, (348381/500000)⟩, ⟨146, false, (465409/1000000)⟩, ⟨17, true, (106867/1000000)⟩, ⟨567, true, (25921/250000)⟩, ⟨67, true, (23307/125000)⟩, ⟨56, true, (392451/1000000)⟩, ⟨236, true, (65733/500000)⟩, ⟨568, true, (211311/1000000)⟩, ⟨468, true, (77841/500000)⟩, ⟨456, true, (136313/1000000)⟩, ⟨179, true, (124837/1000000)⟩, ⟨78, false, (305549/500000)⟩, ⟨134, false, (719951/1000000)⟩, ⟨123, true, (172939/500000)⟩, ⟨59, true, (62191/500000)⟩, ⟨137, true, (349117/1000000)⟩, ⟨25, true, (51807/125000)⟩, ⟨15, true, (23069/200000)⟩, ⟨37, false, (153423/250000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (819598565777/1000000000000)⟩, ⟨149, false, (225467/500000)⟩, ⟨145, false, (225467/500000)⟩, ⟨139, false, (166449821401/250000000000)⟩, ⟨135, false, (868957/1000000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨125, false, (101260483881/125000000000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨234, false, (24868725893/40000000000)⟩, ⟨89, false, (875191492657/1000000000000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274533/500000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 21, 22, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 44, 45, 46, 47, 52, 62, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 12, [77, 70, 76, 16, 53], ⟨357, true, (19991/125000)⟩⟩, ⟨.polynomial 13, [77, 14, 19, 71, 54], ⟨578, true, (41561/250000)⟩⟩, ⟨.polynomial 63, [37, 1, 78, 68, 54], ⟨157, true, (5969/62500)⟩⟩, ⟨.polynomial 65, [81, 15, 78, 34, 46], ⟨13, true, (28883/200000)⟩⟩, ⟨.polynomial 14, [82, 14, 79, 76, 47], ⟨14, true, (164459/1000000)⟩⟩, ⟨.polynomial 15, [1, 61, 80, 71, 46], ⟨15, true, (117111/1000000)⟩⟩, ⟨.polynomial 66, [29, 69, 80, 8, 23], ⟨36, true, (128263/1000000)⟩⟩, ⟨.polynomial 67, [38, 30, 72, 41, 31, 1, 59], ⟨126, true, (43657/200000)⟩⟩]
def state23 : List Endpoint := [⟨126, true, (43657/200000)⟩, ⟨36, true, (128263/1000000)⟩, ⟨15, true, (117111/1000000)⟩, ⟨14, true, (164459/1000000)⟩, ⟨13, true, (28883/200000)⟩, ⟨157, true, (5969/62500)⟩, ⟨578, true, (41561/250000)⟩, ⟨357, true, (19991/125000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 68, [39, 84, 41, 42, 23, 2, 60], ⟨127, true, (253227/1000000)⟩⟩, ⟨.polynomial 69, [72, 41, 12, 32, 71, 27, 61], ⟨689, true, (14583/100000)⟩⟩, ⟨.polynomial 70, [31, 16, 74, 28, 9, 84, 39], ⟨356, true, (14747/100000)⟩⟩, ⟨.polynomial 18, [76, 11, 75, 83, 44, 82, 60], ⟨167, true, (165927/1000000)⟩⟩, ⟨.polynomial 84, [81, 3, 23, 27, 80, 82, 54], ⟨247, true, (108167/500000)⟩⟩, ⟨.polynomial 71, [36, 25, 21, 9, 45, 78, 55], ⟨69, true, (123137/500000)⟩⟩, ⟨.polynomial 72, [15, 79, 41, 45, 85, 80, 44], ⟨256, true, (185967/1000000)⟩⟩, ⟨.polynomial 73, [86, 27, 24, 46, 29, 80, 45], ⟨269, true, (66501/250000)⟩⟩]
def state24 : List Endpoint := [⟨269, true, (66501/250000)⟩, ⟨256, true, (185967/1000000)⟩, ⟨69, true, (123137/500000)⟩, ⟨247, true, (108167/500000)⟩, ⟨167, true, (165927/1000000)⟩, ⟨356, true, (14747/100000)⟩, ⟨689, true, (14583/100000)⟩, ⟨127, true, (253227/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 23, [50, 74, 86, 11, 92, 88, 56], ⟨27, true, (232633/1000000)⟩⟩, ⟨.polynomial 85, [51, 43, 35, 88, 24, 44, 62], ⟨46, true, (177383/1000000)⟩⟩, ⟨.polynomial 26, [13, 16, 76, 36, 38, 77, 56], ⟨47, true, (62273/500000)⟩⟩, ⟨.polynomial 74, [24, 41, 37, 83, 25, 40, 71], ⟨678, true, (3477/31250)⟩⟩, ⟨.polynomial 75, [99, 45, 36, 94, 54, 83, 72], ⟨268, true, (23093/200000)⟩⟩, ⟨.polynomial 28, [93, 75, 13, 78, 92, 49, 40], ⟨279, true, (4457/25000)⟩⟩, ⟨.polynomial 29, [5, 98, 92], ⟨25, true, (418633/1000000)⟩⟩, ⟨.polynomial 30, [16, 45, 87], ⟨37, true, (407719/1000000)⟩⟩]
def state25 : List Endpoint := [⟨37, true, (407719/1000000)⟩, ⟨25, true, (418633/1000000)⟩, ⟨279, true, (4457/25000)⟩, ⟨268, true, (23093/200000)⟩, ⟨678, true, (3477/31250)⟩, ⟨47, true, (62273/500000)⟩, ⟨46, true, (177383/1000000)⟩, ⟨27, true, (232633/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 31, [5, 100, 84], ⟨45, true, (155273/500000)⟩⟩, ⟨.polynomial 32, [7, 99, 51], ⟨48, true, (85213/200000)⟩⟩, ⟨.polynomial 76, [48, 100, 6], ⟨78, true, (1221/3125)⟩⟩, ⟨.polynomial 34, [51, 98, 31], ⟨234, true, (2223/6250)⟩⟩, ⟨.polynomial 35, [52, 13, 17], ⟨235, true, (464903/1000000)⟩⟩, ⟨.polynomial 77, [53, 13, 91], ⟨239, true, (49047/100000)⟩⟩, ⟨.polynomial 78, [101, 9, 56], ⟨248, true, (364147/1000000)⟩⟩, ⟨.polynomial 79, [18, 9, 88], ⟨249, true, (243807/500000)⟩⟩]
def state26 : List Endpoint := [⟨249, true, (243807/500000)⟩, ⟨248, true, (364147/1000000)⟩, ⟨239, true, (49047/100000)⟩, ⟨235, true, (464903/1000000)⟩, ⟨234, true, (2223/6250)⟩, ⟨78, true, (1221/3125)⟩, ⟨48, true, (85213/200000)⟩, ⟨45, true, (155273/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨249, true, (243807/500000)⟩, ⟨248, true, (364147/1000000)⟩, ⟨239, true, (49047/100000)⟩, ⟨235, true, (464903/1000000)⟩, ⟨234, true, (2223/6250)⟩, ⟨78, true, (1221/3125)⟩, ⟨48, true, (85213/200000)⟩, ⟨45, true, (155273/500000)⟩, ⟨37, true, (407719/1000000)⟩, ⟨25, true, (418633/1000000)⟩, ⟨279, true, (4457/25000)⟩, ⟨268, true, (23093/200000)⟩, ⟨47, true, (62273/500000)⟩, ⟨27, true, (232633/1000000)⟩, ⟨256, true, (185967/1000000)⟩, ⟨69, true, (123137/500000)⟩, ⟨247, true, (108167/500000)⟩, ⟨167, true, (165927/1000000)⟩, ⟨356, true, (14747/100000)⟩, ⟨689, true, (14583/100000)⟩, ⟨127, true, (253227/1000000)⟩, ⟨36, true, (128263/1000000)⟩, ⟨15, true, (117111/1000000)⟩, ⟨14, true, (164459/1000000)⟩, ⟨13, true, (28883/200000)⟩, ⟨157, true, (5969/62500)⟩, ⟨346, true, (65607/500000)⟩, ⟨358, true, (114977/1000000)⟩, ⟨38, true, (20151/200000)⟩, ⟨469, true, (79029/250000)⟩, ⟨139, true, (409223/1000000)⟩, ⟨58, true, (348381/500000)⟩, ⟨67, true, (23307/125000)⟩, ⟨56, true, (392451/1000000)⟩, ⟨568, true, (211311/1000000)⟩, ⟨134, false, (719951/1000000)⟩, ⟨37, false, (153423/250000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (819598565777/1000000000000)⟩, ⟨149, false, (225467/500000)⟩, ⟨145, false, (225467/500000)⟩, ⟨139, false, (166449821401/250000000000)⟩, ⟨135, false, (868957/1000000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨125, false, (101260483881/125000000000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨234, false, (24868725893/40000000000)⟩, ⟨89, false, (875191492657/1000000000000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274533/500000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 36, 37, 38, 41, 44, 50, 54, 55, 57, 62, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 37, [14, 11, 34], ⟨258, true, (512743/1000000)⟩⟩, ⟨.polynomial 86, [36, 31, 40], ⟨349, false, (380831/500000)⟩⟩, ⟨.polynomial 40, [67, 66, 19], ⟨137, true, (351927/1000000)⟩⟩, ⟨.polynomial 81, [63, 61, 28], ⟨145, true, (8797/31250)⟩⟩, ⟨.polynomial 43, [8], ⟨123, true, (2223/6250)⟩⟩, ⟨.polynomial 45, [1], ⟨134, false, (22453/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [59, 76, 82, 19, 83, 9], ⟨357, true, (161573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [60, 77, 83, 20, 31, 2, 49], ⟨137, false, (111387/200000)⟩⟩]
def state27 : List Endpoint := [⟨137, false, (111387/200000)⟩, ⟨357, true, (161573/1000000)⟩, ⟨134, false, (22453/31250)⟩, ⟨123, true, (2223/6250)⟩, ⟨145, true, (8797/31250)⟩, ⟨137, true, (351927/1000000)⟩, ⟨349, false, (380831/500000)⟩, ⟨258, true, (512743/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [61, 78, 84, 21, 14, 9, 67], ⟨478, true, (177239/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [62, 79, 85, 22, 40, 8], ⟨578, true, (42157/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 28, 43, 31, 85, 40, 66], ⟨169, true, (235817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [63, 4, 87, 19, 39, 62], ⟨78, false, (608011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [64, 5, 88, 20, 34, 78], ⟨157, true, (1921/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 6, 89, 21, 88, 43, 69], ⟨179, true, (126843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [50, 78, 46, 35, 21, 83, 74], ⟨456, true, (5501/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [51, 79, 47, 36, 21, 82, 6], ⟨468, true, (161079/1000000)⟩⟩]
def state28 : List Endpoint := [⟨468, true, (161079/1000000)⟩, ⟨456, true, (5501/40000)⟩, ⟨179, true, (126843/1000000)⟩, ⟨157, true, (1921/20000)⟩, ⟨78, false, (608011/1000000)⟩, ⟨169, true, (235817/1000000)⟩, ⟨578, true, (42157/250000)⟩, ⟨478, true, (177239/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [52, 80, 48, 37, 47, 43, 6], ⟨568, true, (107177/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [67, 36, 32, 91, 96, 90, 19], ⟨236, true, (33809/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [65, 2, 29, 89, 27, 25, 49], ⟨56, true, (396319/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [66, 3, 30, 90, 32, 31, 24], ⟨67, true, (192363/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [67, 4, 31, 91, 90, 80, 10], ⟨567, true, (13039/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [67, 8, 41, 91, 25, 90, 89], ⟨347, true, (51417/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [66, 77, 32, 92, 93, 7, 51], ⟨467, true, (26301/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [21, 80, 84, 1, 47, 46, 98], ⟨17, true, (108003/1000000)⟩⟩]
def state29 : List Endpoint := [⟨17, true, (108003/1000000)⟩, ⟨467, true, (26301/200000)⟩, ⟨347, true, (51417/250000)⟩, ⟨567, true, (13039/125000)⟩, ⟨67, true, (192363/1000000)⟩, ⟨56, true, (396319/1000000)⟩, ⟨236, true, (33809/250000)⟩, ⟨568, true, (107177/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨17, true, (108003/1000000)⟩, ⟨467, true, (26301/200000)⟩, ⟨347, true, (51417/250000)⟩, ⟨567, true, (13039/125000)⟩, ⟨67, true, (192363/1000000)⟩, ⟨56, true, (396319/1000000)⟩, ⟨236, true, (33809/250000)⟩, ⟨568, true, (107177/500000)⟩, ⟨468, true, (161079/1000000)⟩, ⟨456, true, (5501/40000)⟩, ⟨179, true, (126843/1000000)⟩, ⟨157, true, (1921/20000)⟩, ⟨78, false, (608011/1000000)⟩, ⟨169, true, (235817/1000000)⟩, ⟨137, false, (111387/200000)⟩, ⟨134, false, (22453/31250)⟩, ⟨123, true, (2223/6250)⟩, ⟨137, true, (351927/1000000)⟩, ⟨249, true, (243807/500000)⟩, ⟨239, true, (49047/100000)⟩, ⟨234, true, (2223/6250)⟩, ⟨25, true, (418633/1000000)⟩, ⟨268, true, (23093/200000)⟩, ⟨256, true, (185967/1000000)⟩, ⟨247, true, (108167/500000)⟩, ⟨167, true, (165927/1000000)⟩, ⟨356, true, (14747/100000)⟩, ⟨15, true, (117111/1000000)⟩, ⟨346, true, (65607/500000)⟩, ⟨358, true, (114977/1000000)⟩, ⟨38, true, (20151/200000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (819598565777/1000000000000)⟩, ⟨149, false, (225467/500000)⟩, ⟨145, false, (225467/500000)⟩, ⟨139, false, (166449821401/250000000000)⟩, ⟨135, false, (868957/1000000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨234, false, (24868725893/40000000000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274533/500000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 21, 24, 26, 28, 33, 35, 38, 40, 41, 42, 46, 50, 51, 52, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [14, 25, 56, 57, 15, 50], ⟨146, false, (46301/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [34, 11, 50, 51, 21, 17, 20], ⟨237, true, (191739/500000)⟩⟩, ⟨.polynomial 47, [7, 68, 9], ⟨58, true, (703673/1000000)⟩⟩, ⟨.polynomial 47, [46, 8, 69], ⟨568, false, (96469/250000)⟩⟩, ⟨.polynomial 48, [10, 67, 32], ⟨234, true, (7189/20000)⟩⟩, ⟨.polynomial 49, [11, 28, 31], ⟨235, true, (468673/1000000)⟩⟩, ⟨.polynomial 51, [29, 28, 13], ⟨258, true, (257893/500000)⟩⟩, ⟨.polynomial 3, [9, 60, 56], ⟨349, true, (97917/250000)⟩⟩]
def state30 : List Endpoint := [⟨349, true, (97917/250000)⟩, ⟨258, true, (257893/500000)⟩, ⟨235, true, (468673/1000000)⟩, ⟨234, true, (7189/20000)⟩, ⟨568, false, (96469/250000)⟩, ⟨58, true, (703673/1000000)⟩, ⟨237, true, (191739/500000)⟩, ⟨146, false, (46301/100000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 53, [65, 62, 21], ⟨139, true, (421817/1000000)⟩⟩, ⟨.polynomial 54, [61, 59, 20], ⟨145, true, (5641/20000)⟩⟩, ⟨.polynomial 55, [60, 59, 20], ⟨149, true, (312843/1000000)⟩⟩, ⟨.polynomial 56, [12, 60, 57], ⟨469, true, (63501/200000)⟩⟩, ⟨.polynomial 5, [83, 9, 33, 42, 56], ⟨28, true, (2477/20000)⟩⟩, ⟨.polynomial 7, [84, 42, 82, 78, 54], ⟨38, true, (100983/1000000)⟩⟩, ⟨.polynomial 58, [30, 43, 79, 72, 55], ⟨138, true, (141521/1000000)⟩⟩, ⟨.polynomial 59, [76, 0, 74, 73, 30], ⟨358, true, (2891/25000)⟩⟩]
def state31 : List Endpoint := [⟨358, true, (2891/25000)⟩, ⟨138, true, (141521/1000000)⟩, ⟨38, true, (100983/1000000)⟩, ⟨28, true, (2477/20000)⟩, ⟨469, true, (63501/200000)⟩, ⟨149, true, (312843/1000000)⟩, ⟨145, true, (5641/20000)⟩, ⟨139, true, (421817/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 8, [76, 70, 8, 73, 51], ⟨346, true, (131403/1000000)⟩⟩, ⟨.polynomial 61, [12, 7, 81, 78, 32], ⟨245, true, (48249/200000)⟩⟩, ⟨.polynomial 12, [87, 80, 86, 12, 63], ⟨357, true, (162099/1000000)⟩⟩, ⟨.polynomial 13, [87, 12, 16, 81, 64], ⟨578, true, (5313/31250)⟩⟩, ⟨.polynomial 63, [47, 1, 88, 78, 64], ⟨157, true, (96121/1000000)⟩⟩, ⟨.polynomial 65, [91, 12, 88, 37, 58], ⟨13, true, (148699/1000000)⟩⟩, ⟨.polynomial 14, [92, 11, 89, 86, 59], ⟨14, true, (164843/1000000)⟩⟩, ⟨.polynomial 15, [1, 71, 90, 81, 58], ⟨15, true, (117709/1000000)⟩⟩]
def state32 : List Endpoint := [⟨15, true, (117709/1000000)⟩, ⟨14, true, (164843/1000000)⟩, ⟨13, true, (148699/1000000)⟩, ⟨157, true, (96121/1000000)⟩, ⟨578, true, (5313/31250)⟩, ⟨357, true, (162099/1000000)⟩, ⟨245, true, (48249/200000)⟩, ⟨346, true, (131403/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 66, [29, 79, 90, 50, 20], ⟨36, true, (65529/500000)⟩⟩, ⟨.polynomial 67, [41, 30, 82, 46, 31, 1, 69], ⟨126, true, (225343/1000000)⟩⟩, ⟨.polynomial 68, [42, 94, 43, 47, 24, 2, 70], ⟨127, true, (129779/500000)⟩⟩, ⟨.polynomial 70, [30, 13, 83, 24, 8, 93, 39], ⟨356, true, (149751/1000000)⟩⟩, ⟨.polynomial 18, [85, 52, 84, 92, 45, 91, 70], ⟨167, true, (33427/200000)⟩⟩, ⟨.polynomial 84, [90, 2, 19, 27, 89, 91, 65], ⟨247, true, (222377/1000000)⟩⟩, ⟨.polynomial 72, [12, 87, 39, 46, 93, 88, 45], ⟨256, true, (94567/500000)⟩⟩, ⟨.polynomial 73, [94, 22, 19, 47, 49, 88, 46], ⟨269, true, (274889/1000000)⟩⟩]
def state33 : List Endpoint := [⟨269, true, (274889/1000000)⟩, ⟨256, true, (94567/500000)⟩, ⟨247, true, (222377/1000000)⟩, ⟨167, true, (33427/200000)⟩, ⟨356, true, (149751/1000000)⟩, ⟨127, true, (129779/500000)⟩, ⟨126, true, (225343/1000000)⟩, ⟨36, true, (65529/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 23, [53, 82, 94, 9, 100, 96, 66], ⟨27, true, (233573/1000000)⟩⟩, ⟨.polynomial 85, [54, 41, 30, 96, 20, 42, 72], ⟨46, true, (182177/1000000)⟩⟩, ⟨.polynomial 26, [11, 14, 84, 31, 34, 85, 66], ⟨47, true, (25259/200000)⟩⟩, ⟨.polynomial 74, [19, 39, 32, 91, 21, 38, 79], ⟨678, true, (14129/125000)⟩⟩, ⟨.polynomial 75, [107, 43, 30, 102, 57, 91, 80], ⟨268, true, (23581/200000)⟩⟩, ⟨.polynomial 28, [101, 83, 11, 86, 100, 47, 36], ⟨279, true, (7241/40000)⟩⟩, ⟨.polynomial 29, [5, 106, 100], ⟨25, true, (419573/1000000)⟩⟩, ⟨.polynomial 87, [14, 5, 22], ⟨34, true, (222319/500000)⟩⟩]
def state34 : List Endpoint := [⟨34, true, (222319/500000)⟩, ⟨25, true, (419573/1000000)⟩, ⟨279, true, (7241/40000)⟩, ⟨268, true, (23581/200000)⟩, ⟨678, true, (14129/125000)⟩, ⟨47, true, (25259/200000)⟩, ⟨46, true, (182177/1000000)⟩, ⟨27, true, (233573/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨34, true, (222319/500000)⟩, ⟨25, true, (419573/1000000)⟩, ⟨279, true, (7241/40000)⟩, ⟨268, true, (23581/200000)⟩, ⟨678, true, (14129/125000)⟩, ⟨47, true, (25259/200000)⟩, ⟨46, true, (182177/1000000)⟩, ⟨27, true, (233573/1000000)⟩, ⟨269, true, (274889/1000000)⟩, ⟨256, true, (94567/500000)⟩, ⟨247, true, (222377/1000000)⟩, ⟨167, true, (33427/200000)⟩, ⟨356, true, (149751/1000000)⟩, ⟨36, true, (65529/500000)⟩, ⟨15, true, (117709/1000000)⟩, ⟨14, true, (164843/1000000)⟩, ⟨13, true, (148699/1000000)⟩, ⟨157, true, (96121/1000000)⟩, ⟨346, true, (131403/1000000)⟩, ⟨358, true, (2891/25000)⟩, ⟨38, true, (100983/1000000)⟩, ⟨469, true, (63501/200000)⟩, ⟨139, true, (421817/1000000)⟩, ⟨58, true, (703673/1000000)⟩, ⟨237, true, (191739/500000)⟩, ⟨67, true, (192363/1000000)⟩, ⟨56, true, (396319/1000000)⟩, ⟨236, true, (33809/250000)⟩, ⟨568, true, (107177/500000)⟩, ⟨468, true, (161079/1000000)⟩, ⟨134, false, (22453/31250)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (819598565777/1000000000000)⟩, ⟨149, false, (225467/500000)⟩, ⟨145, false, (225467/500000)⟩, ⟨139, false, (166449821401/250000000000)⟩, ⟨135, false, (868957/1000000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨234, false, (24868725893/40000000000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274533/500000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 23, 24, 26, 28, 31, 37, 38, 44, 45, 46, 47, 48, 55, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 30, [13, 25, 56], ⟨37, true, (416421/1000000)⟩⟩, ⟨.polynomial 31, [6, 69, 53], ⟨45, true, (62459/200000)⟩⟩, ⟨.polynomial 32, [8, 68, 31], ⟨48, true, (13633/31250)⟩⟩, ⟨.polynomial 76, [28, 69, 7], ⟨78, true, (79679/200000)⟩⟩, ⟨.polynomial 34, [31, 67, 22], ⟨234, true, (359639/1000000)⟩⟩, ⟨.polynomial 35, [32, 14, 17], ⟨235, true, (474121/1000000)⟩⟩, ⟨.polynomial 77, [33, 14, 60], ⟨239, true, (161/320)⟩⟩, ⟨.polynomial 78, [70, 10, 36], ⟨248, true, (23249/62500)⟩⟩]
def state35 : List Endpoint := [⟨248, true, (23249/62500)⟩, ⟨239, true, (161/320)⟩, ⟨235, true, (474121/1000000)⟩, ⟨234, true, (359639/1000000)⟩, ⟨78, true, (79679/200000)⟩, ⟨48, true, (13633/31250)⟩, ⟨45, true, (62459/200000)⟩, ⟨37, true, (416421/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 79, [18, 10, 57], ⟨249, true, (248201/500000)⟩⟩, ⟨.polynomial 37, [18, 12, 37], ⟨258, true, (521393/1000000)⟩⟩, ⟨.polynomial 86, [40, 32, 43], ⟨349, false, (747613/1000000)⟩⟩, ⟨.polynomial 40, [68, 67, 22], ⟨137, true, (70627/200000)⟩⟩, ⟨.polynomial 81, [64, 62, 29], ⟨145, true, (282121/1000000)⟩⟩, ⟨.polynomial 43, [8], ⟨123, true, (359639/1000000)⟩⟩, ⟨.polynomial 45, [1], ⟨134, false, (717879/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [60, 77, 83, 22, 15, 10, 76], ⟨347, true, (41327/200000)⟩⟩]
def state36 : List Endpoint := [⟨347, true, (41327/200000)⟩, ⟨134, false, (717879/1000000)⟩, ⟨123, true, (359639/1000000)⟩, ⟨145, true, (282121/1000000)⟩, ⟨137, true, (70627/200000)⟩, ⟨349, false, (747613/1000000)⟩, ⟨258, true, (521393/1000000)⟩, ⟨249, true, (248201/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [61, 78, 84, 23, 85, 10], ⟨357, true, (162859/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [62, 79, 85, 24, 14, 9, 68], ⟨478, true, (22469/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [63, 80, 86, 25, 41, 8], ⟨578, true, (85399/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 31, 45, 32, 86, 41, 67], ⟨169, true, (30371/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [64, 3, 88, 19, 64], ⟨37, false, (306549/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [65, 4, 89, 20, 41, 64], ⟨78, false, (606691/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [66, 5, 90, 21, 36, 80], ⟨157, true, (6021/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 6, 91, 22, 90, 45, 71], ⟨179, true, (128191/1000000)⟩⟩]
def state37 : List Endpoint := [⟨179, true, (128191/1000000)⟩, ⟨157, true, (6021/62500)⟩, ⟨78, false, (606691/1000000)⟩, ⟨37, false, (306549/500000)⟩, ⟨169, true, (30371/125000)⟩, ⟨578, true, (85399/500000)⟩, ⟨478, true, (22469/125000)⟩, ⟨357, true, (162859/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [3, 80, 49, 37, 22, 85, 76], ⟨456, true, (691/5000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [4, 81, 50, 38, 22, 84, 7], ⟨468, true, (40903/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [5, 82, 51, 39, 49, 45, 7], ⟨568, true, (54157/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 31, 93, 52, 98, 51, 92], ⟨236, true, (137527/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [68, 2, 31, 91, 29, 26, 51], ⟨56, true, (99767/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [69, 3, 32, 92, 36, 34, 25], ⟨67, true, (97613/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [70, 4, 33, 93, 92, 82, 11], ⟨567, true, (104637/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [69, 78, 33, 93, 94, 6, 52], ⟨467, true, (132007/1000000)⟩⟩]
def state38 : List Endpoint := [⟨467, true, (132007/1000000)⟩, ⟨567, true, (104637/1000000)⟩, ⟨67, true, (97613/500000)⟩, ⟨56, true, (99767/250000)⟩, ⟨236, true, (137527/1000000)⟩, ⟨568, true, (54157/250000)⟩, ⟨468, true, (40903/250000)⟩, ⟨456, true, (691/5000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨467, true, (132007/1000000)⟩, ⟨567, true, (104637/1000000)⟩, ⟨67, true, (97613/500000)⟩, ⟨56, true, (99767/250000)⟩, ⟨236, true, (137527/1000000)⟩, ⟨568, true, (54157/250000)⟩, ⟨468, true, (40903/250000)⟩, ⟨456, true, (691/5000)⟩, ⟨179, true, (128191/1000000)⟩, ⟨157, true, (6021/62500)⟩, ⟨78, false, (606691/1000000)⟩, ⟨169, true, (30371/125000)⟩, ⟨347, true, (41327/200000)⟩, ⟨134, false, (717879/1000000)⟩, ⟨123, true, (359639/1000000)⟩, ⟨137, true, (70627/200000)⟩, ⟨349, false, (747613/1000000)⟩, ⟨249, true, (248201/500000)⟩, ⟨239, true, (161/320)⟩, ⟨234, true, (359639/1000000)⟩, ⟨25, true, (419573/1000000)⟩, ⟨268, true, (23581/200000)⟩, ⟨256, true, (94567/500000)⟩, ⟨247, true, (222377/1000000)⟩, ⟨356, true, (149751/1000000)⟩, ⟨15, true, (117709/1000000)⟩, ⟨14, true, (164843/1000000)⟩, ⟨13, true, (148699/1000000)⟩, ⟨346, true, (131403/1000000)⟩, ⟨358, true, (2891/25000)⟩, ⟨38, true, (100983/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (819598565777/1000000000000)⟩, ⟨149, false, (225467/500000)⟩, ⟨145, false, (225467/500000)⟩, ⟨139, false, (166449821401/250000000000)⟩, ⟨135, false, (868957/1000000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨234, false, (24868725893/40000000000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274533/500000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 17, 18, 20, 21, 23, 25, 27, 33, 35, 41, 42, 44, 46, 47, 48, 50, 51, 52, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [16, 49, 53, 12, 27, 26, 67], ⟨17, true, (21773/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [34, 9, 50, 51, 20, 15, 19], ⟨237, true, (389231/1000000)⟩⟩, ⟨.polynomial 47, [5, 68, 7], ⟨58, true, (88587/125000)⟩⟩, ⟨.polynomial 47, [46, 6, 69], ⟨568, false, (383127/1000000)⟩⟩, ⟨.polynomial 48, [8, 67, 32], ⟨234, true, (36193/100000)⟩⟩, ⟨.polynomial 49, [9, 27, 29], ⟨235, true, (119103/250000)⟩⟩, ⟨.polynomial 51, [28, 27, 11], ⟨258, true, (523667/1000000)⟩⟩, ⟨.polynomial 3, [19, 60, 56], ⟨349, true, (78527/200000)⟩⟩]
def state39 : List Endpoint := [⟨349, true, (78527/200000)⟩, ⟨258, true, (523667/1000000)⟩, ⟨235, true, (119103/250000)⟩, ⟨234, true, (36193/100000)⟩, ⟨568, false, (383127/1000000)⟩, ⟨58, true, (88587/125000)⟩, ⟨237, true, (389231/1000000)⟩, ⟨17, true, (21773/200000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 53, [65, 62, 19], ⟨139, true, (53621/125000)⟩⟩, ⟨.polynomial 54, [61, 59, 18], ⟨145, true, (8823/31250)⟩⟩, ⟨.polynomial 55, [60, 59, 18], ⟨149, true, (314191/1000000)⟩⟩, ⟨.polynomial 56, [11, 60, 57], ⟨469, true, (318007/1000000)⟩⟩, ⟨.polynomial 5, [83, 9, 32, 42, 56], ⟨28, true, (124607/1000000)⟩⟩, ⟨.polynomial 7, [84, 42, 82, 78, 54], ⟨38, true, (20213/200000)⟩⟩, ⟨.polynomial 58, [28, 43, 79, 72, 55], ⟨138, true, (35613/250000)⟩⟩, ⟨.polynomial 59, [76, 0, 74, 73, 28], ⟨358, true, (115909/1000000)⟩⟩]
def state40 : List Endpoint := [⟨358, true, (115909/1000000)⟩, ⟨138, true, (35613/250000)⟩, ⟨38, true, (20213/200000)⟩, ⟨28, true, (124607/1000000)⟩, ⟨469, true, (318007/1000000)⟩, ⟨149, true, (314191/1000000)⟩, ⟨145, true, (8823/31250)⟩, ⟨139, true, (53621/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 8, [76, 70, 8, 73, 51], ⟨346, true, (65769/500000)⟩⟩, ⟨.polynomial 61, [12, 7, 81, 78, 30], ⟨245, true, (242571/1000000)⟩⟩, ⟨.polynomial 12, [87, 80, 86, 12, 63], ⟨357, true, (81589/500000)⟩⟩, ⟨.polynomial 13, [87, 12, 16, 81, 64], ⟨578, true, (34363/200000)⟩⟩, ⟨.polynomial 63, [45, 1, 88, 78, 64], ⟨157, true, (96379/1000000)⟩⟩, ⟨.polynomial 65, [91, 12, 88, 35, 58], ⟨13, true, (18853/125000)⟩⟩, ⟨.polynomial 14, [92, 11, 89, 86, 59], ⟨14, true, (165101/1000000)⟩⟩, ⟨.polynomial 15, [1, 71, 90, 81, 58], ⟨15, true, (59003/500000)⟩⟩]
def state41 : List Endpoint := [⟨15, true, (59003/500000)⟩, ⟨14, true, (165101/1000000)⟩, ⟨13, true, (18853/125000)⟩, ⟨157, true, (96379/1000000)⟩, ⟨578, true, (34363/200000)⟩, ⟨357, true, (81589/500000)⟩, ⟨245, true, (242571/1000000)⟩, ⟨346, true, (65769/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 66, [27, 79, 90, 48, 20], ⟨36, true, (133219/1000000)⟩⟩, ⟨.polynomial 68, [39, 93, 40, 45, 23, 1, 69], ⟨127, true, (130929/500000)⟩⟩, ⟨.polynomial 70, [27, 12, 82, 23, 7, 92, 36], ⟨356, true, (3777/25000)⟩⟩, ⟨.polynomial 18, [84, 50, 83, 91, 42, 90, 69], ⟨167, true, (8411/50000)⟩⟩, ⟨.polynomial 84, [89, 2, 18, 26, 88, 90, 64], ⟨247, true, (224719/1000000)⟩⟩, ⟨.polynomial 72, [11, 86, 36, 43, 92, 87, 42], ⟨256, true, (38113/200000)⟩⟩, ⟨.polynomial 73, [93, 21, 18, 44, 47, 87, 43], ⟨269, true, (279193/1000000)⟩⟩, ⟨.polynomial 23, [51, 81, 93, 8, 99, 95, 65], ⟨27, true, (11691/50000)⟩⟩]
def state42 : List Endpoint := [⟨27, true, (11691/50000)⟩, ⟨269, true, (279193/1000000)⟩, ⟨256, true, (38113/200000)⟩, ⟨247, true, (224719/1000000)⟩, ⟨167, true, (8411/50000)⟩, ⟨356, true, (3777/25000)⟩, ⟨127, true, (130929/500000)⟩, ⟨36, true, (133219/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 85, [52, 38, 29, 95, 19, 39, 71], ⟨46, true, (184449/1000000)⟩⟩, ⟨.polynomial 26, [10, 13, 83, 30, 32, 84, 65], ⟨47, true, (127379/1000000)⟩⟩, ⟨.polynomial 74, [18, 36, 31, 90, 20, 35, 78], ⟨678, true, (57029/500000)⟩⟩, ⟨.polynomial 75, [106, 40, 29, 101, 55, 90, 79], ⟨268, true, (119077/1000000)⟩⟩, ⟨.polynomial 88, [31, 44, 100, 89, 50, 85, 49], ⟨279, true, (3647/20000)⟩⟩, ⟨.polynomial 29, [5, 105, 99], ⟨25, true, (20991/50000)⟩⟩, ⟨.polynomial 87, [13, 5, 21], ⟨34, true, (224603/500000)⟩⟩, ⟨.polynomial 30, [14, 41, 95], ⟨37, true, (84289/200000)⟩⟩]
def state43 : List Endpoint := [⟨37, true, (84289/200000)⟩, ⟨34, true, (224603/500000)⟩, ⟨25, true, (20991/50000)⟩, ⟨279, true, (3647/20000)⟩, ⟨268, true, (119077/1000000)⟩, ⟨678, true, (57029/500000)⟩, ⟨47, true, (127379/1000000)⟩, ⟨46, true, (184449/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨37, true, (84289/200000)⟩, ⟨34, true, (224603/500000)⟩, ⟨25, true, (20991/50000)⟩, ⟨279, true, (3647/20000)⟩, ⟨268, true, (119077/1000000)⟩, ⟨678, true, (57029/500000)⟩, ⟨47, true, (127379/1000000)⟩, ⟨46, true, (184449/1000000)⟩, ⟨27, true, (11691/50000)⟩, ⟨269, true, (279193/1000000)⟩, ⟨256, true, (38113/200000)⟩, ⟨247, true, (224719/1000000)⟩, ⟨167, true, (8411/50000)⟩, ⟨356, true, (3777/25000)⟩, ⟨36, true, (133219/1000000)⟩, ⟨15, true, (59003/500000)⟩, ⟨14, true, (165101/1000000)⟩, ⟨13, true, (18853/125000)⟩, ⟨157, true, (96379/1000000)⟩, ⟨346, true, (65769/500000)⟩, ⟨358, true, (115909/1000000)⟩, ⟨38, true, (20213/200000)⟩, ⟨469, true, (318007/1000000)⟩, ⟨139, true, (53621/125000)⟩, ⟨58, true, (88587/125000)⟩, ⟨237, true, (389231/1000000)⟩, ⟨67, true, (97613/500000)⟩, ⟨56, true, (99767/250000)⟩, ⟨236, true, (137527/1000000)⟩, ⟨568, true, (54157/250000)⟩, ⟨468, true, (40903/250000)⟩, ⟨134, false, (717879/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (819598565777/1000000000000)⟩, ⟨149, false, (225467/500000)⟩, ⟨145, false, (225467/500000)⟩, ⟨139, false, (166449821401/250000000000)⟩, ⟨135, false, (868957/1000000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨234, false, (24868725893/40000000000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274533/500000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 23, 24, 26, 28, 31, 37, 38, 42, 43, 44, 45, 46, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 31, [6, 69, 53], ⟨45, true, (313379/1000000)⟩⟩, ⟨.polynomial 32, [8, 68, 31], ⟨48, true, (441061/1000000)⟩⟩, ⟨.polynomial 76, [28, 69, 7], ⟨78, true, (100571/250000)⟩⟩, ⟨.polynomial 34, [31, 67, 22], ⟨234, true, (72413/200000)⟩⟩, ⟨.polynomial 35, [32, 14, 17], ⟨235, true, (119793/250000)⟩⟩, ⟨.polynomial 77, [33, 14, 60], ⟨239, true, (12743/25000)⟩⟩, ⟨.polynomial 78, [70, 10, 36], ⟨248, true, (375689/1000000)⟩⟩, ⟨.polynomial 79, [18, 10, 57], ⟨249, true, (500069/1000000)⟩⟩]
def state44 : List Endpoint := [⟨249, true, (500069/1000000)⟩, ⟨248, true, (375689/1000000)⟩, ⟨239, true, (12743/25000)⟩, ⟨235, true, (119793/250000)⟩, ⟨234, true, (72413/200000)⟩, ⟨78, true, (100571/250000)⟩, ⟨48, true, (441061/1000000)⟩, ⟨45, true, (313379/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 37, [18, 12, 37], ⟨258, true, (52627/100000)⟩⟩, ⟨.polynomial 86, [40, 32, 43], ⟨349, false, (147969/200000)⟩⟩, ⟨.polynomial 40, [68, 67, 22], ⟨137, true, (17711/50000)⟩⟩, ⟨.polynomial 81, [64, 62, 29], ⟨145, true, (282379/1000000)⟩⟩, ⟨.polynomial 43, [8], ⟨123, true, (72413/200000)⟩⟩, ⟨.polynomial 45, [1], ⟨134, false, (717621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [60, 77, 83, 22, 15, 10, 76], ⟨347, true, (20761/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [61, 78, 84, 23, 85, 10], ⟨357, true, (163563/1000000)⟩⟩]
def state45 : List Endpoint := [⟨357, true, (163563/1000000)⟩, ⟨347, true, (20761/100000)⟩, ⟨134, false, (717621/1000000)⟩, ⟨123, true, (72413/200000)⟩, ⟨145, true, (282379/1000000)⟩, ⟨137, true, (17711/50000)⟩, ⟨349, false, (147969/200000)⟩, ⟨258, true, (52627/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [62, 79, 85, 24, 14, 9, 68], ⟨478, true, (90469/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [63, 80, 86, 25, 41, 8], ⟨578, true, (86089/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 31, 45, 32, 86, 41, 67], ⟨169, true, (247293/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [64, 3, 88, 19, 64], ⟨37, false, (306197/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [65, 4, 89, 20, 41, 64], ⟨78, false, (302987/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [66, 5, 90, 21, 36, 80], ⟨157, true, (96487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 6, 91, 22, 90, 45, 71], ⟨179, true, (32239/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [3, 80, 49, 37, 22, 85, 76], ⟨456, true, (27719/200000)⟩⟩]
def state46 : List Endpoint := [⟨456, true, (27719/200000)⟩, ⟨179, true, (32239/250000)⟩, ⟨157, true, (96487/1000000)⟩, ⟨78, false, (302987/500000)⟩, ⟨37, false, (306197/500000)⟩, ⟨169, true, (247293/1000000)⟩, ⟨578, true, (86089/500000)⟩, ⟨478, true, (90469/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [4, 81, 50, 38, 22, 84, 7], ⟨468, true, (164987/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [5, 82, 51, 39, 49, 45, 7], ⟨568, true, (54543/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 31, 93, 52, 98, 51, 92], ⟨236, true, (138463/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [68, 2, 31, 91, 29, 26, 51], ⟨56, true, (100189/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [69, 3, 32, 92, 36, 34, 25], ⟨67, true, (39349/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [70, 4, 33, 93, 92, 82, 11], ⟨567, true, (104843/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [69, 78, 33, 93, 94, 6, 52], ⟨467, true, (66123/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [21, 81, 85, 16, 48, 47, 99], ⟨17, true, (109331/1000000)⟩⟩]
def state47 : List Endpoint := [⟨17, true, (109331/1000000)⟩, ⟨467, true, (66123/500000)⟩, ⟨567, true, (104843/1000000)⟩, ⟨67, true, (39349/200000)⟩, ⟨56, true, (100189/250000)⟩, ⟨236, true, (138463/1000000)⟩, ⟨568, true, (54543/250000)⟩, ⟨468, true, (164987/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨17, true, (109331/1000000)⟩, ⟨467, true, (66123/500000)⟩, ⟨567, true, (104843/1000000)⟩, ⟨67, true, (39349/200000)⟩, ⟨56, true, (100189/250000)⟩, ⟨236, true, (138463/1000000)⟩, ⟨568, true, (54543/250000)⟩, ⟨468, true, (164987/1000000)⟩, ⟨456, true, (27719/200000)⟩, ⟨179, true, (32239/250000)⟩, ⟨157, true, (96487/1000000)⟩, ⟨78, false, (302987/500000)⟩, ⟨169, true, (247293/1000000)⟩, ⟨347, true, (20761/100000)⟩, ⟨134, false, (717621/1000000)⟩, ⟨123, true, (72413/200000)⟩, ⟨137, true, (17711/50000)⟩, ⟨249, true, (500069/1000000)⟩, ⟨239, true, (12743/25000)⟩, ⟨234, true, (72413/200000)⟩, ⟨25, true, (20991/50000)⟩, ⟨268, true, (119077/1000000)⟩, ⟨256, true, (38113/200000)⟩, ⟨247, true, (224719/1000000)⟩, ⟨356, true, (3777/25000)⟩, ⟨15, true, (59003/500000)⟩, ⟨346, true, (65769/500000)⟩, ⟨358, true, (115909/1000000)⟩, ⟨38, true, (20213/200000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (819598565777/1000000000000)⟩, ⟨149, false, (225467/500000)⟩, ⟨145, false, (225467/500000)⟩, ⟨139, false, (166449821401/250000000000)⟩, ⟨135, false, (868957/1000000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨234, false, (24868725893/40000000000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274533/500000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17, 18, 19, 21, 24, 26, 28, 34, 36, 42, 43, 45, 47, 51, 52, 53, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [31, 9, 47, 48, 19, 15, 18], ⟨237, true, (392517/1000000)⟩⟩, ⟨.polynomial 47, [5, 65, 7], ⟨58, true, (88991/125000)⟩⟩, ⟨.polynomial 47, [43, 6, 66], ⟨568, false, (381439/1000000)⟩⟩, ⟨.polynomial 48, [8, 64, 29], ⟨234, true, (363001/1000000)⟩⟩, ⟨.polynomial 49, [9, 26, 28], ⟨235, true, (120027/250000)⟩⟩, ⟨.polynomial 51, [27, 26, 11], ⟨258, true, (263907/500000)⟩⟩, ⟨.polynomial 3, [19, 57, 53], ⟨349, true, (39361/100000)⟩⟩, ⟨.polynomial 53, [62, 59, 19], ⟨139, true, (433293/1000000)⟩⟩]
def state48 : List Endpoint := [⟨139, true, (433293/1000000)⟩, ⟨349, true, (39361/100000)⟩, ⟨258, true, (263907/500000)⟩, ⟨235, true, (120027/250000)⟩, ⟨234, true, (363001/1000000)⟩, ⟨568, false, (381439/1000000)⟩, ⟨58, true, (88991/125000)⟩, ⟨237, true, (392517/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 54, [58, 56, 18], ⟨145, true, (282487/1000000)⟩⟩, ⟨.polynomial 55, [57, 56, 18], ⟨149, true, (78739/250000)⟩⟩, ⟨.polynomial 56, [11, 57, 54], ⟨469, true, (159123/500000)⟩⟩, ⟨.polynomial 5, [80, 9, 31, 39, 53], ⟨28, true, (125021/1000000)⟩⟩, ⟨.polynomial 7, [81, 39, 79, 75, 51], ⟨38, true, (101099/1000000)⟩⟩, ⟨.polynomial 58, [28, 40, 76, 69, 52], ⟨138, true, (142959/1000000)⟩⟩, ⟨.polynomial 59, [73, 0, 71, 70, 28], ⟨358, true, (29011/250000)⟩⟩, ⟨.polynomial 8, [73, 67, 8, 70, 48], ⟨346, true, (65837/500000)⟩⟩]
def state49 : List Endpoint := [⟨346, true, (65837/500000)⟩, ⟨358, true, (29011/250000)⟩, ⟨138, true, (142959/1000000)⟩, ⟨38, true, (101099/1000000)⟩, ⟨28, true, (125021/1000000)⟩, ⟨469, true, (159123/500000)⟩, ⟨149, true, (78739/250000)⟩, ⟨145, true, (282487/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 61, [12, 7, 78, 75, 30], ⟨245, true, (60789/250000)⟩⟩, ⟨.polynomial 12, [84, 77, 83, 12, 60], ⟨357, true, (163693/1000000)⟩⟩, ⟨.polynomial 13, [84, 12, 16, 78, 61], ⟨578, true, (43211/250000)⟩⟩, ⟨.polynomial 63, [44, 1, 85, 75, 61], ⟨157, true, (19301/200000)⟩⟩, ⟨.polynomial 65, [88, 12, 85, 35, 55], ⟨13, true, (30423/200000)⟩⟩, ⟨.polynomial 14, [89, 11, 86, 83, 56], ⟨14, true, (165247/1000000)⟩⟩, ⟨.polynomial 15, [1, 68, 87, 78, 55], ⟨15, true, (59093/500000)⟩⟩, ⟨.polynomial 66, [27, 76, 87, 47, 20], ⟨36, true, (26909/200000)⟩⟩]
def state50 : List Endpoint := [⟨36, true, (26909/200000)⟩, ⟨15, true, (59093/500000)⟩, ⟨14, true, (165247/1000000)⟩, ⟨13, true, (30423/200000)⟩, ⟨157, true, (19301/200000)⟩, ⟨578, true, (43211/250000)⟩, ⟨357, true, (163693/1000000)⟩, ⟨245, true, (60789/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 68, [39, 90, 40, 44, 23, 1, 66], ⟨127, true, (26327/100000)⟩⟩, ⟨.polynomial 70, [27, 12, 79, 23, 7, 89, 36], ⟨356, true, (75937/500000)⟩⟩, ⟨.polynomial 18, [81, 49, 80, 88, 42, 87, 66], ⟨167, true, (168733/1000000)⟩⟩, ⟨.polynomial 84, [86, 2, 18, 26, 85, 87, 61], ⟨247, true, (56517/250000)⟩⟩, ⟨.polynomial 72, [11, 83, 36, 43, 89, 84, 42], ⟨256, true, (11961/62500)⟩⟩, ⟨.polynomial 73, [90, 21, 18, 44, 46, 84, 43], ⟨269, true, (11261/40000)⟩⟩, ⟨.polynomial 23, [50, 78, 90, 8, 96, 92, 62], ⟨27, true, (116951/500000)⟩⟩, ⟨.polynomial 85, [51, 38, 29, 92, 19, 39, 68], ⟨46, true, (92847/500000)⟩⟩]
def state51 : List Endpoint := [⟨46, true, (92847/500000)⟩, ⟨27, true, (116951/500000)⟩, ⟨269, true, (11261/40000)⟩, ⟨256, true, (11961/62500)⟩, ⟨247, true, (56517/250000)⟩, ⟨167, true, (168733/1000000)⟩, ⟨356, true, (75937/500000)⟩, ⟨127, true, (26327/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 26, [10, 13, 80, 30, 32, 81, 62], ⟨47, true, (128037/1000000)⟩⟩, ⟨.polynomial 74, [18, 36, 31, 87, 20, 35, 75], ⟨678, true, (57333/500000)⟩⟩, ⟨.polynomial 75, [103, 40, 29, 98, 54, 87, 76], ⟨268, true, (7479/62500)⟩⟩, ⟨.polynomial 88, [31, 44, 97, 86, 50, 82, 49], ⟨279, true, (45827/250000)⟩⟩, ⟨.polynomial 29, [5, 102, 96], ⟨25, true, (209951/500000)⟩⟩, ⟨.polynomial 87, [13, 5, 21], ⟨34, true, (451913/1000000)⟩⟩, ⟨.polynomial 30, [14, 41, 92], ⟨37, true, (42429/100000)⟩⟩, ⟨.polynomial 31, [6, 105, 89], ⟨45, true, (314037/1000000)⟩⟩]
def state52 : List Endpoint := [⟨45, true, (314037/1000000)⟩, ⟨37, true, (42429/100000)⟩, ⟨34, true, (451913/1000000)⟩, ⟨25, true, (209951/500000)⟩, ⟨279, true, (45827/250000)⟩, ⟨268, true, (7479/62500)⟩, ⟨678, true, (57333/500000)⟩, ⟨47, true, (128037/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨45, true, (314037/1000000)⟩, ⟨37, true, (42429/100000)⟩, ⟨34, true, (451913/1000000)⟩, ⟨25, true, (209951/500000)⟩, ⟨279, true, (45827/250000)⟩, ⟨268, true, (7479/62500)⟩, ⟨678, true, (57333/500000)⟩, ⟨47, true, (128037/1000000)⟩, ⟨46, true, (92847/500000)⟩, ⟨27, true, (116951/500000)⟩, ⟨269, true, (11261/40000)⟩, ⟨256, true, (11961/62500)⟩, ⟨247, true, (56517/250000)⟩, ⟨167, true, (168733/1000000)⟩, ⟨356, true, (75937/500000)⟩, ⟨36, true, (26909/200000)⟩, ⟨15, true, (59093/500000)⟩, ⟨14, true, (165247/1000000)⟩, ⟨13, true, (30423/200000)⟩, ⟨157, true, (19301/200000)⟩, ⟨346, true, (65837/500000)⟩, ⟨358, true, (29011/250000)⟩, ⟨38, true, (101099/1000000)⟩, ⟨469, true, (159123/500000)⟩, ⟨139, true, (433293/1000000)⟩, ⟨58, true, (88991/125000)⟩, ⟨237, true, (392517/1000000)⟩, ⟨67, true, (39349/200000)⟩, ⟨56, true, (100189/250000)⟩, ⟨236, true, (138463/1000000)⟩, ⟨568, true, (54543/250000)⟩, ⟨468, true, (164987/1000000)⟩, ⟨134, false, (717621/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (819598565777/1000000000000)⟩, ⟨149, false, (225467/500000)⟩, ⟨145, false, (225467/500000)⟩, ⟨139, false, (166449821401/250000000000)⟩, ⟨135, false, (868957/1000000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨234, false, (24868725893/40000000000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274533/500000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 24, 25, 27, 29, 32, 38, 39, 43, 44, 45, 46, 47, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 32, [8, 68, 31], ⟨48, true, (443681/1000000)⟩⟩, ⟨.polynomial 76, [28, 69, 7], ⟨78, true, (404411/1000000)⟩⟩, ⟨.polynomial 34, [31, 67, 22], ⟨234, true, (363137/1000000)⟩⟩, ⟨.polynomial 35, [32, 14, 17], ⟨235, true, (481713/1000000)⟩⟩, ⟨.polynomial 77, [33, 14, 60], ⟨239, true, (128247/250000)⟩⟩, ⟨.polynomial 78, [70, 10, 36], ⟨248, true, (377651/1000000)⟩⟩, ⟨.polynomial 79, [18, 10, 57], ⟨249, true, (62797/125000)⟩⟩, ⟨.polynomial 37, [18, 12, 37], ⟨258, true, (132303/250000)⟩⟩]
def state53 : List Endpoint := [⟨258, true, (132303/250000)⟩, ⟨249, true, (62797/125000)⟩, ⟨248, true, (377651/1000000)⟩, ⟨239, true, (128247/250000)⟩, ⟨235, true, (481713/1000000)⟩, ⟨234, true, (363137/1000000)⟩, ⟨78, true, (404411/1000000)⟩, ⟨48, true, (443681/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 86, [40, 32, 43], ⟨349, false, (367631/500000)⟩⟩, ⟨.polynomial 40, [68, 67, 22], ⟨137, true, (354733/1000000)⟩⟩, ⟨.polynomial 81, [64, 62, 29], ⟨145, true, (56501/200000)⟩⟩, ⟨.polynomial 43, [8], ⟨123, true, (363137/1000000)⟩⟩, ⟨.polynomial 45, [1], ⟨134, false, (143499/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [60, 77, 83, 22, 15, 10, 76], ⟨347, true, (208137/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [61, 78, 84, 23, 85, 10], ⟨357, true, (163917/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [62, 79, 85, 24, 14, 9, 68], ⟨478, true, (181577/1000000)⟩⟩]
def state54 : List Endpoint := [⟨478, true, (181577/1000000)⟩, ⟨357, true, (163917/1000000)⟩, ⟨347, true, (208137/1000000)⟩, ⟨134, false, (143499/200000)⟩, ⟨123, true, (363137/1000000)⟩, ⟨145, true, (56501/200000)⟩, ⟨137, true, (354733/1000000)⟩, ⟨349, false, (367631/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [63, 80, 86, 25, 41, 8], ⟨578, true, (173039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 31, 45, 32, 86, 41, 67], ⟨169, true, (12497/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [64, 3, 88, 19, 64], ⟨37, false, (15301/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [65, 4, 89, 20, 41, 64], ⟨78, false, (605613/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [66, 5, 90, 21, 36, 80], ⟨157, true, (96569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 6, 91, 22, 90, 45, 71], ⟨179, true, (129419/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [3, 80, 49, 37, 22, 85, 76], ⟨456, true, (27763/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [4, 81, 50, 38, 22, 84, 7], ⟨468, true, (82879/500000)⟩⟩]
def state55 : List Endpoint := [⟨468, true, (82879/500000)⟩, ⟨456, true, (27763/200000)⟩, ⟨179, true, (129419/1000000)⟩, ⟨157, true, (96569/1000000)⟩, ⟨78, false, (605613/1000000)⟩, ⟨37, false, (15301/25000)⟩, ⟨169, true, (12497/50000)⟩, ⟨578, true, (173039/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [5, 82, 51, 39, 49, 45, 7], ⟨568, true, (109559/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 31, 93, 52, 98, 51, 92], ⟨236, true, (69497/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [68, 2, 31, 91, 29, 26, 51], ⟨56, true, (200889/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [69, 3, 32, 92, 36, 34, 25], ⟨67, true, (197601/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [70, 4, 33, 93, 92, 82, 11], ⟨567, true, (26243/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [69, 78, 33, 93, 94, 6, 52], ⟨467, true, (132389/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [21, 81, 85, 16, 48, 47, 99], ⟨17, true, (21923/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [66, 9, 82, 83, 28, 19, 26], ⟨237, true, (197021/500000)⟩⟩]
def state56 : List Endpoint := [⟨237, true, (197021/500000)⟩, ⟨17, true, (21923/200000)⟩, ⟨467, true, (132389/1000000)⟩, ⟨567, true, (26243/250000)⟩, ⟨67, true, (197601/1000000)⟩, ⟨56, true, (200889/500000)⟩, ⟨236, true, (69497/500000)⟩, ⟨568, true, (109559/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨237, true, (197021/500000)⟩, ⟨17, true, (21923/200000)⟩, ⟨467, true, (132389/1000000)⟩, ⟨567, true, (26243/250000)⟩, ⟨67, true, (197601/1000000)⟩, ⟨56, true, (200889/500000)⟩, ⟨236, true, (69497/500000)⟩, ⟨568, true, (109559/500000)⟩, ⟨468, true, (82879/500000)⟩, ⟨456, true, (27763/200000)⟩, ⟨179, true, (129419/1000000)⟩, ⟨157, true, (96569/1000000)⟩, ⟨78, false, (605613/1000000)⟩, ⟨169, true, (12497/50000)⟩, ⟨347, true, (208137/1000000)⟩, ⟨134, false, (143499/200000)⟩, ⟨123, true, (363137/1000000)⟩, ⟨137, true, (354733/1000000)⟩, ⟨249, true, (62797/125000)⟩, ⟨25, true, (209951/500000)⟩, ⟨268, true, (7479/62500)⟩, ⟨256, true, (11961/62500)⟩, ⟨247, true, (56517/250000)⟩, ⟨356, true, (75937/500000)⟩, ⟨15, true, (59093/500000)⟩, ⟨346, true, (65837/500000)⟩, ⟨358, true, (29011/250000)⟩, ⟨38, true, (101099/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (819598565777/1000000000000)⟩, ⟨149, false, (225467/500000)⟩, ⟨145, false, (225467/500000)⟩, ⟨139, false, (166449821401/250000000000)⟩, ⟨135, false, (868957/1000000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨234, false, (24868725893/40000000000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274533/500000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 18, 19, 20, 22, 25, 35, 37, 43, 44, 46, 48, 52, 53, 54, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 47, [5, 63, 7], ⟨58, true, (89237/125000)⟩⟩, ⟨.polynomial 47, [41, 6, 64], ⟨568, false, (380417/1000000)⟩⟩, ⟨.polynomial 48, [8, 62, 27], ⟨234, true, (90917/250000)⟩⟩, ⟨.polynomial 49, [9, 24, 26], ⟨235, true, (120561/250000)⟩⟩, ⟨.polynomial 51, [25, 24, 11], ⟨258, true, (265079/500000)⟩⟩, ⟨.polynomial 3, [19, 55, 51], ⟨349, true, (394137/1000000)⟩⟩, ⟨.polynomial 53, [60, 57, 19], ⟨139, true, (21797/50000)⟩⟩, ⟨.polynomial 54, [56, 54, 18], ⟨145, true, (282569/1000000)⟩⟩]
def state57 : List Endpoint := [⟨145, true, (282569/1000000)⟩, ⟨139, true, (21797/50000)⟩, ⟨349, true, (394137/1000000)⟩, ⟨258, true, (265079/500000)⟩, ⟨235, true, (120561/250000)⟩, ⟨234, true, (90917/250000)⟩, ⟨568, false, (380417/1000000)⟩, ⟨58, true, (89237/125000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 55, [55, 54, 18], ⟨149, true, (315419/1000000)⟩⟩, ⟨.polynomial 56, [11, 55, 52], ⟨469, true, (318389/1000000)⟩⟩, ⟨.polynomial 5, [78, 9, 29, 37, 51], ⟨28, true, (62629/500000)⟩⟩, ⟨.polynomial 7, [79, 37, 77, 73, 49], ⟨38, true, (25279/250000)⟩⟩, ⟨.polynomial 58, [28, 38, 74, 67, 50], ⟨138, true, (17899/125000)⟩⟩, ⟨.polynomial 59, [71, 0, 69, 68, 28], ⟨358, true, (116107/1000000)⟩⟩, ⟨.polynomial 8, [71, 65, 8, 68, 46], ⟨346, true, (32937/250000)⟩⟩, ⟨.polynomial 61, [12, 7, 76, 73, 30], ⟨245, true, (243503/1000000)⟩⟩]
def state58 : List Endpoint := [⟨245, true, (243503/1000000)⟩, ⟨346, true, (32937/250000)⟩, ⟨358, true, (116107/1000000)⟩, ⟨138, true, (17899/125000)⟩, ⟨38, true, (25279/250000)⟩, ⟨28, true, (62629/500000)⟩, ⟨469, true, (318389/1000000)⟩, ⟨149, true, (315419/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 12, [82, 75, 81, 12, 58], ⟨357, true, (163991/1000000)⟩⟩, ⟨.polynomial 13, [82, 12, 16, 76, 59], ⟨578, true, (34689/200000)⟩⟩, ⟨.polynomial 63, [42, 1, 83, 73, 59], ⟨157, true, (96579/1000000)⟩⟩, ⟨.polynomial 65, [86, 12, 83, 35, 53], ⟨13, true, (76413/500000)⟩⟩, ⟨.polynomial 14, [87, 11, 84, 81, 54], ⟨14, true, (33067/200000)⟩⟩, ⟨.polynomial 15, [1, 66, 85, 76, 53], ⟨15, true, (59143/500000)⟩⟩, ⟨.polynomial 66, [27, 74, 85, 45, 20], ⟨36, true, (2707/20000)⟩⟩, ⟨.polynomial 68, [39, 88, 40, 42, 23, 1, 64], ⟨127, true, (263919/1000000)⟩⟩]
def state59 : List Endpoint := [⟨127, true, (263919/1000000)⟩, ⟨36, true, (2707/20000)⟩, ⟨15, true, (59143/500000)⟩, ⟨14, true, (33067/200000)⟩, ⟨13, true, (76413/500000)⟩, ⟨157, true, (96579/1000000)⟩, ⟨578, true, (34689/200000)⟩, ⟨357, true, (163991/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 70, [27, 12, 77, 23, 7, 87, 36], ⟨356, true, (152337/1000000)⟩⟩, ⟨.polynomial 18, [79, 47, 78, 86, 42, 85, 64], ⟨167, true, (169011/1000000)⟩⟩, ⟨.polynomial 84, [84, 2, 18, 26, 83, 85, 59], ⟨247, true, (226699/1000000)⟩⟩, ⟨.polynomial 72, [11, 81, 36, 43, 87, 82, 42], ⟨256, true, (191773/1000000)⟩⟩, ⟨.polynomial 73, [88, 21, 18, 44, 46, 82, 43], ⟨269, true, (70691/250000)⟩⟩, ⟨.polynomial 23, [48, 76, 88, 8, 94, 90, 60], ⟨27, true, (233937/1000000)⟩⟩, ⟨.polynomial 85, [49, 38, 29, 90, 19, 39, 66], ⟨46, true, (233/1250)⟩⟩, ⟨.polynomial 26, [10, 13, 78, 30, 32, 79, 60], ⟨47, true, (8027/62500)⟩⟩]
def state60 : List Endpoint := [⟨47, true, (8027/62500)⟩, ⟨46, true, (233/1250)⟩, ⟨27, true, (233937/1000000)⟩, ⟨269, true, (70691/250000)⟩, ⟨256, true, (191773/1000000)⟩, ⟨247, true, (226699/1000000)⟩, ⟨167, true, (169011/1000000)⟩, ⟨356, true, (152337/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 74, [18, 36, 31, 85, 20, 35, 73], ⟨678, true, (57511/500000)⟩⟩, ⟨.polynomial 75, [101, 40, 29, 96, 52, 85, 74], ⟨268, true, (120003/1000000)⟩⟩, ⟨.polynomial 88, [31, 44, 95, 84, 50, 80, 49], ⟨279, true, (91917/500000)⟩⟩, ⟨.polynomial 29, [5, 100, 94], ⟨25, true, (419937/1000000)⟩⟩, ⟨.polynomial 87, [13, 5, 21], ⟨34, true, (226749/500000)⟩⟩, ⟨.polynomial 30, [14, 41, 90], ⟨37, true, (425951/1000000)⟩⟩, ⟨.polynomial 31, [6, 103, 87], ⟨45, true, (4913/15625)⟩⟩, ⟨.polynomial 32, [8, 102, 47], ⟨48, true, (222579/500000)⟩⟩]
def state61 : List Endpoint := [⟨48, true, (222579/500000)⟩, ⟨45, true, (4913/15625)⟩, ⟨37, true, (425951/1000000)⟩, ⟨34, true, (226749/500000)⟩, ⟨25, true, (419937/1000000)⟩, ⟨279, true, (91917/500000)⟩, ⟨268, true, (120003/1000000)⟩, ⟨678, true, (57511/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨48, true, (222579/500000)⟩, ⟨45, true, (4913/15625)⟩, ⟨37, true, (425951/1000000)⟩, ⟨34, true, (226749/500000)⟩, ⟨25, true, (419937/1000000)⟩, ⟨279, true, (91917/500000)⟩, ⟨268, true, (120003/1000000)⟩, ⟨678, true, (57511/500000)⟩, ⟨47, true, (8027/62500)⟩, ⟨27, true, (233937/1000000)⟩, ⟨269, true, (70691/250000)⟩, ⟨256, true, (191773/1000000)⟩, ⟨247, true, (226699/1000000)⟩, ⟨167, true, (169011/1000000)⟩, ⟨356, true, (152337/1000000)⟩, ⟨36, true, (2707/20000)⟩, ⟨15, true, (59143/500000)⟩, ⟨14, true, (33067/200000)⟩, ⟨13, true, (76413/500000)⟩, ⟨157, true, (96579/1000000)⟩, ⟨346, true, (32937/250000)⟩, ⟨358, true, (116107/1000000)⟩, ⟨38, true, (25279/250000)⟩, ⟨469, true, (318389/1000000)⟩, ⟨139, true, (21797/50000)⟩, ⟨58, true, (89237/125000)⟩, ⟨237, true, (197021/500000)⟩, ⟨67, true, (197601/1000000)⟩, ⟨56, true, (200889/500000)⟩, ⟨236, true, (69497/500000)⟩, ⟨568, true, (109559/500000)⟩, ⟨468, true, (82879/500000)⟩, ⟨134, false, (143499/200000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (819598565777/1000000000000)⟩, ⟨149, false, (225467/500000)⟩, ⟨145, false, (225467/500000)⟩, ⟨139, false, (166449821401/250000000000)⟩, ⟨135, false, (868957/1000000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨234, false, (24868725893/40000000000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274533/500000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 25, 26, 28, 30, 33, 39, 40, 44, 45, 46, 47, 48, 55, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 76, [27, 68, 7], ⟨78, true, (405623/1000000)⟩⟩, ⟨.polynomial 34, [30, 66, 21], ⟨234, true, (181871/500000)⟩⟩, ⟨.polynomial 35, [31, 13, 16], ⟨235, true, (15097/31250)⟩⟩, ⟨.polynomial 77, [32, 13, 59], ⟨239, true, (257379/500000)⟩⟩, ⟨.polynomial 78, [69, 10, 35], ⟨248, true, (378761/1000000)⟩⟩, ⟨.polynomial 79, [17, 10, 56], ⟨249, true, (503533/1000000)⟩⟩, ⟨.polynomial 37, [17, 12, 36], ⟨258, true, (265447/500000)⟩⟩, ⟨.polynomial 86, [39, 31, 42], ⟨349, false, (732489/1000000)⟩⟩]
def state62 : List Endpoint := [⟨349, false, (732489/1000000)⟩, ⟨258, true, (265447/500000)⟩, ⟨249, true, (503533/1000000)⟩, ⟨248, true, (378761/1000000)⟩, ⟨239, true, (257379/500000)⟩, ⟨235, true, (15097/31250)⟩, ⟨234, true, (181871/500000)⟩, ⟨78, true, (405623/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 40, [67, 66, 21], ⟨137, true, (355011/1000000)⟩⟩, ⟨.polynomial 81, [63, 61, 28], ⟨145, true, (282579/1000000)⟩⟩, ⟨.polynomial 43, [8], ⟨123, true, (181871/500000)⟩⟩, ⟨.polynomial 45, [1], ⟨134, false, (717421/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [59, 76, 82, 21, 15, 10, 75], ⟨347, true, (104221/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [60, 77, 83, 22, 84, 10], ⟨357, true, (164111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [61, 78, 84, 23, 14, 9, 67], ⟨478, true, (90969/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [62, 79, 85, 24, 40, 8], ⟨578, true, (43387/250000)⟩⟩]
def state63 : List Endpoint := [⟨578, true, (43387/250000)⟩, ⟨478, true, (90969/500000)⟩, ⟨357, true, (164111/1000000)⟩, ⟨347, true, (104221/500000)⟩, ⟨134, false, (717421/1000000)⟩, ⟨123, true, (181871/500000)⟩, ⟨145, true, (282579/1000000)⟩, ⟨137, true, (355011/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 30, 44, 31, 85, 40, 66], ⟨169, true, (62891/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [63, 3, 87, 19, 63], ⟨37, false, (305923/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [64, 4, 88, 20, 40, 63], ⟨78, false, (75677/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [65, 5, 89, 21, 35, 79], ⟨157, true, (48307/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 6, 90, 22, 89, 44, 70], ⟨179, true, (129703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [3, 79, 48, 36, 22, 84, 75], ⟨456, true, (138943/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [4, 80, 49, 37, 22, 83, 7], ⟨468, true, (83101/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [5, 81, 50, 38, 48, 44, 7], ⟨568, true, (219677/1000000)⟩⟩]
def state64 : List Endpoint := [⟨568, true, (219677/1000000)⟩, ⟨468, true, (83101/500000)⟩, ⟨456, true, (138943/1000000)⟩, ⟨179, true, (129703/1000000)⟩, ⟨157, true, (48307/500000)⟩, ⟨78, false, (75677/125000)⟩, ⟨37, false, (305923/500000)⟩, ⟨169, true, (62891/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 31, 92, 51, 97, 50, 91], ⟨236, true, (34811/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [67, 2, 31, 90, 29, 26, 50], ⟨56, true, (402387/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [68, 3, 32, 91, 35, 34, 25], ⟨67, true, (99049/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [69, 4, 33, 92, 91, 81, 11], ⟨567, true, (13131/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [68, 77, 33, 92, 93, 6, 51], ⟨467, true, (132471/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [21, 80, 84, 16, 47, 46, 98], ⟨17, true, (109779/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [65, 9, 81, 82, 28, 19, 26], ⟨237, true, (394887/1000000)⟩⟩, ⟨.polynomial 47, [5, 99, 7], ⟨58, true, (89383/125000)⟩⟩]
def state65 : List Endpoint := [⟨58, true, (89383/125000)⟩, ⟨237, true, (394887/1000000)⟩, ⟨17, true, (109779/1000000)⟩, ⟨467, true, (132471/1000000)⟩, ⟨567, true, (13131/125000)⟩, ⟨67, true, (99049/500000)⟩, ⟨56, true, (402387/1000000)⟩, ⟨236, true, (34811/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨58, true, (89383/125000)⟩, ⟨237, true, (394887/1000000)⟩, ⟨17, true, (109779/1000000)⟩, ⟨467, true, (132471/1000000)⟩, ⟨567, true, (13131/125000)⟩, ⟨67, true, (99049/500000)⟩, ⟨56, true, (402387/1000000)⟩, ⟨236, true, (34811/250000)⟩, ⟨568, true, (219677/1000000)⟩, ⟨468, true, (83101/500000)⟩, ⟨456, true, (138943/1000000)⟩, ⟨179, true, (129703/1000000)⟩, ⟨157, true, (48307/500000)⟩, ⟨78, false, (75677/125000)⟩, ⟨169, true, (62891/250000)⟩, ⟨347, true, (104221/500000)⟩, ⟨134, false, (717421/1000000)⟩, ⟨123, true, (181871/500000)⟩, ⟨137, true, (355011/1000000)⟩, ⟨249, true, (503533/1000000)⟩, ⟨25, true, (419937/1000000)⟩, ⟨268, true, (120003/1000000)⟩, ⟨256, true, (191773/1000000)⟩, ⟨247, true, (226699/1000000)⟩, ⟨356, true, (152337/1000000)⟩, ⟨15, true, (59143/500000)⟩, ⟨346, true, (32937/250000)⟩, ⟨358, true, (116107/1000000)⟩, ⟨38, true, (25279/250000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (819598565777/1000000000000)⟩, ⟨149, false, (225467/500000)⟩, ⟨145, false, (225467/500000)⟩, ⟨139, false, (166449821401/250000000000)⟩, ⟨135, false, (868957/1000000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨234, false, (24868725893/40000000000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274533/500000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 19, 20, 21, 23, 26, 36, 38, 43, 44, 46, 48, 52, 53, 54, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 47, [41, 6, 64], ⟨568, false, (11869/31250)⟩⟩, ⟨.polynomial 48, [8, 62, 27], ⟨234, true, (45499/125000)⟩⟩, ⟨.polynomial 49, [9, 24, 26], ⟨235, true, (241677/500000)⟩⟩, ⟨.polynomial 51, [25, 24, 11], ⟨258, true, (531453/1000000)⟩⟩, ⟨.polynomial 3, [19, 55, 51], ⟨349, true, (197221/500000)⟩⟩, ⟨.polynomial 53, [60, 57, 19], ⟨139, true, (109391/250000)⟩⟩, ⟨.polynomial 54, [56, 54, 18], ⟨145, true, (141307/500000)⟩⟩, ⟨.polynomial 55, [55, 54, 18], ⟨149, true, (315703/1000000)⟩⟩]
def state66 : List Endpoint := [⟨149, true, (315703/1000000)⟩, ⟨145, true, (141307/500000)⟩, ⟨139, true, (109391/250000)⟩, ⟨349, true, (197221/500000)⟩, ⟨258, true, (531453/1000000)⟩, ⟨235, true, (241677/500000)⟩, ⟨234, true, (45499/125000)⟩, ⟨568, false, (11869/31250)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 56, [11, 55, 52], ⟨469, true, (318471/1000000)⟩⟩, ⟨.polynomial 5, [78, 9, 29, 37, 51], ⟨28, true, (25079/200000)⟩⟩, ⟨.polynomial 7, [79, 37, 77, 73, 49], ⟨38, true, (25281/250000)⟩⟩, ⟨.polynomial 58, [28, 38, 74, 67, 50], ⟨138, true, (143317/1000000)⟩⟩, ⟨.polynomial 59, [71, 0, 69, 68, 28], ⟨358, true, (116141/1000000)⟩⟩, ⟨.polynomial 8, [71, 65, 8, 68, 46], ⟨346, true, (13179/100000)⟩⟩, ⟨.polynomial 61, [12, 7, 76, 73, 30], ⟨245, true, (243679/1000000)⟩⟩, ⟨.polynomial 12, [82, 75, 81, 12, 58], ⟨357, true, (82073/500000)⟩⟩]
def state67 : List Endpoint := [⟨357, true, (82073/500000)⟩, ⟨245, true, (243679/1000000)⟩, ⟨346, true, (13179/100000)⟩, ⟨358, true, (116141/1000000)⟩, ⟨138, true, (143317/1000000)⟩, ⟨38, true, (25281/250000)⟩, ⟨28, true, (25079/200000)⟩, ⟨469, true, (318471/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 13, [82, 12, 16, 76, 59], ⟨578, true, (43447/250000)⟩⟩, ⟨.polynomial 63, [42, 1, 83, 73, 59], ⟨157, true, (96619/1000000)⟩⟩, ⟨.polynomial 65, [86, 12, 83, 35, 53], ⟨13, true, (38313/250000)⟩⟩, ⟨.polynomial 14, [87, 11, 84, 81, 54], ⟨14, true, (16539/100000)⟩⟩, ⟨.polynomial 15, [1, 66, 85, 76, 53], ⟨15, true, (23669/200000)⟩⟩, ⟨.polynomial 66, [27, 74, 85, 45, 20], ⟨36, true, (13583/100000)⟩⟩, ⟨.polynomial 70, [26, 11, 76, 22, 6, 86, 35], ⟨356, true, (38151/250000)⟩⟩, ⟨.polynomial 18, [78, 46, 77, 85, 41, 84, 63], ⟨167, true, (169147/1000000)⟩⟩]
def state68 : List Endpoint := [⟨167, true, (169147/1000000)⟩, ⟨356, true, (38151/250000)⟩, ⟨36, true, (13583/100000)⟩, ⟨15, true, (23669/200000)⟩, ⟨14, true, (16539/100000)⟩, ⟨13, true, (38313/250000)⟩, ⟨157, true, (96619/1000000)⟩, ⟨578, true, (43447/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 72, [9, 79, 34, 41, 85, 80, 40], ⟨256, true, (95999/500000)⟩⟩, ⟨.polynomial 73, [86, 19, 16, 42, 44, 80, 41], ⟨269, true, (35433/125000)⟩⟩, ⟨.polynomial 23, [46, 74, 86, 6, 92, 88, 58], ⟨27, true, (46791/200000)⟩⟩, ⟨.polynomial 85, [47, 36, 27, 88, 17, 37, 64], ⟨46, true, (23351/125000)⟩⟩, ⟨.polynomial 26, [8, 11, 76, 28, 30, 77, 58], ⟨47, true, (16083/125000)⟩⟩, ⟨.polynomial 74, [16, 34, 29, 83, 18, 33, 71], ⟨678, true, (115231/1000000)⟩⟩, ⟨.polynomial 75, [99, 38, 27, 94, 50, 83, 72], ⟨268, true, (24037/200000)⟩⟩, ⟨.polynomial 88, [29, 42, 93, 82, 48, 78, 47], ⟨279, true, (92067/500000)⟩⟩]
def state69 : List Endpoint := [⟨279, true, (92067/500000)⟩, ⟨268, true, (24037/200000)⟩, ⟨678, true, (115231/1000000)⟩, ⟨47, true, (16083/125000)⟩, ⟨46, true, (23351/125000)⟩, ⟨27, true, (46791/200000)⟩, ⟨269, true, (35433/125000)⟩, ⟨256, true, (95999/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨279, true, (92067/500000)⟩, ⟨268, true, (24037/200000)⟩, ⟨678, true, (115231/1000000)⟩, ⟨47, true, (16083/125000)⟩, ⟨46, true, (23351/125000)⟩, ⟨27, true, (46791/200000)⟩, ⟨269, true, (35433/125000)⟩, ⟨256, true, (95999/500000)⟩, ⟨167, true, (169147/1000000)⟩, ⟨356, true, (38151/250000)⟩, ⟨36, true, (13583/100000)⟩, ⟨15, true, (23669/200000)⟩, ⟨14, true, (16539/100000)⟩, ⟨13, true, (38313/250000)⟩, ⟨157, true, (96619/1000000)⟩, ⟨346, true, (13179/100000)⟩, ⟨358, true, (116141/1000000)⟩, ⟨38, true, (25281/250000)⟩, ⟨469, true, (318471/1000000)⟩, ⟨139, true, (109391/250000)⟩, ⟨58, true, (89383/125000)⟩, ⟨237, true, (394887/1000000)⟩, ⟨67, true, (99049/500000)⟩, ⟨56, true, (402387/1000000)⟩, ⟨236, true, (34811/250000)⟩, ⟨568, true, (219677/1000000)⟩, ⟨468, true, (83101/500000)⟩, ⟨134, false, (717421/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (819598565777/1000000000000)⟩, ⟨149, false, (225467/500000)⟩, ⟨145, false, (225467/500000)⟩, ⟨139, false, (166449821401/250000000000)⟩, ⟨135, false, (868957/1000000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274533/500000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 21, 23, 26, 32, 33, 37, 38, 39, 40, 41, 48, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 29, [5, 64, 58], ⟨25, true, (83991/200000)⟩⟩, ⟨.polynomial 87, [11, 5, 16], ⟨34, true, (113607/250000)⟩⟩, ⟨.polynomial 30, [12, 24, 54], ⟨37, true, (26683/62500)⟩⟩, ⟨.polynomial 31, [6, 67, 51], ⟨45, true, (39333/125000)⟩⟩, ⟨.polynomial 32, [8, 66, 30], ⟨48, true, (44601/100000)⟩⟩, ⟨.polynomial 76, [27, 67, 7], ⟨78, true, (406329/1000000)⟩⟩, ⟨.polynomial 34, [30, 65, 21], ⟨234, true, (182017/500000)⟩⟩, ⟨.polynomial 35, [31, 14, 16], ⟨235, true, (241923/500000)⟩⟩]
def state70 : List Endpoint := [⟨235, true, (241923/500000)⟩, ⟨234, true, (182017/500000)⟩, ⟨78, true, (406329/1000000)⟩, ⟨48, true, (44601/100000)⟩, ⟨45, true, (39333/125000)⟩, ⟨37, true, (26683/62500)⟩, ⟨34, true, (113607/250000)⟩, ⟨25, true, (83991/200000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 77, [32, 14, 58], ⟨239, true, (128927/250000)⟩⟩, ⟨.polynomial 78, [68, 10, 35], ⟨248, true, (379387/1000000)⟩⟩, ⟨.polynomial 37, [17, 11, 35], ⟨258, true, (26593/50000)⟩⟩, ⟨.polynomial 86, [38, 30, 41], ⟨349, false, (730791/1000000)⟩⟩, ⟨.polynomial 40, [65, 64, 20], ⟨137, true, (355147/1000000)⟩⟩, ⟨.polynomial 81, [61, 59, 27], ⟨145, true, (282619/1000000)⟩⟩, ⟨.polynomial 43, [7], ⟨123, true, (182017/500000)⟩⟩, ⟨.polynomial 45, [1], ⟨134, false, (717381/1000000)⟩⟩]
def state71 : List Endpoint := [⟨134, false, (717381/1000000)⟩, ⟨123, true, (182017/500000)⟩, ⟨145, true, (282619/1000000)⟩, ⟨137, true, (355147/1000000)⟩, ⟨349, false, (730791/1000000)⟩, ⟨258, true, (26593/50000)⟩, ⟨248, true, (379387/1000000)⟩, ⟨239, true, (128927/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [57, 74, 80, 21, 14, 9, 73], ⟨347, true, (52153/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [58, 75, 81, 22, 82, 9], ⟨357, true, (82107/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [59, 76, 82, 23, 13, 8, 65], ⟨478, true, (2846/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [60, 77, 83, 24, 39, 8], ⟨578, true, (34769/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 29, 43, 30, 83, 39, 64], ⟨169, true, (63139/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [61, 3, 85, 18, 61], ⟨37, false, (611743/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [62, 4, 86, 19, 39, 61], ⟨78, false, (9458/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [63, 5, 87, 20, 34, 77], ⟨157, true, (96639/1000000)⟩⟩]
def state72 : List Endpoint := [⟨157, true, (96639/1000000)⟩, ⟨78, false, (9458/15625)⟩, ⟨37, false, (611743/1000000)⟩, ⟨169, true, (63139/250000)⟩, ⟨578, true, (34769/200000)⟩, ⟨478, true, (2846/15625)⟩, ⟨357, true, (82107/500000)⟩, ⟨347, true, (52153/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 6, 88, 21, 87, 43, 68], ⟨179, true, (32469/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [3, 77, 47, 35, 21, 82, 73], ⟨456, true, (139017/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [4, 78, 48, 36, 21, 81, 7], ⟨468, true, (166459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [5, 79, 49, 37, 47, 43, 7], ⟨568, true, (55001/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 30, 90, 50, 95, 49, 89], ⟨236, true, (139381/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [66, 2, 30, 88, 28, 25, 49], ⟨56, true, (201373/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [67, 3, 31, 89, 35, 33, 24], ⟨67, true, (198387/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [68, 4, 32, 90, 89, 79, 11], ⟨567, true, (26273/250000)⟩⟩]
def state73 : List Endpoint := [⟨567, true, (26273/250000)⟩, ⟨67, true, (198387/1000000)⟩, ⟨56, true, (201373/500000)⟩, ⟨236, true, (139381/1000000)⟩, ⟨568, true, (55001/250000)⟩, ⟨468, true, (166459/1000000)⟩, ⟨456, true, (139017/1000000)⟩, ⟨179, true, (32469/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [67, 75, 32, 90, 91, 6, 50], ⟨467, true, (66259/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [21, 78, 82, 16, 46, 45, 96], ⟨17, true, (109879/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [64, 9, 79, 80, 27, 19, 25], ⟨237, true, (79063/200000)⟩⟩, ⟨.polynomial 47, [5, 97, 7], ⟨58, true, (2863/4000)⟩⟩, ⟨.polynomial 47, [75, 6, 98], ⟨568, false, (379449/1000000)⟩⟩, ⟨.polynomial 48, [8, 96, 52], ⟨234, true, (364171/1000000)⟩⟩, ⟨.polynomial 49, [9, 45, 47], ⟨235, true, (483983/1000000)⟩⟩, ⟨.polynomial 51, [46, 40, 11], ⟨258, true, (532187/1000000)⟩⟩]
def state74 : List Endpoint := [⟨258, true, (532187/1000000)⟩, ⟨235, true, (483983/1000000)⟩, ⟨234, true, (364171/1000000)⟩, ⟨568, false, (379449/1000000)⟩, ⟨58, true, (2863/4000)⟩, ⟨237, true, (79063/200000)⟩, ⟨17, true, (109879/1000000)⟩, ⟨467, true, (66259/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨258, true, (532187/1000000)⟩, ⟨235, true, (483983/1000000)⟩, ⟨234, true, (364171/1000000)⟩, ⟨568, false, (379449/1000000)⟩, ⟨58, true, (2863/4000)⟩, ⟨237, true, (79063/200000)⟩, ⟨17, true, (109879/1000000)⟩, ⟨467, true, (66259/500000)⟩, ⟨567, true, (26273/250000)⟩, ⟨67, true, (198387/1000000)⟩, ⟨56, true, (201373/500000)⟩, ⟨236, true, (139381/1000000)⟩, ⟨568, true, (55001/250000)⟩, ⟨468, true, (166459/1000000)⟩, ⟨456, true, (139017/1000000)⟩, ⟨179, true, (32469/250000)⟩, ⟨157, true, (96639/1000000)⟩, ⟨78, false, (9458/15625)⟩, ⟨169, true, (63139/250000)⟩, ⟨347, true, (52153/250000)⟩, ⟨134, false, (717381/1000000)⟩, ⟨123, true, (182017/500000)⟩, ⟨137, true, (355147/1000000)⟩, ⟨25, true, (83991/200000)⟩, ⟨356, true, (38151/250000)⟩, ⟨15, true, (23669/200000)⟩, ⟨358, true, (116141/1000000)⟩, ⟨38, true, (25281/250000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (819598565777/1000000000000)⟩, ⟨145, false, (225467/500000)⟩, ⟨139, false, (166449821401/250000000000)⟩, ⟨135, false, (868957/1000000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (274533/500000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 23, 24, 25, 27, 39, 49, 51, 56, 57, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 3, [19, 48, 44], ⟨349, true, (98653/250000)⟩⟩, ⟨.polynomial 53, [53, 50, 19], ⟨139, true, (109639/250000)⟩⟩, ⟨.polynomial 54, [49, 47, 18], ⟨145, true, (282639/1000000)⟩⟩, ⟨.polynomial 55, [48, 47, 18], ⟨149, true, (78969/250000)⟩⟩, ⟨.polynomial 56, [11, 48, 45], ⟨469, true, (159259/500000)⟩⟩, ⟨.polynomial 5, [71, 9, 28, 32, 44], ⟨28, true, (62737/500000)⟩⟩, ⟨.polynomial 7, [72, 32, 70, 66, 43], ⟨38, true, (12641/125000)⟩⟩, ⟨.polynomial 58, [28, 33, 67, 60, 44], ⟨138, true, (143379/1000000)⟩⟩]
def state75 : List Endpoint := [⟨138, true, (143379/1000000)⟩, ⟨38, true, (12641/125000)⟩, ⟨28, true, (62737/500000)⟩, ⟨469, true, (159259/500000)⟩, ⟨149, true, (78969/250000)⟩, ⟨145, true, (282639/1000000)⟩, ⟨139, true, (109639/250000)⟩, ⟨349, true, (98653/250000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 59, [64, 0, 62, 61, 28], ⟨358, true, (116159/1000000)⟩⟩, ⟨.polynomial 8, [64, 58, 8, 61, 40], ⟨346, true, (65907/500000)⟩⟩, ⟨.polynomial 61, [12, 7, 69, 66, 30], ⟨245, true, (9751/40000)⟩⟩, ⟨.polynomial 12, [75, 68, 74, 12, 51], ⟨357, true, (164233/1000000)⟩⟩, ⟨.polynomial 13, [75, 12, 16, 69, 52], ⟨578, true, (86993/500000)⟩⟩, ⟨.polynomial 63, [38, 1, 76, 66, 52], ⟨157, true, (48321/500000)⟩⟩, ⟨.polynomial 65, [79, 12, 76, 35, 47], ⟨13, true, (76749/500000)⟩⟩, ⟨.polynomial 14, [80, 11, 77, 74, 48], ⟨14, true, (165423/1000000)⟩⟩]
def state76 : List Endpoint := [⟨14, true, (165423/1000000)⟩, ⟨13, true, (76749/500000)⟩, ⟨157, true, (48321/500000)⟩, ⟨578, true, (86993/500000)⟩, ⟨357, true, (164233/1000000)⟩, ⟨245, true, (9751/40000)⟩, ⟨346, true, (65907/500000)⟩, ⟨358, true, (116159/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 15, [1, 59, 78, 69, 47], ⟨15, true, (118379/1000000)⟩⟩, ⟨.polynomial 66, [27, 67, 78, 41, 20], ⟨36, true, (136111/1000000)⟩⟩, ⟨.polynomial 68, [39, 81, 40, 41, 23, 1, 57], ⟨127, true, (66113/250000)⟩⟩, ⟨.polynomial 70, [27, 12, 70, 23, 7, 80, 36], ⟨356, true, (152757/1000000)⟩⟩, ⟨.polynomial 84, [76, 1, 17, 25, 75, 77, 52], ⟨247, true, (9089/40000)⟩⟩, ⟨.polynomial 72, [10, 73, 35, 42, 79, 74, 41], ⟨256, true, (38423/200000)⟩⟩, ⟨.polynomial 23, [45, 67, 79, 6, 85, 81, 52], ⟨27, true, (116983/500000)⟩⟩, ⟨.polynomial 85, [46, 36, 27, 81, 17, 37, 58], ⟨46, true, (37409/200000)⟩⟩]
def state77 : List Endpoint := [⟨46, true, (37409/200000)⟩, ⟨27, true, (116983/500000)⟩, ⟨256, true, (38423/200000)⟩, ⟨247, true, (9089/40000)⟩, ⟨356, true, (152757/1000000)⟩, ⟨127, true, (66113/250000)⟩, ⟨36, true, (136111/1000000)⟩, ⟨15, true, (118379/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 26, [8, 11, 69, 28, 30, 70, 53], ⟨47, true, (161/1250)⟩⟩, ⟨.polynomial 74, [16, 34, 29, 76, 18, 33, 64], ⟨678, true, (115353/1000000)⟩⟩, ⟨.polynomial 75, [92, 38, 27, 87, 49, 76, 65], ⟨268, true, (120289/1000000)⟩⟩, ⟨.polynomial 88, [29, 42, 86, 75, 48, 71, 47], ⟨279, true, (92151/500000)⟩⟩, ⟨.polynomial 29, [5, 91, 85], ⟨25, true, (209983/500000)⟩⟩, ⟨.polynomial 30, [11, 38, 80], ⟨37, true, (213749/500000)⟩⟩, ⟨.polynomial 31, [5, 93, 77], ⟨45, true, (787/2500)⟩⟩, ⟨.polynomial 32, [7, 92, 44], ⟨48, true, (55813/125000)⟩⟩]
def state78 : List Endpoint := [⟨48, true, (55813/125000)⟩, ⟨45, true, (787/2500)⟩, ⟨37, true, (213749/500000)⟩, ⟨25, true, (209983/500000)⟩, ⟨279, true, (92151/500000)⟩, ⟨268, true, (120289/1000000)⟩, ⟨678, true, (115353/1000000)⟩, ⟨47, true, (161/1250)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨48, true, (55813/125000)⟩, ⟨45, true, (787/2500)⟩, ⟨37, true, (213749/500000)⟩, ⟨25, true, (209983/500000)⟩, ⟨279, true, (92151/500000)⟩, ⟨268, true, (120289/1000000)⟩, ⟨678, true, (115353/1000000)⟩, ⟨47, true, (161/1250)⟩, ⟨27, true, (116983/500000)⟩, ⟨256, true, (38423/200000)⟩, ⟨247, true, (9089/40000)⟩, ⟨356, true, (152757/1000000)⟩, ⟨36, true, (136111/1000000)⟩, ⟨15, true, (118379/1000000)⟩, ⟨157, true, (48321/500000)⟩, ⟨346, true, (65907/500000)⟩, ⟨358, true, (116159/1000000)⟩, ⟨38, true, (12641/125000)⟩, ⟨469, true, (159259/500000)⟩, ⟨139, true, (109639/250000)⟩, ⟨58, true, (2863/4000)⟩, ⟨237, true, (79063/200000)⟩, ⟨67, true, (198387/1000000)⟩, ⟨56, true, (201373/500000)⟩, ⟨236, true, (139381/1000000)⟩, ⟨568, true, (55001/250000)⟩, ⟨468, true, (166459/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (225467/500000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨259, false, (29801/40000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨58, false, (875194082699/1000000000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 18, 22, 23, 25, 27, 30, 36, 37, 41, 42, 43, 44, 45, 60, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 76, [22, 56, 6], ⟨78, true, (20337/50000)⟩⟩, ⟨.polynomial 34, [25, 54, 16], ⟨234, true, (72839/200000)⟩⟩, ⟨.polynomial 35, [26, 11, 13], ⟨235, true, (484253/1000000)⟩⟩, ⟨.polynomial 78, [56, 8, 29], ⟨248, true, (94937/250000)⟩⟩, ⟨.polynomial 79, [14, 8, 44], ⟨249, true, (504527/1000000)⟩⟩, ⟨.polynomial 37, [14, 10, 30], ⟨258, true, (66551/125000)⟩⟩, ⟨.polynomial 81, [49, 47, 20], ⟨145, true, (141321/500000)⟩⟩, ⟨.polynomial 43, [5], ⟨123, true, (72839/200000)⟩⟩]
def state79 : List Endpoint := [⟨123, true, (72839/200000)⟩, ⟨145, true, (141321/500000)⟩, ⟨258, true, (66551/125000)⟩, ⟨249, true, (504527/1000000)⟩, ⟨248, true, (94937/250000)⟩, ⟨235, true, (484253/1000000)⟩, ⟨234, true, (72839/200000)⟩, ⟨78, true, (20337/50000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 45, [1], ⟨134, false, (358679/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [45, 61, 67, 17, 68, 6], ⟨357, true, (164271/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [46, 62, 68, 18, 10, 6, 52], ⟨478, true, (182263/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [47, 63, 69, 19, 31, 5], ⟨578, true, (174017/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [47, 23, 35, 24, 69, 31, 51], ⟨169, true, (253159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [48, 3, 71, 15, 48], ⟨37, false, (305843/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [49, 4, 72, 16, 31, 48], ⟨78, false, (302627/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [50, 5, 73, 17, 28, 64], ⟨157, true, (48327/500000)⟩⟩]
def state80 : List Endpoint := [⟨157, true, (48327/500000)⟩, ⟨78, false, (302627/500000)⟩, ⟨37, false, (305843/500000)⟩, ⟨169, true, (253159/1000000)⟩, ⟨578, true, (174017/1000000)⟩, ⟨478, true, (182263/1000000)⟩, ⟨357, true, (164271/1000000)⟩, ⟨134, false, (358679/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [51, 6, 74, 18, 73, 35, 55], ⟨179, true, (129983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [3, 64, 39, 29, 18, 68, 60], ⟨456, true, (6953/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [4, 65, 40, 30, 18, 68, 7], ⟨468, true, (10413/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [5, 66, 41, 31, 39, 35, 7], ⟨568, true, (110097/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 26, 76, 42, 81, 41, 75], ⟨236, true, (34863/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [53, 2, 26, 74, 24, 22, 41], ⟨56, true, (100739/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [54, 3, 27, 75, 30, 29, 21], ⟨67, true, (49639/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [55, 4, 28, 76, 75, 66, 11], ⟨567, true, (52559/500000)⟩⟩]
def state81 : List Endpoint := [⟨567, true, (52559/500000)⟩, ⟨67, true, (49639/250000)⟩, ⟨56, true, (100739/250000)⟩, ⟨236, true, (34863/250000)⟩, ⟨568, true, (110097/500000)⟩, ⟨468, true, (10413/62500)⟩, ⟨456, true, (6953/50000)⟩, ⟨179, true, (129983/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [54, 62, 28, 76, 77, 6, 42], ⟨467, true, (26509/200000)⟩⟩, ⟨.polynomial 47, [3, 81, 5], ⟨58, true, (14323/20000)⟩⟩, ⟨.polynomial 47, [60, 4, 82], ⟨568, false, (379239/1000000)⟩⟩, ⟨.polynomial 48, [6, 80, 42], ⟨234, true, (182133/500000)⟩⟩, ⟨.polynomial 49, [7, 37, 39], ⟨235, true, (121081/250000)⟩⟩, ⟨.polynomial 53, [77, 74, 16], ⟨139, true, (439159/1000000)⟩⟩, ⟨.polynomial 54, [73, 71, 14], ⟨145, true, (141327/500000)⟩⟩, ⟨.polynomial 55, [72, 71, 14], ⟨149, true, (315983/1000000)⟩⟩]
def state82 : List Endpoint := [⟨149, true, (315983/1000000)⟩, ⟨145, true, (141327/500000)⟩, ⟨139, true, (439159/1000000)⟩, ⟨235, true, (121081/250000)⟩, ⟨234, true, (182133/500000)⟩, ⟨568, false, (379239/1000000)⟩, ⟨58, true, (14323/20000)⟩, ⟨467, true, (26509/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨149, true, (315983/1000000)⟩, ⟨145, true, (141327/500000)⟩, ⟨139, true, (439159/1000000)⟩, ⟨235, true, (121081/250000)⟩, ⟨234, true, (182133/500000)⟩, ⟨568, false, (379239/1000000)⟩, ⟨58, true, (14323/20000)⟩, ⟨467, true, (26509/200000)⟩, ⟨567, true, (52559/500000)⟩, ⟨67, true, (49639/250000)⟩, ⟨56, true, (100739/250000)⟩, ⟨236, true, (34863/250000)⟩, ⟨568, true, (110097/500000)⟩, ⟨468, true, (10413/62500)⟩, ⟨456, true, (6953/50000)⟩, ⟨179, true, (129983/1000000)⟩, ⟨78, false, (302627/500000)⟩, ⟨134, false, (358679/500000)⟩, ⟨123, true, (72839/200000)⟩, ⟨249, true, (504527/1000000)⟩, ⟨25, true, (209983/500000)⟩, ⟨356, true, (152757/1000000)⟩, ⟨15, true, (118379/1000000)⟩, ⟨358, true, (116159/1000000)⟩, ⟨38, true, (12641/125000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (225467/500000)⟩, ⟨129, false, (30391561251/62500000000)⟩, ⟨258, false, (32914520179/40000000000)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨235, false, (29801/40000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (131043/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (274533/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 23, 24, 27, 35, 43, 45, 48, 49, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 56, [7, 35, 33], ⟨469, true, (63709/200000)⟩⟩, ⟨.polynomial 57, [9, 35, 34], ⟨569, true, (145559/500000)⟩⟩, ⟨.polynomial 5, [58, 8, 22, 26, 33], ⟨28, true, (1569/12500)⟩⟩, ⟨.polynomial 7, [59, 26, 57, 53, 33], ⟨38, true, (10113/100000)⟩⟩, ⟨.polynomial 61, [8, 5, 53, 50, 21], ⟨245, true, (60957/250000)⟩⟩, ⟨.polynomial 12, [59, 52, 58, 8, 37], ⟨357, true, (164281/1000000)⟩⟩, ⟨.polynomial 63, [28, 0, 59, 50, 37], ⟨157, true, (19331/200000)⟩⟩, ⟨.polynomial 14, [62, 7, 59, 56, 34], ⟨14, true, (165443/1000000)⟩⟩]
def state83 : List Endpoint := [⟨14, true, (165443/1000000)⟩, ⟨157, true, (19331/200000)⟩, ⟨357, true, (164281/1000000)⟩, ⟨245, true, (60957/250000)⟩, ⟨38, true, (10113/100000)⟩, ⟨28, true, (1569/12500)⟩, ⟨569, true, (145559/500000)⟩, ⟨469, true, (63709/200000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 66, [18, 49, 59, 29, 13], ⟨36, true, (34069/250000)⟩⟩, ⟨.polynomial 70, [17, 5, 51, 15, 3, 60, 25], ⟨356, true, (76423/500000)⟩⟩, ⟨.polynomial 72, [5, 53, 24, 28, 58, 54, 27], ⟨256, true, (192181/1000000)⟩⟩, ⟨.polynomial 73, [59, 13, 10, 29, 30, 54, 28], ⟨269, true, (284063/1000000)⟩⟩, ⟨.polynomial 23, [32, 48, 59, 4, 65, 61, 38], ⟨27, true, (58493/250000)⟩⟩, ⟨.polynomial 85, [33, 26, 19, 61, 10, 27, 41], ⟨46, true, (187183/1000000)⟩⟩, ⟨.polynomial 75, [70, 26, 17, 65, 34, 55, 45], ⟨268, true, (120347/1000000)⟩⟩, ⟨.polynomial 88, [19, 30, 64, 54, 33, 50, 32], ⟨279, true, (184401/1000000)⟩⟩]
def state84 : List Endpoint := [⟨279, true, (184401/1000000)⟩, ⟨268, true, (120347/1000000)⟩, ⟨46, true, (187183/1000000)⟩, ⟨27, true, (58493/250000)⟩, ⟨269, true, (284063/1000000)⟩, ⟨256, true, (192181/1000000)⟩, ⟨356, true, (76423/500000)⟩, ⟨36, true, (34069/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨279, true, (184401/1000000)⟩, ⟨268, true, (120347/1000000)⟩, ⟨46, true, (187183/1000000)⟩, ⟨27, true, (58493/250000)⟩, ⟨269, true, (284063/1000000)⟩, ⟨256, true, (192181/1000000)⟩, ⟨356, true, (76423/500000)⟩, ⟨36, true, (34069/250000)⟩, ⟨157, true, (19331/200000)⟩, ⟨569, true, (145559/500000)⟩, ⟨149, true, (315983/1000000)⟩, ⟨58, true, (14323/20000)⟩, ⟨67, true, (49639/250000)⟩, ⟨236, true, (34863/250000)⟩, ⟨568, true, (110097/500000)⟩, ⟨468, true, (10413/62500)⟩, ⟨345, false, (153/500)⟩, ⟨248, false, (19429217087/31250000000)⟩, ⟨35, false, (868957/1000000)⟩, ⟨25, false, (333525478117/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 9, 14, 16, 22, 25, 27, 28, 29, 41, 45, 47, 48, 50, 52, 53, 54, 56, 58, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 29, [3, 32, 27], ⟨25, true, (104993/250000)⟩⟩, ⟨.polynomial 30, [8, 13, 26], ⟨37, true, (53479/125000)⟩⟩, ⟨.polynomial 32, [4, 32, 17], ⟨48, true, (446791/1000000)⟩⟩, ⟨.polynomial 35, [16, 8, 9], ⟨235, true, (484479/1000000)⟩⟩, ⟨.polynomial 77, [17, 8, 28], ⟨239, true, (103303/200000)⟩⟩, ⟨.polynomial 78, [33, 6, 20], ⟨248, true, (75991/200000)⟩⟩, ⟨.polynomial 37, [11, 7, 20], ⟨258, true, (266361/500000)⟩⟩, ⟨.polynomial 80, [34, 7, 27], ⟨259, true, (370401/1000000)⟩⟩]
def state85 : List Endpoint := [⟨259, true, (370401/1000000)⟩, ⟨258, true, (266361/500000)⟩, ⟨248, true, (75991/200000)⟩, ⟨239, true, (103303/200000)⟩, ⟨235, true, (484479/1000000)⟩, ⟨48, true, (446791/1000000)⟩, ⟨37, true, (53479/125000)⟩, ⟨25, true, (104993/250000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 81, [31, 29, 16], ⟨145, true, (56531/200000)⟩⟩, ⟨.polynomial 45, [0], ⟨134, false, (143469/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [29, 37, 42, 13, 43, 6], ⟨357, true, (164303/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [30, 38, 43, 14, 8, 5, 33], ⟨478, true, (45583/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [31, 39, 44, 15, 23, 5], ⟨578, true, (174117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [31, 2, 45, 11, 31], ⟨37, false, (305827/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [0, 39, 26, 21, 11, 40, 2], ⟨468, true, (33339/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [32, 0, 16, 43, 42, 38, 2], ⟨567, true, (105133/1000000)⟩⟩]
def state86 : List Endpoint := [⟨567, true, (105133/1000000)⟩, ⟨468, true, (33339/200000)⟩, ⟨37, false, (305827/500000)⟩, ⟨578, true, (174117/1000000)⟩, ⟨478, true, (45583/250000)⟩, ⟨357, true, (164303/1000000)⟩, ⟨134, false, (143469/200000)⟩, ⟨145, true, (56531/200000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-446791/1000000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-484479/1000000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-103303/200000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-370401/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor10 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((143469/200000),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-315983/1000000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-145559/500000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-105133/1000000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-164303/1000000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-184401/1000000),[])]
def factor17 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5]),(-1,[3])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]),(-1,[3])]
def factor28 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-104993/250000),[])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state86, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (446791/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((446791/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (484479/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((484479/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (103303/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((103303/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (370401/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((370401/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (143469/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((143469/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (315983/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((315983/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (145559/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((145559/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (105133/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((105133/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (164303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((164303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (184401/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((184401/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨25, true, (104993/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((104993/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((72901/500000),(258331/500000)), ((144911/1000000),(68657/200000)), ((330167/500000),(214647/250000)), ((575899/1000000),(787573/1000000)), ((575899/1000000),(214647/250000)), ((575899/1000000),(787573/1000000)), ((507479/1000000),(340637/500000)), ((227907/1000000),(4899/12500)), ((73347/200000),(347603/500000)), ((333081/500000),(870109/1000000)), ((833367/1000000),1), ((129921/1000000),(172827/500000)), ((144911/1000000),(15159/31250)), ((444109/500000),1)]

def box0 : Box := [((31207/250000),(571901/1000000)), ((123943/1000000),(192239/500000)), ((304211/500000),(868957/1000000)), ((571503/1000000),(834493/1000000)), ((550237/1000000),(868957/1000000)), ((274533/500000),(218793/250000)), ((116007/250000),(695441/1000000)), ((217801/1000000),(439619/1000000)), ((76683/250000),(354697/500000)), ((320779/500000),(220/251)), ((191877/250000),1), ((124829/1000000),(193851/500000)), ((123943/1000000),(498951/1000000)), ((372649/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(31207/250000)⟩, ⟨1,1,true,(123943/1000000)⟩, ⟨2,3,true,(571503/1000000)⟩, ⟨2,11,false,(193851/500000)⟩, ⟨3,12,true,(123943/1000000)⟩, ⟨4,11,true,(124829/1000000)⟩, ⟨5,1,false,(192239/500000)⟩, ⟨5,2,true,(304211/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31207/250000),(571901/1000000)), ((123943/1000000),(176221/500000)), ((320229/500000),(868957/1000000)), ((571503/1000000),(405907/500000)), ((281411/500000),(868957/1000000)), ((274533/500000),(795883/1000000)), ((116007/250000),(695441/1000000)), ((217801/1000000),(439619/1000000)), ((76683/250000),(354697/500000)), ((320779/500000),(220/251)), ((161137/200000),1), ((124829/1000000),(193851/500000)), ((123943/1000000),(124639/250000)), ((867829/1000000),1)]
def cutGroup1 : List Cut := [⟨6,1,false,(176221/500000)⟩, ⟨6,2,true,(320229/500000)⟩, ⟨7,12,false,(124639/250000)⟩, ⟨8,10,true,(161137/200000)⟩, ⟨9,4,true,(281411/500000)⟩, ⟨10,3,false,(405907/500000)⟩, ⟨11,5,false,(795883/1000000)⟩, ⟨11,13,true,(867829/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31207/250000),(571901/1000000)), ((123943/1000000),(176221/500000)), ((320229/500000),(868957/1000000)), ((571503/1000000),(405907/500000)), ((281411/500000),(868957/1000000)), ((274533/500000),(795883/1000000)), ((116007/250000),(695441/1000000)), ((54457/250000),(439619/1000000)), ((15929/50000),(352327/500000)), ((81123/125000),(875171/1000000)), ((161137/200000),1), ((124829/1000000),(193851/500000)), ((123943/1000000),(496779/1000000)), ((867829/1000000),1)]
def cutGroup2 : List Cut := [⟨12,12,false,(496779/1000000)⟩, ⟨13,9,false,(875171/1000000)⟩, ⟨14,8,false,(35343/50000)⟩, ⟨15,8,false,(352327/500000)⟩, ⟨16,8,true,(38543/125000)⟩, ⟨17,9,true,(81123/125000)⟩, ⟨18,8,true,(15929/50000)⟩, ⟨19,7,true,(54457/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31207/250000),(571901/1000000)), ((123943/1000000),(176221/500000)), ((320229/500000),(861413/1000000)), ((571503/1000000),(795883/1000000)), ((281411/500000),(861413/1000000)), ((571503/1000000),(795883/1000000)), ((473567/1000000),(694887/1000000)), ((54457/250000),(52929/125000)), ((15929/50000),(352327/500000)), ((81123/125000),(875171/1000000)), ((161137/200000),1), ((124829/1000000),(193851/500000)), ((138587/1000000),(496779/1000000)), ((867829/1000000),1)]
def cutGroup3 : List Cut := [⟨20,6,true,(473567/1000000)⟩, ⟨20,7,false,(52929/125000)⟩, ⟨21,6,false,(694887/1000000)⟩, ⟨22,3,false,(795883/1000000)⟩, ⟨22,5,true,(571503/1000000)⟩, ⟨23,2,false,(861413/1000000)⟩, ⟨24,4,false,(861413/1000000)⟩, ⟨25,12,true,(138587/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((132679/1000000),(53201/100000)), ((35057/250000),(176221/500000)), ((320229/500000),(861413/1000000)), ((28581/50000),(795883/1000000)), ((571503/1000000),(861413/1000000)), ((571503/1000000),(795883/1000000)), ((473567/1000000),(694887/1000000)), ((54457/250000),(52929/125000)), ((15929/50000),(352327/500000)), ((81123/125000),(875171/1000000)), ((161137/200000),1), ((124829/1000000),(87273/250000)), ((138587/1000000),(496779/1000000)), ((867829/1000000),1)]
def cutGroup4 : List Cut := [⟨26,0,false,(53201/100000)⟩, ⟨26,1,true,(138587/1000000)⟩, ⟨27,4,true,(571503/1000000)⟩, ⟨0,0,true,(128661/1000000)⟩, ⟨28,0,true,(132679/1000000)⟩, ⟨1,1,true,(35057/250000)⟩, ⟨2,3,true,(28581/50000)⟩, ⟨2,11,false,(87273/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((132679/1000000),(53201/100000)), ((35057/250000),(172449/500000)), ((656743/1000000),(172111/200000)), ((28581/50000),(198393/250000)), ((571503/1000000),(861413/1000000)), ((571503/1000000),(795883/1000000)), ((473567/1000000),(694887/1000000)), ((54457/250000),(52929/125000)), ((15929/50000),(352327/500000)), ((81123/125000),(875171/1000000)), ((829211/1000000),1), ((64477/500000),(87273/250000)), ((35057/250000),(122753/250000)), ((867829/1000000),1)]
def cutGroup5 : List Cut := [⟨3,12,true,(35057/250000)⟩, ⟨4,11,true,(64477/500000)⟩, ⟨6,1,false,(172449/500000)⟩, ⟨6,2,true,(656743/1000000)⟩, ⟨7,12,false,(122753/250000)⟩, ⟨8,2,false,(172111/200000)⟩, ⟨8,10,true,(829211/1000000)⟩, ⟨10,3,false,(198393/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((132679/1000000),(53201/100000)), ((35057/250000),(172449/500000)), ((656743/1000000),(172111/200000)), ((28581/50000),(198393/250000)), ((571503/1000000),(861413/1000000)), ((571503/1000000),(158489/200000)), ((473567/1000000),(694887/1000000)), ((54457/250000),(52929/125000)), ((324629/1000000),(697/1000)), ((33227/50000),(435523/500000)), ((829211/1000000),1), ((64477/500000),(87273/250000)), ((35057/250000),(244611/500000)), ((443751/500000),1)]
def cutGroup6 : List Cut := [⟨11,5,false,(158489/200000)⟩, ⟨11,13,true,(443751/500000)⟩, ⟨12,12,false,(244611/500000)⟩, ⟨13,9,false,(435523/500000)⟩, ⟨14,8,false,(699547/1000000)⟩, ⟨15,8,false,(697/1000)⟩, ⟨16,8,true,(324629/1000000)⟩, ⟨17,9,true,(33227/50000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((132679/1000000),(53201/100000)), ((35057/250000),(172449/500000)), ((656743/1000000),(172111/200000)), ((28581/50000),(158489/200000)), ((571503/1000000),(172111/200000)), ((28581/50000),(158489/200000)), ((499119/1000000),(136943/200000)), ((22309/100000),(50473/125000)), ((180283/500000),(697/1000)), ((33227/50000),(435523/500000)), ((829211/1000000),1), ((64477/500000),(87273/250000)), ((35057/250000),(244611/500000)), ((443751/500000),1)]
def cutGroup7 : List Cut := [⟨18,8,true,(180283/500000)⟩, ⟨19,7,true,(22309/100000)⟩, ⟨20,6,true,(499119/1000000)⟩, ⟨20,7,false,(50473/125000)⟩, ⟨21,6,false,(136943/200000)⟩, ⟨22,3,false,(158489/200000)⟩, ⟨22,5,true,(28581/50000)⟩, ⟨29,4,false,(172111/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((72901/500000),(522801/1000000)), ((140959/1000000),(172449/500000)), ((656743/1000000),(4299/5000)), ((28581/50000),(158489/200000)), ((28581/50000),(4299/5000)), ((28581/50000),(158489/200000)), ((499119/1000000),(136943/200000)), ((22309/100000),(50473/125000)), ((180283/500000),(697/1000)), ((33227/50000),(435523/500000)), ((829211/1000000),1), ((32277/250000),(87273/250000)), ((140959/1000000),(244611/500000)), ((443751/500000),1)]
def cutGroup8 : List Cut := [⟨30,11,true,(32277/250000)⟩, ⟨23,2,false,(4299/5000)⟩, ⟨24,4,false,(4299/5000)⟩, ⟨25,12,true,(140959/1000000)⟩, ⟨26,0,false,(522801/1000000)⟩, ⟨26,1,true,(140959/1000000)⟩, ⟨27,4,true,(28581/50000)⟩, ⟨28,0,true,(72901/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((72901/500000),(522801/1000000)), ((143819/1000000),(68657/200000)), ((330167/500000),(171927/200000)), ((575899/1000000),(158489/200000)), ((28581/50000),(4299/5000)), ((28581/50000),(158489/200000)), ((499119/1000000),(136943/200000)), ((22309/100000),(50473/125000)), ((180283/500000),(697/1000)), ((33227/50000),(435523/500000)), ((829211/1000000),1), ((129891/1000000),(172827/500000)), ((143819/1000000),(244611/500000)), ((443751/500000),1)]
def cutGroup9 : List Cut := [⟨1,1,true,(143819/1000000)⟩, ⟨2,3,true,(575899/1000000)⟩, ⟨2,11,false,(172827/500000)⟩, ⟨3,12,true,(143819/1000000)⟩, ⟨4,11,true,(129891/1000000)⟩, ⟨6,1,false,(68657/200000)⟩, ⟨6,2,true,(330167/500000)⟩, ⟨8,2,false,(171927/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((72901/500000),(522801/1000000)), ((143819/1000000),(68657/200000)), ((330167/500000),(171927/200000)), ((575899/1000000),(49519/62500)), ((572023/1000000),(4299/5000)), ((28581/50000),(787573/1000000)), ((499119/1000000),(136943/200000)), ((22309/100000),(50473/125000)), ((180283/500000),(347603/500000)), ((33227/50000),(870109/1000000)), ((833367/1000000),1), ((129891/1000000),(172827/500000)), ((143819/1000000),(15159/31250)), ((444109/500000),1)]
def cutGroup10 : List Cut := [⟨8,10,true,(833367/1000000)⟩, ⟨9,4,true,(572023/1000000)⟩, ⟨10,3,false,(49519/62500)⟩, ⟨11,5,false,(787573/1000000)⟩, ⟨11,13,true,(444109/500000)⟩, ⟨12,12,false,(15159/31250)⟩, ⟨13,9,false,(870109/1000000)⟩, ⟨14,8,false,(347603/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((72901/500000),(522801/1000000)), ((143819/1000000),(68657/200000)), ((330167/500000),(171927/200000)), ((575899/1000000),(787573/1000000)), ((572023/1000000),(4299/5000)), ((575899/1000000),(787573/1000000)), ((507479/1000000),(340637/500000)), ((227907/1000000),(4899/12500)), ((73347/200000),(347603/500000)), ((333081/500000),(870109/1000000)), ((833367/1000000),1), ((129891/1000000),(172827/500000)), ((143819/1000000),(15159/31250)), ((444109/500000),1)]
def cutGroup11 : List Cut := [⟨17,9,true,(333081/500000)⟩, ⟨18,8,true,(73347/200000)⟩, ⟨19,7,true,(227907/1000000)⟩, ⟨20,6,true,(507479/1000000)⟩, ⟨20,7,false,(4899/12500)⟩, ⟨21,6,false,(340637/500000)⟩, ⟨22,3,false,(787573/1000000)⟩, ⟨22,5,true,(575899/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨29,4,false,(171927/200000)⟩, ⟨30,11,true,(129921/1000000)⟩, ⟨23,2,false,(214647/250000)⟩, ⟨24,4,false,(214647/250000)⟩, ⟨25,12,true,(144911/1000000)⟩, ⟨26,0,false,(258331/500000)⟩, ⟨26,1,true,(144911/1000000)⟩, ⟨27,4,true,(575899/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state86, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCPS hEQS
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
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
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
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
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
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  exact coordinate_bounds p hbox hs hstate86


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-7136768579/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-28819797157/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((27852804537/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((19419476333/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-103316677643/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-9365149269/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((4942668891/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (0,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-136230314383/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((472044397/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,5,6) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-172796214901/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,6) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-112141210679/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,1,7) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((2849207481/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,6,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-4096622079/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-97138590221/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-12975313363/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((14072747853/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-8131232893/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,7,8) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((65043117923/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((1286979447/2000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (9,3,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨158, false, (100876544883/125000000000)⟩, ⟨469, false, (583188998741/1000000000000)⟩, ⟨149, false, (424101/1000000)⟩, ⟨146, false, (279833/500000)⟩, ⟨145, false, (424101/1000000)⟩, ⟨139, false, (1286979447/2000000000)⟩, ⟨135, false, (214647/250000)⟩, ⟨346, false, (331946159497/1000000000000)⟩, ⟨129, false, (454965214119/1000000000000)⟩, ⟨259, false, (713677/1000000)⟩, ⟨258, false, (199773652013/250000000000)⟩, ⟨125, false, (749123729619/1000000000000)⟩, ⟨249, false, (855089/1000000)⟩, ⟨248, false, (140587747757/250000000000)⟩, ⟨239, false, (713677/1000000)⟩, ⟨235, false, (713677/1000000)⟩, ⟨234, false, (562072735921/1000000000000)⟩, ⟨58, false, (216958309007/250000000000)⟩, ⟨48, false, (164413/250000)⟩, ⟨39, false, (804130953/1000000000)⟩, ⟨35, false, (214647/250000)⟩, ⟨29, false, (208274610793/500000000000)⟩, ⟨26, false, (166955949713/500000000000)⟩, ⟨25, false, (304761239293/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (54204847919/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (61828045019/500000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (94147415581/500000000000)⟩, ⟨134, true, (575899/1000000)⟩, ⟨345, true, (35353/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (112141210679/500000000000)⟩, ⟨126, true, (172796214901/1000000000000)⟩, ⟨258, true, (155982728419/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (471625869751/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (575899/1000000)⟩, ⟨245, true, (250876270381/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (182588202051/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (49258939623/500000000000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (116054866249/1000000000000)⟩, ⟨27, true, (12887658443/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (100876544883/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((100876544883/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (583188998741/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((583188998741/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (424101/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((424101/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (279833/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((279833/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (424101/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((424101/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (1286979447/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((1286979447/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (214647/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((214647/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,6) true (331946159497/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((331946159497/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (454965214119/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((454965214119/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (713677/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((713677/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (199773652013/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((199773652013/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (749123729619/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((749123729619/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (855089/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((855089/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (140587747757/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((140587747757/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (713677/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((713677/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (713677/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((713677/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (562072735921/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((562072735921/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (216958309007/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((216958309007/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (164413/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((164413/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (804130953/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((804130953/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (214647/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((214647/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (208274610793/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((208274610793/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,6) true (166955949713/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 true
              [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((166955949713/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (304761239293/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((304761239293/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,6,9) true (54204847919/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 false
              [(-1,[6, 13]), (1,[5, 6]), (1,[7, 12]), (-1,[5, 12])] ((-54204847919/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (61828045019/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-61828045019/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (94147415581/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-94147415581/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (575899/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-575899/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (35353/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-35353/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (112141210679/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-112141210679/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (172796214901/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-172796214901/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,8) false (155982728419/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-155982728419/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (471625869751/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-471625869751/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (575899/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-575899/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (250876270381/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-250876270381/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,1) true (182588202051/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-182588202051/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (49258939623/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-49258939623/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,8) true (116054866249/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-116054866249/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (12887658443/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-12887658443/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (-1,[456, 28]), (1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 9 0 5 6 8
def clause : Clause := [[(-1,[56, 389]), (1,[568, 39]), (-1,[68, 359]), (-1,[58, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 2 4 6 8
def clause : Clause := [[(-1,[246, 389]), (1,[468, 239]), (-1,[268, 349]), (-1,[248, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (1,[146, 279]), (-1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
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
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (0,7,4,6,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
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
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (-1,[469, 123]), (1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [[(1,[356, 389]), (-1,[358, 369]), (-1,[359, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (3,4,1,9)
def clause : Clause := [[(1,[134]), (-1,[139]), (-1,[349]), (1,[149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [[(-1,[45, 567]), (1,[56, 457]), (-1,[57, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 6 0 4 7 8
def clause : Clause := [[(-1,[47, 368]), (-1,[478, 36]), (1,[78, 346]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,6,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.1
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [73, 67, 54], ⟨25, true, (78719/250000)⟩⟩, ⟨.polynomial 1, [48, 38, 31], ⟨349, true, (187147/500000)⟩⟩, ⟨.polynomial 2, [44, 40, 28], ⟨139, true, (294409/1000000)⟩⟩, ⟨.polynomial 3, [78, 72, 77, 74, 26], ⟨13, true, (120079/1000000)⟩⟩, ⟨.polynomial 4, [75, 67, 74, 72, 21], ⟨36, true, (106043/1000000)⟩⟩, ⟨.polynomial 5, [80, 49, 76, 65, 20], ⟨38, true, (51277/500000)⟩⟩, ⟨.polynomial 6, [68, 52, 66, 54, 22], ⟨138, true, (62749/500000)⟩⟩, ⟨.polynomial 7, [55, 45, 5, 49, 12], ⟨346, true, (68663/500000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (68663/500000)⟩, ⟨138, true, (62749/500000)⟩, ⟨38, true, (51277/500000)⟩, ⟨36, true, (106043/1000000)⟩, ⟨13, true, (120079/1000000)⟩, ⟨139, true, (294409/1000000)⟩, ⟨349, true, (187147/500000)⟩, ⟨25, true, (78719/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [54, 46, 6, 47, 15], ⟨389, true, (130919/1000000)⟩⟩, ⟨.polynomial 9, [54, 47, 52, 51, 14], ⟨356, true, (70311/500000)⟩⟩, ⟨.polynomial 10, [68, 40, 65, 42, 12], ⟨247, true, (57427/250000)⟩⟩, ⟨.polynomial 11, [59, 41, 9, 43, 13], ⟨347, true, (41673/200000)⟩⟩, ⟨.polynomial 12, [79, 65, 78, 66, 35], ⟨578, true, (9593/62500)⟩⟩, ⟨.polynomial 13, [87, 44, 77, 71, 21], ⟨14, true, (699/4000)⟩⟩, ⟨.polynomial 14, [10, 43, 78, 59, 19], ⟨15, true, (58827/500000)⟩⟩, ⟨.polynomial 15, [9, 48, 81, 61, 33], ⟨358, true, (56321/500000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (56321/500000)⟩, ⟨15, true, (58827/500000)⟩, ⟨14, true, (699/4000)⟩, ⟨578, true, (9593/62500)⟩, ⟨347, true, (41673/200000)⟩, ⟨247, true, (57427/250000)⟩, ⟨356, true, (70311/500000)⟩, ⟨389, true, (130919/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [75, 79, 51, 88, 73, 82, 34], ⟨256, true, (77719/500000)⟩⟩, ⟨.polynomial 17, [59, 6, 57, 75, 58, 74, 33], ⟨167, true, (89729/500000)⟩⟩, ⟨.polynomial 18, [60, 73, 56, 76, 15, 75, 34], ⟨169, true, (44407/200000)⟩⟩, ⟨.polynomial 19, [77, 9, 71, 68, 76, 64, 34], ⟨146, true, (238149/1000000)⟩⟩, ⟨.polynomial 20, [88, 11, 83, 63, 86, 58, 39], ⟨568, true, (157953/1000000)⟩⟩, ⟨.polynomial 21, [78, 12, 71, 19, 77, 59, 35], ⟨468, true, (102191/1000000)⟩⟩, ⟨.polynomial 22, [21, 54, 76, 8, 89, 80, 26], ⟨27, true, (29207/125000)⟩⟩, ⟨.polynomial 23, [91, 55, 51, 9, 90, 3, 27], ⟨67, true, (37931/250000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (37931/250000)⟩, ⟨27, true, (29207/125000)⟩, ⟨468, true, (102191/1000000)⟩, ⟨568, true, (157953/1000000)⟩, ⟨146, true, (238149/1000000)⟩, ⟨169, true, (44407/200000)⟩, ⟨167, true, (89729/500000)⟩, ⟨256, true, (77719/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [99, 59, 95, 81, 23, 16, 39], ⟨46, true, (83569/500000)⟩⟩, ⟨.polynomial 25, [11, 12, 57, 91, 90, 58, 25], ⟨47, true, (123929/1000000)⟩⟩, ⟨.polynomial 26, [75, 8, 62, 66, 74, 54, 32], ⟨467, true, (122157/1000000)⟩⟩, ⟨.polynomial 27, [85, 51, 79, 57, 84, 52, 30], ⟨279, true, (17483/125000)⟩⟩, ⟨.polynomial 28, [5, 95, 82], ⟨25, true, (52457/125000)⟩⟩, ⟨.polynomial 29, [24, 5, 69], ⟨37, true, (350767/1000000)⟩⟩, ⟨.polynomial 30, [4, 97, 64], ⟨45, true, (309929/1000000)⟩⟩, ⟨.polynomial 31, [6, 94, 9], ⟨48, true, (362329/1000000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (362329/1000000)⟩, ⟨45, true, (309929/1000000)⟩, ⟨37, true, (350767/1000000)⟩, ⟨25, true, (52457/125000)⟩, ⟨279, true, (17483/125000)⟩, ⟨467, true, (122157/1000000)⟩, ⟨47, true, (123929/1000000)⟩, ⟨46, true, (83569/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨48, true, (362329/1000000)⟩, ⟨45, true, (309929/1000000)⟩, ⟨37, true, (350767/1000000)⟩, ⟨25, true, (52457/125000)⟩, ⟨279, true, (17483/125000)⟩, ⟨467, true, (122157/1000000)⟩, ⟨46, true, (83569/500000)⟩, ⟨27, true, (29207/125000)⟩, ⟨468, true, (102191/1000000)⟩, ⟨568, true, (157953/1000000)⟩, ⟨169, true, (44407/200000)⟩, ⟨167, true, (89729/500000)⟩, ⟨256, true, (77719/500000)⟩, ⟨358, true, (56321/500000)⟩, ⟨15, true, (58827/500000)⟩, ⟨14, true, (699/4000)⟩, ⟨347, true, (41673/200000)⟩, ⟨356, true, (70311/500000)⟩, ⟨389, true, (130919/1000000)⟩, ⟨346, true, (68663/500000)⟩, ⟨138, true, (62749/500000)⟩, ⟨36, true, (106043/1000000)⟩, ⟨13, true, (120079/1000000)⟩, ⟨158, false, (100876544883/125000000000)⟩, ⟨469, false, (583188998741/1000000000000)⟩, ⟨149, false, (424101/1000000)⟩, ⟨145, false, (424101/1000000)⟩, ⟨139, false, (1286979447/2000000000)⟩, ⟨135, false, (214647/250000)⟩, ⟨346, false, (331946159497/1000000000000)⟩, ⟨129, false, (454965214119/1000000000000)⟩, ⟨259, false, (713677/1000000)⟩, ⟨258, false, (199773652013/250000000000)⟩, ⟨125, false, (749123729619/1000000000000)⟩, ⟨249, false, (855089/1000000)⟩, ⟨248, false, (140587747757/250000000000)⟩, ⟨235, false, (713677/1000000)⟩, ⟨234, false, (562072735921/1000000000000)⟩, ⟨58, false, (216958309007/250000000000)⟩, ⟨48, false, (164413/250000)⟩, ⟨35, false, (214647/250000)⟩, ⟨29, false, (208274610793/500000000000)⟩, ⟨26, false, (166955949713/500000000000)⟩, ⟨25, false, (304761239293/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (575899/1000000)⟩, ⟨345, true, (35353/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (112141210679/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (575899/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (116054866249/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 27, 28, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 52, 53, 54, 55, 56, 59, 61, 62, 64, 65, 66, 68, 69, 70, 71, 72, 74, 77, 78, 80, 81, 82, 83, 86, 89, 90, 92, 93, 95, 96, 98, 99, 103, 104, 106, 107] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [67, 64, 19], ⟨234, true, (161663/500000)⟩⟩, ⟨.polynomial 33, [68, 13, 18], ⟨235, true, (19453/50000)⟩⟩, ⟨.polynomial 34, [66, 63, 10], ⟨248, true, (288191/1000000)⟩⟩, ⟨.polynomial 35, [15, 64, 12], ⟨258, true, (406391/1000000)⟩⟩, ⟨.polynomial 36, [67, 8, 49], ⟨259, true, (40733/125000)⟩⟩, ⟨.polynomial 37, [21, 57, 52], ⟨349, true, (78873/200000)⟩⟩, ⟨.polynomial 38, [62, 61, 17], ⟨137, true, (182729/500000)⟩⟩, ⟨.polynomial 39, [63, 60, 17], ⟨139, true, (81607/200000)⟩⟩]
def state4 : List Endpoint := [⟨139, true, (81607/200000)⟩, ⟨137, true, (182729/500000)⟩, ⟨349, true, (78873/200000)⟩, ⟨259, true, (40733/125000)⟩, ⟨258, true, (406391/1000000)⟩, ⟨248, true, (288191/1000000)⟩, ⟨235, true, (19453/50000)⟩, ⟨234, true, (161663/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [13, 55, 52], ⟨469, true, (308157/1000000)⟩⟩, ⟨.polynomial 41, [16, 51], ⟨67, true, (157389/1000000)⟩⟩, ⟨.polynomial 42, [5, 53], ⟨59, true, (32927/250000)⟩⟩, ⟨.polynomial 43, [10], ⟨123, true, (161663/500000)⟩⟩, ⟨.polynomial 44, [63], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [56, 76, 84, 20, 88, 53], ⟨37, false, (116479/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [57, 77, 85, 21, 87, 52], ⟨78, false, (585301/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [58, 78, 86, 22, 87, 13], ⟨357, true, (165251/1000000)⟩⟩]
def state5 : List Endpoint := [⟨357, true, (165251/1000000)⟩, ⟨78, false, (585301/1000000)⟩, ⟨37, false, (116479/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (161663/500000)⟩, ⟨59, true, (32927/250000)⟩, ⟨67, true, (157389/1000000)⟩, ⟨469, true, (308157/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [59, 79, 87, 23, 38, 4, 44], ⟨137, false, (52893/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [60, 80, 88, 24, 17, 14, 66], ⟨478, true, (1311/8000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [61, 81, 89, 25, 88, 14], ⟨578, true, (33579/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [59, 3, 90, 21, 33, 76], ⟨157, true, (12227/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 4, 91, 22, 89, 12, 66], ⟨179, true, (127123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [7, 76, 11, 42, 22, 81, 71], ⟨456, true, (140723/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [8, 77, 12, 43, 22, 80, 4], ⟨468, true, (9307/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [9, 78, 13, 44, 93, 36, 4], ⟨568, true, (13471/62500)⟩⟩]
def state6 : List Endpoint := [⟨568, true, (13471/62500)⟩, ⟨468, true, (9307/62500)⟩, ⟨456, true, (140723/1000000)⟩, ⟨179, true, (127123/1000000)⟩, ⟨157, true, (12227/125000)⟩, ⟨578, true, (33579/200000)⟩, ⟨478, true, (1311/8000)⟩, ⟨137, false, (52893/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [63, 1, 92, 30, 99, 23, 90], ⟨236, true, (12557/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [62, 44, 89, 0, 99, 47, 40], ⟨16, true, (115743/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [61, 3, 87, 90, 29, 27, 96], ⟨56, true, (402501/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [62, 4, 88, 91, 90, 77, 8], ⟨567, true, (21077/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [61, 8, 90, 91, 27, 88, 87], ⟨347, true, (6847/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [60, 74, 33, 92, 93, 7, 20], ⟨467, true, (130389/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 41, 85, 86, 87, 14], ⟨356, true, (151079/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [14, 42, 86, 87, 91, 82, 81], ⟨456, true, (142129/1000000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (142129/1000000)⟩, ⟨356, true, (151079/1000000)⟩, ⟨467, true, (130389/1000000)⟩, ⟨347, true, (6847/31250)⟩, ⟨567, true, (21077/200000)⟩, ⟨56, true, (402501/1000000)⟩, ⟨16, true, (115743/1000000)⟩, ⟨236, true, (12557/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨456, true, (142129/1000000)⟩, ⟨356, true, (151079/1000000)⟩, ⟨467, true, (130389/1000000)⟩, ⟨347, true, (6847/31250)⟩, ⟨567, true, (21077/200000)⟩, ⟨56, true, (402501/1000000)⟩, ⟨16, true, (115743/1000000)⟩, ⟨236, true, (12557/100000)⟩, ⟨568, true, (13471/62500)⟩, ⟨468, true, (9307/62500)⟩, ⟨179, true, (127123/1000000)⟩, ⟨157, true, (12227/125000)⟩, ⟨137, false, (52893/100000)⟩, ⟨78, false, (585301/1000000)⟩, ⟨37, false, (116479/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (161663/500000)⟩, ⟨59, true, (32927/250000)⟩, ⟨139, true, (81607/200000)⟩, ⟨137, true, (182729/500000)⟩, ⟨349, true, (78873/200000)⟩, ⟨25, true, (52457/125000)⟩, ⟨169, true, (44407/200000)⟩, ⟨167, true, (89729/500000)⟩, ⟨256, true, (77719/500000)⟩, ⟨358, true, (56321/500000)⟩, ⟨14, true, (699/4000)⟩, ⟨389, true, (130919/1000000)⟩, ⟨138, true, (62749/500000)⟩, ⟨158, false, (100876544883/125000000000)⟩, ⟨469, false, (583188998741/1000000000000)⟩, ⟨149, false, (424101/1000000)⟩, ⟨145, false, (424101/1000000)⟩, ⟨139, false, (1286979447/2000000000)⟩, ⟨135, false, (214647/250000)⟩, ⟨346, false, (331946159497/1000000000000)⟩, ⟨129, false, (454965214119/1000000000000)⟩, ⟨259, false, (713677/1000000)⟩, ⟨258, false, (199773652013/250000000000)⟩, ⟨249, false, (855089/1000000)⟩, ⟨248, false, (140587747757/250000000000)⟩, ⟨235, false, (713677/1000000)⟩, ⟨234, false, (562072735921/1000000000000)⟩, ⟨58, false, (216958309007/250000000000)⟩, ⟨48, false, (164413/250000)⟩, ⟨35, false, (214647/250000)⟩, ⟨29, false, (208274610793/500000000000)⟩, ⟨25, false, (304761239293/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (575899/1000000)⟩, ⟨345, true, (35353/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (575899/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 17, 18, 19, 20, 21, 24, 25, 26, 35, 42, 43, 44, 45, 47, 50, 52, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 100, 101, 103, 104, 106, 107] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [12, 23, 58, 59, 15, 52], ⟨146, false, (451107/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [34, 23, 57, 60, 63, 21], ⟨346, true, (70113/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [33, 12, 53, 54, 63, 30, 29], ⟨378, true, (108441/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [33, 51, 54, 5, 29, 9, 73], ⟨17, true, (109663/1000000)⟩⟩, ⟨.polynomial 45, [9, 73, 12], ⟨58, true, (711037/1000000)⟩⟩, ⟨.polynomial 45, [48, 10, 74], ⟨568, false, (372333/1000000)⟩⟩, ⟨.polynomial 46, [13, 72, 4], ⟨234, true, (89699/250000)⟩⟩, ⟨.polynomial 47, [14, 31, 8], ⟨235, true, (432087/1000000)⟩⟩]
def state8 : List Endpoint := [⟨235, true, (432087/1000000)⟩, ⟨234, true, (89699/250000)⟩, ⟨568, false, (372333/1000000)⟩, ⟨58, true, (711037/1000000)⟩, ⟨17, true, (109663/1000000)⟩, ⟨378, true, (108441/1000000)⟩, ⟨346, true, (70113/500000)⟩, ⟨146, false, (451107/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [32, 72, 16], ⟨258, true, (231987/500000)⟩⟩, ⟨.polynomial 1, [12, 64, 60], ⟨349, true, (25319/62500)⟩⟩, ⟨.polynomial 49, [64, 62, 21], ⟨145, true, (35477/125000)⟩⟩, ⟨.polynomial 50, [63, 62, 21], ⟨149, true, (313123/1000000)⟩⟩, ⟨.polynomial 51, [14, 63, 60], ⟨469, true, (316389/1000000)⟩⟩, ⟨.polynomial 52, [34, 83, 86, 30, 59], ⟨15, true, (123099/1000000)⟩⟩, ⟨.polynomial 5, [88, 39, 86, 82, 55], ⟨38, true, (52557/500000)⟩⟩, ⟨.polynomial 6, [31, 76, 83, 77, 57], ⟨138, true, (9299/62500)⟩⟩]
def state9 : List Endpoint := [⟨138, true, (9299/62500)⟩, ⟨38, true, (52557/500000)⟩, ⟨15, true, (123099/1000000)⟩, ⟨469, true, (316389/1000000)⟩, ⟨149, true, (313123/1000000)⟩, ⟨145, true, (35477/125000)⟩, ⟨349, true, (25319/62500)⟩, ⟨258, true, (231987/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [79, 0, 77, 76, 31], ⟨358, true, (59349/500000)⟩⟩, ⟨.polynomial 7, [79, 73, 7, 76, 50], ⟨346, true, (70889/500000)⟩⟩, ⟨.polynomial 8, [79, 74, 8, 75, 53], ⟨389, true, (139551/1000000)⟩⟩, ⟨.polynomial 54, [12, 8, 86, 82, 34], ⟨245, true, (25419/100000)⟩⟩, ⟨.polynomial 55, [13, 8, 87, 10, 35], ⟨249, true, (239699/500000)⟩⟩, ⟨.polynomial 10, [88, 72, 0, 73, 52], ⟨247, true, (231413/1000000)⟩⟩, ⟨.polynomial 56, [94, 87, 93, 14, 69], ⟨357, true, (21477/125000)⟩⟩, ⟨.polynomial 12, [94, 14, 18, 88, 70], ⟨578, true, (179281/1000000)⟩⟩]
def state10 : List Endpoint := [⟨578, true, (179281/1000000)⟩, ⟨357, true, (21477/125000)⟩, ⟨247, true, (231413/1000000)⟩, ⟨249, true, (239699/500000)⟩, ⟨245, true, (25419/100000)⟩, ⟨389, true, (139551/1000000)⟩, ⟨346, true, (70889/500000)⟩, ⟨358, true, (59349/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [10, 1, 95, 84, 69], ⟨157, true, (49903/500000)⟩⟩, ⟨.polynomial 58, [98, 43, 95, 41, 61], ⟨13, true, (74749/500000)⟩⟩, ⟨.polynomial 13, [99, 14, 96, 93, 62], ⟨14, true, (90863/500000)⟩⟩, ⟨.polynomial 59, [32, 84, 96, 28, 21], ⟨36, true, (138271/1000000)⟩⟩, ⟨.polynomial 60, [44, 33, 87, 49, 35, 14, 73], ⟨126, true, (26879/125000)⟩⟩, ⟨.polynomial 61, [33, 14, 87, 24, 6, 98, 42], ⟨356, true, (39801/250000)⟩⟩, ⟨.polynomial 17, [89, 8, 88, 97, 49, 96, 72], ⟨167, true, (38809/200000)⟩⟩, ⟨.polynomial 18, [90, 10, 87, 98, 49, 97, 73], ⟨169, true, (242121/1000000)⟩⟩]
def state11 : List Endpoint := [⟨169, true, (242121/1000000)⟩, ⟨167, true, (38809/200000)⟩, ⟨356, true, (39801/250000)⟩, ⟨126, true, (26879/125000)⟩, ⟨36, true, (138271/1000000)⟩, ⟨14, true, (90863/500000)⟩, ⟨13, true, (74749/500000)⟩, ⟨157, true, (49903/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 19, [99, 2, 3, 95, 98, 92, 73], ⟨146, true, (32689/125000)⟩⟩, ⟨.polynomial 62, [13, 92, 33, 49, 99, 93, 48], ⟨256, true, (186041/1000000)⟩⟩, ⟨.polynomial 63, [100, 53, 36, 50, 12, 93, 49], ⟨267, true, (6773/50000)⟩⟩, ⟨.polynomial 64, [101, 53, 22, 51, 14, 94, 50], ⟨269, true, (256349/1000000)⟩⟩, ⟨.polynomial 65, [41, 33, 105, 13, 31, 94, 50], ⟨568, true, (215923/1000000)⟩⟩, ⟨.polynomial 22, [58, 89, 102, 10, 108, 104, 69], ⟨27, true, (129081/500000)⟩⟩, ⟨.polynomial 23, [43, 90, 42, 11, 109, 5, 70], ⟨67, true, (95383/500000)⟩⟩, ⟨.polynomial 24, [113, 39, 111, 105, 60, 21, 80], ⟨46, true, (7693/40000)⟩⟩]
def state12 : List Endpoint := [⟨46, true, (7693/40000)⟩, ⟨67, true, (95383/500000)⟩, ⟨27, true, (129081/500000)⟩, ⟨568, true, (215923/1000000)⟩, ⟨269, true, (256349/1000000)⟩, ⟨267, true, (6773/50000)⟩, ⟨256, true, (186041/1000000)⟩, ⟨146, true, (32689/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨46, true, (7693/40000)⟩, ⟨67, true, (95383/500000)⟩, ⟨27, true, (129081/500000)⟩, ⟨568, true, (215923/1000000)⟩, ⟨269, true, (256349/1000000)⟩, ⟨267, true, (6773/50000)⟩, ⟨256, true, (186041/1000000)⟩, ⟨169, true, (242121/1000000)⟩, ⟨167, true, (38809/200000)⟩, ⟨356, true, (39801/250000)⟩, ⟨126, true, (26879/125000)⟩, ⟨36, true, (138271/1000000)⟩, ⟨14, true, (90863/500000)⟩, ⟨13, true, (74749/500000)⟩, ⟨157, true, (49903/500000)⟩, ⟨578, true, (179281/1000000)⟩, ⟨247, true, (231413/1000000)⟩, ⟨389, true, (139551/1000000)⟩, ⟨346, true, (70889/500000)⟩, ⟨358, true, (59349/500000)⟩, ⟨138, true, (9299/62500)⟩, ⟨38, true, (52557/500000)⟩, ⟨15, true, (123099/1000000)⟩, ⟨145, true, (35477/125000)⟩, ⟨235, true, (432087/1000000)⟩, ⟨58, true, (711037/1000000)⟩, ⟨17, true, (109663/1000000)⟩, ⟨146, false, (451107/1000000)⟩, ⟨567, true, (21077/200000)⟩, ⟨56, true, (402501/1000000)⟩, ⟨236, true, (12557/100000)⟩, ⟨468, true, (9307/62500)⟩, ⟨179, true, (127123/1000000)⟩, ⟨37, false, (116479/200000)⟩, ⟨25, true, (52457/125000)⟩, ⟨158, false, (100876544883/125000000000)⟩, ⟨149, false, (424101/1000000)⟩, ⟨145, false, (424101/1000000)⟩, ⟨135, false, (214647/250000)⟩, ⟨129, false, (454965214119/1000000000000)⟩, ⟨259, false, (713677/1000000)⟩, ⟨258, false, (199773652013/250000000000)⟩, ⟨249, false, (855089/1000000)⟩, ⟨248, false, (140587747757/250000000000)⟩, ⟨235, false, (713677/1000000)⟩, ⟨234, false, (562072735921/1000000000000)⟩, ⟨58, false, (216958309007/250000000000)⟩, ⟨48, false, (164413/250000)⟩, ⟨35, false, (214647/250000)⟩, ⟨29, false, (208274610793/500000000000)⟩, ⟨25, false, (304761239293/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (575899/1000000)⟩, ⟨345, true, (35353/250000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (575899/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 22, 23, 24, 25, 26, 29, 32, 35, 36, 39, 44, 45, 47, 49, 50, 54, 61, 69, 71, 72, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 113, 114] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 25, [12, 15, 55, 25, 26, 56, 35], ⟨47, true, (33737/250000)⟩⟩, ⟨.polynomial 66, [20, 2, 26, 62, 22, 29, 49], ⟨678, true, (29073/250000)⟩⟩, ⟨.polynomial 26, [68, 10, 25, 63, 67, 30, 40], ⟨467, true, (133389/1000000)⟩⟩, ⟨.polynomial 67, [78, 6, 27, 74, 37, 63, 51], ⟨268, true, (57823/500000)⟩⟩, ⟨.polynomial 27, [73, 55, 14, 58, 72, 36, 31], ⟨279, true, (37853/200000)⟩⟩, ⟨.polynomial 28, [7, 78, 72], ⟨25, true, (222081/500000)⟩⟩, ⟨.polynomial 68, [17, 6, 24], ⟨34, true, (236187/500000)⟩⟩, ⟨.polynomial 69, [18, 36, 16], ⟨35, true, (87497/125000)⟩⟩]
def state13 : List Endpoint := [⟨35, true, (87497/125000)⟩, ⟨34, true, (236187/500000)⟩, ⟨25, true, (222081/500000)⟩, ⟨279, true, (37853/200000)⟩, ⟨268, true, (57823/500000)⟩, ⟨467, true, (133389/1000000)⟩, ⟨678, true, (29073/250000)⟩, ⟨47, true, (33737/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 29, [19, 9, 69], ⟨37, true, (422037/1000000)⟩⟩, ⟨.polynomial 30, [8, 82, 66], ⟨45, true, (80237/250000)⟩⟩, ⟨.polynomial 31, [10, 81, 41], ⟨48, true, (434237/1000000)⟩⟩, ⟨.polynomial 70, [40, 82, 14], ⟨58, true, (11116/15625)⟩⟩, ⟨.polynomial 71, [13, 83, 10], ⟨78, true, (200029/500000)⟩⟩, ⟨.polynomial 32, [43, 81, 31], ⟨234, true, (90087/250000)⟩⟩, ⟨.polynomial 33, [44, 20, 23], ⟨235, true, (94163/200000)⟩⟩, ⟨.polynomial 72, [45, 20, 76], ⟨237, true, (35403/100000)⟩⟩]
def state14 : List Endpoint := [⟨237, true, (35403/100000)⟩, ⟨235, true, (94163/200000)⟩, ⟨234, true, (90087/250000)⟩, ⟨78, true, (200029/500000)⟩, ⟨58, true, (11116/15625)⟩, ⟨48, true, (434237/1000000)⟩, ⟨45, true, (80237/250000)⟩, ⟨37, true, (422037/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 73, [46, 20, 75], ⟨239, true, (474919/1000000)⟩⟩, ⟨.polynomial 34, [85, 13, 48], ⟨248, true, (178779/500000)⟩⟩, ⟨.polynomial 74, [34, 13, 72], ⟨249, true, (256839/500000)⟩⟩, ⟨.polynomial 35, [25, 15, 22], ⟨258, true, (51761/100000)⟩⟩, ⟨.polynomial 36, [87, 15, 72], ⟨259, true, (75053/200000)⟩⟩, ⟨.polynomial 38, [83, 82, 29], ⟨137, true, (76009/200000)⟩⟩, ⟨.polynomial 39, [84, 81, 29], ⟨139, true, (428121/1000000)⟩⟩, ⟨.polynomial 75, [80, 78, 37], ⟨145, true, (142903/500000)⟩⟩]
def state15 : List Endpoint := [⟨145, true, (142903/500000)⟩, ⟨139, true, (428121/1000000)⟩, ⟨137, true, (76009/200000)⟩, ⟨259, true, (75053/200000)⟩, ⟨258, true, (51761/100000)⟩, ⟨249, true, (256839/500000)⟩, ⟨248, true, (178779/500000)⟩, ⟨239, true, (474919/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [21, 78, 75], ⟨469, true, (319389/1000000)⟩⟩, ⟨.polynomial 42, [4, 75], ⟨59, true, (6067/40000)⟩⟩, ⟨.polynomial 43, [12], ⟨123, true, (90087/250000)⟩⟩, ⟨.polynomial 44, [3], ⟨134, false, (357097/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [78, 95, 101, 30, 21, 14, 94], ⟨347, true, (112657/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [79, 96, 102, 31, 21, 14], ⟨357, true, (178637/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [80, 97, 103, 32, 43, 3, 68], ⟨137, false, (518793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [81, 98, 104, 33, 20, 13, 87], ⟨478, true, (185431/1000000)⟩⟩]
def state16 : List Endpoint := [⟨478, true, (185431/1000000)⟩, ⟨137, false, (518793/1000000)⟩, ⟨357, true, (178637/1000000)⟩, ⟨347, true, (112657/500000)⟩, ⟨134, false, (357097/500000)⟩, ⟨123, true, (90087/250000)⟩, ⟨59, true, (6067/40000)⟩, ⟨469, true, (319389/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [82, 99, 105, 34, 20, 12], ⟨578, true, (46881/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 42, 62, 44, 105, 10, 86], ⟨169, true, (125051/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [82, 4, 107, 25, 55, 80], ⟨78, false, (290943/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [83, 5, 108, 26, 57, 98], ⟨157, true, (6299/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [84, 6, 109, 27, 108, 13, 89], ⟨179, true, (129299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [70, 98, 38, 48, 27, 103, 94], ⟨456, true, (145257/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [71, 99, 39, 49, 27, 102, 6], ⟨468, true, (33887/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [72, 100, 40, 50, 27, 58, 6], ⟨568, true, (28711/125000)⟩⟩]
def state17 : List Endpoint := [⟨568, true, (28711/125000)⟩, ⟨468, true, (33887/200000)⟩, ⟨456, true, (145257/1000000)⟩, ⟨179, true, (129299/1000000)⟩, ⟨157, true, (6299/62500)⟩, ⟨78, false, (290943/500000)⟩, ⟨169, true, (125051/500000)⟩, ⟨578, true, (46881/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨568, true, (28711/125000)⟩, ⟨468, true, (33887/200000)⟩, ⟨456, true, (145257/1000000)⟩, ⟨179, true, (129299/1000000)⟩, ⟨157, true, (6299/62500)⟩, ⟨78, false, (290943/500000)⟩, ⟨169, true, (125051/500000)⟩, ⟨578, true, (46881/250000)⟩, ⟨137, false, (518793/1000000)⟩, ⟨357, true, (178637/1000000)⟩, ⟨347, true, (112657/500000)⟩, ⟨134, false, (357097/500000)⟩, ⟨123, true, (90087/250000)⟩, ⟨59, true, (6067/40000)⟩, ⟨469, true, (319389/1000000)⟩, ⟨145, true, (142903/500000)⟩, ⟨137, true, (76009/200000)⟩, ⟨249, true, (256839/500000)⟩, ⟨239, true, (474919/1000000)⟩, ⟨237, true, (35403/100000)⟩, ⟨234, true, (90087/250000)⟩, ⟨78, true, (200029/500000)⟩, ⟨58, true, (11116/15625)⟩, ⟨45, true, (80237/250000)⟩, ⟨25, true, (222081/500000)⟩, ⟨279, true, (37853/200000)⟩, ⟨268, true, (57823/500000)⟩, ⟨678, true, (29073/250000)⟩, ⟨47, true, (33737/250000)⟩, ⟨67, true, (95383/500000)⟩, ⟨27, true, (129081/500000)⟩, ⟨256, true, (186041/1000000)⟩, ⟨167, true, (38809/200000)⟩, ⟨356, true, (39801/250000)⟩, ⟨36, true, (138271/1000000)⟩, ⟨14, true, (90863/500000)⟩, ⟨247, true, (231413/1000000)⟩, ⟨389, true, (139551/1000000)⟩, ⟨358, true, (59349/500000)⟩, ⟨138, true, (9299/62500)⟩, ⟨38, true, (52557/500000)⟩, ⟨37, false, (116479/200000)⟩, ⟨158, false, (100876544883/125000000000)⟩, ⟨149, false, (424101/1000000)⟩, ⟨145, false, (424101/1000000)⟩, ⟨135, false, (214647/250000)⟩, ⟨129, false, (454965214119/1000000000000)⟩, ⟨259, false, (713677/1000000)⟩, ⟨258, false, (199773652013/250000000000)⟩, ⟨249, false, (855089/1000000)⟩, ⟨248, false, (140587747757/250000000000)⟩, ⟨235, false, (713677/1000000)⟩, ⟨234, false, (562072735921/1000000000000)⟩, ⟨58, false, (216958309007/250000000000)⟩, ⟨48, false, (164413/250000)⟩, ⟨35, false, (214647/250000)⟩, ⟨29, false, (208274610793/500000000000)⟩, ⟨25, false, (304761239293/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (575899/1000000)⟩, ⟨345, true, (35353/250000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (575899/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 23, 24, 26, 27, 28, 30, 34, 35, 36, 38, 39, 41, 42, 46, 48, 49, 51, 52, 56, 57, 59, 60, 61, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 27, 78, 29, 82, 19, 77], ⟨236, true, (134719/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [51, 2, 27, 76, 25, 24, 23], ⟨56, true, (422647/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [52, 3, 28, 77, 32, 30, 23], ⟨67, true, (43183/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [53, 4, 29, 78, 77, 67, 10], ⟨567, true, (13579/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [53, 65, 29, 40, 85, 39, 83], ⟨17, true, (56319/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [52, 64, 30, 79, 80, 7, 19], ⟨467, true, (136359/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [14, 38, 74, 75, 78, 16], ⟨346, true, (143627/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [15, 39, 75, 76, 80, 22, 71], ⟨456, true, (14567/100000)⟩⟩]
def state18 : List Endpoint := [⟨456, true, (14567/100000)⟩, ⟨346, true, (143627/1000000)⟩, ⟨467, true, (136359/1000000)⟩, ⟨17, true, (56319/500000)⟩, ⟨567, true, (13579/125000)⟩, ⟨67, true, (43183/200000)⟩, ⟨56, true, (422647/1000000)⟩, ⟨236, true, (134719/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [51, 11, 69, 70, 28, 20, 26], ⟨237, true, (385471/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [52, 12, 70, 71, 85, 26], ⟨247, true, (23893/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [53, 13, 71, 72, 81, 49, 47], ⟨378, true, (1443/12500)⟩⟩, ⟨.polynomial 76, [45, 9, 44], ⟨35, true, (360061/500000)⟩⟩, ⟨.polynomial 76, [67, 46, 10], ⟨356, false, (29767/100000)⟩⟩, ⟨.polynomial 45, [11, 91, 13], ⟨58, true, (149067/200000)⟩⟩, ⟨.polynomial 45, [67, 12, 92], ⟨568, false, (352187/1000000)⟩⟩, ⟨.polynomial 46, [14, 90, 8], ⟨234, true, (185673/500000)⟩⟩]
def state19 : List Endpoint := [⟨234, true, (185673/500000)⟩, ⟨568, false, (352187/1000000)⟩, ⟨58, true, (149067/200000)⟩, ⟨356, false, (29767/100000)⟩, ⟨35, true, (360061/500000)⟩, ⟨378, true, (1443/12500)⟩, ⟨247, true, (23893/100000)⟩, ⟨237, true, (385471/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 47, [15, 47, 49], ⟨235, true, (119991/250000)⟩⟩, ⟨.polynomial 77, [7, 42, 78], ⟨249, true, (104239/200000)⟩⟩, ⟨.polynomial 48, [49, 44, 18], ⟨258, true, (4251/8000)⟩⟩, ⟨.polynomial 78, [28, 84, 78], ⟨359, true, (364637/1000000)⟩⟩, ⟨.polynomial 2, [89, 86, 26], ⟨139, true, (218051/500000)⟩⟩, ⟨.polynomial 49, [85, 83, 25], ⟨145, true, (4481/15625)⟩⟩, ⟨.polynomial 50, [84, 83, 25], ⟨149, true, (315299/1000000)⟩⟩, ⟨.polynomial 51, [17, 84, 81], ⟨469, true, (322359/1000000)⟩⟩]
def state20 : List Endpoint := [⟨469, true, (322359/1000000)⟩, ⟨149, true, (315299/1000000)⟩, ⟨145, true, (4481/15625)⟩, ⟨139, true, (218051/500000)⟩, ⟨359, true, (364637/1000000)⟩, ⟨258, true, (4251/8000)⟩, ⟨249, true, (104239/200000)⟩, ⟨235, true, (119991/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨469, true, (322359/1000000)⟩, ⟨149, true, (315299/1000000)⟩, ⟨145, true, (4481/15625)⟩, ⟨139, true, (218051/500000)⟩, ⟨359, true, (364637/1000000)⟩, ⟨258, true, (4251/8000)⟩, ⟨249, true, (104239/200000)⟩, ⟨235, true, (119991/250000)⟩, ⟨234, true, (185673/500000)⟩, ⟨568, false, (352187/1000000)⟩, ⟨58, true, (149067/200000)⟩, ⟨356, false, (29767/100000)⟩, ⟨35, true, (360061/500000)⟩, ⟨378, true, (1443/12500)⟩, ⟨237, true, (385471/1000000)⟩, ⟨456, true, (14567/100000)⟩, ⟨346, true, (143627/1000000)⟩, ⟨17, true, (56319/500000)⟩, ⟨567, true, (13579/125000)⟩, ⟨67, true, (43183/200000)⟩, ⟨56, true, (422647/1000000)⟩, ⟨236, true, (134719/1000000)⟩, ⟨468, true, (33887/200000)⟩, ⟨78, false, (290943/500000)⟩, ⟨134, false, (357097/500000)⟩, ⟨123, true, (90087/250000)⟩, ⟨59, true, (6067/40000)⟩, ⟨137, true, (76009/200000)⟩, ⟨25, true, (222081/500000)⟩, ⟨356, true, (39801/250000)⟩, ⟨358, true, (59349/500000)⟩, ⟨38, true, (52557/500000)⟩, ⟨37, false, (116479/200000)⟩, ⟨158, false, (100876544883/125000000000)⟩, ⟨149, false, (424101/1000000)⟩, ⟨145, false, (424101/1000000)⟩, ⟨135, false, (214647/250000)⟩, ⟨129, false, (454965214119/1000000000000)⟩, ⟨258, false, (199773652013/250000000000)⟩, ⟨248, false, (140587747757/250000000000)⟩, ⟨235, false, (713677/1000000)⟩, ⟨234, false, (562072735921/1000000000000)⟩, ⟨58, false, (216958309007/250000000000)⟩, ⟨48, false, (164413/250000)⟩, ⟨35, false, (214647/250000)⟩, ⟨29, false, (208274610793/500000000000)⟩, ⟨25, false, (304761239293/500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (575899/1000000)⟩, ⟨345, true, (35353/250000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (575899/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 25, 29, 35, 36, 37, 40, 48, 57, 62, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 79, [69, 10, 28, 31, 44], ⟨28, true, (135109/1000000)⟩⟩, ⟨.polynomial 52, [29, 67, 69, 27, 46], ⟨15, true, (33257/250000)⟩⟩, ⟨.polynomial 5, [71, 32, 14, 66, 42], ⟨38, true, (109307/1000000)⟩⟩, ⟨.polynomial 6, [28, 61, 67, 62, 44], ⟨138, true, (15491/100000)⟩⟩, ⟨.polynomial 53, [64, 0, 62, 61, 28], ⟨358, true, (60521/500000)⟩⟩, ⟨.polynomial 80, [0, 58, 9, 59, 16], ⟨389, true, (75869/500000)⟩⟩, ⟨.polynomial 54, [14, 8, 69, 66, 30], ⟨245, true, (131571/500000)⟩⟩, ⟨.polynomial 10, [70, 55, 13, 56, 41], ⟨247, true, (120289/500000)⟩⟩]
def state21 : List Endpoint := [⟨247, true, (120289/500000)⟩, ⟨245, true, (131571/500000)⟩, ⟨389, true, (75869/500000)⟩, ⟨358, true, (60521/500000)⟩, ⟨138, true, (15491/100000)⟩, ⟨38, true, (109307/1000000)⟩, ⟨15, true, (33257/250000)⟩, ⟨28, true, (135109/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 56, [20, 69, 75, 15, 54], ⟨357, true, (183107/1000000)⟩⟩, ⟨.polynomial 12, [76, 14, 19, 70, 55], ⟨578, true, (97399/500000)⟩⟩, ⟨.polynomial 57, [8, 1, 77, 67, 54], ⟨157, true, (51771/500000)⟩⟩, ⟨.polynomial 58, [79, 14, 77, 36, 48], ⟨13, true, (162803/1000000)⟩⟩, ⟨.polynomial 13, [80, 13, 78, 75, 49], ⟨14, true, (18217/100000)⟩⟩, ⟨.polynomial 59, [33, 67, 78, 42, 22], ⟨36, true, (76823/500000)⟩⟩, ⟨.polynomial 60, [39, 34, 70, 42, 35, 12, 58], ⟨126, true, (246367/1000000)⟩⟩, ⟨.polynomial 61, [33, 12, 70, 25, 6, 80, 38], ⟨356, true, (84397/500000)⟩⟩]
def state22 : List Endpoint := [⟨356, true, (84397/500000)⟩, ⟨126, true, (246367/1000000)⟩, ⟨36, true, (76823/500000)⟩, ⟨14, true, (18217/100000)⟩, ⟨13, true, (162803/1000000)⟩, ⟨157, true, (51771/500000)⟩, ⟨578, true, (97399/500000)⟩, ⟨357, true, (183107/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 17, [72, 8, 71, 79, 43, 78, 57], ⟨167, true, (7919/40000)⟩⟩, ⟨.polynomial 18, [73, 23, 70, 80, 20, 79, 58], ⟨169, true, (253681/1000000)⟩⟩, ⟨.polynomial 62, [11, 74, 33, 43, 80, 75, 42], ⟨256, true, (198133/1000000)⟩⟩, ⟨.polynomial 64, [81, 22, 19, 44, 25, 75, 43], ⟨269, true, (143651/500000)⟩⟩, ⟨.polynomial 65, [40, 33, 85, 11, 30, 75, 52], ⟨568, true, (116017/500000)⟩⟩, ⟨.polynomial 22, [49, 70, 82, 8, 88, 84, 56], ⟨27, true, (131817/500000)⟩⟩, ⟨.polynomial 81, [50, 44, 32, 84, 21, 37, 60], ⟨46, true, (4111/20000)⟩⟩, ⟨.polynomial 25, [10, 13, 72, 33, 40, 73, 56], ⟨47, true, (28569/200000)⟩⟩]
def state23 : List Endpoint := [⟨47, true, (28569/200000)⟩, ⟨46, true, (4111/20000)⟩, ⟨27, true, (131817/500000)⟩, ⟨568, true, (116017/500000)⟩, ⟨269, true, (143651/500000)⟩, ⟨256, true, (198133/1000000)⟩, ⟨169, true, (253681/1000000)⟩, ⟨167, true, (7919/40000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 66, [19, 43, 34, 79, 21, 42, 68], ⟨678, true, (125001/1000000)⟩⟩, ⟨.polynomial 67, [94, 4, 32, 90, 53, 79, 69], ⟨268, true, (7827/62500)⟩⟩, ⟨.polynomial 28, [4, 93, 87], ⟨25, true, (224817/500000)⟩⟩, ⟨.polynomial 68, [13, 4, 43], ⟨34, true, (502823/1000000)⟩⟩, ⟨.polynomial 69, [14, 48, 12], ⟨35, true, (745087/1000000)⟩⟩, ⟨.polynomial 29, [15, 48, 84], ⟨37, true, (462561/1000000)⟩⟩, ⟨.polynomial 30, [6, 97, 81], ⟨45, true, (65769/200000)⟩⟩, ⟨.polynomial 31, [8, 96, 53], ⟨48, true, (93597/200000)⟩⟩]
def state24 : List Endpoint := [⟨48, true, (93597/200000)⟩, ⟨45, true, (65769/200000)⟩, ⟨37, true, (462561/1000000)⟩, ⟨35, true, (745087/1000000)⟩, ⟨34, true, (502823/1000000)⟩, ⟨25, true, (224817/500000)⟩, ⟨268, true, (7827/62500)⟩, ⟨678, true, (125001/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨48, true, (93597/200000)⟩, ⟨45, true, (65769/200000)⟩, ⟨37, true, (462561/1000000)⟩, ⟨35, true, (745087/1000000)⟩, ⟨34, true, (502823/1000000)⟩, ⟨25, true, (224817/500000)⟩, ⟨268, true, (7827/62500)⟩, ⟨678, true, (125001/1000000)⟩, ⟨47, true, (28569/200000)⟩, ⟨46, true, (4111/20000)⟩, ⟨27, true, (131817/500000)⟩, ⟨568, true, (116017/500000)⟩, ⟨269, true, (143651/500000)⟩, ⟨256, true, (198133/1000000)⟩, ⟨169, true, (253681/1000000)⟩, ⟨167, true, (7919/40000)⟩, ⟨356, true, (84397/500000)⟩, ⟨126, true, (246367/1000000)⟩, ⟨36, true, (76823/500000)⟩, ⟨14, true, (18217/100000)⟩, ⟨13, true, (162803/1000000)⟩, ⟨157, true, (51771/500000)⟩, ⟨389, true, (75869/500000)⟩, ⟨358, true, (60521/500000)⟩, ⟨138, true, (15491/100000)⟩, ⟨38, true, (109307/1000000)⟩, ⟨15, true, (33257/250000)⟩, ⟨139, true, (218051/500000)⟩, ⟨234, true, (185673/500000)⟩, ⟨237, true, (385471/1000000)⟩, ⟨67, true, (43183/200000)⟩, ⟨56, true, (422647/1000000)⟩, ⟨236, true, (134719/1000000)⟩, ⟨468, true, (33887/200000)⟩, ⟨134, false, (357097/500000)⟩, ⟨158, false, (100876544883/125000000000)⟩, ⟨149, false, (424101/1000000)⟩, ⟨135, false, (214647/250000)⟩, ⟨129, false, (454965214119/1000000000000)⟩, ⟨248, false, (140587747757/250000000000)⟩, ⟨235, false, (713677/1000000)⟩, ⟨58, false, (216958309007/250000000000)⟩, ⟨48, false, (164413/250000)⟩, ⟨35, false, (214647/250000)⟩, ⟨25, false, (304761239293/500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (575899/1000000)⟩, ⟨345, true, (35353/250000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (575899/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 28, 29, 30, 35, 40, 46, 51, 52, 53, 54, 56, 65, 66, 68, 69, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 70, [31, 63, 11], ⟨58, true, (747681/1000000)⟩⟩, ⟨.polynomial 71, [31, 64, 8], ⟨78, true, (108479/250000)⟩⟩, ⟨.polynomial 33, [34, 15, 18], ⟨235, true, (250823/500000)⟩⟩, ⟨.polynomial 34, [63, 9, 36], ⟨248, true, (387667/1000000)⟩⟩, ⟨.polynomial 35, [17, 10, 15], ⟨258, true, (555399/1000000)⟩⟩, ⟨.polynomial 82, [39, 32, 41], ⟨349, false, (702193/1000000)⟩⟩, ⟨.polynomial 39, [60, 57, 20], ⟨139, true, (439681/1000000)⟩⟩, ⟨.polynomial 75, [56, 54, 28], ⟨145, true, (144771/500000)⟩⟩]
def state25 : List Endpoint := [⟨145, true, (144771/500000)⟩, ⟨139, true, (439681/1000000)⟩, ⟨349, false, (702193/1000000)⟩, ⟨258, true, (555399/1000000)⟩, ⟨248, true, (387667/1000000)⟩, ⟨235, true, (250823/500000)⟩, ⟨78, true, (108479/250000)⟩, ⟨58, true, (747681/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 43, [36], ⟨123, true, (185673/500000)⟩⟩, ⟨.polynomial 44, [1], ⟨134, false, (355229/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [54, 69, 75, 20, 14, 38, 68], ⟨347, true, (115819/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [55, 70, 76, 21, 14, 8], ⟨357, true, (11889/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [56, 71, 77, 22, 32, 3, 49], ⟨137, false, (103017/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [57, 72, 78, 23, 13, 9, 61], ⟨478, true, (97587/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [58, 73, 79, 24, 13, 9], ⟨578, true, (198821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [58, 3, 80, 17, 58], ⟨37, false, (143841/250000)⟩⟩]
def state26 : List Endpoint := [⟨37, false, (143841/250000)⟩, ⟨578, true, (198821/1000000)⟩, ⟨478, true, (97587/500000)⟩, ⟨137, false, (103017/200000)⟩, ⟨357, true, (11889/62500)⟩, ⟨347, true, (115819/500000)⟩, ⟨134, false, (355229/500000)⟩, ⟨123, true, (185673/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [59, 4, 81, 18, 41, 57], ⟨78, false, (14243/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [60, 5, 82, 19, 60], ⟨357, false, (303027/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [61, 6, 83, 20, 44, 73], ⟨157, true, (20929/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 7, 84, 21, 83, 12, 64], ⟨179, true, (130551/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [4, 73, 50, 38, 23, 8], ⟨356, true, (171231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [5, 74, 51, 39, 22, 79, 70], ⟨456, true, (18661/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [6, 75, 52, 40, 22, 78, 8], ⟨468, true, (5653/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [7, 76, 53, 41, 22, 46, 8], ⟨568, true, (2431/10000)⟩⟩]
def state27 : List Endpoint := [⟨568, true, (2431/10000)⟩, ⟨468, true, (5653/31250)⟩, ⟨456, true, (18661/125000)⟩, ⟨356, true, (171231/1000000)⟩, ⟨179, true, (130551/1000000)⟩, ⟨157, true, (20929/200000)⟩, ⟨357, false, (303027/1000000)⟩, ⟨78, false, (14243/25000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [65, 0, 87, 55, 65], ⟨56, false, (265867/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 32, 88, 55, 92, 54, 87], ⟨236, true, (70371/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [65, 3, 32, 86, 31, 27, 25], ⟨56, true, (218483/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [66, 4, 33, 87, 37, 35, 25], ⟨67, true, (57459/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [67, 5, 34, 88, 87, 77, 13], ⟨567, true, (221/2000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [23, 75, 79, 18, 49, 48, 93], ⟨17, true, (57027/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [17, 45, 83, 84, 87, 19], ⟨346, true, (145803/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [67, 11, 77, 78, 91, 48, 43], ⟨267, true, (169239/1000000)⟩⟩]
def state28 : List Endpoint := [⟨267, true, (169239/1000000)⟩, ⟨346, true, (145803/1000000)⟩, ⟨17, true, (57027/500000)⟩, ⟨567, true, (221/2000)⟩, ⟨67, true, (57459/250000)⟩, ⟨56, true, (218483/500000)⟩, ⟨236, true, (70371/500000)⟩, ⟨56, false, (265867/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨267, true, (169239/1000000)⟩, ⟨346, true, (145803/1000000)⟩, ⟨17, true, (57027/500000)⟩, ⟨567, true, (221/2000)⟩, ⟨67, true, (57459/250000)⟩, ⟨56, true, (218483/500000)⟩, ⟨236, true, (70371/500000)⟩, ⟨56, false, (265867/500000)⟩, ⟨568, true, (2431/10000)⟩, ⟨468, true, (5653/31250)⟩, ⟨456, true, (18661/125000)⟩, ⟨356, true, (171231/1000000)⟩, ⟨179, true, (130551/1000000)⟩, ⟨157, true, (20929/200000)⟩, ⟨357, false, (303027/1000000)⟩, ⟨78, false, (14243/25000)⟩, ⟨37, false, (143841/250000)⟩, ⟨478, true, (97587/500000)⟩, ⟨134, false, (355229/500000)⟩, ⟨123, true, (185673/500000)⟩, ⟨45, true, (65769/200000)⟩, ⟨25, true, (224817/500000)⟩, ⟨268, true, (7827/62500)⟩, ⟨47, true, (28569/200000)⟩, ⟨46, true, (4111/20000)⟩, ⟨256, true, (198133/1000000)⟩, ⟨36, true, (76823/500000)⟩, ⟨389, true, (75869/500000)⟩, ⟨358, true, (60521/500000)⟩, ⟨138, true, (15491/100000)⟩, ⟨158, false, (100876544883/125000000000)⟩, ⟨149, false, (424101/1000000)⟩, ⟨129, false, (454965214119/1000000000000)⟩, ⟨248, false, (140587747757/250000000000)⟩, ⟨235, false, (713677/1000000)⟩, ⟨58, false, (216958309007/250000000000)⟩, ⟨48, false, (164413/250000)⟩, ⟨35, false, (214647/250000)⟩, ⟨25, false, (304761239293/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (35353/250000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (575899/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 22, 23, 33, 37, 38, 40, 41, 45, 50, 54, 55, 56, 67, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [31, 12, 39, 40, 47, 29, 27], ⟨378, true, (3733/31250)⟩⟩, ⟨.polynomial 76, [27, 6, 12], ⟨35, true, (761843/1000000)⟩⟩, ⟨.polynomial 83, [28, 6, 46], ⟨37, true, (238241/500000)⟩⟩, ⟨.polynomial 84, [27, 56, 12], ⟨48, true, (239723/500000)⟩⟩, ⟨.polynomial 85, [11, 59, 7], ⟨67, false, (164117/500000)⟩⟩, ⟨.polynomial 45, [10, 58, 13], ⟨58, true, (386533/500000)⟩⟩, ⟨.polynomial 45, [41, 11, 59], ⟨568, false, (84467/250000)⟩⟩, ⟨.polynomial 46, [13, 57, 8], ⟨234, true, (75909/200000)⟩⟩]
def state29 : List Endpoint := [⟨234, true, (75909/200000)⟩, ⟨568, false, (84467/250000)⟩, ⟨58, true, (386533/500000)⟩, ⟨67, false, (164117/500000)⟩, ⟨48, true, (239723/500000)⟩, ⟨37, true, (238241/500000)⟩, ⟨35, true, (761843/1000000)⟩, ⟨378, true, (3733/31250)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 47, [14, 33, 19], ⟨235, true, (255053/500000)⟩⟩, ⟨.polynomial 86, [15, 9, 53], ⟨237, true, (402981/1000000)⟩⟩, ⟨.polynomial 48, [35, 32, 18], ⟨258, true, (113293/200000)⟩⟩, ⟨.polynomial 49, [53, 51, 24], ⟨145, true, (58129/200000)⟩⟩, ⟨.polynomial 50, [52, 51, 24], ⟨149, true, (316551/1000000)⟩⟩, ⟨.polynomial 5, [70, 41, 11, 65, 47], ⟨38, true, (115049/1000000)⟩⟩, ⟨.polynomial 54, [6, 2, 65, 62, 32], ⟨245, true, (134949/500000)⟩⟩, ⟨.polynomial 56, [13, 64, 70, 6, 53], ⟨357, true, (24259/125000)⟩⟩]
def state30 : List Endpoint := [⟨357, true, (24259/125000)⟩, ⟨245, true, (134949/500000)⟩, ⟨38, true, (115049/1000000)⟩, ⟨149, true, (316551/1000000)⟩, ⟨145, true, (58129/200000)⟩, ⟨258, true, (113293/200000)⟩, ⟨237, true, (402981/1000000)⟩, ⟨235, true, (255053/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 12, [71, 5, 10, 65, 54], ⟨578, true, (204383/1000000)⟩⟩, ⟨.polynomial 87, [37, 20, 72, 27, 24], ⟨457, true, (94447/1000000)⟩⟩, ⟨.polynomial 13, [74, 5, 72, 69, 50], ⟨14, true, (91213/500000)⟩⟩, ⟨.polynomial 88, [45, 22, 24, 63, 14], ⟨356, true, (43883/250000)⟩⟩, ⟨.polynomial 59, [25, 63, 73, 0, 13], ⟨36, true, (168593/1000000)⟩⟩, ⟨.polynomial 89, [18, 70, 76, 11, 35], ⟨27, true, (26991/100000)⟩⟩, ⟨.polynomial 15, [8, 63, 16, 69, 58], ⟨358, true, (12559/100000)⟩⟩, ⟨.polynomial 61, [26, 9, 67, 17, 7, 76, 38], ⟨356, true, (45047/250000)⟩⟩]
def state31 : List Endpoint := [⟨356, true, (45047/250000)⟩, ⟨358, true, (12559/100000)⟩, ⟨27, true, (26991/100000)⟩, ⟨36, true, (168593/1000000)⟩, ⟨356, true, (43883/250000)⟩, ⟨14, true, (91213/500000)⟩, ⟨457, true, (94447/1000000)⟩, ⟨578, true, (204383/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨356, true, (45047/250000)⟩, ⟨358, true, (12559/100000)⟩, ⟨27, true, (26991/100000)⟩, ⟨36, true, (168593/1000000)⟩, ⟨14, true, (91213/500000)⟩, ⟨457, true, (94447/1000000)⟩, ⟨578, true, (204383/1000000)⟩, ⟨357, true, (24259/125000)⟩, ⟨245, true, (134949/500000)⟩, ⟨235, true, (255053/500000)⟩, ⟨58, true, (386533/500000)⟩, ⟨48, true, (239723/500000)⟩, ⟨35, true, (761843/1000000)⟩, ⟨378, true, (3733/31250)⟩, ⟨17, true, (57027/500000)⟩, ⟨567, true, (221/2000)⟩, ⟨67, true, (57459/250000)⟩, ⟨56, true, (218483/500000)⟩, ⟨236, true, (70371/500000)⟩, ⟨468, true, (5653/31250)⟩, ⟨456, true, (18661/125000)⟩, ⟨78, false, (14243/25000)⟩, ⟨37, false, (143841/250000)⟩, ⟨478, true, (97587/500000)⟩, ⟨134, false, (355229/500000)⟩, ⟨123, true, (185673/500000)⟩, ⟨25, true, (224817/500000)⟩, ⟨47, true, (28569/200000)⟩, ⟨158, false, (100876544883/125000000000)⟩, ⟨248, false, (140587747757/250000000000)⟩, ⟨235, false, (713677/1000000)⟩, ⟨58, false, (216958309007/250000000000)⟩, ⟨35, false, (214647/250000)⟩, ⟨25, false, (304761239293/500000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (35353/250000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 5, 6, 7, 8, 9, 15, 18, 20, 22, 23, 26, 27, 28, 29, 30, 33, 34, 39, 40, 41, 42, 43, 45, 47, 54, 57, 58, 59, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 77, 79, 81] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 62, [8, 38, 20, 25, 43, 39, 24], ⟨256, true, (102103/500000)⟩⟩, ⟨.polynomial 90, [28, 37, 24, 4, 12, 38, 22], ⟨346, true, (159337/1000000)⟩⟩, ⟨.polynomial 65, [19, 15, 46, 9, 12, 39, 24], ⟨568, true, (247047/1000000)⟩⟩, ⟨.polynomial 24, [49, 23, 15, 46, 29, 1, 33], ⟨46, true, (54779/250000)⟩⟩, ⟨.polynomial 25, [8, 10, 38, 14, 18, 39, 32], ⟨47, true, (9277/62500)⟩⟩, ⟨.polynomial 67, [51, 2, 14, 49, 31, 41, 37], ⟨268, true, (32679/250000)⟩⟩, ⟨.polynomial 28, [8, 51, 48], ⟨25, true, (45591/100000)⟩⟩, ⟨.polynomial 69, [10, 24, 7], ⟨35, true, (785747/1000000)⟩⟩]
def state32 : List Endpoint := [⟨35, true, (785747/1000000)⟩, ⟨25, true, (45591/100000)⟩, ⟨268, true, (32679/250000)⟩, ⟨47, true, (9277/62500)⟩, ⟨46, true, (54779/250000)⟩, ⟨568, true, (247047/1000000)⟩, ⟨346, true, (159337/1000000)⟩, ⟨256, true, (102103/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 69, [40, 11, 8], ⟨56, false, (509807/1000000)⟩⟩, ⟨.polynomial 29, [12, 25, 46], ⟨37, true, (491429/1000000)⟩⟩, ⟨.polynomial 30, [5, 55, 15], ⟨45, true, (335879/1000000)⟩⟩, ⟨.polynomial 31, [7, 55, 30], ⟨48, true, (123253/250000)⟩⟩, ⟨.polynomial 70, [29, 56, 9], ⟨58, true, (777013/1000000)⟩⟩, ⟨.polynomial 33, [31, 12, 13], ⟨235, true, (32821/62500)⟩⟩, ⟨.polynomial 34, [57, 8, 33], ⟨248, true, (101153/250000)⟩⟩, ⟨.polynomial 35, [14, 9, 12], ⟨258, true, (581969/1000000)⟩⟩]
def state33 : List Endpoint := [⟨258, true, (581969/1000000)⟩, ⟨248, true, (101153/250000)⟩, ⟨235, true, (32821/62500)⟩, ⟨58, true, (777013/1000000)⟩, ⟨48, true, (123253/250000)⟩, ⟨45, true, (335879/1000000)⟩, ⟨37, true, (491429/1000000)⟩, ⟨56, false, (509807/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨258, true, (581969/1000000)⟩, ⟨248, true, (101153/250000)⟩, ⟨235, true, (32821/62500)⟩, ⟨58, true, (777013/1000000)⟩, ⟨48, true, (123253/250000)⟩, ⟨45, true, (335879/1000000)⟩, ⟨37, true, (491429/1000000)⟩, ⟨56, false, (509807/1000000)⟩, ⟨35, true, (785747/1000000)⟩, ⟨25, true, (45591/100000)⟩, ⟨268, true, (32679/250000)⟩, ⟨358, true, (12559/100000)⟩, ⟨27, true, (26991/100000)⟩, ⟨36, true, (168593/1000000)⟩, ⟨457, true, (94447/1000000)⟩, ⟨567, true, (221/2000)⟩, ⟨67, true, (57459/250000)⟩, ⟨248, false, (140587747757/250000000000)⟩, ⟨58, false, (216958309007/250000000000)⟩, ⟨35, false, (214647/250000)⟩, ⟨25, false, (304761239293/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (35353/250000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 21, 31, 32, 45, 47, 48, 49, 51, 52, 53, 56, 57, 58, 59, 60, 61] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [20, 26, 29, 12, 8, 2], ⟨357, true, (50003/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [21, 27, 30, 13, 5, 2, 22], ⟨478, true, (100789/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [22, 28, 31, 14, 5, 2], ⟨578, true, (207351/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [22, 2, 32, 9, 22], ⟨37, false, (70697/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [0, 27, 20, 17, 12, 3], ⟨356, true, (7553/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [1, 28, 21, 18, 10, 30, 19], ⟨456, true, (9577/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [2, 29, 22, 19, 10, 30, 4], ⟨468, true, (191141/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [3, 30, 23, 20, 10, 18, 4], ⟨568, true, (128539/500000)⟩⟩]
def state34 : List Endpoint := [⟨568, true, (128539/500000)⟩, ⟨468, true, (191141/1000000)⟩, ⟨456, true, (9577/62500)⟩, ⟨356, true, (7553/40000)⟩, ⟨37, false, (70697/125000)⟩, ⟨578, true, (207351/1000000)⟩, ⟨478, true, (100789/500000)⟩, ⟨357, true, (50003/250000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [15, 23, 24, 37, 13, 2], ⟨457, true, (50377/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [16, 24, 25, 38, 12, 1], ⟨578, true, (215313/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [27, 3, 20, 37, 19, 15, 13], ⟨56, true, (44963/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [28, 4, 21, 38, 37, 2, 1], ⟨567, true, (11503/100000)⟩⟩, ⟨.polynomial 76, [31, 25, 7], ⟨56, false, (50117/100000)⟩⟩, ⟨.polynomial 76, [32, 26, 2], ⟨356, false, (48073/200000)⟩⟩, ⟨.polynomial 85, [1, 43, 2], ⟨67, false, (14657/50000)⟩⟩, ⟨.polynomial 45, [33, 4, 43], ⟨568, false, (81301/250000)⟩⟩]
def state35 : List Endpoint := [⟨568, false, (81301/250000)⟩, ⟨67, false, (14657/50000)⟩, ⟨356, false, (48073/200000)⟩, ⟨56, false, (50117/100000)⟩, ⟨567, true, (11503/100000)⟩, ⟨56, true, (44963/100000)⟩, ⟨578, true, (215313/1000000)⟩, ⟨457, true, (50377/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨568, false, (81301/250000)⟩, ⟨67, false, (14657/50000)⟩, ⟨356, false, (48073/200000)⟩, ⟨567, true, (11503/100000)⟩, ⟨56, true, (44963/100000)⟩, ⟨36, true, (168593/1000000)⟩, ⟨35, false, (214647/250000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 4, 5, 29, 35, 38, 39, 44, 45] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 88, [5, 3, 4, 8, 2], ⟨67, true, (254649/1000000)⟩⟩, ⟨.polynomial 88, [6, 4, 5, 9, 2], ⟨356, true, (52201/250000)⟩⟩, ⟨.polynomial 59, [6, 9, 11, 0, 2], ⟨36, true, (37659/200000)⟩⟩, ⟨.polynomial 69, [9, 0, 1], ⟨56, false, (461489/1000000)⟩⟩, ⟨.polynomial 91, [14, 3, 7], ⟨56, true, (462679/1000000)⟩⟩]
def state36 : List Endpoint := [⟨56, true, (462679/1000000)⟩, ⟨56, false, (461489/1000000)⟩, ⟨36, true, (37659/200000)⟩, ⟨356, true, (52201/250000)⟩, ⟨67, true, (254649/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCPS hEQS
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  exact false_of_endpoints (index := areaIndex (0,5,6))
    (l := 0) (u := 1) (low := (462679/1000000)) (high := (461489/1000000))
    hstate36 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmmmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCPS hEQS
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmmpmm
