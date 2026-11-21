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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmmpmmp

/-! The scalar contradiction of the BC/FS route BoundsRppmmmpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmpmmpm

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (3,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (3,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((2023849039227/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1654199744571/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-949778066627/10040000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((780833529/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((116447969/1575025000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-97366904659/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-18424237819559/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-30685888581/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-95608464369/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((1899620792267/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((752428468011/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((80789238244651/125500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (9,3,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨469, false, (8150874617/12600200000)⟩, ⟨139, false, (80789238244651/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51853682441/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51801067319/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (157918689513949/251000000000000)⟩, ⟨37, false, (41812137787/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (169461908850289/251000000000000)⟩, ⟨24, false, (172274848850289/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (40534999755349/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (539913517/1575025000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨245, true, (11147317559/63001000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (93081310486051/251000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,6,9) false (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (80789238244651/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((80789238244651/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51853682441/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51853682441/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (51801067319/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((51801067319/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (157918689513949/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((157918689513949/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (41812137787/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((41812137787/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (169461908850289/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((169461908850289/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (172274848850289/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((172274848850289/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 4 5 1 false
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
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (40534999755349/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-40534999755349/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (539913517/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-539913517/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (562901/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-562901/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (11147317559/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-11147317559/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,4) true (93081310486051/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-93081310486051/251000000000000))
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
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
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
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (1,[689, 35]), (-1,[389, 56]), (-1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 37, 25], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [71, 60, 69, 65, 11], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [77, 53, 75, 60, 19], ⟨123, true, (28519/250000)⟩⟩, ⟨.polynomial 3, [78, 43, 73, 57, 10], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 4, [48, 37, 46, 42, 5], ⟨346, true, (73461/500000)⟩⟩, ⟨.polynomial 5, [46, 38, 44, 43, 6], ⟨356, true, (140567/1000000)⟩⟩, ⟨.polynomial 6, [76, 53, 69, 63, 22], ⟨357, true, (33507/250000)⟩⟩, ⟨.polynomial 7, [80, 51, 73, 4, 13], ⟨13, true, (27487/250000)⟩⟩]
def state0 : List Endpoint := [⟨13, true, (27487/250000)⟩, ⟨357, true, (33507/250000)⟩, ⟨356, true, (140567/1000000)⟩, ⟨346, true, (73461/500000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (28519/250000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨347, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 30, 69, 49, 9], ⟨15, true, (23229/200000)⟩⟩, ⟨.polynomial 9, [6, 34, 60, 46, 12], ⟨127, true, (191283/1000000)⟩⟩, ⟨.polynomial 10, [51, 35, 47, 40, 13], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [55, 33, 47, 41, 13], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [81, 37, 77, 49, 11], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 13, [9, 40, 75, 56, 25], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 14, [3, 89, 51, 88, 7, 87, 16], ⟨27, true, (57507/500000)⟩⟩, ⟨.polynomial 15, [67, 84, 43, 90, 62, 86, 30], ⟨247, true, (105537/1000000)⟩⟩]
def state1 : List Endpoint := [⟨247, true, (105537/1000000)⟩, ⟨27, true, (57507/500000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (191283/1000000)⟩, ⟨15, true, (23229/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [54, 0, 51, 67, 53, 66, 24], ⟨167, true, (2086/15625)⟩⟩, ⟨.polynomial 17, [55, 65, 50, 68, 53, 67, 25], ⟨169, true, (166937/1000000)⟩⟩, ⟨.polynomial 18, [62, 65, 43, 75, 55, 70, 22], ⟨347, true, (531/3125)⟩⟩, ⟨.polynomial 19, [86, 65, 46, 91, 81, 69, 31], ⟨256, true, (131659/1000000)⟩⟩, ⟨.polynomial 20, [91, 67, 65, 5, 87, 75, 35], ⟨247, true, (36091/250000)⟩⟩, ⟨.polynomial 21, [85, 53, 80, 14, 83, 56, 35], ⟨568, true, (77563/500000)⟩⟩, ⟨.polynomial 22, [79, 47, 69, 66, 77, 52, 28], ⟨357, true, (142553/1000000)⟩⟩, ⟨.polynomial 23, [78, 11, 54, 74, 76, 48, 26], ⟨279, true, (125283/1000000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (125283/1000000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨568, true, (77563/500000)⟩, ⟨247, true, (36091/250000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨347, true, (531/3125)⟩, ⟨169, true, (166937/1000000)⟩, ⟨167, true, (2086/15625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [99, 53, 94, 74, 98, 19, 31], ⟨46, true, (75819/500000)⟩⟩, ⟨.polynomial 25, [70, 8, 55, 60, 69, 46, 27], ⟨467, true, (105553/1000000)⟩⟩, ⟨.polynomial 26, [11, 89, 73], ⟨25, true, (150507/500000)⟩⟩, ⟨.polynomial 27, [25, 87, 62], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 28, [93, 15, 53], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 29, [4, 88, 53], ⟨48, true, (168819/500000)⟩⟩, ⟨.polynomial 30, [86, 80, 25], ⟨234, true, (166461/500000)⟩⟩, ⟨.polynomial 31, [87, 11, 25], ⟨235, true, (182613/500000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (182613/500000)⟩, ⟨234, true, (166461/500000)⟩, ⟨48, true, (168819/500000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨25, true, (150507/500000)⟩, ⟨467, true, (105553/1000000)⟩, ⟨46, true, (75819/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [11, 8, 55], ⟨249, true, (362647/1000000)⟩⟩, ⟨.polynomial 33, [13, 79, 11], ⟨258, true, (75957/200000)⟩⟩, ⟨.polynomial 34, [15, 65, 57], ⟨349, true, (4449/12500)⟩⟩, ⟨.polynomial 35, [12, 66, 54], ⟨359, true, (328553/1000000)⟩⟩, ⟨.polynomial 36, [74, 71, 19], ⟨137, true, (19969/62500)⟩⟩, ⟨.polynomial 37, [75, 70, 19], ⟨139, true, (352937/1000000)⟩⟩, ⟨.polynomial 38, [63, 12, 21], ⟨146, true, (332057/1000000)⟩⟩, ⟨.polynomial 39, [8], ⟨123, true, (166461/500000)⟩⟩]
def state4 : List Endpoint := [⟨123, true, (166461/500000)⟩, ⟨146, true, (332057/1000000)⟩, ⟨139, true, (352937/1000000)⟩, ⟨137, true, (19969/62500)⟩, ⟨359, true, (328553/1000000)⟩, ⟨349, true, (4449/12500)⟩, ⟨258, true, (75957/200000)⟩, ⟨249, true, (362647/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨123, true, (166461/500000)⟩, ⟨146, true, (332057/1000000)⟩, ⟨139, true, (352937/1000000)⟩, ⟨137, true, (19969/62500)⟩, ⟨359, true, (328553/1000000)⟩, ⟨349, true, (4449/12500)⟩, ⟨258, true, (75957/200000)⟩, ⟨249, true, (362647/1000000)⟩, ⟨235, true, (182613/500000)⟩, ⟨234, true, (166461/500000)⟩, ⟨48, true, (168819/500000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨25, true, (150507/500000)⟩, ⟨46, true, (75819/500000)⟩, ⟨279, true, (125283/1000000)⟩, ⟨247, true, (36091/250000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨167, true, (2086/15625)⟩, ⟨27, true, (57507/500000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (191283/1000000)⟩, ⟨15, true, (23229/200000)⟩, ⟨356, true, (140567/1000000)⟩, ⟨346, true, (73461/500000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨469, false, (8150874617/12600200000)⟩, ⟨139, false, (80789238244651/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51853682441/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51801067319/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (157918689513949/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (169461908850289/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 23, 25, 26, 28, 29, 30, 31, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 58, 60, 62, 63, 65, 66, 67, 68, 70, 71, 73, 74, 75, 78, 81, 83, 84, 85, 86, 87, 89, 90, 91, 94, 99, 100, 101, 102, 103, 104, 105, 107, 110, 112, 113, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [24], ⟨13, true, (23229/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [45, 65, 74, 20, 81, 44], ⟨37, false, (311107/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [46, 66, 75, 21, 79, 10], ⟨357, true, (72953/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [47, 67, 76, 22, 13, 68, 54], ⟨478, true, (152319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [48, 68, 77, 23, 76, 10], ⟨578, true, (147911/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [48, 30, 79, 33, 76, 7, 52], ⟨169, true, (175741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [49, 3, 79, 18, 77, 8, 53], ⟨179, true, (6029/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [5, 64, 77, 35, 83, 69, 59], ⟨456, true, (1567/12500)⟩⟩]
def state5 : List Endpoint := [⟨456, true, (1567/12500)⟩, ⟨179, true, (6029/50000)⟩, ⟨169, true, (175741/1000000)⟩, ⟨578, true, (147911/1000000)⟩, ⟨478, true, (152319/1000000)⟩, ⟨357, true, (72953/500000)⟩, ⟨37, false, (311107/500000)⟩, ⟨13, true, (23229/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [6, 65, 78, 36, 18, 68, 4], ⟨468, true, (139407/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [7, 66, 79, 37, 81, 29, 4], ⟨568, true, (19517/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [52, 62, 83, 85, 88, 76, 27], ⟨267, true, (49357/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [52, 2, 80, 25, 91, 20, 79], ⟨236, true, (15329/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [51, 2, 81, 86, 51], ⟨56, false, (23533/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [50, 39, 79, 1, 26, 90, 89], ⟨56, true, (171189/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [51, 40, 80, 2, 93, 13, 25], ⟨16, true, (66327/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [52, 41, 81, 3, 34, 27, 90], ⟨67, true, (7847/62500)⟩⟩]
def state6 : List Endpoint := [⟨67, true, (7847/62500)⟩, ⟨16, true, (66327/500000)⟩, ⟨56, true, (171189/500000)⟩, ⟨56, false, (23533/40000)⟩, ⟨236, true, (15329/125000)⟩, ⟨267, true, (49357/500000)⟩, ⟨568, true, (19517/100000)⟩, ⟨468, true, (139407/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [50, 7, 79, 82, 80, 68, 11], ⟨567, true, (100737/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [50, 39, 40, 81, 26, 79, 78], ⟨347, true, (108353/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [51, 40, 41, 82, 84, 10, 19], ⟨467, true, (31883/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [51, 68, 22, 1, 19, 86], ⟨127, true, (60129/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [52, 69, 23, 2, 79, 73], ⟨157, true, (118657/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [52, 0, 24, 18, 101, 34, 100], ⟨27, true, (84413/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [52, 16, 77, 80, 83, 27], ⟨346, true, (474/3125)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [53, 17, 78, 81, 82, 27], ⟨356, true, (73863/500000)⟩⟩]
def state7 : List Endpoint := [⟨356, true, (73863/500000)⟩, ⟨346, true, (474/3125)⟩, ⟨27, true, (84413/500000)⟩, ⟨157, true, (118657/1000000)⟩, ⟨127, true, (60129/250000)⟩, ⟨467, true, (31883/250000)⟩, ⟨347, true, (108353/500000)⟩, ⟨567, true, (100737/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [54, 18, 79, 82, 56, 45], ⟨146, false, (24277/40000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [55, 19, 80, 83, 56, 72], ⟨156, false, (609807/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 44, 7, 75, 76, 73, 72], ⟨579, true, (121501/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [56, 72, 75, 8, 38, 12, 98], ⟨17, true, (126859/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 46, 11, 7, 90, 89, 5], ⟨347, true, (22323/100000)⟩⟩, ⟨.polynomial 41, [7, 102, 93], ⟨25, true, (177413/500000)⟩⟩, ⟨.polynomial 42, [105, 2, 79], ⟨14, true, (312859/1000000)⟩⟩, ⟨.polynomial 43, [19, 48, 7], ⟨235, true, (402017/1000000)⟩⟩]
def state8 : List Endpoint := [⟨235, true, (402017/1000000)⟩, ⟨14, true, (312859/1000000)⟩, ⟨25, true, (177413/500000)⟩, ⟨347, true, (22323/100000)⟩, ⟨17, true, (126859/1000000)⟩, ⟨579, true, (121501/1000000)⟩, ⟨156, false, (609807/1000000)⟩, ⟨146, false, (24277/40000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨235, true, (402017/1000000)⟩, ⟨14, true, (312859/1000000)⟩, ⟨25, true, (177413/500000)⟩, ⟨347, true, (22323/100000)⟩, ⟨579, true, (121501/1000000)⟩, ⟨156, false, (609807/1000000)⟩, ⟨157, true, (118657/1000000)⟩, ⟨127, true, (60129/250000)⟩, ⟨467, true, (31883/250000)⟩, ⟨567, true, (100737/1000000)⟩, ⟨67, true, (7847/62500)⟩, ⟨56, true, (171189/500000)⟩, ⟨56, false, (23533/40000)⟩, ⟨236, true, (15329/125000)⟩, ⟨267, true, (49357/500000)⟩, ⟨568, true, (19517/100000)⟩, ⟨468, true, (139407/1000000)⟩, ⟨456, true, (1567/12500)⟩, ⟨179, true, (6029/50000)⟩, ⟨169, true, (175741/1000000)⟩, ⟨357, true, (72953/500000)⟩, ⟨37, false, (311107/500000)⟩, ⟨123, true, (166461/500000)⟩, ⟨137, true, (19969/62500)⟩, ⟨249, true, (362647/1000000)⟩, ⟨279, true, (125283/1000000)⟩, ⟨247, true, (36091/250000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨15, true, (23229/200000)⟩, ⟨38, true, (243/2500)⟩, ⟨139, false, (80789238244651/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51853682441/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51801067319/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (169461908850289/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 35, 39, 47, 48, 52, 56, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 100, 101, 103, 104, 105, 107, 108, 109, 111, 112] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [13, 14, 55], ⟨237, true, (157173/500000)⟩⟩, ⟨.polynomial 45, [62, 8, 7], ⟨125, true, (452173/1000000)⟩⟩, ⟨.polynomial 46, [63, 27, 6], ⟨259, true, (42473/125000)⟩⟩, ⟨.polynomial 47, [6, 55, 49], ⟨349, true, (40923/100000)⟩⟩, ⟨.polynomial 48, [24, 56, 8], ⟨359, true, (360407/1000000)⟩⟩, ⟨.polynomial 49, [61, 58, 24], ⟨139, true, (361741/1000000)⟩⟩, ⟨.polynomial 50, [15, 10, 50], ⟨569, true, (157619/500000)⟩⟩, ⟨.polynomial 1, [78, 72, 36, 18, 46], ⟨36, true, (22321/200000)⟩⟩]
def state9 : List Endpoint := [⟨36, true, (22321/200000)⟩, ⟨569, true, (157619/500000)⟩, ⟨139, true, (361741/1000000)⟩, ⟨359, true, (360407/1000000)⟩, ⟨349, true, (40923/100000)⟩, ⟨259, true, (42473/125000)⟩, ⟨125, true, (452173/1000000)⟩, ⟨237, true, (157173/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 3, [81, 35, 79, 72, 44], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 4, [68, 62, 5, 65, 39], ⟨346, true, (159381/1000000)⟩⟩, ⟨.polynomial 5, [67, 63, 5, 66, 40], ⟨356, true, (19041/125000)⟩⟩, ⟨.polynomial 51, [13, 71, 81, 11, 53], ⟨245, true, (35593/200000)⟩⟩, ⟨.polynomial 52, [83, 57, 40, 7, 43], ⟨59, true, (60697/500000)⟩⟩, ⟨.polynomial 7, [85, 72, 14, 35, 48], ⟨13, true, (19247/100000)⟩⟩, ⟨.polynomial 53, [0, 61, 15, 37, 46], ⟨17, true, (67233/500000)⟩⟩, ⟨.polynomial 8, [1, 60, 81, 72, 45], ⟨15, true, (64033/500000)⟩⟩]
def state10 : List Endpoint := [⟨15, true, (64033/500000)⟩, ⟨17, true, (67233/500000)⟩, ⟨13, true, (19247/100000)⟩, ⟨59, true, (60697/500000)⟩, ⟨245, true, (35593/200000)⟩, ⟨356, true, (19041/125000)⟩, ⟨346, true, (159381/1000000)⟩, ⟨38, true, (97783/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 11, [75, 61, 10, 67, 47], ⟨149, true, (124609/1000000)⟩⟩, ⟨.polynomial 13, [8, 66, 84, 75, 58], ⟨358, true, (97791/1000000)⟩⟩, ⟨.polynomial 16, [74, 44, 73, 81, 41, 80, 55], ⟨167, true, (144683/1000000)⟩⟩, ⟨.polynomial 17, [75, 43, 72, 82, 13, 81, 56], ⟨169, true, (181393/1000000)⟩⟩, ⟨.polynomial 54, [22, 43, 81, 6, 88, 42, 51], ⟨27, true, (185089/1000000)⟩⟩, ⟨.polynomial 55, [32, 15, 14, 7, 8, 77, 52], ⟨69, true, (223407/1000000)⟩⟩, ⟨.polynomial 56, [10, 78, 39, 44, 84, 79, 54], ⟨256, true, (28027/200000)⟩⟩, ⟨.polynomial 57, [11, 46, 73, 45, 84, 82, 54], ⟨247, true, (173833/1000000)⟩⟩]
def state11 : List Endpoint := [⟨247, true, (173833/1000000)⟩, ⟨256, true, (28027/200000)⟩, ⟨69, true, (223407/1000000)⟩, ⟨27, true, (185089/1000000)⟩, ⟨169, true, (181393/1000000)⟩, ⟨167, true, (144683/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨149, true, (124609/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [1, 18, 17, 46, 21, 80, 55], ⟨269, true, (106813/500000)⟩⟩, ⟨.polynomial 22, [25, 72, 86, 84, 24, 76, 60], ⟨357, true, (80293/500000)⟩⟩, ⟨.polynomial 24, [99, 43, 97, 88, 28, 16, 62], ⟨46, true, (176301/1000000)⟩⟩, ⟨.polynomial 59, [72, 30, 21, 77, 22, 74, 58], ⟨479, true, (25077/250000)⟩⟩, ⟨.polynomial 60, [101, 43, 28, 93, 30, 82, 70], ⟨268, true, (25253/250000)⟩⟩, ⟨.polynomial 61, [11, 7, 96, 82, 20, 22, 71], ⟨689, true, (13373/100000)⟩⟩, ⟨.polynomial 62, [30, 48, 28, 82, 52, 34, 61], ⟨279, true, (149433/1000000)⟩⟩, ⟨.polynomial 26, [10, 99, 92], ⟨25, true, (371089/1000000)⟩⟩]
def state12 : List Endpoint := [⟨25, true, (371089/1000000)⟩, ⟨279, true, (149433/1000000)⟩, ⟨689, true, (13373/100000)⟩, ⟨268, true, (25253/250000)⟩, ⟨479, true, (25077/250000)⟩, ⟨46, true, (176301/1000000)⟩, ⟨357, true, (80293/500000)⟩, ⟨269, true, (106813/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [24, 42, 87], ⟨37, true, (330157/1000000)⟩⟩, ⟨.polynomial 28, [102, 18, 80], ⟨14, true, (160233/500000)⟩⟩, ⟨.polynomial 29, [7, 99, 50], ⟨48, true, (102177/250000)⟩⟩, ⟨.polynomial 30, [48, 97, 25], ⟨234, true, (375013/1000000)⟩⟩, ⟨.polynomial 63, [49, 11, 89], ⟨239, true, (214629/500000)⟩⟩, ⟨.polynomial 64, [99, 8, 53], ⟨248, true, (333419/1000000)⟩⟩, ⟨.polynomial 33, [15, 9, 53], ⟨258, true, (436317/1000000)⟩⟩, ⟨.polynomial 34, [42, 91, 11], ⟨349, true, (208269/500000)⟩⟩]
def state13 : List Endpoint := [⟨349, true, (208269/500000)⟩, ⟨258, true, (436317/1000000)⟩, ⟨248, true, (333419/1000000)⟩, ⟨239, true, (214629/500000)⟩, ⟨234, true, (375013/1000000)⟩, ⟨48, true, (102177/250000)⟩, ⟨14, true, (160233/500000)⟩, ⟨37, true, (330157/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨349, true, (208269/500000)⟩, ⟨258, true, (436317/1000000)⟩, ⟨248, true, (333419/1000000)⟩, ⟨239, true, (214629/500000)⟩, ⟨234, true, (375013/1000000)⟩, ⟨48, true, (102177/250000)⟩, ⟨14, true, (160233/500000)⟩, ⟨37, true, (330157/1000000)⟩, ⟨25, true, (371089/1000000)⟩, ⟨279, true, (149433/1000000)⟩, ⟨689, true, (13373/100000)⟩, ⟨479, true, (25077/250000)⟩, ⟨357, true, (80293/500000)⟩, ⟨247, true, (173833/1000000)⟩, ⟨256, true, (28027/200000)⟩, ⟨69, true, (223407/1000000)⟩, ⟨27, true, (185089/1000000)⟩, ⟨169, true, (181393/1000000)⟩, ⟨167, true, (144683/1000000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨149, true, (124609/1000000)⟩, ⟨15, true, (64033/500000)⟩, ⟨13, true, (19247/100000)⟩, ⟨356, true, (19041/125000)⟩, ⟨346, true, (159381/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨36, true, (22321/200000)⟩, ⟨569, true, (157619/500000)⟩, ⟨579, true, (121501/1000000)⟩, ⟨156, false, (609807/1000000)⟩, ⟨157, true, (118657/1000000)⟩, ⟨127, true, (60129/250000)⟩, ⟨467, true, (31883/250000)⟩, ⟨567, true, (100737/1000000)⟩, ⟨67, true, (7847/62500)⟩, ⟨56, true, (171189/500000)⟩, ⟨56, false, (23533/40000)⟩, ⟨37, false, (311107/500000)⟩, ⟨139, false, (80789238244651/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51853682441/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51801067319/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (169461908850289/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 29, 30, 31, 32, 33, 44, 45, 46, 47, 48, 49, 50, 51, 52, 61, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [12, 59, 28], ⟨359, true, (375087/1000000)⟩⟩, ⟨.polynomial 36, [64, 63, 19], ⟨137, true, (330683/1000000)⟩⟩, ⟨.polynomial 37, [65, 62, 19], ⟨139, true, (367393/1000000)⟩⟩, ⟨.polynomial 38, [57, 35, 21], ⟨146, true, (73043/200000)⟩⟩, ⟨.polynomial 65, [34, 37, 22], ⟨156, true, (364077/1000000)⟩⟩, ⟨.polynomial 66, [32, 41], ⟨59, true, (26789/200000)⟩⟩, ⟨.polynomial 39, [10], ⟨123, true, (375013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [58, 75, 82, 23, 12, 9, 63], ⟨478, true, (33921/200000)⟩⟩]
def state14 : List Endpoint := [⟨478, true, (33921/200000)⟩, ⟨123, true, (375013/1000000)⟩, ⟨59, true, (26789/200000)⟩, ⟨156, true, (364077/1000000)⟩, ⟨146, true, (73043/200000)⟩, ⟨139, true, (367393/1000000)⟩, ⟨137, true, (330683/1000000)⟩, ⟨359, true, (375087/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [59, 76, 83, 24, 82, 9], ⟨578, true, (77849/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 32, 44, 35, 82, 6, 62], ⟨169, true, (200183/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 22, 85, 17, 83, 7, 63], ⟨179, true, (61057/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [48, 73, 45, 37, 88, 78, 68], ⟨456, true, (31739/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [49, 74, 46, 38, 17, 77, 4], ⟨468, true, (19241/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [50, 75, 47, 39, 87, 32, 4], ⟨568, true, (19729/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [61, 0, 86, 49, 92, 39], ⟨36, true, (13979/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [61, 25, 30, 87, 95, 86, 18], ⟨236, true, (64339/500000)⟩⟩]
def state15 : List Endpoint := [⟨236, true, (64339/500000)⟩, ⟨36, true, (13979/125000)⟩, ⟨568, true, (19729/100000)⟩, ⟨468, true, (19241/125000)⟩, ⟨456, true, (31739/250000)⟩, ⟨179, true, (61057/500000)⟩, ⟨169, true, (200183/1000000)⟩, ⟨578, true, (77849/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [61, 40, 85, 0, 24, 94, 93], ⟨56, true, (89929/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [62, 41, 86, 1, 33, 24, 93], ⟨67, true, (9291/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [63, 42, 87, 2, 86, 30, 75], ⟨567, true, (102523/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [60, 49, 50, 87, 23, 86, 85], ⟨347, true, (112113/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [61, 50, 51, 88, 89, 8, 16], ⟨467, true, (133681/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [61, 75, 19, 1, 43, 27], ⟨17, true, (141327/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [62, 76, 20, 2, 15, 92], ⟨127, true, (252161/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [63, 77, 21, 3, 87, 81], ⟨157, true, (15029/125000)⟩⟩]
def state16 : List Endpoint := [⟨157, true, (15029/125000)⟩, ⟨127, true, (252161/1000000)⟩, ⟨17, true, (141327/1000000)⟩, ⟨467, true, (133681/1000000)⟩, ⟨347, true, (112113/500000)⟩, ⟨567, true, (102523/1000000)⟩, ⟨67, true, (9291/62500)⟩, ⟨56, true, (89929/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [63, 19, 87, 47, 104, 32, 103], ⟨26, true, (61253/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [64, 1, 23, 37, 105, 33, 104], ⟨27, true, (197917/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 0,5, false⟩, [64, 16, 86, 89, 76, 47, 20], ⟨56, false, (585391/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [65, 17, 87, 90, 93, 27], ⟨346, true, (160437/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [66, 18, 88, 91, 92, 27], ⟨356, true, (154449/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [67, 19, 89, 92, 69, 49], ⟨146, false, (605241/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 48, 9, 84, 85, 83, 57], ⟨579, true, (31787/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [60, 49, 12, 7, 98, 97, 3], ⟨347, true, (226701/1000000)⟩⟩]
def state17 : List Endpoint := [⟨347, true, (226701/1000000)⟩, ⟨579, true, (31787/250000)⟩, ⟨146, false, (605241/1000000)⟩, ⟨356, true, (154449/1000000)⟩, ⟨346, true, (160437/1000000)⟩, ⟨56, false, (585391/1000000)⟩, ⟨27, true, (197917/1000000)⟩, ⟨26, true, (61253/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨347, true, (226701/1000000)⟩, ⟨579, true, (31787/250000)⟩, ⟨356, true, (154449/1000000)⟩, ⟨346, true, (160437/1000000)⟩, ⟨56, false, (585391/1000000)⟩, ⟨27, true, (197917/1000000)⟩, ⟨26, true, (61253/500000)⟩, ⟨157, true, (15029/125000)⟩, ⟨127, true, (252161/1000000)⟩, ⟨17, true, (141327/1000000)⟩, ⟨467, true, (133681/1000000)⟩, ⟨567, true, (102523/1000000)⟩, ⟨67, true, (9291/62500)⟩, ⟨56, true, (89929/250000)⟩, ⟨236, true, (64339/500000)⟩, ⟨36, true, (13979/125000)⟩, ⟨568, true, (19729/100000)⟩, ⟨468, true, (19241/125000)⟩, ⟨456, true, (31739/250000)⟩, ⟨179, true, (61057/500000)⟩, ⟨169, true, (200183/1000000)⟩, ⟨123, true, (375013/1000000)⟩, ⟨59, true, (26789/200000)⟩, ⟨137, true, (330683/1000000)⟩, ⟨279, true, (149433/1000000)⟩, ⟨479, true, (25077/250000)⟩, ⟨357, true, (80293/500000)⟩, ⟨247, true, (173833/1000000)⟩, ⟨256, true, (28027/200000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨156, false, (609807/1000000)⟩, ⟨139, false, (80789238244651/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51853682441/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51801067319/63001000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (169461908850289/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 30, 41, 43, 44, 45, 46, 51, 57, 61, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 41, [5, 69, 62], ⟨25, true, (383917/1000000)⟩⟩, ⟨.polynomial 67, [16, 13, 57], ⟨37, true, (22093/62500)⟩⟩, ⟨.polynomial 42, [72, 11, 50], ⟨14, true, (327327/1000000)⟩⟩, ⟨.polynomial 68, [17, 66, 6], ⟨234, true, (76423/200000)⟩⟩, ⟨.polynomial 43, [18, 32, 6], ⟨235, true, (211631/500000)⟩⟩, ⟨.polynomial 45, [67, 13, 12], ⟨125, true, (465393/1000000)⟩⟩, ⟨.polynomial 46, [68, 30, 7], ⟨259, true, (369581/1000000)⟩⟩, ⟨.polynomial 47, [7, 60, 32], ⟨349, true, (420009/1000000)⟩⟩]
def state18 : List Endpoint := [⟨349, true, (420009/1000000)⟩, ⟨259, true, (369581/1000000)⟩, ⟨125, true, (465393/1000000)⟩, ⟨235, true, (211631/500000)⟩, ⟨234, true, (76423/200000)⟩, ⟨14, true, (327327/1000000)⟩, ⟨37, true, (22093/62500)⟩, ⟨25, true, (383917/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 48, [34, 61, 9], ⟨359, true, (190367/500000)⟩⟩, ⟨.polynomial 49, [66, 63, 29], ⟨139, true, (386183/1000000)⟩⟩, ⟨.polynomial 50, [21, 11, 56], ⟨569, true, (322671/1000000)⟩⟩, ⟨.polynomial 1, [83, 77, 41, 24, 52], ⟨36, true, (113767/1000000)⟩⟩, ⟨.polynomial 3, [86, 41, 84, 77, 50], ⟨38, true, (1528/15625)⟩⟩, ⟨.polynomial 4, [73, 67, 5, 70, 45], ⟨346, true, (160939/1000000)⟩⟩, ⟨.polynomial 5, [72, 68, 5, 71, 46], ⟨356, true, (31053/200000)⟩⟩, ⟨.polynomial 51, [14, 76, 86, 10, 59], ⟨245, true, (188827/1000000)⟩⟩]
def state19 : List Endpoint := [⟨245, true, (188827/1000000)⟩, ⟨356, true, (31053/200000)⟩, ⟨346, true, (160939/1000000)⟩, ⟨38, true, (1528/15625)⟩, ⟨36, true, (113767/1000000)⟩, ⟨569, true, (322671/1000000)⟩, ⟨139, true, (386183/1000000)⟩, ⟨359, true, (190367/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 7, [89, 76, 13, 37, 53], ⟨13, true, (42737/200000)⟩⟩, ⟨.polynomial 53, [0, 65, 14, 40, 51], ⟨17, true, (73083/500000)⟩⟩, ⟨.polynomial 8, [1, 65, 85, 76, 50], ⟨15, true, (131131/1000000)⟩⟩, ⟨.polynomial 11, [79, 66, 9, 71, 52], ⟨149, true, (128053/1000000)⟩⟩, ⟨.polynomial 13, [7, 70, 88, 79, 63], ⟨358, true, (1528/15625)⟩⟩, ⟨.polynomial 69, [68, 19, 11, 90, 12, 3, 54], ⟨79, true, (70987/500000)⟩⟩, ⟨.polynomial 16, [79, 49, 78, 86, 45, 85, 61], ⟨167, true, (150411/1000000)⟩⟩, ⟨.polynomial 54, [22, 46, 85, 6, 92, 44, 56], ⟨27, true, (207307/1000000)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (207307/1000000)⟩, ⟨167, true, (150411/1000000)⟩, ⟨79, true, (70987/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨149, true, (128053/1000000)⟩, ⟨15, true, (131131/1000000)⟩, ⟨17, true, (73083/500000)⟩, ⟨13, true, (42737/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 55, [37, 14, 13, 7, 46, 81, 57], ⟨69, true, (31421/125000)⟩⟩, ⟨.polynomial 56, [9, 82, 43, 46, 88, 83, 59], ⟨256, true, (14799/100000)⟩⟩, ⟨.polynomial 57, [10, 49, 77, 47, 88, 86, 59], ⟨247, true, (184667/1000000)⟩⟩, ⟨.polynomial 58, [1, 17, 16, 48, 20, 84, 60], ⟨269, true, (9699/40000)⟩⟩, ⟨.polynomial 24, [102, 46, 100, 91, 27, 14, 66], ⟨46, true, (3669/20000)⟩⟩, ⟨.polynomial 59, [76, 29, 19, 80, 20, 77, 62], ⟨479, true, (105427/1000000)⟩⟩, ⟨.polynomial 70, [26, 37, 90, 92, 51, 81, 67], ⟨357, true, (165843/1000000)⟩⟩, ⟨.polynomial 60, [105, 47, 26, 97, 30, 86, 75], ⟨268, true, (53289/500000)⟩⟩]
def state21 : List Endpoint := [⟨268, true, (53289/500000)⟩, ⟨357, true, (165843/1000000)⟩, ⟨479, true, (105427/1000000)⟩, ⟨46, true, (3669/20000)⟩, ⟨269, true, (9699/40000)⟩, ⟨247, true, (184667/1000000)⟩, ⟨256, true, (14799/100000)⟩, ⟨69, true, (31421/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 61, [11, 7, 100, 86, 19, 21, 76], ⟨689, true, (137683/1000000)⟩⟩, ⟨.polynomial 62, [28, 52, 27, 86, 54, 34, 66], ⟨279, true, (651/4000)⟩⟩, ⟨.polynomial 26, [10, 103, 96], ⟨25, true, (393307/1000000)⟩⟩, ⟨.polynomial 71, [79, 104, 4], ⟨37, false, (154413/250000)⟩⟩, ⟨.polynomial 27, [24, 48, 92], ⟨37, true, (355423/1000000)⟩⟩, ⟨.polynomial 28, [107, 19, 85], ⟨14, true, (166083/500000)⟩⟩, ⟨.polynomial 29, [9, 104, 55], ⟨48, true, (215189/500000)⟩⟩, ⟨.polynomial 30, [53, 102, 25], ⟨234, true, (382617/1000000)⟩⟩]
def state22 : List Endpoint := [⟨234, true, (382617/1000000)⟩, ⟨48, true, (215189/500000)⟩, ⟨14, true, (166083/500000)⟩, ⟨37, true, (355423/1000000)⟩, ⟨37, false, (154413/250000)⟩, ⟨25, true, (393307/1000000)⟩, ⟨279, true, (651/4000)⟩, ⟨689, true, (137683/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨234, true, (382617/1000000)⟩, ⟨48, true, (215189/500000)⟩, ⟨14, true, (166083/500000)⟩, ⟨37, true, (355423/1000000)⟩, ⟨37, false, (154413/250000)⟩, ⟨25, true, (393307/1000000)⟩, ⟨279, true, (651/4000)⟩, ⟨689, true, (137683/1000000)⟩, ⟨268, true, (53289/500000)⟩, ⟨357, true, (165843/1000000)⟩, ⟨479, true, (105427/1000000)⟩, ⟨269, true, (9699/40000)⟩, ⟨247, true, (184667/1000000)⟩, ⟨256, true, (14799/100000)⟩, ⟨69, true, (31421/125000)⟩, ⟨27, true, (207307/1000000)⟩, ⟨167, true, (150411/1000000)⟩, ⟨79, true, (70987/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨149, true, (128053/1000000)⟩, ⟨15, true, (131131/1000000)⟩, ⟨13, true, (42737/200000)⟩, ⟨356, true, (31053/200000)⟩, ⟨346, true, (160939/1000000)⟩, ⟨38, true, (1528/15625)⟩, ⟨36, true, (113767/1000000)⟩, ⟨569, true, (322671/1000000)⟩, ⟨139, true, (386183/1000000)⟩, ⟨347, true, (226701/1000000)⟩, ⟨579, true, (31787/250000)⟩, ⟨56, false, (585391/1000000)⟩, ⟨26, true, (61253/500000)⟩, ⟨157, true, (15029/125000)⟩, ⟨127, true, (252161/1000000)⟩, ⟨467, true, (133681/1000000)⟩, ⟨67, true, (9291/62500)⟩, ⟨56, true, (89929/250000)⟩, ⟨236, true, (64339/500000)⟩, ⟨568, true, (19729/100000)⟩, ⟨468, true, (19241/125000)⟩, ⟨156, false, (609807/1000000)⟩, ⟨139, false, (80789238244651/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51853682441/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (51801067319/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (169461908850289/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 30, 40, 41, 44, 46, 47, 48, 50, 52, 53, 54, 56, 57, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 63, [37, 11, 62], ⟨239, true, (464153/1000000)⟩⟩, ⟨.polynomial 64, [72, 9, 40], ⟨248, true, (176753/500000)⟩⟩, ⟨.polynomial 33, [15, 10, 40], ⟨258, true, (225929/500000)⟩⟩, ⟨.polynomial 34, [31, 64, 13], ⟨349, true, (53141/125000)⟩⟩, ⟨.polynomial 35, [13, 65, 33], ⟨359, true, (385991/1000000)⟩⟩, ⟨.polynomial 36, [70, 69, 21], ⟨137, true, (336411/1000000)⟩⟩, ⟨.polynomial 38, [62, 40, 22], ⟨146, true, (94273/250000)⟩⟩, ⟨.polynomial 66, [33, 37], ⟨59, true, (138029/1000000)⟩⟩]
def state23 : List Endpoint := [⟨59, true, (138029/1000000)⟩, ⟨146, true, (94273/250000)⟩, ⟨137, true, (336411/1000000)⟩, ⟨359, true, (385991/1000000)⟩, ⟨349, true, (53141/125000)⟩, ⟨258, true, (225929/500000)⟩, ⟨248, true, (176753/500000)⟩, ⟨239, true, (464153/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 39, [8], ⟨123, true, (382617/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [62, 79, 86, 24, 10, 7, 67], ⟨478, true, (175357/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [63, 80, 87, 25, 86, 7], ⟨578, true, (157839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 33, 47, 36, 86, 38, 66], ⟨169, true, (213323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 21, 89, 15, 87, 39, 67], ⟨179, true, (31027/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [17, 77, 48, 38, 92, 82, 72], ⟨456, true, (32087/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [18, 78, 49, 39, 15, 81, 4], ⟨468, true, (19871/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [19, 79, 50, 40, 91, 33, 4], ⟨568, true, (198623/1000000)⟩⟩]
def state24 : List Endpoint := [⟨568, true, (198623/1000000)⟩, ⟨468, true, (19871/125000)⟩, ⟨456, true, (32087/250000)⟩, ⟨179, true, (31027/250000)⟩, ⟨169, true, (213323/1000000)⟩, ⟨578, true, (157839/1000000)⟩, ⟨478, true, (175357/1000000)⟩, ⟨123, true, (382617/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [67, 26, 33, 94, 47, 87, 27], ⟨267, true, (11369/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [66, 24, 31, 91, 99, 90, 16], ⟨236, true, (132381/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [66, 41, 89, 0, 23, 98, 97], ⟨56, true, (45669/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [67, 42, 90, 1, 34, 22, 97], ⟨67, true, (39463/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [68, 43, 91, 2, 90, 29, 79], ⟨567, true, (3227/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [65, 53, 54, 91, 92, 7, 14], ⟨467, true, (135929/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [65, 78, 16, 50, 43, 24], ⟨17, true, (150163/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [66, 79, 17, 51, 14, 95], ⟨127, true, (128323/500000)⟩⟩]
def state25 : List Endpoint := [⟨127, true, (128323/500000)⟩, ⟨17, true, (150163/1000000)⟩, ⟨467, true, (135929/1000000)⟩, ⟨567, true, (3227/31250)⟩, ⟨67, true, (39463/250000)⟩, ⟨56, true, (45669/125000)⟩, ⟨236, true, (132381/1000000)⟩, ⟨267, true, (11369/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨127, true, (128323/500000)⟩, ⟨17, true, (150163/1000000)⟩, ⟨467, true, (135929/1000000)⟩, ⟨567, true, (3227/31250)⟩, ⟨67, true, (39463/250000)⟩, ⟨56, true, (45669/125000)⟩, ⟨236, true, (132381/1000000)⟩, ⟨267, true, (11369/100000)⟩, ⟨568, true, (198623/1000000)⟩, ⟨468, true, (19871/125000)⟩, ⟨456, true, (32087/250000)⟩, ⟨179, true, (31027/250000)⟩, ⟨169, true, (213323/1000000)⟩, ⟨123, true, (382617/1000000)⟩, ⟨59, true, (138029/1000000)⟩, ⟨137, true, (336411/1000000)⟩, ⟨359, true, (385991/1000000)⟩, ⟨349, true, (53141/125000)⟩, ⟨25, true, (393307/1000000)⟩, ⟨279, true, (651/4000)⟩, ⟨357, true, (165843/1000000)⟩, ⟨479, true, (105427/1000000)⟩, ⟨269, true, (9699/40000)⟩, ⟨247, true, (184667/1000000)⟩, ⟨256, true, (14799/100000)⟩, ⟨167, true, (150411/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨149, true, (128053/1000000)⟩, ⟨15, true, (131131/1000000)⟩, ⟨38, true, (1528/15625)⟩, ⟨569, true, (322671/1000000)⟩, ⟨347, true, (226701/1000000)⟩, ⟨156, false, (609807/1000000)⟩, ⟨139, false, (80789238244651/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51853682441/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (169461908850289/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 20, 29, 30, 33, 34, 35, 36, 37, 40, 42, 43, 44, 48, 50, 52, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [35, 47, 15, 31, 57, 51], ⟨157, true, (121039/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [35, 0, 16, 21, 74, 19, 73], ⟨27, true, (104131/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 0,5, false⟩, [35, 14, 55, 58, 45, 30, 16], ⟨56, false, (292179/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [36, 15, 56, 59, 62, 20], ⟨346, true, (80839/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [37, 16, 57, 60, 61, 20], ⟨356, true, (19503/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [38, 17, 58, 61, 40, 32], ⟨146, false, (604743/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 31, 8, 53, 54, 52, 36], ⟨579, true, (128319/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [39, 32, 10, 6, 67, 66, 3], ⟨347, true, (227689/1000000)⟩⟩]
def state26 : List Endpoint := [⟨347, true, (227689/1000000)⟩, ⟨579, true, (128319/1000000)⟩, ⟨146, false, (604743/1000000)⟩, ⟨356, true, (19503/125000)⟩, ⟨346, true, (80839/500000)⟩, ⟨56, false, (292179/500000)⟩, ⟨27, true, (104131/500000)⟩, ⟨157, true, (121039/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 41, [6, 76, 69], ⟨25, true, (197131/500000)⟩⟩, ⟨.polynomial 42, [78, 10, 56], ⟨14, true, (336163/1000000)⟩⟩, ⟨.polynomial 72, [52, 15, 75], ⟨568, false, (418143/1000000)⟩⟩, ⟨.polynomial 43, [17, 35, 6], ⟨235, true, (87279/200000)⟩⟩, ⟨.polynomial 44, [18, 19, 67], ⟨237, true, (339071/1000000)⟩⟩, ⟨.polynomial 73, [19, 35, 66], ⟨239, true, (29241/62500)⟩⟩, ⟨.polynomial 45, [75, 14, 13], ⟨125, true, (94137/200000)⟩⟩, ⟨.polynomial 46, [76, 34, 8], ⟨259, true, (384069/1000000)⟩⟩]
def state27 : List Endpoint := [⟨259, true, (384069/1000000)⟩, ⟨125, true, (94137/200000)⟩, ⟨239, true, (29241/62500)⟩, ⟨237, true, (339071/1000000)⟩, ⟨235, true, (87279/200000)⟩, ⟨568, false, (418143/1000000)⟩, ⟨14, true, (336163/1000000)⟩, ⟨25, true, (197131/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [8, 68, 37], ⟨349, true, (106529/250000)⟩⟩, ⟨.polynomial 48, [37, 69, 10], ⟨359, true, (193581/500000)⟩⟩, ⟨.polynomial 49, [74, 71, 30], ⟨139, true, (399323/1000000)⟩⟩, ⟨.polynomial 50, [22, 12, 64], ⟨569, true, (324583/1000000)⟩⟩, ⟨.polynomial 74, [84, 3, 6, 78, 60], ⟨389, true, (12597/100000)⟩⟩, ⟨.polynomial 4, [80, 74, 4, 77, 54], ⟨346, true, (161821/1000000)⟩⟩, ⟨.polynomial 5, [79, 75, 4, 78, 55], ⟨356, true, (156193/1000000)⟩⟩, ⟨.polynomial 51, [14, 83, 93, 11, 66], ⟨245, true, (38893/200000)⟩⟩]
def state28 : List Endpoint := [⟨245, true, (38893/200000)⟩, ⟨356, true, (156193/1000000)⟩, ⟨346, true, (161821/1000000)⟩, ⟨389, true, (12597/100000)⟩, ⟨569, true, (324583/1000000)⟩, ⟨139, true, (399323/1000000)⟩, ⟨359, true, (193581/500000)⟩, ⟨349, true, (106529/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 7, [96, 83, 14, 37, 62], ⟨13, true, (110191/500000)⟩⟩, ⟨.polynomial 53, [0, 72, 15, 40, 60], ⟨17, true, (152407/1000000)⟩⟩, ⟨.polynomial 8, [1, 72, 92, 83, 59], ⟨15, true, (132099/1000000)⟩⟩, ⟨.polynomial 11, [86, 73, 8, 78, 61], ⟨149, true, (8119/62500)⟩⟩, ⟨.polynomial 75, [33, 82, 93, 5, 17], ⟨36, true, (115997/1000000)⟩⟩, ⟨.polynomial 76, [83, 43, 8, 34, 82, 96, 72], ⟨689, true, (14079/100000)⟩⟩, ⟨.polynomial 16, [86, 53, 85, 93, 45, 92, 70], ⟨167, true, (19093/125000)⟩⟩, ⟨.polynomial 54, [22, 46, 92, 6, 99, 44, 65], ⟨27, true, (26913/125000)⟩⟩]
def state29 : List Endpoint := [⟨27, true, (26913/125000)⟩, ⟨167, true, (19093/125000)⟩, ⟨689, true, (14079/100000)⟩, ⟨36, true, (115997/1000000)⟩, ⟨149, true, (8119/62500)⟩, ⟨15, true, (132099/1000000)⟩, ⟨17, true, (152407/1000000)⟩, ⟨13, true, (110191/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 55, [37, 13, 12, 7, 46, 88, 66], ⟨69, true, (65677/250000)⟩⟩, ⟨.polynomial 56, [9, 89, 43, 46, 95, 90, 68], ⟨256, true, (75149/500000)⟩⟩, ⟨.polynomial 57, [10, 49, 84, 47, 95, 93, 68], ⟨247, true, (23609/125000)⟩⟩, ⟨.polynomial 58, [1, 16, 15, 48, 19, 91, 69], ⟨269, true, (62729/250000)⟩⟩, ⟨.polynomial 22, [24, 83, 97, 95, 23, 87, 74], ⟨357, true, (83859/500000)⟩⟩, ⟨.polynomial 24, [110, 47, 108, 99, 28, 15, 76], ⟨46, true, (37259/200000)⟩⟩, ⟨.polynomial 59, [84, 30, 19, 88, 20, 85, 72], ⟨479, true, (13451/125000)⟩⟩, ⟨.polynomial 60, [112, 47, 27, 104, 30, 93, 82], ⟨268, true, (109211/1000000)⟩⟩]
def state30 : List Endpoint := [⟨268, true, (109211/1000000)⟩, ⟨479, true, (13451/125000)⟩, ⟨46, true, (37259/200000)⟩, ⟨357, true, (83859/500000)⟩, ⟨269, true, (62729/250000)⟩, ⟨247, true, (23609/125000)⟩, ⟨256, true, (75149/500000)⟩, ⟨69, true, (65677/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨268, true, (109211/1000000)⟩, ⟨479, true, (13451/125000)⟩, ⟨46, true, (37259/200000)⟩, ⟨357, true, (83859/500000)⟩, ⟨269, true, (62729/250000)⟩, ⟨247, true, (23609/125000)⟩, ⟨256, true, (75149/500000)⟩, ⟨69, true, (65677/250000)⟩, ⟨27, true, (26913/125000)⟩, ⟨167, true, (19093/125000)⟩, ⟨689, true, (14079/100000)⟩, ⟨36, true, (115997/1000000)⟩, ⟨149, true, (8119/62500)⟩, ⟨15, true, (132099/1000000)⟩, ⟨17, true, (152407/1000000)⟩, ⟨13, true, (110191/500000)⟩, ⟨356, true, (156193/1000000)⟩, ⟨346, true, (161821/1000000)⟩, ⟨569, true, (324583/1000000)⟩, ⟨139, true, (399323/1000000)⟩, ⟨125, true, (94137/200000)⟩, ⟨235, true, (87279/200000)⟩, ⟨347, true, (227689/1000000)⟩, ⟨579, true, (128319/1000000)⟩, ⟨56, false, (292179/500000)⟩, ⟨157, true, (121039/1000000)⟩, ⟨127, true, (128323/500000)⟩, ⟨467, true, (135929/1000000)⟩, ⟨67, true, (39463/250000)⟩, ⟨56, true, (45669/125000)⟩, ⟨236, true, (132381/1000000)⟩, ⟨568, true, (198623/1000000)⟩, ⟨468, true, (19871/125000)⟩, ⟨179, true, (31027/250000)⟩, ⟨123, true, (382617/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (609807/1000000)⟩, ⟨139, false, (80789238244651/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51853682441/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (169461908850289/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 25, 28, 32, 33, 37, 39, 40, 42, 44, 45, 46, 48, 49, 51, 53, 66, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 62, [21, 33, 20, 57, 34, 23, 39], ⟨279, true, (41937/250000)⟩⟩, ⟨.polynomial 26, [9, 74, 67], ⟨25, true, (50163/125000)⟩⟩, ⟨.polynomial 71, [50, 75, 5], ⟨37, false, (615777/1000000)⟩⟩, ⟨.polynomial 27, [14, 31, 63], ⟨37, true, (366849/1000000)⟩⟩, ⟨.polynomial 28, [78, 18, 56], ⟨14, true, (338407/1000000)⟩⟩, ⟨.polynomial 29, [7, 75, 37], ⟨48, true, (438263/1000000)⟩⟩, ⟨.polynomial 30, [36, 73, 23], ⟨234, true, (193601/500000)⟩⟩, ⟨.polynomial 63, [37, 11, 65], ⟨239, true, (476297/1000000)⟩⟩]
def state31 : List Endpoint := [⟨239, true, (476297/1000000)⟩, ⟨234, true, (193601/500000)⟩, ⟨48, true, (438263/1000000)⟩, ⟨14, true, (338407/1000000)⟩, ⟨37, true, (366849/1000000)⟩, ⟨37, false, (615777/1000000)⟩, ⟨25, true, (50163/125000)⟩, ⟨279, true, (41937/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 64, [75, 8, 40], ⟨248, true, (361179/1000000)⟩⟩, ⟨.polynomial 33, [15, 9, 40], ⟨258, true, (114533/250000)⟩⟩, ⟨.polynomial 34, [32, 67, 11], ⟨349, true, (428297/1000000)⟩⟩, ⟨.polynomial 35, [14, 68, 34], ⟨359, true, (389037/1000000)⟩⟩, ⟨.polynomial 36, [73, 72, 21], ⟨137, true, (42343/125000)⟩⟩, ⟨.polynomial 38, [65, 40, 22], ⟨146, true, (381673/1000000)⟩⟩, ⟨.polynomial 66, [32, 38], ⟨59, true, (69587/500000)⟩⟩, ⟨.polynomial 39, [8], ⟨123, true, (193601/500000)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (193601/500000)⟩, ⟨59, true, (69587/500000)⟩, ⟨146, true, (381673/1000000)⟩, ⟨137, true, (42343/125000)⟩, ⟨359, true, (389037/1000000)⟩, ⟨349, true, (428297/1000000)⟩, ⟨258, true, (114533/250000)⟩, ⟨248, true, (361179/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [65, 82, 89, 24, 10, 7, 70], ⟨478, true, (71/400)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [66, 83, 90, 25, 89, 7], ⟨578, true, (158703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 34, 47, 29, 89, 37, 69], ⟨169, true, (44137/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 22, 92, 15, 90, 38, 70], ⟨179, true, (62751/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [17, 80, 48, 31, 95, 85, 75], ⟨456, true, (128911/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [18, 81, 49, 32, 15, 84, 4], ⟨468, true, (80531/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [19, 82, 50, 33, 94, 57, 4], ⟨568, true, (19931/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [69, 33, 30, 93, 101, 92, 15], ⟨236, true, (133669/1000000)⟩⟩]
def state33 : List Endpoint := [⟨236, true, (133669/1000000)⟩, ⟨568, true, (19931/100000)⟩, ⟨468, true, (80531/500000)⟩, ⟨456, true, (128911/1000000)⟩, ⟨179, true, (62751/500000)⟩, ⟨169, true, (44137/200000)⟩, ⟨578, true, (158703/1000000)⟩, ⟨478, true, (71/400)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [69, 41, 91, 0, 22, 100, 99], ⟨56, true, (73493/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [70, 42, 92, 1, 33, 21, 99], ⟨67, true, (6463/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [71, 43, 93, 2, 92, 29, 81], ⟨567, true, (12941/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [68, 52, 53, 93, 94, 6, 13], ⟨467, true, (27363/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [68, 80, 15, 50, 43, 23], ⟨17, true, (154169/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [69, 81, 16, 51, 13, 97], ⟨127, true, (258631/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [70, 82, 17, 52, 92, 86], ⟨157, true, (15171/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 0,5, false⟩, [69, 12, 89, 92, 79, 44, 16], ⟨56, false, (584053/1000000)⟩⟩]
def state34 : List Endpoint := [⟨56, false, (584053/1000000)⟩, ⟨157, true, (15171/125000)⟩, ⟨127, true, (258631/1000000)⟩, ⟨17, true, (154169/1000000)⟩, ⟨467, true, (27363/200000)⟩, ⟨567, true, (12941/125000)⟩, ⟨67, true, (6463/40000)⟩, ⟨56, true, (73493/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨56, false, (584053/1000000)⟩, ⟨157, true, (15171/125000)⟩, ⟨127, true, (258631/1000000)⟩, ⟨17, true, (154169/1000000)⟩, ⟨467, true, (27363/200000)⟩, ⟨567, true, (12941/125000)⟩, ⟨67, true, (6463/40000)⟩, ⟨56, true, (73493/200000)⟩, ⟨236, true, (133669/1000000)⟩, ⟨568, true, (19931/100000)⟩, ⟨468, true, (80531/500000)⟩, ⟨456, true, (128911/1000000)⟩, ⟨179, true, (62751/500000)⟩, ⟨169, true, (44137/200000)⟩, ⟨123, true, (193601/500000)⟩, ⟨59, true, (69587/500000)⟩, ⟨137, true, (42343/125000)⟩, ⟨359, true, (389037/1000000)⟩, ⟨349, true, (428297/1000000)⟩, ⟨25, true, (50163/125000)⟩, ⟨279, true, (41937/250000)⟩, ⟨479, true, (13451/125000)⟩, ⟨357, true, (83859/500000)⟩, ⟨269, true, (62729/250000)⟩, ⟨247, true, (23609/125000)⟩, ⟨256, true, (75149/500000)⟩, ⟨167, true, (19093/125000)⟩, ⟨149, true, (8119/62500)⟩, ⟨569, true, (324583/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (609807/1000000)⟩, ⟨139, false, (80789238244651/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51853682441/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (169461908850289/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 21, 30, 31, 33, 35, 36, 37, 38, 41, 44, 50, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [32, 13, 52, 55, 58, 18], ⟨346, true, (20267/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [33, 14, 53, 56, 57, 18], ⟨356, true, (9779/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [34, 15, 54, 57, 36, 29], ⟨146, false, (151119/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 29, 7, 49, 50, 48, 31], ⟨579, true, (128629/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [35, 30, 9, 5, 63, 62, 3], ⟨347, true, (14253/62500)⟩⟩, ⟨.polynomial 42, [73, 8, 51], ⟨14, true, (340169/1000000)⟩⟩, ⟨.polynomial 72, [47, 13, 70], ⟨568, false, (41603/100000)⟩⟩, ⟨.polynomial 68, [15, 68, 6], ⟨234, true, (77761/200000)⟩⟩]
def state35 : List Endpoint := [⟨234, true, (77761/200000)⟩, ⟨568, false, (41603/100000)⟩, ⟨14, true, (340169/1000000)⟩, ⟨347, true, (14253/62500)⟩, ⟨579, true, (128629/1000000)⟩, ⟨146, false, (151119/250000)⟩, ⟨356, true, (9779/62500)⟩, ⟨346, true, (20267/125000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 43, [16, 33, 6], ⟨235, true, (440431/1000000)⟩⟩, ⟨.polynomial 73, [17, 32, 61], ⟨239, true, (95517/200000)⟩⟩, ⟨.polynomial 45, [70, 12, 11], ⟨125, true, (472999/1000000)⟩⟩, ⟨.polynomial 46, [71, 31, 7], ⟨259, true, (389377/1000000)⟩⟩, ⟨.polynomial 47, [7, 63, 33], ⟨349, true, (26791/62500)⟩⟩, ⟨.polynomial 48, [35, 64, 9], ⟨359, true, (389347/1000000)⟩⟩, ⟨.polynomial 49, [69, 66, 27], ⟨139, true, (81337/200000)⟩⟩, ⟨.polynomial 50, [20, 11, 59], ⟨569, true, (325157/1000000)⟩⟩]
def state36 : List Endpoint := [⟨569, true, (325157/1000000)⟩, ⟨139, true, (81337/200000)⟩, ⟨359, true, (389347/1000000)⟩, ⟨349, true, (26791/62500)⟩, ⟨259, true, (389377/1000000)⟩, ⟨125, true, (472999/1000000)⟩, ⟨239, true, (95517/200000)⟩, ⟨235, true, (440431/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 74, [79, 3, 6, 73, 55], ⟨389, true, (127699/1000000)⟩⟩, ⟨.polynomial 4, [75, 69, 4, 72, 49], ⟨346, true, (40547/250000)⟩⟩, ⟨.polynomial 5, [74, 70, 4, 73, 50], ⟨356, true, (156509/1000000)⟩⟩, ⟨.polynomial 51, [38, 78, 88, 10, 61], ⟨245, true, (98371/500000)⟩⟩, ⟨.polynomial 7, [91, 78, 14, 34, 57], ⟨13, true, (22391/100000)⟩⟩, ⟨.polynomial 53, [0, 67, 15, 37, 55], ⟨17, true, (6209/40000)⟩⟩, ⟨.polynomial 11, [80, 67, 7, 72, 55], ⟨149, true, (65471/500000)⟩⟩, ⟨.polynomial 75, [30, 76, 87, 4, 16], ⟨36, true, (117129/1000000)⟩⟩]
def state37 : List Endpoint := [⟨36, true, (117129/1000000)⟩, ⟨149, true, (65471/500000)⟩, ⟨17, true, (6209/40000)⟩, ⟨13, true, (22391/100000)⟩, ⟨245, true, (98371/500000)⟩, ⟨356, true, (156509/1000000)⟩, ⟨346, true, (40547/250000)⟩, ⟨389, true, (127699/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 76, [77, 39, 7, 31, 76, 90, 66], ⟨689, true, (7097/50000)⟩⟩, ⟨.polynomial 16, [80, 49, 79, 87, 41, 86, 64], ⟨167, true, (76833/500000)⟩⟩, ⟨.polynomial 54, [45, 42, 86, 5, 93, 40, 59], ⟨27, true, (6873/31250)⟩⟩, ⟨.polynomial 55, [34, 12, 11, 6, 42, 82, 60], ⟨69, true, (67083/250000)⟩⟩, ⟨.polynomial 56, [8, 83, 39, 42, 89, 84, 62], ⟨256, true, (151459/1000000)⟩⟩, ⟨.polynomial 57, [9, 45, 78, 43, 89, 87, 62], ⟨247, true, (47689/250000)⟩⟩, ⟨.polynomial 77, [91, 46, 34, 44, 0, 85, 64], ⟨267, true, (58311/500000)⟩⟩, ⟨.polynomial 58, [2, 16, 15, 45, 19, 86, 64], ⟨269, true, (3988/15625)⟩⟩]
def state38 : List Endpoint := [⟨269, true, (3988/15625)⟩, ⟨267, true, (58311/500000)⟩, ⟨247, true, (47689/250000)⟩, ⟨256, true, (151459/1000000)⟩, ⟨69, true, (67083/250000)⟩, ⟨27, true, (6873/31250)⟩, ⟨167, true, (76833/500000)⟩, ⟨689, true, (7097/50000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 24, [104, 43, 102, 93, 51, 14, 70], ⟨46, true, (188073/1000000)⟩⟩, ⟨.polynomial 59, [78, 28, 18, 82, 19, 79, 66], ⟨479, true, (108659/1000000)⟩⟩, ⟨.polynomial 70, [26, 35, 92, 94, 48, 83, 71], ⟨357, true, (84279/500000)⟩⟩, ⟨.polynomial 60, [107, 44, 26, 99, 54, 88, 77], ⟨268, true, (110459/1000000)⟩⟩, ⟨.polynomial 62, [27, 48, 25, 87, 50, 32, 69], ⟨279, true, (85037/500000)⟩⟩, ⟨.polynomial 26, [10, 104, 97], ⟨25, true, (25371/62500)⟩⟩, ⟨.polynomial 71, [80, 105, 3], ⟨37, false, (614937/1000000)⟩⟩, ⟨.polynomial 27, [15, 45, 93], ⟨37, true, (46463/125000)⟩⟩]
def state39 : List Endpoint := [⟨37, true, (46463/125000)⟩, ⟨37, false, (614937/1000000)⟩, ⟨25, true, (25371/62500)⟩, ⟨279, true, (85037/500000)⟩, ⟨268, true, (110459/1000000)⟩, ⟨357, true, (84279/500000)⟩, ⟨479, true, (108659/1000000)⟩, ⟨46, true, (188073/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨37, true, (46463/125000)⟩, ⟨37, false, (614937/1000000)⟩, ⟨25, true, (25371/62500)⟩, ⟨279, true, (85037/500000)⟩, ⟨268, true, (110459/1000000)⟩, ⟨357, true, (84279/500000)⟩, ⟨479, true, (108659/1000000)⟩, ⟨46, true, (188073/1000000)⟩, ⟨269, true, (3988/15625)⟩, ⟨267, true, (58311/500000)⟩, ⟨247, true, (47689/250000)⟩, ⟨256, true, (151459/1000000)⟩, ⟨69, true, (67083/250000)⟩, ⟨27, true, (6873/31250)⟩, ⟨167, true, (76833/500000)⟩, ⟨689, true, (7097/50000)⟩, ⟨36, true, (117129/1000000)⟩, ⟨149, true, (65471/500000)⟩, ⟨17, true, (6209/40000)⟩, ⟨13, true, (22391/100000)⟩, ⟨356, true, (156509/1000000)⟩, ⟨346, true, (40547/250000)⟩, ⟨569, true, (325157/1000000)⟩, ⟨139, true, (81337/200000)⟩, ⟨347, true, (14253/62500)⟩, ⟨579, true, (128629/1000000)⟩, ⟨56, false, (584053/1000000)⟩, ⟨157, true, (15171/125000)⟩, ⟨127, true, (258631/1000000)⟩, ⟨467, true, (27363/200000)⟩, ⟨67, true, (6463/40000)⟩, ⟨56, true, (73493/200000)⟩, ⟨236, true, (133669/1000000)⟩, ⟨568, true, (19931/100000)⟩, ⟨468, true, (80531/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (609807/1000000)⟩, ⟨139, false, (80789238244651/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51853682441/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (169461908850289/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 35, 36, 40, 41, 42, 44, 46, 47, 48, 49, 50, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 28, [74, 18, 52], ⟨14, true, (13649/40000)⟩⟩, ⟨.polynomial 29, [8, 71, 35], ⟨48, true, (88427/200000)⟩⟩, ⟨.polynomial 30, [34, 69, 23], ⟨234, true, (388857/1000000)⟩⟩, ⟨.polynomial 63, [35, 11, 61], ⟨239, true, (481901/1000000)⟩⟩, ⟨.polynomial 64, [71, 8, 38], ⟨248, true, (364521/1000000)⟩⟩, ⟨.polynomial 33, [16, 9, 38], ⟨258, true, (115307/250000)⟩⟩, ⟨.polynomial 34, [30, 63, 12], ⟨349, true, (429707/1000000)⟩⟩, ⟨.polynomial 35, [12, 64, 32], ⟨359, true, (390187/1000000)⟩⟩]
def state40 : List Endpoint := [⟨359, true, (390187/1000000)⟩, ⟨349, true, (429707/1000000)⟩, ⟨258, true, (115307/250000)⟩, ⟨248, true, (364521/1000000)⟩, ⟨239, true, (481901/1000000)⟩, ⟨234, true, (388857/1000000)⟩, ⟨48, true, (88427/200000)⟩, ⟨14, true, (13649/40000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 36, [69, 68, 22], ⟨137, true, (169833/500000)⟩⟩, ⟨.polynomial 38, [61, 38, 23], ⟨146, true, (383481/1000000)⟩⟩, ⟨.polynomial 66, [32, 36], ⟨59, true, (139517/1000000)⟩⟩, ⟨.polynomial 39, [8], ⟨123, true, (388857/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [61, 78, 85, 25, 10, 7, 66], ⟨478, true, (178493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [62, 79, 86, 26, 85, 7], ⟨578, true, (15913/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 34, 45, 30, 85, 37, 65], ⟨169, true, (22451/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 20, 88, 15, 86, 38, 66], ⟨179, true, (126283/1000000)⟩⟩]
def state41 : List Endpoint := [⟨179, true, (126283/1000000)⟩, ⟨169, true, (22451/100000)⟩, ⟨578, true, (15913/100000)⟩, ⟨478, true, (178493/1000000)⟩, ⟨123, true, (388857/1000000)⟩, ⟨59, true, (139517/1000000)⟩, ⟨146, true, (383481/1000000)⟩, ⟨137, true, (169833/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [17, 76, 46, 32, 91, 81, 71], ⟨456, true, (25829/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [18, 77, 47, 33, 15, 80, 4], ⟨468, true, (32417/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [19, 78, 48, 34, 90, 53, 4], ⟨568, true, (99821/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [66, 0, 89, 50, 66], ⟨56, false, (583853/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [66, 35, 32, 90, 98, 89, 16], ⟨236, true, (16783/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [66, 42, 88, 0, 23, 97, 96], ⟨56, true, (368671/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [67, 43, 89, 1, 35, 22, 96], ⟨67, true, (81733/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [68, 44, 90, 2, 89, 28, 78], ⟨567, true, (51823/500000)⟩⟩]
def state42 : List Endpoint := [⟨567, true, (51823/500000)⟩, ⟨67, true, (81733/500000)⟩, ⟨56, true, (368671/1000000)⟩, ⟨236, true, (16783/125000)⟩, ⟨56, false, (583853/1000000)⟩, ⟨568, true, (99821/500000)⟩, ⟨468, true, (32417/200000)⟩, ⟨456, true, (25829/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [65, 51, 52, 90, 91, 7, 14], ⟨467, true, (6859/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [65, 77, 16, 49, 44, 24], ⟨17, true, (19499/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [66, 78, 17, 50, 14, 94], ⟨127, true, (259399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [67, 79, 18, 51, 89, 83], ⟨157, true, (60749/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [66, 13, 86, 89, 92, 21], ⟨346, true, (8117/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [67, 14, 87, 90, 91, 21], ⟨356, true, (15663/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [68, 15, 88, 91, 70, 47], ⟨146, false, (302163/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 45, 6, 83, 84, 82, 53], ⟨579, true, (64363/500000)⟩⟩]
def state43 : List Endpoint := [⟨579, true, (64363/500000)⟩, ⟨146, false, (302163/500000)⟩, ⟨356, true, (15663/100000)⟩, ⟨346, true, (8117/50000)⟩, ⟨157, true, (60749/500000)⟩, ⟨127, true, (259399/1000000)⟩, ⟨17, true, (19499/125000)⟩, ⟨467, true, (6859/50000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨579, true, (64363/500000)⟩, ⟨356, true, (15663/100000)⟩, ⟨346, true, (8117/50000)⟩, ⟨157, true, (60749/500000)⟩, ⟨127, true, (259399/1000000)⟩, ⟨17, true, (19499/125000)⟩, ⟨467, true, (6859/50000)⟩, ⟨567, true, (51823/500000)⟩, ⟨67, true, (81733/500000)⟩, ⟨56, true, (368671/1000000)⟩, ⟨236, true, (16783/125000)⟩, ⟨56, false, (583853/1000000)⟩, ⟨568, true, (99821/500000)⟩, ⟨468, true, (32417/200000)⟩, ⟨456, true, (25829/200000)⟩, ⟨179, true, (126283/1000000)⟩, ⟨169, true, (22451/100000)⟩, ⟨123, true, (388857/1000000)⟩, ⟨59, true, (139517/1000000)⟩, ⟨137, true, (169833/500000)⟩, ⟨25, true, (25371/62500)⟩, ⟨279, true, (85037/500000)⟩, ⟨357, true, (84279/500000)⟩, ⟨479, true, (108659/1000000)⟩, ⟨269, true, (3988/15625)⟩, ⟨267, true, (58311/500000)⟩, ⟨247, true, (47689/250000)⟩, ⟨256, true, (151459/1000000)⟩, ⟨167, true, (76833/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (609807/1000000)⟩, ⟨139, false, (80789238244651/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51853682441/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (169461908850289/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 34, 35, 37, 38, 40, 41, 42, 43, 46, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [31, 28, 7, 3, 59, 58, 2], ⟨347, true, (228207/1000000)⟩⟩, ⟨.polynomial 42, [69, 6, 47], ⟨14, true, (42749/125000)⟩⟩, ⟨.polynomial 72, [43, 11, 66], ⟨568, false, (51853/125000)⟩⟩, ⟨.polynomial 43, [13, 30, 4], ⟨235, true, (442353/1000000)⟩⟩, ⟨.polynomial 44, [14, 29, 58], ⟨237, true, (171943/500000)⟩⟩, ⟨.polynomial 73, [15, 29, 57], ⟨239, true, (7539/15625)⟩⟩, ⟨.polynomial 45, [66, 10, 9], ⟨125, true, (473897/1000000)⟩⟩, ⟨.polynomial 46, [67, 28, 7], ⟨259, true, (1959/5000)⟩⟩]
def state44 : List Endpoint := [⟨259, true, (1959/5000)⟩, ⟨125, true, (473897/1000000)⟩, ⟨239, true, (7539/15625)⟩, ⟨237, true, (171943/500000)⟩, ⟨235, true, (442353/1000000)⟩, ⟨568, false, (51853/125000)⟩, ⟨14, true, (42749/125000)⟩, ⟨347, true, (228207/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 47, [7, 59, 31], ⟨349, true, (214933/500000)⟩⟩, ⟨.polynomial 48, [31, 60, 9], ⟨359, true, (97571/250000)⟩⟩, ⟨.polynomial 49, [65, 62, 26], ⟨139, true, (41051/100000)⟩⟩, ⟨.polynomial 50, [18, 11, 55], ⟨569, true, (81343/250000)⟩⟩, ⟨.polynomial 74, [75, 3, 6, 69, 51], ⟨389, true, (64281/500000)⟩⟩, ⟨.polynomial 4, [71, 65, 4, 68, 45], ⟨346, true, (162363/1000000)⟩⟩, ⟨.polynomial 5, [70, 66, 4, 69, 46], ⟨356, true, (39161/250000)⟩⟩, ⟨.polynomial 51, [35, 74, 84, 11, 57], ⟨245, true, (198007/1000000)⟩⟩]
def state45 : List Endpoint := [⟨245, true, (198007/1000000)⟩, ⟨356, true, (39161/250000)⟩, ⟨346, true, (162363/1000000)⟩, ⟨389, true, (64281/500000)⟩, ⟨569, true, (81343/250000)⟩, ⟨139, true, (41051/100000)⟩, ⟨359, true, (97571/250000)⟩, ⟨349, true, (214933/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 7, [87, 74, 14, 33, 53], ⟨13, true, (225361/1000000)⟩⟩, ⟨.polynomial 53, [0, 63, 15, 36, 51], ⟨17, true, (156443/1000000)⟩⟩, ⟨.polynomial 11, [76, 63, 7, 68, 51], ⟨149, true, (131481/1000000)⟩⟩, ⟨.polynomial 75, [28, 72, 83, 4, 16], ⟨36, true, (117771/1000000)⟩⟩, ⟨.polynomial 76, [73, 38, 7, 29, 72, 86, 62], ⟨689, true, (28503/200000)⟩⟩, ⟨.polynomial 16, [76, 47, 75, 83, 40, 82, 60], ⟨167, true, (154061/1000000)⟩⟩, ⟨.polynomial 54, [42, 41, 82, 5, 89, 39, 55], ⟨27, true, (111241/500000)⟩⟩, ⟨.polynomial 55, [32, 12, 11, 6, 41, 78, 56], ⟨69, true, (27113/100000)⟩⟩]
def state46 : List Endpoint := [⟨69, true, (27113/100000)⟩, ⟨27, true, (111241/500000)⟩, ⟨167, true, (154061/1000000)⟩, ⟨689, true, (28503/200000)⟩, ⟨36, true, (117771/1000000)⟩, ⟨149, true, (131481/1000000)⟩, ⟨17, true, (156443/1000000)⟩, ⟨13, true, (225361/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 56, [8, 79, 38, 41, 85, 80, 58], ⟨256, true, (151941/1000000)⟩⟩, ⟨.polynomial 57, [9, 44, 74, 42, 85, 83, 58], ⟨247, true, (191629/1000000)⟩⟩, ⟨.polynomial 77, [87, 45, 32, 43, 0, 81, 60], ⟨267, true, (7327/62500)⟩⟩, ⟨.polynomial 58, [2, 16, 15, 44, 19, 82, 60], ⟨269, true, (51417/200000)⟩⟩, ⟨.polynomial 22, [24, 74, 88, 86, 23, 78, 65], ⟨357, true, (42257/250000)⟩⟩, ⟨.polynomial 24, [101, 43, 99, 90, 49, 15, 67], ⟨46, true, (94597/500000)⟩⟩, ⟨.polynomial 59, [75, 29, 19, 79, 20, 76, 63], ⟨479, true, (109181/1000000)⟩⟩, ⟨.polynomial 60, [103, 43, 27, 95, 51, 84, 73], ⟨268, true, (11119/100000)⟩⟩]
def state47 : List Endpoint := [⟨268, true, (11119/100000)⟩, ⟨479, true, (109181/1000000)⟩, ⟨46, true, (94597/500000)⟩, ⟨357, true, (42257/250000)⟩, ⟨269, true, (51417/200000)⟩, ⟨267, true, (7327/62500)⟩, ⟨247, true, (191629/1000000)⟩, ⟨256, true, (151941/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 62, [28, 47, 25, 83, 49, 32, 65], ⟨279, true, (1369/8000)⟩⟩, ⟨.polynomial 26, [10, 100, 93], ⟨25, true, (204241/500000)⟩⟩, ⟨.polynomial 71, [76, 101, 5], ⟨37, false, (614467/1000000)⟩⟩, ⟨.polynomial 27, [15, 43, 89], ⟨37, true, (374237/1000000)⟩⟩, ⟨.polynomial 28, [104, 18, 82], ⟨14, true, (342443/1000000)⟩⟩, ⟨.polynomial 29, [7, 101, 50], ⟨48, true, (444279/1000000)⟩⟩, ⟨.polynomial 30, [48, 99, 24], ⟨234, true, (389627/1000000)⟩⟩, ⟨.polynomial 63, [49, 11, 91], ⟨239, true, (484349/1000000)⟩⟩]
def state48 : List Endpoint := [⟨239, true, (484349/1000000)⟩, ⟨234, true, (389627/1000000)⟩, ⟨48, true, (444279/1000000)⟩, ⟨14, true, (342443/1000000)⟩, ⟨37, true, (374237/1000000)⟩, ⟨37, false, (614467/1000000)⟩, ⟨25, true, (204241/500000)⟩, ⟨279, true, (1369/8000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨239, true, (484349/1000000)⟩, ⟨234, true, (389627/1000000)⟩, ⟨48, true, (444279/1000000)⟩, ⟨14, true, (342443/1000000)⟩, ⟨37, true, (374237/1000000)⟩, ⟨37, false, (614467/1000000)⟩, ⟨25, true, (204241/500000)⟩, ⟨279, true, (1369/8000)⟩, ⟨268, true, (11119/100000)⟩, ⟨479, true, (109181/1000000)⟩, ⟨357, true, (42257/250000)⟩, ⟨269, true, (51417/200000)⟩, ⟨267, true, (7327/62500)⟩, ⟨247, true, (191629/1000000)⟩, ⟨256, true, (151941/1000000)⟩, ⟨69, true, (27113/100000)⟩, ⟨27, true, (111241/500000)⟩, ⟨167, true, (154061/1000000)⟩, ⟨689, true, (28503/200000)⟩, ⟨36, true, (117771/1000000)⟩, ⟨149, true, (131481/1000000)⟩, ⟨13, true, (225361/1000000)⟩, ⟨356, true, (39161/250000)⟩, ⟨346, true, (162363/1000000)⟩, ⟨569, true, (81343/250000)⟩, ⟨139, true, (41051/100000)⟩, ⟨347, true, (228207/1000000)⟩, ⟨579, true, (64363/500000)⟩, ⟨157, true, (60749/500000)⟩, ⟨127, true, (259399/1000000)⟩, ⟨467, true, (6859/50000)⟩, ⟨67, true, (81733/500000)⟩, ⟨56, true, (368671/1000000)⟩, ⟨56, false, (583853/1000000)⟩, ⟨568, true, (99821/500000)⟩, ⟨468, true, (32417/200000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (609807/1000000)⟩, ⟨139, false, (80789238244651/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51853682441/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (169461908850289/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 28, 29, 39, 40, 43, 44, 46, 48, 49, 51, 52, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 64, [68, 8, 35], ⟨248, true, (14651/40000)⟩⟩, ⟨.polynomial 33, [15, 9, 35], ⟨258, true, (462773/1000000)⟩⟩, ⟨.polynomial 34, [28, 60, 11], ⟨349, true, (107597/250000)⟩⟩, ⟨.polynomial 35, [13, 61, 30], ⟨359, true, (195377/500000)⟩⟩, ⟨.polynomial 36, [66, 65, 21], ⟨137, true, (340061/1000000)⟩⟩, ⟨.polynomial 38, [58, 35, 22], ⟨146, true, (384241/1000000)⟩⟩, ⟨.polynomial 66, [30, 39], ⟨59, true, (139673/1000000)⟩⟩, ⟨.polynomial 39, [8], ⟨123, true, (389627/1000000)⟩⟩]
def state49 : List Endpoint := [⟨123, true, (389627/1000000)⟩, ⟨59, true, (139673/1000000)⟩, ⟨146, true, (384241/1000000)⟩, ⟨137, true, (340061/1000000)⟩, ⟨359, true, (195377/500000)⟩, ⟨349, true, (107597/250000)⟩, ⟨258, true, (462773/1000000)⟩, ⟨248, true, (14651/40000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [58, 75, 82, 24, 10, 7, 63], ⟨478, true, (17903/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [59, 76, 83, 25, 82, 7], ⟨578, true, (79671/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 32, 42, 29, 82, 35, 62], ⟨169, true, (226551/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 21, 85, 15, 83, 36, 63], ⟨179, true, (126689/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [17, 73, 43, 31, 88, 78, 68], ⟨456, true, (64633/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [18, 74, 44, 32, 15, 77, 4], ⟨468, true, (32531/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [19, 75, 45, 33, 87, 50, 4], ⟨568, true, (7993/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [63, 0, 86, 47, 63], ⟨56, false, (58367/100000)⟩⟩]
def state50 : List Endpoint := [⟨56, false, (58367/100000)⟩, ⟨568, true, (7993/40000)⟩, ⟨468, true, (32531/200000)⟩, ⟨456, true, (64633/500000)⟩, ⟨179, true, (126689/1000000)⟩, ⟨169, true, (226551/1000000)⟩, ⟨578, true, (79671/500000)⟩, ⟨478, true, (17903/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [63, 34, 31, 87, 95, 86, 16], ⟨236, true, (134523/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [63, 40, 85, 0, 33, 21, 92], ⟨67, true, (164483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [64, 41, 86, 1, 85, 28, 74], ⟨567, true, (103713/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [62, 5, 27, 87, 25, 95, 92], ⟨56, true, (369389/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [62, 48, 49, 87, 88, 7, 14], ⟨467, true, (137337/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [62, 74, 16, 47, 42, 24], ⟨17, true, (39193/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [63, 75, 17, 48, 14, 91], ⟨127, true, (129867/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [64, 76, 18, 49, 86, 80], ⟨157, true, (60777/500000)⟩⟩]
def state51 : List Endpoint := [⟨157, true, (60777/500000)⟩, ⟨127, true, (129867/500000)⟩, ⟨17, true, (39193/250000)⟩, ⟨467, true, (137337/1000000)⟩, ⟨56, true, (369389/1000000)⟩, ⟨567, true, (103713/1000000)⟩, ⟨67, true, (164483/1000000)⟩, ⟨236, true, (134523/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [63, 13, 83, 86, 89, 21], ⟨346, true, (81219/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [64, 14, 84, 87, 88, 21], ⟨356, true, (19589/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [65, 15, 85, 88, 67, 46], ⟨146, false, (75531/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 44, 6, 80, 81, 79, 51], ⟨579, true, (32191/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [66, 45, 9, 4, 94, 93, 3], ⟨347, true, (228293/1000000)⟩⟩, ⟨.polynomial 42, [104, 7, 82], ⟨14, true, (85693/250000)⟩⟩, ⟨.polynomial 72, [78, 10, 101], ⟨568, false, (207053/500000)⟩⟩, ⟨.polynomial 43, [14, 45, 5], ⟨235, true, (55397/125000)⟩⟩]
def state52 : List Endpoint := [⟨235, true, (55397/125000)⟩, ⟨568, false, (207053/500000)⟩, ⟨14, true, (85693/250000)⟩, ⟨347, true, (228293/1000000)⟩, ⟨579, true, (32191/250000)⟩, ⟨146, false, (75531/125000)⟩, ⟨356, true, (19589/125000)⟩, ⟨346, true, (81219/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨235, true, (55397/125000)⟩, ⟨568, false, (207053/500000)⟩, ⟨14, true, (85693/250000)⟩, ⟨347, true, (228293/1000000)⟩, ⟨579, true, (32191/250000)⟩, ⟨157, true, (60777/500000)⟩, ⟨127, true, (129867/500000)⟩, ⟨467, true, (137337/1000000)⟩, ⟨56, true, (369389/1000000)⟩, ⟨567, true, (103713/1000000)⟩, ⟨67, true, (164483/1000000)⟩, ⟨236, true, (134523/1000000)⟩, ⟨56, false, (58367/100000)⟩, ⟨568, true, (7993/40000)⟩, ⟨468, true, (32531/200000)⟩, ⟨456, true, (64633/500000)⟩, ⟨179, true, (126689/1000000)⟩, ⟨169, true, (226551/1000000)⟩, ⟨123, true, (389627/1000000)⟩, ⟨59, true, (139673/1000000)⟩, ⟨137, true, (340061/1000000)⟩, ⟨25, true, (204241/500000)⟩, ⟨279, true, (1369/8000)⟩, ⟨479, true, (109181/1000000)⟩, ⟨357, true, (42257/250000)⟩, ⟨269, true, (51417/200000)⟩, ⟨267, true, (7327/62500)⟩, ⟨247, true, (191629/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (609807/1000000)⟩, ⟨139, false, (80789238244651/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51853682441/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (169461908850289/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 27, 38, 39, 41, 42, 43, 44, 45, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 44, [11, 26, 53], ⟨237, true, (68951/200000)⟩⟩, ⟨.polynomial 73, [12, 26, 52], ⟨239, true, (7572/15625)⟩⟩, ⟨.polynomial 45, [61, 8, 7], ⟨125, true, (29643/62500)⟩⟩, ⟨.polynomial 46, [62, 25, 7], ⟨259, true, (392889/1000000)⟩⟩, ⟨.polynomial 47, [7, 54, 27], ⟨349, true, (215237/500000)⟩⟩, ⟨.polynomial 48, [29, 55, 9], ⟨359, true, (48849/125000)⟩⟩, ⟨.polynomial 49, [60, 57, 23], ⟨139, true, (412551/1000000)⟩⟩, ⟨.polynomial 50, [16, 11, 50], ⟨569, true, (325477/1000000)⟩⟩]
def state53 : List Endpoint := [⟨569, true, (325477/1000000)⟩, ⟨139, true, (412551/1000000)⟩, ⟨359, true, (48849/125000)⟩, ⟨349, true, (215237/500000)⟩, ⟨259, true, (392889/1000000)⟩, ⟨125, true, (29643/62500)⟩, ⟨239, true, (7572/15625)⟩, ⟨237, true, (68951/200000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 74, [70, 3, 6, 64, 46], ⟨389, true, (25789/200000)⟩⟩, ⟨.polynomial 4, [66, 60, 4, 63, 40], ⟨346, true, (162451/1000000)⟩⟩, ⟨.polynomial 5, [65, 61, 4, 64, 41], ⟨356, true, (78359/500000)⟩⟩, ⟨.polynomial 51, [32, 69, 79, 11, 52], ⟨245, true, (198627/1000000)⟩⟩, ⟨.polynomial 7, [82, 69, 14, 30, 48], ⟨13, true, (28251/125000)⟩⟩, ⟨.polynomial 53, [0, 58, 15, 33, 46], ⟨17, true, (19621/125000)⟩⟩, ⟨.polynomial 11, [71, 58, 7, 63, 46], ⟨149, true, (16471/125000)⟩⟩, ⟨.polynomial 75, [23, 67, 78, 4, 16], ⟨36, true, (118153/1000000)⟩⟩]
def state54 : List Endpoint := [⟨36, true, (118153/1000000)⟩, ⟨149, true, (16471/125000)⟩, ⟨17, true, (19621/125000)⟩, ⟨13, true, (28251/125000)⟩, ⟨245, true, (198627/1000000)⟩, ⟨356, true, (78359/500000)⟩, ⟨346, true, (162451/1000000)⟩, ⟨389, true, (25789/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 76, [68, 35, 7, 24, 67, 81, 57], ⟨689, true, (71399/500000)⟩⟩, ⟨.polynomial 16, [71, 44, 70, 78, 37, 77, 55], ⟨167, true, (482/3125)⟩⟩, ⟨.polynomial 54, [39, 38, 77, 5, 84, 36, 50], ⟨27, true, (223803/1000000)⟩⟩, ⟨.polynomial 55, [27, 12, 11, 6, 38, 73, 51], ⟨69, true, (27261/100000)⟩⟩, ⟨.polynomial 56, [8, 74, 35, 38, 80, 75, 53], ⟨256, true, (76087/500000)⟩⟩, ⟨.polynomial 57, [9, 41, 69, 39, 80, 78, 53], ⟨247, true, (4801/25000)⟩⟩, ⟨.polynomial 77, [82, 42, 29, 40, 0, 76, 55], ⟨267, true, (29377/250000)⟩⟩, ⟨.polynomial 58, [2, 16, 15, 41, 19, 77, 55], ⟨269, true, (257997/1000000)⟩⟩]
def state55 : List Endpoint := [⟨269, true, (257997/1000000)⟩, ⟨267, true, (29377/250000)⟩, ⟨247, true, (4801/25000)⟩, ⟨256, true, (76087/500000)⟩, ⟨69, true, (27261/100000)⟩, ⟨27, true, (223803/1000000)⟩, ⟨167, true, (482/3125)⟩, ⟨689, true, (71399/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 22, [24, 69, 83, 81, 23, 73, 60], ⟨357, true, (84619/500000)⟩⟩, ⟨.polynomial 24, [96, 40, 94, 85, 46, 15, 62], ⟨46, true, (94903/500000)⟩⟩, ⟨.polynomial 59, [70, 29, 19, 74, 20, 71, 58], ⟨479, true, (109461/1000000)⟩⟩, ⟨.polynomial 60, [98, 40, 27, 90, 48, 79, 68], ⟨268, true, (111567/1000000)⟩⟩, ⟨.polynomial 62, [28, 44, 25, 78, 46, 32, 60], ⟨279, true, (8581/50000)⟩⟩, ⟨.polynomial 26, [10, 95, 88], ⟨25, true, (409803/1000000)⟩⟩, ⟨.polynomial 71, [71, 96, 5], ⟨37, false, (614257/1000000)⟩⟩, ⟨.polynomial 27, [15, 41, 84], ⟨37, true, (93909/250000)⟩⟩]
def state56 : List Endpoint := [⟨37, true, (93909/250000)⟩, ⟨37, false, (614257/1000000)⟩, ⟨25, true, (409803/1000000)⟩, ⟨279, true, (8581/50000)⟩, ⟨268, true, (111567/1000000)⟩, ⟨479, true, (109461/1000000)⟩, ⟨46, true, (94903/500000)⟩, ⟨357, true, (84619/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 28, [99, 18, 77], ⟨14, true, (42871/125000)⟩⟩, ⟨.polynomial 29, [7, 96, 47], ⟨48, true, (445461/1000000)⟩⟩, ⟨.polynomial 30, [45, 94, 24], ⟨234, true, (194987/500000)⟩⟩, ⟨.polynomial 63, [46, 11, 86], ⟨239, true, (6069/12500)⟩⟩, ⟨.polynomial 64, [96, 8, 50], ⟨248, true, (183611/500000)⟩⟩, ⟨.polynomial 33, [16, 9, 50], ⟨258, true, (231783/500000)⟩⟩, ⟨.polynomial 34, [41, 88, 11], ⟨349, true, (215377/500000)⟩⟩, ⟨.polynomial 35, [14, 89, 43], ⟨359, true, (195501/500000)⟩⟩]
def state57 : List Endpoint := [⟨359, true, (195501/500000)⟩, ⟨349, true, (215377/500000)⟩, ⟨258, true, (231783/500000)⟩, ⟨248, true, (183611/500000)⟩, ⟨239, true, (6069/12500)⟩, ⟨234, true, (194987/500000)⟩, ⟨48, true, (445461/1000000)⟩, ⟨14, true, (42871/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 36, [94, 93, 22], ⟨137, true, (4253/12500)⟩⟩, ⟨.polynomial 38, [86, 48, 23], ⟨146, true, (384577/1000000)⟩⟩, ⟨.polynomial 66, [34, 54], ⟨59, true, (2184/15625)⟩⟩, ⟨.polynomial 39, [8], ⟨123, true, (194987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [86, 103, 110, 25, 10, 7, 91], ⟨478, true, (44831/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [87, 104, 111, 26, 110, 7], ⟨578, true, (39863/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 35, 54, 30, 110, 39, 90], ⟨169, true, (227671/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 22, 113, 15, 111, 40, 91], ⟨179, true, (25381/200000)⟩⟩]
def state58 : List Endpoint := [⟨179, true, (25381/200000)⟩, ⟨169, true, (227671/1000000)⟩, ⟨578, true, (39863/250000)⟩, ⟨478, true, (44831/250000)⟩, ⟨123, true, (194987/500000)⟩, ⟨59, true, (2184/15625)⟩, ⟨146, true, (384577/1000000)⟩, ⟨137, true, (4253/12500)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨179, true, (25381/200000)⟩, ⟨169, true, (227671/1000000)⟩, ⟨578, true, (39863/250000)⟩, ⟨478, true, (44831/250000)⟩, ⟨123, true, (194987/500000)⟩, ⟨59, true, (2184/15625)⟩, ⟨146, true, (384577/1000000)⟩, ⟨137, true, (4253/12500)⟩, ⟨359, true, (195501/500000)⟩, ⟨349, true, (215377/500000)⟩, ⟨239, true, (6069/12500)⟩, ⟨48, true, (445461/1000000)⟩, ⟨14, true, (42871/125000)⟩, ⟨37, true, (93909/250000)⟩, ⟨37, false, (614257/1000000)⟩, ⟨25, true, (409803/1000000)⟩, ⟨279, true, (8581/50000)⟩, ⟨268, true, (111567/1000000)⟩, ⟨479, true, (109461/1000000)⟩, ⟨357, true, (84619/500000)⟩, ⟨269, true, (257997/1000000)⟩, ⟨267, true, (29377/250000)⟩, ⟨247, true, (4801/25000)⟩, ⟨256, true, (76087/500000)⟩, ⟨69, true, (27261/100000)⟩, ⟨27, true, (223803/1000000)⟩, ⟨167, true, (482/3125)⟩, ⟨689, true, (71399/500000)⟩, ⟨36, true, (118153/1000000)⟩, ⟨149, true, (16471/125000)⟩, ⟨13, true, (28251/125000)⟩, ⟨346, true, (162451/1000000)⟩, ⟨569, true, (325477/1000000)⟩, ⟨347, true, (228293/1000000)⟩, ⟨157, true, (60777/500000)⟩, ⟨127, true, (129867/500000)⟩, ⟨56, true, (369389/1000000)⟩, ⟨67, true, (164483/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (609807/1000000)⟩, ⟨139, false, (80789238244651/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51853682441/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (169461908850289/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 38, 40, 51, 53, 54, 56, 58, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [14, 63, 37, 28, 78, 68, 58], ⟨456, true, (129329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [15, 64, 38, 29, 12, 67, 4], ⟨468, true, (162967/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [16, 65, 39, 30, 77, 40, 4], ⟨568, true, (199919/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [53, 0, 76, 39, 53], ⟨56, false, (72947/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [53, 31, 28, 77, 85, 76, 14], ⟨236, true, (16831/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [53, 36, 75, 0, 30, 18, 82], ⟨67, true, (82511/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [54, 37, 76, 1, 75, 25, 64], ⟨567, true, (51871/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [52, 5, 24, 77, 22, 85, 82], ⟨56, true, (23111/62500)⟩⟩]
def state59 : List Endpoint := [⟨56, true, (23111/62500)⟩, ⟨567, true, (51871/500000)⟩, ⟨67, true, (82511/500000)⟩, ⟨236, true, (16831/125000)⟩, ⟨56, false, (72947/125000)⟩, ⟨568, true, (199919/1000000)⟩, ⟨468, true, (162967/1000000)⟩, ⟨456, true, (129329/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [52, 42, 43, 77, 78, 7, 14], ⟨467, true, (13741/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [52, 64, 16, 42, 39, 21], ⟨17, true, (78557/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [53, 65, 17, 43, 14, 81], ⟨127, true, (129943/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [54, 66, 18, 44, 76, 70], ⟨157, true, (121579/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [53, 13, 73, 76, 79, 21], ⟨346, true, (162491/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [54, 14, 74, 77, 78, 21], ⟨356, true, (39187/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [55, 15, 75, 78, 57, 43], ⟨146, false, (604207/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 41, 6, 70, 71, 69, 47], ⟨579, true, (128783/1000000)⟩⟩]
def state60 : List Endpoint := [⟨579, true, (128783/1000000)⟩, ⟨146, false, (604207/1000000)⟩, ⟨356, true, (39187/250000)⟩, ⟨346, true, (162491/1000000)⟩, ⟨157, true, (121579/1000000)⟩, ⟨127, true, (129943/500000)⟩, ⟨17, true, (78557/500000)⟩, ⟨467, true, (13741/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [56, 42, 9, 4, 84, 83, 3], ⟨347, true, (57083/250000)⟩⟩, ⟨.polynomial 42, [94, 7, 72], ⟨14, true, (171557/500000)⟩⟩, ⟨.polynomial 72, [68, 10, 91], ⟨568, false, (413719/1000000)⟩⟩, ⟨.polynomial 43, [14, 42, 5], ⟨235, true, (44357/100000)⟩⟩, ⟨.polynomial 44, [15, 41, 83], ⟨237, true, (86289/250000)⟩⟩, ⟨.polynomial 73, [16, 41, 82], ⟨239, true, (97129/200000)⟩⟩, ⟨.polynomial 45, [91, 11, 10], ⟨125, true, (94893/200000)⟩⟩, ⟨.polynomial 46, [92, 39, 7], ⟨259, true, (393403/1000000)⟩⟩]
def state61 : List Endpoint := [⟨259, true, (393403/1000000)⟩, ⟨125, true, (94893/200000)⟩, ⟨239, true, (97129/200000)⟩, ⟨237, true, (86289/250000)⟩, ⟨235, true, (44357/100000)⟩, ⟨568, false, (413719/1000000)⟩, ⟨14, true, (171557/500000)⟩, ⟨347, true, (57083/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨259, true, (393403/1000000)⟩, ⟨125, true, (94893/200000)⟩, ⟨239, true, (97129/200000)⟩, ⟨237, true, (86289/250000)⟩, ⟨235, true, (44357/100000)⟩, ⟨568, false, (413719/1000000)⟩, ⟨14, true, (171557/500000)⟩, ⟨347, true, (57083/250000)⟩, ⟨579, true, (128783/1000000)⟩, ⟨157, true, (121579/1000000)⟩, ⟨127, true, (129943/500000)⟩, ⟨467, true, (13741/100000)⟩, ⟨56, true, (23111/62500)⟩, ⟨567, true, (51871/500000)⟩, ⟨67, true, (82511/500000)⟩, ⟨236, true, (16831/125000)⟩, ⟨56, false, (72947/125000)⟩, ⟨568, true, (199919/1000000)⟩, ⟨468, true, (162967/1000000)⟩, ⟨456, true, (129329/1000000)⟩, ⟨179, true, (25381/200000)⟩, ⟨169, true, (227671/1000000)⟩, ⟨123, true, (194987/500000)⟩, ⟨59, true, (2184/15625)⟩, ⟨137, true, (4253/12500)⟩, ⟨25, true, (409803/1000000)⟩, ⟨479, true, (109461/1000000)⟩, ⟨357, true, (84619/500000)⟩, ⟨247, true, (4801/25000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (609807/1000000)⟩, ⟨139, false, (80789238244651/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51853682441/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (169461908850289/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 31, 39, 42, 43, 46, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 47, [7, 51, 26], ⟨349, true, (430793/1000000)⟩⟩, ⟨.polynomial 48, [28, 52, 9], ⟨359, true, (391021/1000000)⟩⟩, ⟨.polynomial 49, [57, 54, 23], ⟨139, true, (413671/1000000)⟩⟩, ⟨.polynomial 50, [16, 11, 47], ⟨569, true, (13021/40000)⟩⟩, ⟨.polynomial 74, [67, 3, 6, 61, 43], ⟨389, true, (8071/62500)⟩⟩, ⟨.polynomial 4, [63, 57, 4, 60, 37], ⟨346, true, (162497/1000000)⟩⟩, ⟨.polynomial 5, [62, 58, 4, 61, 38], ⟨356, true, (156751/1000000)⟩⟩, ⟨.polynomial 51, [32, 66, 76, 11, 49], ⟨245, true, (198939/1000000)⟩⟩]
def state62 : List Endpoint := [⟨245, true, (198939/1000000)⟩, ⟨356, true, (156751/1000000)⟩, ⟨346, true, (162497/1000000)⟩, ⟨389, true, (8071/62500)⟩, ⟨569, true, (13021/40000)⟩, ⟨139, true, (413671/1000000)⟩, ⟨359, true, (391021/1000000)⟩, ⟨349, true, (430793/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 7, [79, 66, 14, 30, 45], ⟨13, true, (28287/125000)⟩⟩, ⟨.polynomial 53, [0, 55, 15, 33, 43], ⟨17, true, (78601/500000)⟩⟩, ⟨.polynomial 11, [68, 55, 7, 60, 43], ⟨149, true, (65963/500000)⟩⟩, ⟨.polynomial 75, [23, 64, 75, 4, 16], ⟨36, true, (59179/500000)⟩⟩, ⟨.polynomial 76, [65, 35, 7, 24, 64, 78, 54], ⟨689, true, (142947/1000000)⟩⟩, ⟨.polynomial 16, [68, 41, 67, 75, 37, 74, 52], ⟨167, true, (154323/1000000)⟩⟩, ⟨.polynomial 54, [39, 38, 74, 5, 81, 36, 47], ⟨27, true, (224467/1000000)⟩⟩, ⟨.polynomial 55, [27, 12, 11, 6, 38, 70, 48], ⟨69, true, (54679/200000)⟩⟩]
def state63 : List Endpoint := [⟨69, true, (54679/200000)⟩, ⟨27, true, (224467/1000000)⟩, ⟨167, true, (154323/1000000)⟩, ⟨689, true, (142947/1000000)⟩, ⟨36, true, (59179/500000)⟩, ⟨149, true, (65963/500000)⟩, ⟨17, true, (78601/500000)⟩, ⟨13, true, (28287/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 56, [8, 71, 35, 38, 77, 72, 50], ⟨256, true, (76143/500000)⟩⟩, ⟨.polynomial 57, [9, 41, 66, 39, 77, 75, 50], ⟨247, true, (192239/1000000)⟩⟩, ⟨.polynomial 77, [79, 42, 29, 40, 0, 73, 52], ⟨267, true, (23527/200000)⟩⟩, ⟨.polynomial 58, [2, 16, 15, 41, 19, 74, 52], ⟨269, true, (258449/1000000)⟩⟩, ⟨.polynomial 22, [24, 66, 80, 78, 23, 70, 57], ⟨357, true, (21167/125000)⟩⟩, ⟨.polynomial 24, [93, 40, 91, 82, 46, 15, 59], ⟨46, true, (47531/250000)⟩⟩, ⟨.polynomial 59, [67, 29, 19, 71, 20, 68, 55], ⟨479, true, (13701/125000)⟩⟩, ⟨.polynomial 60, [95, 40, 27, 87, 48, 76, 65], ⟨268, true, (111759/1000000)⟩⟩]
def state64 : List Endpoint := [⟨268, true, (111759/1000000)⟩, ⟨479, true, (13701/125000)⟩, ⟨46, true, (47531/250000)⟩, ⟨357, true, (21167/125000)⟩, ⟨269, true, (258449/1000000)⟩, ⟨267, true, (23527/200000)⟩, ⟨247, true, (192239/1000000)⟩, ⟨256, true, (76143/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 62, [28, 44, 25, 75, 46, 32, 57], ⟨279, true, (21483/125000)⟩⟩, ⟨.polynomial 26, [10, 92, 85], ⟨25, true, (410467/1000000)⟩⟩, ⟨.polynomial 71, [68, 93, 5], ⟨37, false, (614159/1000000)⟩⟩, ⟨.polynomial 27, [15, 41, 81], ⟨37, true, (18819/50000)⟩⟩, ⟨.polynomial 28, [96, 18, 74], ⟨14, true, (171601/500000)⟩⟩, ⟨.polynomial 29, [7, 93, 47], ⟨48, true, (446091/1000000)⟩⟩, ⟨.polynomial 30, [45, 91, 24], ⟨234, true, (78029/200000)⟩⟩, ⟨.polynomial 63, [46, 11, 83], ⟨239, true, (486097/1000000)⟩⟩]
def state65 : List Endpoint := [⟨239, true, (486097/1000000)⟩, ⟨234, true, (78029/200000)⟩, ⟨48, true, (446091/1000000)⟩, ⟨14, true, (171601/500000)⟩, ⟨37, true, (18819/50000)⟩, ⟨37, false, (614159/1000000)⟩, ⟨25, true, (410467/1000000)⟩, ⟨279, true, (21483/125000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 64, [93, 8, 50], ⟨248, true, (183863/500000)⟩⟩, ⟨.polynomial 33, [16, 9, 50], ⟨258, true, (115991/250000)⟩⟩, ⟨.polynomial 34, [41, 85, 11], ⟨349, true, (21547/50000)⟩⟩, ⟨.polynomial 35, [14, 86, 43], ⟨359, true, (391119/1000000)⟩⟩, ⟨.polynomial 36, [91, 90, 22], ⟨137, true, (340323/1000000)⟩⟩, ⟨.polynomial 38, [83, 48, 23], ⟨146, true, (384733/1000000)⟩⟩, ⟨.polynomial 66, [34, 54], ⟨59, true, (139827/1000000)⟩⟩, ⟨.polynomial 39, [8], ⟨123, true, (78029/200000)⟩⟩]
def state66 : List Endpoint := [⟨123, true, (78029/200000)⟩, ⟨59, true, (139827/1000000)⟩, ⟨146, true, (384733/1000000)⟩, ⟨137, true, (340323/1000000)⟩, ⟨359, true, (391119/1000000)⟩, ⟨349, true, (21547/50000)⟩, ⟨258, true, (115991/250000)⟩, ⟨248, true, (183863/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [83, 100, 107, 25, 10, 7, 88], ⟨478, true, (4487/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [84, 101, 108, 26, 107, 7], ⟨578, true, (79753/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 35, 54, 30, 107, 39, 87], ⟨169, true, (57071/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [85, 22, 110, 15, 108, 40, 88], ⟨179, true, (7939/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [17, 98, 58, 32, 113, 103, 93], ⟨456, true, (64681/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [18, 99, 59, 33, 15, 102, 4], ⟨468, true, (163133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [19, 100, 60, 34, 112, 75, 4], ⟨568, true, (99983/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [87, 34, 31, 111, 119, 110, 15], ⟨236, true, (134709/1000000)⟩⟩]
def state67 : List Endpoint := [⟨236, true, (134709/1000000)⟩, ⟨568, true, (99983/500000)⟩, ⟨468, true, (163133/1000000)⟩, ⟨456, true, (64681/500000)⟩, ⟨179, true, (7939/62500)⟩, ⟨169, true, (57071/250000)⟩, ⟨578, true, (79753/500000)⟩, ⟨478, true, (4487/25000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨236, true, (134709/1000000)⟩, ⟨568, true, (99983/500000)⟩, ⟨468, true, (163133/1000000)⟩, ⟨456, true, (64681/500000)⟩, ⟨179, true, (7939/62500)⟩, ⟨169, true, (57071/250000)⟩, ⟨123, true, (78029/200000)⟩, ⟨59, true, (139827/1000000)⟩, ⟨146, true, (384733/1000000)⟩, ⟨137, true, (340323/1000000)⟩, ⟨359, true, (391119/1000000)⟩, ⟨349, true, (21547/50000)⟩, ⟨14, true, (171601/500000)⟩, ⟨37, true, (18819/50000)⟩, ⟨25, true, (410467/1000000)⟩, ⟨279, true, (21483/125000)⟩, ⟨268, true, (111759/1000000)⟩, ⟨479, true, (13701/125000)⟩, ⟨357, true, (21167/125000)⟩, ⟨269, true, (258449/1000000)⟩, ⟨267, true, (23527/200000)⟩, ⟨247, true, (192239/1000000)⟩, ⟨256, true, (76143/500000)⟩, ⟨27, true, (224467/1000000)⟩, ⟨167, true, (154323/1000000)⟩, ⟨149, true, (65963/500000)⟩, ⟨13, true, (28287/125000)⟩, ⟨346, true, (162497/1000000)⟩, ⟨569, true, (13021/40000)⟩, ⟨347, true, (57083/250000)⟩, ⟨157, true, (121579/1000000)⟩, ⟨127, true, (129943/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (609807/1000000)⟩, ⟨139, false, (80789238244651/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51853682441/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (169461908850289/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 19, 20, 22, 23, 24, 25, 27, 28, 29, 30, 31, 33, 34, 37, 39, 42, 44, 55, 57, 58, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [42, 27, 64, 0, 23, 13, 71], ⟨67, true, (1653/10000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 28, 65, 1, 64, 19, 53], ⟨567, true, (25939/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [41, 4, 18, 66, 16, 74, 71], ⟨56, true, (369973/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [41, 33, 34, 66, 67, 6, 11], ⟨467, true, (27489/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [41, 53, 13, 33, 30, 16], ⟨17, true, (39317/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [42, 54, 14, 34, 11, 70], ⟨127, true, (129979/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [43, 55, 15, 35, 65, 59], ⟨157, true, (121591/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [42, 12, 62, 65, 68, 18], ⟨346, true, (81259/500000)⟩⟩]
def state68 : List Endpoint := [⟨346, true, (81259/500000)⟩, ⟨157, true, (121591/1000000)⟩, ⟨127, true, (129979/500000)⟩, ⟨17, true, (39317/250000)⟩, ⟨467, true, (27489/200000)⟩, ⟨56, true, (369973/1000000)⟩, ⟨567, true, (25939/250000)⟩, ⟨67, true, (1653/10000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [43, 13, 63, 66, 67, 18], ⟨356, true, (31353/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [44, 14, 64, 67, 46, 34], ⟨146, false, (75523/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 34, 6, 59, 60, 58, 38], ⟨579, true, (128791/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [45, 35, 9, 4, 73, 72, 3], ⟨347, true, (228351/1000000)⟩⟩, ⟨.polynomial 42, [83, 7, 61], ⟨14, true, (85817/250000)⟩⟩, ⟨.polynomial 72, [57, 10, 80], ⟨568, false, (206761/500000)⟩⟩, ⟨.polynomial 43, [14, 36, 5], ⟨235, true, (5547/12500)⟩⟩, ⟨.polynomial 44, [15, 35, 72], ⟨237, true, (5396/15625)⟩⟩]
def state69 : List Endpoint := [⟨237, true, (5396/15625)⟩, ⟨235, true, (5547/12500)⟩, ⟨568, false, (206761/500000)⟩, ⟨14, true, (85817/250000)⟩, ⟨347, true, (228351/1000000)⟩, ⟨579, true, (128791/1000000)⟩, ⟨146, false, (75523/125000)⟩, ⟨356, true, (31353/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 73, [16, 35, 71], ⟨239, true, (243079/500000)⟩⟩, ⟨.polynomial 45, [80, 11, 10], ⟨125, true, (474549/1000000)⟩⟩, ⟨.polynomial 46, [81, 33, 7], ⟨259, true, (78731/200000)⟩⟩, ⟨.polynomial 47, [7, 73, 36], ⟨349, true, (430959/1000000)⟩⟩, ⟨.polynomial 48, [38, 74, 9], ⟨359, true, (391127/1000000)⟩⟩, ⟨.polynomial 49, [79, 76, 26], ⟨139, true, (103571/250000)⟩⟩, ⟨.polynomial 50, [20, 11, 69], ⟨569, true, (325547/1000000)⟩⟩, ⟨.polynomial 74, [89, 3, 6, 83, 65], ⟨389, true, (8077/62500)⟩⟩]
def state70 : List Endpoint := [⟨389, true, (8077/62500)⟩, ⟨569, true, (325547/1000000)⟩, ⟨139, true, (103571/250000)⟩, ⟨359, true, (391127/1000000)⟩, ⟨349, true, (430959/1000000)⟩, ⟨259, true, (78731/200000)⟩, ⟨125, true, (474549/1000000)⟩, ⟨239, true, (243079/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 4, [85, 79, 4, 82, 59], ⟨346, true, (162521/1000000)⟩⟩, ⟨.polynomial 5, [84, 80, 4, 83, 60], ⟨356, true, (78383/500000)⟩⟩, ⟨.polynomial 51, [40, 88, 98, 11, 71], ⟨245, true, (199093/1000000)⟩⟩, ⟨.polynomial 7, [101, 88, 14, 33, 67], ⟨13, true, (226431/1000000)⟩⟩, ⟨.polynomial 53, [0, 77, 15, 37, 65], ⟨17, true, (39327/250000)⟩⟩, ⟨.polynomial 11, [90, 77, 7, 82, 65], ⟨149, true, (33003/250000)⟩⟩, ⟨.polynomial 75, [27, 86, 97, 4, 16], ⟨36, true, (59231/500000)⟩⟩, ⟨.polynomial 76, [87, 38, 7, 28, 86, 100, 76], ⟨689, true, (71511/500000)⟩⟩]
def state71 : List Endpoint := [⟨689, true, (71511/500000)⟩, ⟨36, true, (59231/500000)⟩, ⟨149, true, (33003/250000)⟩, ⟨17, true, (39327/250000)⟩, ⟨13, true, (226431/1000000)⟩, ⟨245, true, (199093/1000000)⟩, ⟨356, true, (78383/500000)⟩, ⟨346, true, (162521/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨689, true, (71511/500000)⟩, ⟨36, true, (59231/500000)⟩, ⟨149, true, (33003/250000)⟩, ⟨17, true, (39327/250000)⟩, ⟨13, true, (226431/1000000)⟩, ⟨245, true, (199093/1000000)⟩, ⟨356, true, (78383/500000)⟩, ⟨346, true, (162521/1000000)⟩, ⟨569, true, (325547/1000000)⟩, ⟨139, true, (103571/250000)⟩, ⟨359, true, (391127/1000000)⟩, ⟨259, true, (78731/200000)⟩, ⟨125, true, (474549/1000000)⟩, ⟨237, true, (5396/15625)⟩, ⟨235, true, (5547/12500)⟩, ⟨347, true, (228351/1000000)⟩, ⟨579, true, (128791/1000000)⟩, ⟨157, true, (121591/1000000)⟩, ⟨127, true, (129979/500000)⟩, ⟨467, true, (27489/200000)⟩, ⟨56, true, (369973/1000000)⟩, ⟨67, true, (1653/10000)⟩, ⟨236, true, (134709/1000000)⟩, ⟨568, true, (99983/500000)⟩, ⟨468, true, (163133/1000000)⟩, ⟨456, true, (64681/500000)⟩, ⟨179, true, (7939/62500)⟩, ⟨123, true, (78029/200000)⟩, ⟨59, true, (139827/1000000)⟩, ⟨137, true, (340323/1000000)⟩, ⟨25, true, (410467/1000000)⟩, ⟨247, true, (192239/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (609807/1000000)⟩, ⟨139, false, (80789238244651/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51853682441/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (169461908850289/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 16, 17, 20, 21, 25, 26, 28, 29, 31, 32, 33, 34, 35, 36, 38, 39, 41, 46, 53, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 16, [56, 31, 55, 63, 29, 62, 41], ⟨167, true, (154363/1000000)⟩⟩, ⟨.polynomial 54, [31, 30, 62, 5, 69, 28, 37], ⟨27, true, (56199/250000)⟩⟩, ⟨.polynomial 55, [22, 11, 10, 6, 30, 58, 38], ⟨69, true, (17113/62500)⟩⟩, ⟨.polynomial 56, [8, 59, 28, 30, 65, 60, 40], ⟨256, true, (76171/500000)⟩⟩, ⟨.polynomial 57, [9, 33, 54, 31, 65, 63, 40], ⟨247, true, (12021/62500)⟩⟩, ⟨.polynomial 58, [1, 14, 13, 32, 16, 61, 41], ⟨269, true, (129341/500000)⟩⟩, ⟨.polynomial 22, [20, 53, 67, 65, 19, 57, 45], ⟨357, true, (169383/1000000)⟩⟩, ⟨.polynomial 24, [80, 32, 78, 69, 37, 14, 47], ⟨46, true, (47571/250000)⟩⟩]
def state72 : List Endpoint := [⟨46, true, (47571/250000)⟩, ⟨357, true, (169383/1000000)⟩, ⟨269, true, (129341/500000)⟩, ⟨247, true, (12021/62500)⟩, ⟨256, true, (76171/500000)⟩, ⟨69, true, (17113/62500)⟩, ⟨27, true, (56199/250000)⟩, ⟨167, true, (154363/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 59, [54, 23, 17, 58, 18, 55, 44], ⟨479, true, (54843/500000)⟩⟩, ⟨.polynomial 60, [82, 32, 23, 74, 39, 63, 52], ⟨268, true, (55927/500000)⟩⟩, ⟨.polynomial 62, [24, 36, 22, 62, 37, 26, 46], ⟨279, true, (17199/100000)⟩⟩, ⟨.polynomial 26, [9, 79, 72], ⟨25, true, (102699/250000)⟩⟩, ⟨.polynomial 71, [55, 80, 5], ⟨37, false, (19191/31250)⟩⟩, ⟨.polynomial 27, [14, 34, 68], ⟨37, true, (188381/500000)⟩⟩, ⟨.polynomial 28, [83, 17, 61], ⟨14, true, (85827/250000)⟩⟩, ⟨.polynomial 29, [7, 80, 39], ⟨48, true, (446417/1000000)⟩⟩]
def state73 : List Endpoint := [⟨48, true, (446417/1000000)⟩, ⟨14, true, (85827/250000)⟩, ⟨37, true, (188381/500000)⟩, ⟨37, false, (19191/31250)⟩, ⟨25, true, (102699/250000)⟩, ⟨279, true, (17199/100000)⟩, ⟨268, true, (55927/500000)⟩, ⟨479, true, (54843/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 30, [38, 78, 23], ⟨234, true, (39023/100000)⟩⟩, ⟨.polynomial 63, [39, 11, 70], ⟨239, true, (486391/1000000)⟩⟩, ⟨.polynomial 64, [80, 8, 42], ⟨248, true, (367987/1000000)⟩⟩, ⟨.polynomial 34, [34, 71, 10], ⟨349, true, (431037/1000000)⟩⟩, ⟨.polynomial 35, [13, 72, 36], ⟨359, true, (195587/500000)⟩⟩, ⟨.polynomial 36, [77, 76, 20], ⟨137, true, (340363/1000000)⟩⟩, ⟨.polynomial 38, [69, 41, 21], ⟨146, true, (48101/125000)⟩⟩, ⟨.polynomial 39, [6], ⟨123, true, (39023/100000)⟩⟩]
def state74 : List Endpoint := [⟨123, true, (39023/100000)⟩, ⟨146, true, (48101/125000)⟩, ⟨137, true, (340363/1000000)⟩, ⟨359, true, (195587/500000)⟩, ⟨349, true, (431037/1000000)⟩, ⟨248, true, (367987/1000000)⟩, ⟨239, true, (486391/1000000)⟩, ⟨234, true, (39023/100000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [68, 85, 92, 22, 8, 5, 73], ⟨478, true, (179561/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 31, 45, 26, 91, 34, 71], ⟨169, true, (45723/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 19, 94, 12, 92, 35, 72], ⟨179, true, (127089/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [14, 82, 48, 28, 97, 87, 77], ⟨456, true, (64689/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [15, 83, 49, 29, 12, 86, 3], ⟨468, true, (81609/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [71, 29, 26, 94, 102, 93, 11], ⟨236, true, (6737/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [71, 37, 92, 0, 28, 16, 99], ⟨67, true, (165439/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [72, 38, 93, 1, 92, 24, 81], ⟨567, true, (103763/1000000)⟩⟩]
def state75 : List Endpoint := [⟨567, true, (103763/1000000)⟩, ⟨67, true, (165439/1000000)⟩, ⟨236, true, (6737/50000)⟩, ⟨468, true, (81609/500000)⟩, ⟨456, true, (64689/500000)⟩, ⟨179, true, (127089/1000000)⟩, ⟨169, true, (45723/200000)⟩, ⟨478, true, (179561/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨567, true, (103763/1000000)⟩, ⟨67, true, (165439/1000000)⟩, ⟨236, true, (6737/50000)⟩, ⟨468, true, (81609/500000)⟩, ⟨456, true, (64689/500000)⟩, ⟨179, true, (127089/1000000)⟩, ⟨169, true, (45723/200000)⟩, ⟨123, true, (39023/100000)⟩, ⟨146, true, (48101/125000)⟩, ⟨137, true, (340363/1000000)⟩, ⟨359, true, (195587/500000)⟩, ⟨349, true, (431037/1000000)⟩, ⟨14, true, (85827/250000)⟩, ⟨25, true, (102699/250000)⟩, ⟨279, true, (17199/100000)⟩, ⟨479, true, (54843/500000)⟩, ⟨247, true, (12021/62500)⟩, ⟨256, true, (76171/500000)⟩, ⟨167, true, (154363/1000000)⟩, ⟨149, true, (33003/250000)⟩, ⟨13, true, (226431/1000000)⟩, ⟨569, true, (325547/1000000)⟩, ⟨347, true, (228351/1000000)⟩, ⟨157, true, (121591/1000000)⟩, ⟨127, true, (129979/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (609807/1000000)⟩, ⟨139, false, (80789238244651/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (51853682441/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 17, 20, 21, 23, 27, 28, 31, 34, 36, 40, 47, 49, 50, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 99, 101, 102, 103, 104, 105] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [31, 23, 24, 49, 50, 4, 8], ⟨467, true, (137461/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [31, 39, 10, 23, 21, 13], ⟨17, true, (157339/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [32, 40, 11, 24, 9, 53], ⟨127, true, (32499/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [33, 41, 12, 25, 48, 43], ⟨157, true, (30399/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [32, 10, 46, 48, 51, 15], ⟨346, true, (40633/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [33, 11, 47, 49, 50, 15], ⟨356, true, (156773/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [34, 12, 48, 50, 36, 25], ⟨146, false, (604171/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 25, 6, 45, 46, 44, 28], ⟨579, true, (25759/200000)⟩⟩]
def state76 : List Endpoint := [⟨579, true, (25759/200000)⟩, ⟨146, false, (604171/1000000)⟩, ⟨356, true, (156773/1000000)⟩, ⟨346, true, (40633/250000)⟩, ⟨157, true, (30399/250000)⟩, ⟨127, true, (32499/125000)⟩, ⟨17, true, (157339/1000000)⟩, ⟨467, true, (137461/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [35, 26, 8, 4, 56, 55, 3], ⟨347, true, (228361/1000000)⟩⟩, ⟨.polynomial 42, [63, 7, 47], ⟨14, true, (343339/1000000)⟩⟩, ⟨.polynomial 43, [12, 27, 4], ⟨235, true, (88771/200000)⟩⟩, ⟨.polynomial 45, [60, 8, 7], ⟨125, true, (118647/250000)⟩⟩, ⟨.polynomial 46, [61, 26, 4], ⟨259, true, (78757/200000)⟩⟩, ⟨.polynomial 47, [4, 54, 28], ⟨349, true, (431047/1000000)⟩⟩, ⟨.polynomial 49, [58, 56, 20], ⟨139, true, (82923/200000)⟩⟩, ⟨.polynomial 50, [15, 7, 51], ⟨569, true, (162779/500000)⟩⟩]
def state77 : List Endpoint := [⟨569, true, (162779/500000)⟩, ⟨139, true, (82923/200000)⟩, ⟨349, true, (431047/1000000)⟩, ⟨259, true, (78757/200000)⟩, ⟨125, true, (118647/250000)⟩, ⟨235, true, (88771/200000)⟩, ⟨14, true, (343339/1000000)⟩, ⟨347, true, (228361/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 4, [63, 58, 2, 60, 44], ⟨346, true, (162533/1000000)⟩⟩, ⟨.polynomial 51, [30, 65, 72, 6, 52], ⟨245, true, (199169/1000000)⟩⟩, ⟨.polynomial 7, [75, 65, 8, 25, 50], ⟨13, true, (3539/15625)⟩⟩, ⟨.polynomial 53, [0, 57, 9, 28, 49], ⟨17, true, (78679/500000)⟩⟩, ⟨.polynomial 16, [64, 36, 63, 71, 29, 70, 54], ⟨167, true, (77191/500000)⟩⟩, ⟨.polynomial 56, [3, 65, 25, 28, 71, 66, 51], ⟨256, true, (15237/100000)⟩⟩, ⟨.polynomial 58, [0, 7, 6, 29, 9, 66, 51], ⟨269, true, (258803/1000000)⟩⟩, ⟨.polynomial 24, [81, 27, 79, 73, 36, 6, 56], ⟨46, true, (47591/250000)⟩⟩]
def state78 : List Endpoint := [⟨46, true, (47591/250000)⟩, ⟨269, true, (258803/1000000)⟩, ⟨256, true, (15237/100000)⟩, ⟨167, true, (77191/500000)⟩, ⟨17, true, (78679/500000)⟩, ⟨13, true, (3539/15625)⟩, ⟨245, true, (199169/1000000)⟩, ⟨346, true, (162533/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨46, true, (47591/250000)⟩, ⟨269, true, (258803/1000000)⟩, ⟨167, true, (77191/500000)⟩, ⟨17, true, (78679/500000)⟩, ⟨346, true, (162533/1000000)⟩, ⟨569, true, (162779/500000)⟩, ⟨139, true, (82923/200000)⟩, ⟨125, true, (118647/250000)⟩, ⟨235, true, (88771/200000)⟩, ⟨347, true, (228361/1000000)⟩, ⟨579, true, (25759/200000)⟩, ⟨567, true, (103763/1000000)⟩, ⟨67, true, (165439/1000000)⟩, ⟨236, true, (6737/50000)⟩, ⟨468, true, (81609/500000)⟩, ⟨179, true, (127089/1000000)⟩, ⟨123, true, (39023/100000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (562901/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 3, 4, 7, 8, 9, 12, 13, 15, 16, 24, 25, 26, 27, 29, 31, 49, 50, 53, 54, 59, 62, 65, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 78] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 78, [17, 12, 33, 25, 18, 11, 21], ⟨678, true, (103671/1000000)⟩⟩, ⟨.polynomial 62, [9, 16, 8, 24, 17, 11, 20], ⟨279, true, (34411/200000)⟩⟩, ⟨.polynomial 28, [36, 5, 24], ⟨14, true, (171679/500000)⟩⟩, ⟨.polynomial 29, [3, 35, 17], ⟨48, true, (223291/500000)⟩⟩, ⟨.polynomial 79, [16, 36, 3], ⟨78, true, (36211/100000)⟩⟩, ⟨.polynomial 30, [18, 35, 9], ⟨234, true, (390273/1000000)⟩⟩, ⟨.polynomial 63, [19, 7, 30], ⟨239, true, (486543/1000000)⟩⟩, ⟨.polynomial 36, [33, 32, 9], ⟨137, true, (170191/500000)⟩⟩]
def state79 : List Endpoint := [⟨137, true, (170191/500000)⟩, ⟨239, true, (486543/1000000)⟩, ⟨234, true, (390273/1000000)⟩, ⟨78, true, (36211/100000)⟩, ⟨48, true, (223291/500000)⟩, ⟨14, true, (171679/500000)⟩, ⟨279, true, (34411/200000)⟩, ⟨678, true, (103671/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 39, [2], ⟨123, true, (390273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [29, 31, 1, 18, 0, 40], ⟨127, true, (260009/1000000)⟩⟩]
def state80 : List Endpoint := [⟨127, true, (260009/1000000)⟩, ⟨123, true, (390273/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-223291/500000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-171679/500000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-390273/1000000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-486543/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-82923/200000),[])]
def factor7 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-162779/500000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-34411/200000),[])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-36211/100000),[])]
def factor12 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-260009/1000000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[4]),(-1,[3])]
def factor15 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (223291/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((223291/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (171679/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((171679/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (390273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((390273/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (486543/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((486543/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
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
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (82923/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((82923/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (162779/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((162779/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (34411/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((34411/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (36211/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((36211/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (260009/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((260009/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(533137/1000000)), ((31/251),(6093/15625)), ((9532/15625),(220/251)), ((577347/1000000),(220/251)), ((577347/1000000),(220/251)), ((577347/1000000),(220/251)), ((89223/200000),(173383/250000)), ((43301/200000),(231961/500000)), ((309751/1000000),(169539/250000)), ((97123/200000),(156699/200000)), ((7711/10000),1), ((31/251),(429913/1000000)), ((31/251),(230487/500000)), ((746741/1000000),1)]

def box0 : Box := [((31/251),(533137/1000000)), ((31/251),(6093/15625)), ((9532/15625),(220/251)), ((570087/1000000),(220/251)), ((562901/1000000),(220/251)), ((562901/1000000),(220/251)), ((89223/200000),(706213/1000000)), ((43301/200000),(476603/1000000)), ((17721/62500),(689827/1000000)), ((481969/1000000),(156699/200000)), ((7711/10000),1), ((31/251),(429913/1000000)), ((31/251),(231501/500000)), ((182649/250000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(570087/1000000)⟩, ⟨0,11,false,(429913/1000000)⟩, ⟨1,0,false,(533137/1000000)⟩, ⟨2,1,false,(431229/1000000)⟩, ⟨2,2,true,(568771/1000000)⟩, ⟨3,1,false,(6093/15625)⟩, ⟨3,2,true,(9532/15625)⟩, ⟨4,10,true,(7711/10000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmpmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(533137/1000000)), ((31/251),(6093/15625)), ((9532/15625),(220/251)), ((577347/1000000),(220/251)), ((562901/1000000),(220/251)), ((562901/1000000),(220/251)), ((89223/200000),(173383/250000)), ((43301/200000),(476603/1000000)), ((309091/1000000),(169539/250000)), ((97123/200000),(156699/200000)), ((7711/10000),1), ((31/251),(429913/1000000)), ((31/251),(230487/500000)), ((73859/100000),1)]
def cutGroup1 : List Cut := [⟨5,3,true,(577347/1000000)⟩, ⟨6,13,true,(73859/100000)⟩, ⟨7,12,false,(230487/500000)⟩, ⟨8,8,true,(7389/25000)⟩, ⟨9,8,false,(169539/250000)⟩, ⟨10,6,false,(173383/250000)⟩, ⟨11,9,true,(97123/200000)⟩, ⟨12,8,true,(309091/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨13,5,true,(577347/1000000)⟩, ⟨14,4,true,(577347/1000000)⟩, ⟨6,13,true,(746741/1000000)⟩, ⟨15,7,false,(231961/500000)⟩, ⟨12,8,true,(309751/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hCPS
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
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
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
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
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  exact coordinate_bounds p hbox hs hstate80


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (3,6,9) false] ++ base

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
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (3,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((1992219279699/50200000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-30995229440637/251000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1303197203173/12550000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((1943532847/125000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((190605701/3150050000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-116852097321/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-93396192689/784375000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7648567471/125000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-56526432221/500000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-254923452117/125500000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((2329781638097/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((79892645475239/125500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (9,3,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨149, false, (422653/1000000)⟩, ⟨139, false, (79892645475239/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (803659633/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (803659633/984390625)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (154232037839341/251000000000000)⟩, ⟨37, false, (5215165717/7875125000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (2546652098509/3921875000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (41681840024761/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (1130002687/3150050000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨245, true, (180730992/984390625)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (1985496333/15625000000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (392551043151/980468750000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (422653/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((422653/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (79892645475239/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((79892645475239/125500000000000))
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
    cap_seed hs (3,4,9) true (803659633/984390625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((803659633/984390625))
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
    cap_seed hs (2,5,1) true (803659633/984390625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((803659633/984390625))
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
    cap_seed hs (0,4,5) true (154232037839341/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((154232037839341/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (5215165717/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((5215165717/7875125000))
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
    cap_seed hs (0,2,5) true (2546652098509/3921875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((2546652098509/3921875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (41681840024761/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-41681840024761/125500000000000))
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
    floor_seed hs (2,4,9) true (1130002687/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-1130002687/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (577347/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-577347/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (180730992/984390625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-180730992/984390625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,1) true (1985496333/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-1985496333/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,4) true (392551043151/980468750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-392551043151/980468750000))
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
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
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
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (-1,[137, 245]), (1,[347, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (1,[689, 35]), (-1,[389, 56]), (-1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    signed_clause hs C38.terms (by simpa [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 36, 24], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [70, 59, 68, 64, 12], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [76, 41, 71, 55, 10], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 3, [46, 35, 44, 40, 4], ⟨346, true, (74953/500000)⟩⟩, ⟨.polynomial 4, [44, 36, 42, 41, 5], ⟨356, true, (28429/200000)⟩⟩, ⟨.polynomial 5, [74, 51, 67, 62, 21], ⟨357, true, (69677/500000)⟩⟩, ⟨.polynomial 6, [78, 49, 71, 62, 13], ⟨13, true, (22817/200000)⟩⟩, ⟨.polynomial 7, [0, 28, 67, 47, 8], ⟨15, true, (29513/250000)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (29513/250000)⟩, ⟨13, true, (22817/200000)⟩, ⟨357, true, (69677/500000)⟩, ⟨356, true, (28429/200000)⟩, ⟨346, true, (74953/500000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨347, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 32, 58, 44, 12], ⟨127, true, (9863/50000)⟩⟩, ⟨.polynomial 9, [49, 33, 45, 38, 13], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 10, [53, 31, 45, 39, 12], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [79, 35, 75, 47, 10], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 12, [9, 38, 73, 54, 24], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 13, [3, 87, 49, 86, 7, 85, 15], ⟨27, true, (5779/50000)⟩⟩, ⟨.polynomial 14, [65, 82, 41, 88, 60, 84, 29], ⟨247, true, (11079/100000)⟩⟩, ⟨.polynomial 15, [52, 0, 49, 65, 51, 64, 24], ⟨167, true, (3407/25000)⟩⟩]
def state1 : List Endpoint := [⟨167, true, (3407/25000)⟩, ⟨247, true, (11079/100000)⟩, ⟨27, true, (5779/50000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (9863/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [53, 63, 48, 66, 51, 65, 25], ⟨169, true, (171217/1000000)⟩⟩, ⟨.polynomial 17, [60, 63, 41, 74, 53, 68, 22], ⟨347, true, (173581/1000000)⟩⟩, ⟨.polynomial 18, [84, 63, 44, 89, 79, 67, 30], ⟨256, true, (131659/1000000)⟩⟩, ⟨.polynomial 19, [89, 65, 63, 5, 85, 73, 34], ⟨247, true, (18447/125000)⟩⟩, ⟨.polynomial 20, [83, 51, 78, 14, 81, 54, 34], ⟨568, true, (39053/250000)⟩⟩, ⟨.polynomial 21, [78, 45, 67, 64, 75, 50, 28], ⟨357, true, (142553/1000000)⟩⟩, ⟨.polynomial 22, [76, 11, 52, 72, 74, 46, 26], ⟨279, true, (25363/200000)⟩⟩, ⟨.polynomial 23, [97, 51, 92, 72, 96, 19, 31], ⟨46, true, (19093/125000)⟩⟩]
def state2 : List Endpoint := [⟨46, true, (19093/125000)⟩, ⟨279, true, (25363/200000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨568, true, (39053/250000)⟩, ⟨247, true, (18447/125000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨347, true, (173581/1000000)⟩, ⟨169, true, (171217/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [68, 8, 53, 58, 67, 44, 26], ⟨467, true, (13243/125000)⟩⟩, ⟨.polynomial 25, [11, 87, 71], ⟨25, true, (15079/50000)⟩⟩, ⟨.polynomial 26, [24, 85, 60], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 27, [91, 15, 51], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 28, [4, 86, 51], ⟨48, true, (42343/125000)⟩⟩, ⟨.polynomial 29, [84, 78, 25], ⟨234, true, (167953/500000)⟩⟩, ⟨.polynomial 30, [85, 11, 25], ⟨235, true, (91701/250000)⟩⟩, ⟨.polynomial 31, [11, 8, 53], ⟨249, true, (367391/1000000)⟩⟩]
def state3 : List Endpoint := [⟨249, true, (367391/1000000)⟩, ⟨235, true, (91701/250000)⟩, ⟨234, true, (167953/500000)⟩, ⟨48, true, (42343/125000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨25, true, (15079/50000)⟩, ⟨467, true, (13243/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [13, 77, 11], ⟨258, true, (380871/1000000)⟩⟩, ⟨.polynomial 33, [15, 63, 55], ⟨349, true, (359581/1000000)⟩⟩, ⟨.polynomial 34, [12, 64, 52], ⟨359, true, (328553/1000000)⟩⟩, ⟨.polynomial 35, [72, 69, 19], ⟨137, true, (8057/25000)⟩⟩, ⟨.polynomial 36, [73, 68, 19], ⟨139, true, (357217/1000000)⟩⟩, ⟨.polynomial 37, [61, 12, 21], ⟨146, true, (41903/125000)⟩⟩, ⟨.polynomial 38, [8], ⟨123, true, (167953/500000)⟩⟩, ⟨.polynomial 39, [31], ⟨13, true, (29513/250000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (29513/250000)⟩, ⟨123, true, (167953/500000)⟩, ⟨146, true, (41903/125000)⟩, ⟨139, true, (357217/1000000)⟩, ⟨137, true, (8057/25000)⟩, ⟨359, true, (328553/1000000)⟩, ⟨349, true, (359581/1000000)⟩, ⟨258, true, (380871/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨13, true, (29513/250000)⟩, ⟨123, true, (167953/500000)⟩, ⟨146, true, (41903/125000)⟩, ⟨139, true, (357217/1000000)⟩, ⟨137, true, (8057/25000)⟩, ⟨359, true, (328553/1000000)⟩, ⟨349, true, (359581/1000000)⟩, ⟨258, true, (380871/1000000)⟩, ⟨249, true, (367391/1000000)⟩, ⟨235, true, (91701/250000)⟩, ⟨234, true, (167953/500000)⟩, ⟨48, true, (42343/125000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨25, true, (15079/50000)⟩, ⟨46, true, (19093/125000)⟩, ⟨279, true, (25363/200000)⟩, ⟨247, true, (18447/125000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨167, true, (3407/25000)⟩, ⟨27, true, (5779/50000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (9863/50000)⟩, ⟨15, true, (29513/250000)⟩, ⟨356, true, (28429/200000)⟩, ⟨346, true, (74953/500000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨149, false, (422653/1000000)⟩, ⟨139, false, (79892645475239/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (803659633/984390625)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (803659633/984390625)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (154232037839341/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (2546652098509/3921875000000)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨245, true, (180730992/984390625)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 24, 26, 27, 29, 30, 31, 32, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 59, 61, 62, 64, 65, 66, 67, 69, 70, 72, 73, 74, 77, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 98, 99, 100, 101, 102, 103, 104, 106, 109, 111, 112, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [45, 65, 75, 20, 82, 44], ⟨37, false, (61211/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [46, 66, 76, 21, 80, 10], ⟨357, true, (151929/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [47, 67, 77, 22, 13, 68, 54], ⟨478, true, (77417/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [48, 68, 78, 23, 77, 10], ⟨578, true, (19243/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [48, 30, 80, 33, 77, 7, 52], ⟨169, true, (177103/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [49, 3, 80, 18, 78, 8, 53], ⟨179, true, (60517/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [5, 64, 78, 35, 84, 69, 59], ⟨456, true, (62947/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [6, 65, 79, 36, 18, 68, 4], ⟨468, true, (28153/200000)⟩⟩]
def state5 : List Endpoint := [⟨468, true, (28153/200000)⟩, ⟨456, true, (62947/500000)⟩, ⟨179, true, (60517/500000)⟩, ⟨169, true, (177103/1000000)⟩, ⟨578, true, (19243/125000)⟩, ⟨478, true, (77417/500000)⟩, ⟨357, true, (151929/1000000)⟩, ⟨37, false, (61211/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [7, 66, 80, 37, 82, 29, 4], ⟨568, true, (197797/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [52, 62, 84, 86, 89, 76, 27], ⟨267, true, (98851/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [52, 2, 81, 25, 92, 20, 80], ⟨236, true, (123/1000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [52, 2, 82, 87, 52], ⟨56, false, (292849/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 39, 79, 1, 26, 91, 90], ⟨56, true, (171303/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [52, 40, 80, 2, 94, 13, 25], ⟨16, true, (16629/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [53, 41, 81, 3, 34, 27, 91], ⟨67, true, (6289/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [51, 7, 79, 82, 80, 68, 11], ⟨567, true, (101587/1000000)⟩⟩]
def state6 : List Endpoint := [⟨567, true, (101587/1000000)⟩, ⟨67, true, (6289/50000)⟩, ⟨16, true, (16629/125000)⟩, ⟨56, true, (171303/500000)⟩, ⟨56, false, (292849/500000)⟩, ⟨236, true, (123/1000)⟩, ⟨267, true, (98851/1000000)⟩, ⟨568, true, (197797/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [51, 39, 40, 81, 26, 79, 78], ⟨347, true, (217879/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [52, 40, 41, 82, 84, 10, 19], ⟨467, true, (6427/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [52, 68, 22, 1, 19, 86], ⟨127, true, (247927/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [53, 69, 23, 2, 79, 73], ⟨157, true, (14881/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [52, 0, 24, 18, 102, 34, 101], ⟨27, true, (169693/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [52, 16, 77, 80, 83, 27], ⟨346, true, (153917/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [53, 17, 78, 81, 82, 27], ⟨356, true, (18673/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [54, 18, 79, 82, 57, 45], ⟨146, false, (6039/10000)⟩⟩]
def state7 : List Endpoint := [⟨146, false, (6039/10000)⟩, ⟨356, true, (18673/125000)⟩, ⟨346, true, (153917/1000000)⟩, ⟨27, true, (169693/1000000)⟩, ⟨157, true, (14881/125000)⟩, ⟨127, true, (247927/1000000)⟩, ⟨467, true, (6427/50000)⟩, ⟨347, true, (217879/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,9, true⟩, [55, 19, 80, 83, 57, 54], ⟨469, false, (639613/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [56, 20, 81, 84, 57, 73], ⟨156, false, (121363/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 45, 8, 76, 77, 74, 73], ⟨579, true, (121643/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 73, 76, 9, 39, 13, 100], ⟨17, true, (127299/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 47, 12, 8, 91, 90, 6], ⟨347, true, (112489/500000)⟩⟩, ⟨.polynomial 40, [8, 104, 94], ⟨25, true, (355693/1000000)⟩⟩, ⟨.polynomial 41, [107, 2, 80], ⟨14, true, (313299/1000000)⟩⟩, ⟨.polynomial 42, [20, 49, 8], ⟨235, true, (404043/1000000)⟩⟩]
def state8 : List Endpoint := [⟨235, true, (404043/1000000)⟩, ⟨14, true, (313299/1000000)⟩, ⟨25, true, (355693/1000000)⟩, ⟨347, true, (112489/500000)⟩, ⟨17, true, (127299/1000000)⟩, ⟨579, true, (121643/1000000)⟩, ⟨156, false, (121363/200000)⟩, ⟨469, false, (639613/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨235, true, (404043/1000000)⟩, ⟨14, true, (313299/1000000)⟩, ⟨25, true, (355693/1000000)⟩, ⟨347, true, (112489/500000)⟩, ⟨579, true, (121643/1000000)⟩, ⟨156, false, (121363/200000)⟩, ⟨157, true, (14881/125000)⟩, ⟨127, true, (247927/1000000)⟩, ⟨467, true, (6427/50000)⟩, ⟨567, true, (101587/1000000)⟩, ⟨67, true, (6289/50000)⟩, ⟨56, true, (171303/500000)⟩, ⟨56, false, (292849/500000)⟩, ⟨236, true, (123/1000)⟩, ⟨267, true, (98851/1000000)⟩, ⟨568, true, (197797/1000000)⟩, ⟨468, true, (28153/200000)⟩, ⟨456, true, (62947/500000)⟩, ⟨179, true, (60517/500000)⟩, ⟨169, true, (177103/1000000)⟩, ⟨357, true, (151929/1000000)⟩, ⟨37, false, (61211/100000)⟩, ⟨123, true, (167953/500000)⟩, ⟨137, true, (8057/25000)⟩, ⟨249, true, (367391/1000000)⟩, ⟨279, true, (25363/200000)⟩, ⟨247, true, (18447/125000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨15, true, (29513/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨139, false, (79892645475239/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (803659633/984390625)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (2546652098509/3921875000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨245, true, (180730992/984390625)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 33, 36, 40, 48, 49, 53, 57, 60, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 99, 100, 101, 102, 103, 105, 106, 107, 109, 110, 111, 113, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [13, 14, 54], ⟨237, true, (314851/1000000)⟩⟩, ⟨.polynomial 44, [61, 8, 7], ⟨125, true, (18399/40000)⟩⟩, ⟨.polynomial 45, [62, 27, 6], ⟨259, true, (170729/500000)⟩⟩, ⟨.polynomial 46, [6, 54, 48], ⟨349, true, (205489/500000)⟩⟩, ⟨.polynomial 47, [24, 55, 8], ⟨359, true, (91643/250000)⟩⟩, ⟨.polynomial 48, [60, 57, 24], ⟨139, true, (363103/1000000)⟩⟩, ⟨.polynomial 49, [15, 10, 49], ⟨569, true, (31623/100000)⟩⟩, ⟨.polynomial 1, [78, 72, 36, 18, 46], ⟨36, true, (11163/100000)⟩⟩]
def state9 : List Endpoint := [⟨36, true, (11163/100000)⟩, ⟨569, true, (31623/100000)⟩, ⟨139, true, (363103/1000000)⟩, ⟨359, true, (91643/250000)⟩, ⟨349, true, (205489/500000)⟩, ⟨259, true, (170729/500000)⟩, ⟨125, true, (18399/40000)⟩, ⟨237, true, (314851/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 2, [81, 35, 79, 72, 44], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 3, [67, 61, 5, 64, 39], ⟨346, true, (80713/500000)⟩⟩, ⟨.polynomial 4, [66, 62, 5, 65, 40], ⟨356, true, (77469/500000)⟩⟩, ⟨.polynomial 50, [82, 55, 39, 6, 42], ⟨59, true, (1922/15625)⟩⟩, ⟨.polynomial 6, [84, 70, 13, 34, 47], ⟨13, true, (24213/125000)⟩⟩, ⟨.polynomial 51, [0, 59, 14, 36, 45], ⟨17, true, (543/4000)⟩⟩, ⟨.polynomial 10, [72, 58, 8, 64, 45], ⟨149, true, (124801/1000000)⟩⟩, ⟨.polynomial 12, [6, 63, 82, 72, 55], ⟨358, true, (97791/1000000)⟩⟩]
def state10 : List Endpoint := [⟨358, true, (97791/1000000)⟩, ⟨149, true, (124801/1000000)⟩, ⟨17, true, (543/4000)⟩, ⟨13, true, (24213/125000)⟩, ⟨59, true, (1922/15625)⟩, ⟨356, true, (77469/500000)⟩, ⟨346, true, (80713/500000)⟩, ⟨38, true, (97783/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 15, [71, 42, 70, 78, 39, 77, 53], ⟨167, true, (73781/500000)⟩⟩, ⟨.polynomial 16, [72, 41, 69, 79, 11, 78, 54], ⟨169, true, (184289/1000000)⟩⟩, ⟨.polynomial 52, [20, 41, 78, 5, 86, 40, 49], ⟨27, true, (186979/1000000)⟩⟩, ⟨.polynomial 53, [30, 13, 12, 6, 7, 74, 50], ⟨69, true, (56217/250000)⟩⟩, ⟨.polynomial 54, [83, 75, 37, 42, 81, 76, 52], ⟨256, true, (35341/250000)⟩⟩, ⟨.polynomial 55, [84, 44, 70, 43, 81, 79, 52], ⟨247, true, (11049/62500)⟩⟩, ⟨.polynomial 56, [1, 16, 15, 44, 19, 77, 53], ⟨269, true, (13499/62500)⟩⟩, ⟨.polynomial 21, [23, 69, 83, 81, 22, 73, 58], ⟨357, true, (20109/125000)⟩⟩]
def state11 : List Endpoint := [⟨357, true, (20109/125000)⟩, ⟨269, true, (13499/62500)⟩, ⟨247, true, (11049/62500)⟩, ⟨256, true, (35341/250000)⟩, ⟨69, true, (56217/250000)⟩, ⟨27, true, (186979/1000000)⟩, ⟨169, true, (184289/1000000)⟩, ⟨167, true, (73781/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [97, 41, 95, 85, 26, 14, 60], ⟨46, true, (177517/1000000)⟩⟩, ⟨.polynomial 57, [69, 28, 19, 74, 20, 71, 56], ⟨479, true, (101293/1000000)⟩⟩, ⟨.polynomial 58, [99, 41, 26, 91, 28, 79, 67], ⟨268, true, (50799/500000)⟩⟩, ⟨.polynomial 59, [11, 7, 94, 79, 18, 20, 68], ⟨689, true, (33501/250000)⟩⟩, ⟨.polynomial 60, [28, 46, 26, 79, 50, 32, 59], ⟨279, true, (151217/1000000)⟩⟩, ⟨.polynomial 25, [10, 97, 89], ⟨25, true, (372979/1000000)⟩⟩, ⟨.polynomial 26, [22, 40, 84], ⟨37, true, (33041/100000)⟩⟩, ⟨.polynomial 27, [100, 17, 77], ⟨14, true, (1287/4000)⟩⟩]
def state12 : List Endpoint := [⟨14, true, (1287/4000)⟩, ⟨37, true, (33041/100000)⟩, ⟨25, true, (372979/1000000)⟩, ⟨279, true, (151217/1000000)⟩, ⟨689, true, (33501/250000)⟩, ⟨268, true, (50799/500000)⟩, ⟨479, true, (101293/1000000)⟩, ⟨46, true, (177517/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 28, [7, 97, 48], ⟨48, true, (205641/500000)⟩⟩, ⟨.polynomial 29, [46, 94, 23], ⟨234, true, (188713/500000)⟩⟩, ⟨.polynomial 61, [47, 11, 86], ⟨239, true, (26999/62500)⟩⟩, ⟨.polynomial 62, [96, 8, 51], ⟨248, true, (335363/1000000)⟩⟩, ⟨.polynomial 32, [15, 9, 51], ⟨258, true, (440759/1000000)⟩⟩, ⟨.polynomial 33, [40, 88, 11], ⟨349, true, (419271/1000000)⟩⟩, ⟨.polynomial 34, [14, 89, 42], ⟨359, true, (75103/200000)⟩⟩, ⟨.polynomial 35, [94, 93, 22], ⟨137, true, (166781/500000)⟩⟩]
def state13 : List Endpoint := [⟨137, true, (166781/500000)⟩, ⟨359, true, (75103/200000)⟩, ⟨349, true, (419271/1000000)⟩, ⟨258, true, (440759/1000000)⟩, ⟨248, true, (335363/1000000)⟩, ⟨239, true, (26999/62500)⟩, ⟨234, true, (188713/500000)⟩, ⟨48, true, (205641/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨137, true, (166781/500000)⟩, ⟨359, true, (75103/200000)⟩, ⟨349, true, (419271/1000000)⟩, ⟨258, true, (440759/1000000)⟩, ⟨248, true, (335363/1000000)⟩, ⟨239, true, (26999/62500)⟩, ⟨234, true, (188713/500000)⟩, ⟨48, true, (205641/500000)⟩, ⟨14, true, (1287/4000)⟩, ⟨37, true, (33041/100000)⟩, ⟨25, true, (372979/1000000)⟩, ⟨279, true, (151217/1000000)⟩, ⟨689, true, (33501/250000)⟩, ⟨268, true, (50799/500000)⟩, ⟨479, true, (101293/1000000)⟩, ⟨357, true, (20109/125000)⟩, ⟨247, true, (11049/62500)⟩, ⟨256, true, (35341/250000)⟩, ⟨69, true, (56217/250000)⟩, ⟨27, true, (186979/1000000)⟩, ⟨169, true, (184289/1000000)⟩, ⟨167, true, (73781/500000)⟩, ⟨358, true, (97791/1000000)⟩, ⟨149, true, (124801/1000000)⟩, ⟨13, true, (24213/125000)⟩, ⟨356, true, (77469/500000)⟩, ⟨346, true, (80713/500000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨36, true, (11163/100000)⟩, ⟨569, true, (31623/100000)⟩, ⟨156, false, (121363/200000)⟩, ⟨157, true, (14881/125000)⟩, ⟨127, true, (247927/1000000)⟩, ⟨467, true, (6427/50000)⟩, ⟨67, true, (6289/50000)⟩, ⟨56, true, (171303/500000)⟩, ⟨56, false, (292849/500000)⟩, ⟨37, false, (61211/100000)⟩, ⟨139, false, (79892645475239/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (803659633/984390625)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (2546652098509/3921875000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 45, 46, 47, 48, 50, 51, 52, 61, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [62, 59, 20], ⟨139, true, (370289/1000000)⟩⟩, ⟨.polynomial 37, [54, 34, 22], ⟨146, true, (184551/500000)⟩⟩, ⟨.polynomial 63, [31, 38], ⟨59, true, (67589/500000)⟩⟩, ⟨.polynomial 38, [9], ⟨123, true, (188713/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [54, 71, 78, 23, 11, 8, 59], ⟨478, true, (10831/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [55, 72, 79, 24, 78, 8], ⟨578, true, (162521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [55, 31, 41, 34, 78, 5, 58], ⟨169, true, (201387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 22, 81, 16, 79, 6, 59], ⟨179, true, (122421/1000000)⟩⟩]
def state14 : List Endpoint := [⟨179, true, (122421/1000000)⟩, ⟨169, true, (201387/1000000)⟩, ⟨578, true, (162521/1000000)⟩, ⟨478, true, (10831/62500)⟩, ⟨123, true, (188713/500000)⟩, ⟨59, true, (67589/500000)⟩, ⟨146, true, (184551/500000)⟩, ⟨139, true, (370289/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [45, 69, 42, 36, 84, 74, 64], ⟨456, true, (15941/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [46, 70, 43, 37, 16, 73, 4], ⟨468, true, (156001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [47, 71, 44, 38, 83, 32, 4], ⟨568, true, (200179/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [57, 23, 29, 82, 90, 81, 16], ⟨236, true, (128967/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [57, 38, 80, 0, 22, 89, 88], ⟨56, true, (22529/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 39, 81, 1, 32, 22, 88], ⟨67, true, (149439/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [56, 4, 27, 82, 81, 70, 8], ⟨567, true, (25699/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [56, 46, 47, 82, 21, 81, 80], ⟨347, true, (2819/12500)⟩⟩]
def state15 : List Endpoint := [⟨347, true, (2819/12500)⟩, ⟨567, true, (25699/250000)⟩, ⟨67, true, (149439/1000000)⟩, ⟨56, true, (22529/62500)⟩, ⟨236, true, (128967/1000000)⟩, ⟨568, true, (200179/1000000)⟩, ⟨468, true, (156001/1000000)⟩, ⟨456, true, (15941/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [57, 47, 48, 83, 84, 7, 14], ⟨467, true, (134937/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [57, 70, 17, 1, 41, 25], ⟨17, true, (142999/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [58, 71, 18, 2, 14, 87], ⟨127, true, (64941/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [59, 72, 19, 3, 82, 76], ⟨157, true, (60319/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [59, 0, 20, 35, 99, 30, 98], ⟨27, true, (199549/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [59, 14, 80, 83, 86, 23], ⟨346, true, (162637/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [60, 15, 81, 84, 85, 23], ⟨356, true, (31249/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [61, 16, 82, 85, 63, 46], ⟨146, false, (602169/1000000)⟩⟩]
def state16 : List Endpoint := [⟨146, false, (602169/1000000)⟩, ⟨356, true, (31249/200000)⟩, ⟨346, true, (162637/1000000)⟩, ⟨27, true, (199549/1000000)⟩, ⟨157, true, (60319/500000)⟩, ⟨127, true, (64941/250000)⟩, ⟨17, true, (142999/1000000)⟩, ⟨467, true, (134937/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 45, 7, 77, 78, 76, 53], ⟨579, true, (31869/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [55, 46, 10, 5, 91, 90, 3], ⟨347, true, (28491/125000)⟩⟩, ⟨.polynomial 40, [5, 100, 93], ⟨25, true, (385549/1000000)⟩⟩, ⟨.polynomial 41, [102, 9, 80], ⟨14, true, (328999/1000000)⟩⟩, ⟨.polynomial 64, [16, 96, 6], ⟨234, true, (96151/250000)⟩⟩, ⟨.polynomial 42, [17, 46, 6], ⟨235, true, (26661/62500)⟩⟩, ⟨.polynomial 44, [97, 11, 10], ⟨125, true, (236701/500000)⟩⟩, ⟨.polynomial 45, [98, 42, 6], ⟨259, true, (371693/1000000)⟩⟩]
def state17 : List Endpoint := [⟨259, true, (371693/1000000)⟩, ⟨125, true, (236701/500000)⟩, ⟨235, true, (26661/62500)⟩, ⟨234, true, (96151/250000)⟩, ⟨14, true, (328999/1000000)⟩, ⟨25, true, (385549/1000000)⟩, ⟨347, true, (28491/125000)⟩, ⟨579, true, (31869/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨259, true, (371693/1000000)⟩, ⟨125, true, (236701/500000)⟩, ⟨235, true, (26661/62500)⟩, ⟨234, true, (96151/250000)⟩, ⟨14, true, (328999/1000000)⟩, ⟨25, true, (385549/1000000)⟩, ⟨347, true, (28491/125000)⟩, ⟨579, true, (31869/250000)⟩, ⟨157, true, (60319/500000)⟩, ⟨127, true, (64941/250000)⟩, ⟨467, true, (134937/1000000)⟩, ⟨567, true, (25699/250000)⟩, ⟨67, true, (149439/1000000)⟩, ⟨56, true, (22529/62500)⟩, ⟨236, true, (128967/1000000)⟩, ⟨568, true, (200179/1000000)⟩, ⟨468, true, (156001/1000000)⟩, ⟨456, true, (15941/125000)⟩, ⟨179, true, (122421/1000000)⟩, ⟨169, true, (201387/1000000)⟩, ⟨123, true, (188713/500000)⟩, ⟨59, true, (67589/500000)⟩, ⟨137, true, (166781/500000)⟩, ⟨479, true, (101293/1000000)⟩, ⟨357, true, (20109/125000)⟩, ⟨247, true, (11049/62500)⟩, ⟨358, true, (97791/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨156, false, (121363/200000)⟩, ⟨37, false, (61211/100000)⟩, ⟨139, false, (79892645475239/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (803659633/984390625)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (2546652098509/3921875000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 32, 46, 47, 48, 54, 59, 62, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [6, 50, 23], ⟨349, true, (422221/1000000)⟩⟩, ⟨.polynomial 47, [25, 51, 8], ⟨359, true, (95337/250000)⟩⟩, ⟨.polynomial 48, [56, 53, 21], ⟨139, true, (387387/1000000)⟩⟩, ⟨.polynomial 49, [14, 10, 46], ⟨569, true, (40409/125000)⟩⟩, ⟨.polynomial 1, [73, 67, 31, 17, 43], ⟨36, true, (2277/20000)⟩⟩, ⟨.polynomial 2, [76, 31, 74, 67, 41], ⟨38, true, (1528/15625)⟩⟩, ⟨.polynomial 3, [63, 57, 5, 60, 36], ⟨346, true, (40767/250000)⟩⟩, ⟨.polynomial 4, [62, 58, 5, 61, 37], ⟨356, true, (157097/1000000)⟩⟩]
def state18 : List Endpoint := [⟨356, true, (157097/1000000)⟩, ⟨346, true, (40767/250000)⟩, ⟨38, true, (1528/15625)⟩, ⟨36, true, (2277/20000)⟩, ⟨569, true, (40409/125000)⟩, ⟨139, true, (387387/1000000)⟩, ⟨359, true, (95337/250000)⟩, ⟨349, true, (422221/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 65, [13, 66, 76, 10, 49], ⟨245, true, (5941/31250)⟩⟩, ⟨.polynomial 6, [79, 66, 13, 29, 44], ⟨13, true, (107653/500000)⟩⟩, ⟨.polynomial 51, [0, 55, 14, 32, 42], ⟨17, true, (2961/20000)⟩⟩, ⟨.polynomial 10, [68, 55, 8, 60, 42], ⟨149, true, (64111/500000)⟩⟩, ⟨.polynomial 12, [6, 59, 77, 68, 52], ⟨358, true, (1528/15625)⟩⟩, ⟨.polynomial 15, [67, 38, 66, 74, 35, 73, 50], ⟨167, true, (38317/250000)⟩⟩, ⟨.polynomial 52, [19, 36, 73, 4, 80, 34, 45], ⟨27, true, (209617/1000000)⟩⟩, ⟨.polynomial 53, [28, 12, 11, 5, 36, 69, 46], ⟨69, true, (63267/250000)⟩⟩]
def state19 : List Endpoint := [⟨69, true, (63267/250000)⟩, ⟨27, true, (209617/1000000)⟩, ⟨167, true, (38317/250000)⟩, ⟨358, true, (1528/15625)⟩, ⟨149, true, (64111/500000)⟩, ⟨17, true, (2961/20000)⟩, ⟨13, true, (107653/500000)⟩, ⟨245, true, (5941/31250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [7, 70, 33, 36, 76, 71, 48], ⟨256, true, (74361/500000)⟩⟩, ⟨.polynomial 55, [8, 39, 65, 37, 76, 74, 48], ⟨247, true, (11627/62500)⟩⟩, ⟨.polynomial 56, [1, 15, 14, 38, 18, 72, 49], ⟨269, true, (244373/1000000)⟩⟩, ⟨.polynomial 23, [90, 36, 88, 79, 24, 12, 55], ⟨46, true, (578/3125)⟩⟩, ⟨.polynomial 57, [64, 26, 17, 68, 18, 65, 51], ⟨479, true, (423/4000)⟩⟩, ⟨.polynomial 66, [24, 29, 78, 80, 41, 69, 56], ⟨357, true, (83309/500000)⟩⟩, ⟨.polynomial 58, [93, 37, 24, 85, 27, 74, 63], ⟨268, true, (10741/100000)⟩⟩, ⟨.polynomial 59, [10, 7, 88, 74, 17, 19, 64], ⟨689, true, (137939/1000000)⟩⟩]
def state20 : List Endpoint := [⟨689, true, (137939/1000000)⟩, ⟨268, true, (10741/100000)⟩, ⟨357, true, (83309/500000)⟩, ⟨479, true, (423/4000)⟩, ⟨46, true, (578/3125)⟩, ⟨269, true, (244373/1000000)⟩, ⟨247, true, (11627/62500)⟩, ⟨256, true, (74361/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 60, [26, 42, 25, 74, 44, 31, 55], ⟨279, true, (82351/500000)⟩⟩, ⟨.polynomial 25, [10, 91, 84], ⟨25, true, (395617/1000000)⟩⟩, ⟨.polynomial 26, [21, 38, 79], ⟨37, true, (356289/1000000)⟩⟩, ⟨.polynomial 27, [94, 16, 72], ⟨14, true, (6681/20000)⟩⟩, ⟨.polynomial 28, [8, 91, 44], ⟨48, true, (433961/1000000)⟩⟩, ⟨.polynomial 29, [43, 89, 22], ⟨234, true, (77007/200000)⟩⟩, ⟨.polynomial 61, [44, 11, 81], ⟨239, true, (23317/50000)⟩⟩, ⟨.polynomial 62, [91, 8, 47], ⟨248, true, (356411/1000000)⟩⟩]
def state21 : List Endpoint := [⟨248, true, (356411/1000000)⟩, ⟨239, true, (23317/50000)⟩, ⟨234, true, (77007/200000)⟩, ⟨48, true, (433961/1000000)⟩, ⟨14, true, (6681/20000)⟩, ⟨37, true, (356289/1000000)⟩, ⟨25, true, (395617/1000000)⟩, ⟨279, true, (82351/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 32, [15, 9, 47], ⟨258, true, (456311/1000000)⟩⟩, ⟨.polynomial 67, [92, 8, 40], ⟨259, true, (192589/500000)⟩⟩, ⟨.polynomial 33, [40, 84, 13], ⟨349, true, (213339/500000)⟩⟩, ⟨.polynomial 34, [13, 85, 42], ⟨359, true, (193547/500000)⟩⟩, ⟨.polynomial 35, [90, 89, 22], ⟨137, true, (84817/250000)⟩⟩, ⟨.polynomial 37, [82, 47, 23], ⟨146, true, (76241/200000)⟩⟩, ⟨.polynomial 68, [4, 80], ⟨59, true, (140687/1000000)⟩⟩, ⟨.polynomial 38, [9], ⟨123, true, (77007/200000)⟩⟩]
def state22 : List Endpoint := [⟨123, true, (77007/200000)⟩, ⟨59, true, (140687/1000000)⟩, ⟨146, true, (76241/200000)⟩, ⟨137, true, (84817/250000)⟩, ⟨359, true, (193547/500000)⟩, ⟨349, true, (213339/500000)⟩, ⟨259, true, (192589/500000)⟩, ⟨258, true, (456311/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨123, true, (77007/200000)⟩, ⟨59, true, (140687/1000000)⟩, ⟨146, true, (76241/200000)⟩, ⟨137, true, (84817/250000)⟩, ⟨359, true, (193547/500000)⟩, ⟨349, true, (213339/500000)⟩, ⟨258, true, (456311/1000000)⟩, ⟨248, true, (356411/1000000)⟩, ⟨239, true, (23317/50000)⟩, ⟨48, true, (433961/1000000)⟩, ⟨14, true, (6681/20000)⟩, ⟨37, true, (356289/1000000)⟩, ⟨25, true, (395617/1000000)⟩, ⟨279, true, (82351/500000)⟩, ⟨689, true, (137939/1000000)⟩, ⟨357, true, (83309/500000)⟩, ⟨479, true, (423/4000)⟩, ⟨269, true, (244373/1000000)⟩, ⟨247, true, (11627/62500)⟩, ⟨256, true, (74361/500000)⟩, ⟨69, true, (63267/250000)⟩, ⟨27, true, (209617/1000000)⟩, ⟨167, true, (38317/250000)⟩, ⟨358, true, (1528/15625)⟩, ⟨149, true, (64111/500000)⟩, ⟨13, true, (107653/500000)⟩, ⟨356, true, (157097/1000000)⟩, ⟨346, true, (40767/250000)⟩, ⟨38, true, (1528/15625)⟩, ⟨36, true, (2277/20000)⟩, ⟨569, true, (40409/125000)⟩, ⟨139, true, (387387/1000000)⟩, ⟨347, true, (28491/125000)⟩, ⟨157, true, (60319/500000)⟩, ⟨127, true, (64941/250000)⟩, ⟨67, true, (149439/1000000)⟩, ⟨56, true, (22529/62500)⟩, ⟨156, false, (121363/200000)⟩, ⟨37, false, (61211/100000)⟩, ⟨139, false, (79892645475239/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (803659633/984390625)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (2546652098509/3921875000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 46, 48, 49, 52, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [50, 67, 74, 21, 9, 7, 55], ⟨478, true, (89779/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [51, 68, 75, 22, 74, 7], ⟨578, true, (41187/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 28, 38, 31, 74, 33, 54], ⟨169, true, (53517/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 18, 77, 14, 75, 34, 55], ⟨179, true, (24847/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [42, 65, 39, 33, 80, 70, 60], ⟨456, true, (128707/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [43, 66, 40, 34, 14, 69, 4], ⟨468, true, (80451/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [44, 67, 41, 35, 79, 29, 4], ⟨568, true, (200829/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [54, 21, 27, 78, 86, 77, 15], ⟨236, true, (132613/1000000)⟩⟩]
def state23 : List Endpoint := [⟨236, true, (132613/1000000)⟩, ⟨568, true, (200829/1000000)⟩, ⟨468, true, (80451/500000)⟩, ⟨456, true, (128707/1000000)⟩, ⟨179, true, (24847/200000)⟩, ⟨169, true, (53517/250000)⟩, ⟨578, true, (41187/250000)⟩, ⟨478, true, (89779/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [54, 35, 76, 0, 20, 85, 84], ⟨56, true, (366291/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [55, 36, 77, 1, 30, 20, 84], ⟨67, true, (158913/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [56, 37, 78, 2, 77, 25, 66], ⟨567, true, (103373/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [53, 44, 45, 78, 79, 6, 13], ⟨467, true, (137191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [53, 65, 15, 44, 37, 22], ⟨17, true, (76073/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [54, 66, 16, 45, 13, 82], ⟨127, true, (264329/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [55, 67, 17, 46, 77, 71], ⟨157, true, (60721/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [55, 0, 18, 30, 94, 27, 93], ⟨27, true, (42027/200000)⟩⟩]
def state24 : List Endpoint := [⟨27, true, (42027/200000)⟩, ⟨157, true, (60721/500000)⟩, ⟨127, true, (264329/1000000)⟩, ⟨17, true, (76073/500000)⟩, ⟨467, true, (137191/1000000)⟩, ⟨567, true, (103373/1000000)⟩, ⟨67, true, (158913/1000000)⟩, ⟨56, true, (366291/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [55, 13, 75, 78, 81, 21], ⟨346, true, (163719/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [56, 14, 76, 79, 80, 21], ⟨356, true, (9871/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [57, 15, 77, 80, 59, 42], ⟨146, false, (601669/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 41, 7, 72, 73, 71, 49], ⟨579, true, (128593/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [57, 42, 9, 5, 86, 85, 3], ⟨347, true, (228739/1000000)⟩⟩, ⟨.polynomial 40, [5, 95, 88], ⟨25, true, (79227/200000)⟩⟩, ⟨.polynomial 41, [97, 9, 75], ⟨14, true, (169073/500000)⟩⟩, ⟨.polynomial 69, [71, 14, 94], ⟨568, false, (104301/250000)⟩⟩]
def state25 : List Endpoint := [⟨568, false, (104301/250000)⟩, ⟨14, true, (169073/500000)⟩, ⟨25, true, (79227/200000)⟩, ⟨347, true, (228739/1000000)⟩, ⟨579, true, (128593/1000000)⟩, ⟨146, false, (601669/1000000)⟩, ⟨356, true, (9871/62500)⟩, ⟨346, true, (163719/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 64, [16, 92, 7], ⟨234, true, (97333/250000)⟩⟩, ⟨.polynomial 42, [17, 44, 7], ⟨235, true, (439271/1000000)⟩⟩, ⟨.polynomial 70, [18, 43, 85], ⟨239, true, (234993/500000)⟩⟩, ⟨.polynomial 44, [94, 13, 12], ⟨125, true, (478771/1000000)⟩⟩, ⟨.polynomial 45, [95, 41, 8], ⟨259, true, (77259/200000)⟩⟩, ⟨.polynomial 46, [8, 87, 45], ⟨349, true, (427489/1000000)⟩⟩, ⟨.polynomial 47, [45, 88, 10], ⟨359, true, (388211/1000000)⟩⟩, ⟨.polynomial 48, [93, 90, 28], ⟨139, true, (100017/250000)⟩⟩]
def state26 : List Endpoint := [⟨139, true, (100017/250000)⟩, ⟨359, true, (388211/1000000)⟩, ⟨349, true, (427489/1000000)⟩, ⟨259, true, (77259/200000)⟩, ⟨125, true, (478771/1000000)⟩, ⟨239, true, (234993/500000)⟩, ⟨235, true, (439271/1000000)⟩, ⟨234, true, (97333/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨139, true, (100017/250000)⟩, ⟨359, true, (388211/1000000)⟩, ⟨349, true, (427489/1000000)⟩, ⟨259, true, (77259/200000)⟩, ⟨125, true, (478771/1000000)⟩, ⟨239, true, (234993/500000)⟩, ⟨235, true, (439271/1000000)⟩, ⟨234, true, (97333/250000)⟩, ⟨568, false, (104301/250000)⟩, ⟨14, true, (169073/500000)⟩, ⟨25, true, (79227/200000)⟩, ⟨347, true, (228739/1000000)⟩, ⟨579, true, (128593/1000000)⟩, ⟨157, true, (60721/500000)⟩, ⟨127, true, (264329/1000000)⟩, ⟨467, true, (137191/1000000)⟩, ⟨567, true, (103373/1000000)⟩, ⟨67, true, (158913/1000000)⟩, ⟨56, true, (366291/1000000)⟩, ⟨236, true, (132613/1000000)⟩, ⟨568, true, (200829/1000000)⟩, ⟨468, true, (80451/500000)⟩, ⟨456, true, (128707/1000000)⟩, ⟨179, true, (24847/200000)⟩, ⟨123, true, (77007/200000)⟩, ⟨59, true, (140687/1000000)⟩, ⟨137, true, (84817/250000)⟩, ⟨247, true, (11627/62500)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (121363/200000)⟩, ⟨37, false, (61211/100000)⟩, ⟨139, false, (79892645475239/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (803659633/984390625)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (2546652098509/3921875000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 35, 50, 55, 60, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 49, [16, 12, 44], ⟨569, true, (162483/500000)⟩⟩, ⟨.polynomial 71, [64, 3, 6, 58, 40], ⟨389, true, (1976/15625)⟩⟩, ⟨.polynomial 3, [60, 54, 4, 57, 34], ⟨346, true, (81919/500000)⟩⟩, ⟨.polynomial 4, [59, 55, 4, 58, 35], ⟨356, true, (158099/1000000)⟩⟩, ⟨.polynomial 65, [14, 63, 73, 10, 46], ⟨245, true, (48911/250000)⟩⟩, ⟨.polynomial 6, [76, 63, 14, 29, 42], ⟨13, true, (11109/50000)⟩⟩, ⟨.polynomial 51, [0, 52, 15, 32, 40], ⟨17, true, (154461/1000000)⟩⟩, ⟨.polynomial 10, [65, 52, 7, 57, 40], ⟨149, true, (130009/1000000)⟩⟩]
def state27 : List Endpoint := [⟨149, true, (130009/1000000)⟩, ⟨17, true, (154461/1000000)⟩, ⟨13, true, (11109/50000)⟩, ⟨245, true, (48911/250000)⟩, ⟨356, true, (158099/1000000)⟩, ⟨346, true, (81919/500000)⟩, ⟨389, true, (1976/15625)⟩, ⟨569, true, (162483/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 72, [26, 61, 72, 4, 16], ⟨36, true, (116893/1000000)⟩⟩, ⟨.polynomial 73, [62, 34, 7, 27, 61, 75, 51], ⟨689, true, (141413/1000000)⟩⟩, ⟨.polynomial 15, [65, 37, 64, 72, 36, 71, 49], ⟨167, true, (1243/8000)⟩⟩, ⟨.polynomial 52, [21, 37, 71, 5, 78, 35, 44], ⟨27, true, (217761/1000000)⟩⟩, ⟨.polynomial 53, [30, 12, 11, 6, 37, 67, 45], ⟨69, true, (66123/250000)⟩⟩, ⟨.polynomial 54, [8, 68, 35, 37, 74, 69, 47], ⟨256, true, (75467/500000)⟩⟩, ⟨.polynomial 55, [9, 40, 63, 38, 74, 72, 47], ⟨247, true, (190219/1000000)⟩⟩, ⟨.polynomial 56, [1, 15, 14, 39, 18, 70, 48], ⟨269, true, (126317/500000)⟩⟩]
def state28 : List Endpoint := [⟨269, true, (126317/500000)⟩, ⟨247, true, (190219/1000000)⟩, ⟨256, true, (75467/500000)⟩, ⟨69, true, (66123/250000)⟩, ⟨27, true, (217761/1000000)⟩, ⟨167, true, (1243/8000)⟩, ⟨689, true, (141413/1000000)⟩, ⟨36, true, (116893/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 23, [88, 38, 86, 77, 26, 13, 54], ⟨46, true, (187803/1000000)⟩⟩, ⟨.polynomial 57, [62, 28, 17, 66, 18, 63, 50], ⟨479, true, (10791/100000)⟩⟩, ⟨.polynomial 66, [25, 31, 76, 78, 42, 67, 55], ⟨357, true, (84217/500000)⟩⟩, ⟨.polynomial 58, [91, 39, 25, 83, 29, 72, 61], ⟨268, true, (109949/1000000)⟩⟩, ⟨.polynomial 60, [26, 43, 24, 71, 44, 32, 53], ⟨279, true, (10597/62500)⟩⟩, ⟨.polynomial 25, [9, 88, 81], ⟨25, true, (403761/1000000)⟩⟩, ⟨.polynomial 26, [13, 39, 76], ⟨37, true, (184403/500000)⟩⟩, ⟨.polynomial 27, [91, 16, 69], ⟨14, true, (340461/1000000)⟩⟩]
def state29 : List Endpoint := [⟨14, true, (340461/1000000)⟩, ⟨37, true, (184403/500000)⟩, ⟨25, true, (403761/1000000)⟩, ⟨279, true, (10597/62500)⟩, ⟨268, true, (109949/1000000)⟩, ⟨357, true, (84217/500000)⟩, ⟨479, true, (10791/100000)⟩, ⟨46, true, (187803/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 28, [7, 88, 45], ⟨48, true, (88341/200000)⟩⟩, ⟨.polynomial 29, [44, 86, 22], ⟨234, true, (389451/1000000)⟩⟩, ⟨.polynomial 61, [45, 10, 78], ⟨239, true, (478247/1000000)⟩⟩, ⟨.polynomial 62, [88, 7, 48], ⟨248, true, (363851/1000000)⟩⟩, ⟨.polynomial 32, [14, 8, 48], ⟨258, true, (28857/62500)⟩⟩, ⟨.polynomial 67, [89, 8, 41], ⟨259, true, (78229/200000)⟩⟩, ⟨.polynomial 33, [41, 81, 12], ⟨349, true, (429649/1000000)⟩⟩, ⟨.polynomial 34, [12, 82, 43], ⟨359, true, (390027/1000000)⟩⟩]
def state30 : List Endpoint := [⟨359, true, (390027/1000000)⟩, ⟨349, true, (429649/1000000)⟩, ⟨259, true, (78229/200000)⟩, ⟨258, true, (28857/62500)⟩, ⟨248, true, (363851/1000000)⟩, ⟨239, true, (478247/1000000)⟩, ⟨234, true, (389451/1000000)⟩, ⟨48, true, (88341/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 35, [87, 86, 21], ⟨137, true, (2731/8000)⟩⟩, ⟨.polynomial 37, [79, 48, 22], ⟨146, true, (192783/500000)⟩⟩, ⟨.polynomial 68, [4, 77], ⟨59, true, (142867/1000000)⟩⟩, ⟨.polynomial 38, [9], ⟨123, true, (389451/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [79, 96, 103, 24, 11, 8, 84], ⟨478, true, (181733/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [80, 97, 104, 25, 103, 8], ⟨578, true, (82761/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 34, 56, 29, 103, 38, 83], ⟨169, true, (8853/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [81, 20, 106, 16, 104, 39, 84], ⟨179, true, (125581/1000000)⟩⟩]
def state31 : List Endpoint := [⟨179, true, (125581/1000000)⟩, ⟨169, true, (8853/40000)⟩, ⟨578, true, (82761/500000)⟩, ⟨478, true, (181733/1000000)⟩, ⟨123, true, (389451/1000000)⟩, ⟨59, true, (142867/1000000)⟩, ⟨146, true, (192783/500000)⟩, ⟨137, true, (2731/8000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨179, true, (125581/1000000)⟩, ⟨169, true, (8853/40000)⟩, ⟨578, true, (82761/500000)⟩, ⟨478, true, (181733/1000000)⟩, ⟨123, true, (389451/1000000)⟩, ⟨59, true, (142867/1000000)⟩, ⟨146, true, (192783/500000)⟩, ⟨137, true, (2731/8000)⟩, ⟨359, true, (390027/1000000)⟩, ⟨349, true, (429649/1000000)⟩, ⟨239, true, (478247/1000000)⟩, ⟨48, true, (88341/200000)⟩, ⟨14, true, (340461/1000000)⟩, ⟨37, true, (184403/500000)⟩, ⟨25, true, (403761/1000000)⟩, ⟨279, true, (10597/62500)⟩, ⟨357, true, (84217/500000)⟩, ⟨479, true, (10791/100000)⟩, ⟨269, true, (126317/500000)⟩, ⟨247, true, (190219/1000000)⟩, ⟨256, true, (75467/500000)⟩, ⟨69, true, (66123/250000)⟩, ⟨27, true, (217761/1000000)⟩, ⟨167, true, (1243/8000)⟩, ⟨689, true, (141413/1000000)⟩, ⟨36, true, (116893/1000000)⟩, ⟨149, true, (130009/1000000)⟩, ⟨13, true, (11109/50000)⟩, ⟨346, true, (81919/500000)⟩, ⟨569, true, (162483/500000)⟩, ⟨347, true, (228739/1000000)⟩, ⟨157, true, (60721/500000)⟩, ⟨127, true, (264329/1000000)⟩, ⟨67, true, (158913/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (121363/200000)⟩, ⟨37, false, (61211/100000)⟩, ⟨139, false, (79892645475239/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (803659633/984390625)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (2546652098509/3921875000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 37, 39, 51, 53, 54, 57, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [37, 60, 33, 25, 75, 65, 55], ⟨456, true, (129179/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [38, 61, 34, 26, 12, 64, 4], ⟨468, true, (6517/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [39, 62, 35, 27, 74, 36, 4], ⟨568, true, (20131/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [49, 27, 24, 73, 81, 72, 13], ⟨236, true, (33469/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [49, 32, 71, 0, 18, 80, 79], ⟨56, true, (368449/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [50, 33, 72, 1, 27, 18, 79], ⟨67, true, (32567/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [51, 34, 73, 2, 72, 22, 61], ⟨567, true, (103629/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [48, 38, 39, 73, 74, 6, 13], ⟨467, true, (138041/1000000)⟩⟩]
def state32 : List Endpoint := [⟨467, true, (138041/1000000)⟩, ⟨567, true, (103629/1000000)⟩, ⟨67, true, (32567/200000)⟩, ⟨56, true, (368449/1000000)⟩, ⟨236, true, (33469/250000)⟩, ⟨568, true, (20131/100000)⟩, ⟨468, true, (6517/40000)⟩, ⟨456, true, (129179/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [48, 60, 15, 38, 35, 20], ⟨17, true, (9761/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [49, 61, 16, 39, 13, 77], ⟨127, true, (133093/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [50, 62, 17, 40, 72, 66], ⟨157, true, (121739/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [49, 12, 69, 72, 75, 20], ⟨346, true, (164153/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [50, 13, 70, 73, 74, 20], ⟨356, true, (31673/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [51, 14, 71, 74, 53, 39], ⟨146, false, (9397/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 37, 6, 66, 67, 65, 43], ⟨579, true, (12887/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [51, 38, 8, 4, 80, 79, 3], ⟨347, true, (114543/500000)⟩⟩]
def state33 : List Endpoint := [⟨347, true, (114543/500000)⟩, ⟨579, true, (12887/100000)⟩, ⟨146, false, (9397/15625)⟩, ⟨356, true, (31673/200000)⟩, ⟨346, true, (164153/1000000)⟩, ⟨157, true, (121739/1000000)⟩, ⟨127, true, (133093/500000)⟩, ⟨17, true, (9761/62500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 41, [90, 7, 68], ⟨14, true, (10693/31250)⟩⟩, ⟨.polynomial 69, [64, 12, 87], ⟨568, false, (207523/500000)⟩⟩, ⟨.polynomial 64, [14, 85, 6], ⟨234, true, (391029/1000000)⟩⟩, ⟨.polynomial 42, [15, 39, 6], ⟨235, true, (17727/40000)⟩⟩, ⟨.polynomial 70, [16, 38, 78], ⟨239, true, (47951/100000)⟩⟩, ⟨.polynomial 44, [87, 11, 10], ⟨125, true, (19237/40000)⟩⟩, ⟨.polynomial 45, [88, 37, 7], ⟨259, true, (195711/500000)⟩⟩, ⟨.polynomial 46, [7, 80, 40], ⟨349, true, (107499/250000)⟩⟩]
def state34 : List Endpoint := [⟨349, true, (107499/250000)⟩, ⟨259, true, (195711/500000)⟩, ⟨125, true, (19237/40000)⟩, ⟨239, true, (47951/100000)⟩, ⟨235, true, (17727/40000)⟩, ⟨234, true, (391029/1000000)⟩, ⟨568, false, (207523/500000)⟩, ⟨14, true, (10693/31250)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 47, [40, 81, 9], ⟨359, true, (12197/31250)⟩⟩, ⟨.polynomial 48, [86, 83, 26], ⟨139, true, (16293/40000)⟩⟩, ⟨.polynomial 49, [19, 11, 76], ⟨569, true, (325499/1000000)⟩⟩, ⟨.polynomial 71, [96, 3, 6, 90, 72], ⟨389, true, (128159/1000000)⟩⟩, ⟨.polynomial 3, [92, 86, 4, 89, 66], ⟨346, true, (41051/250000)⟩⟩, ⟨.polynomial 4, [91, 87, 4, 90, 67], ⟨356, true, (31681/200000)⟩⟩, ⟨.polynomial 65, [44, 95, 105, 10, 78], ⟨245, true, (98981/500000)⟩⟩, ⟨.polynomial 6, [108, 95, 14, 35, 74], ⟨13, true, (112837/500000)⟩⟩]
def state35 : List Endpoint := [⟨13, true, (112837/500000)⟩, ⟨245, true, (98981/500000)⟩, ⟨356, true, (31681/200000)⟩, ⟨346, true, (41051/250000)⟩, ⟨389, true, (128159/1000000)⟩, ⟨569, true, (325499/1000000)⟩, ⟨139, true, (16293/40000)⟩, ⟨359, true, (12197/31250)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨13, true, (112837/500000)⟩, ⟨245, true, (98981/500000)⟩, ⟨356, true, (31681/200000)⟩, ⟨346, true, (41051/250000)⟩, ⟨389, true, (128159/1000000)⟩, ⟨569, true, (325499/1000000)⟩, ⟨139, true, (16293/40000)⟩, ⟨359, true, (12197/31250)⟩, ⟨259, true, (195711/500000)⟩, ⟨125, true, (19237/40000)⟩, ⟨235, true, (17727/40000)⟩, ⟨234, true, (391029/1000000)⟩, ⟨568, false, (207523/500000)⟩, ⟨14, true, (10693/31250)⟩, ⟨347, true, (114543/500000)⟩, ⟨579, true, (12887/100000)⟩, ⟨157, true, (121739/1000000)⟩, ⟨127, true, (133093/500000)⟩, ⟨467, true, (138041/1000000)⟩, ⟨67, true, (32567/200000)⟩, ⟨56, true, (368449/1000000)⟩, ⟨236, true, (33469/250000)⟩, ⟨568, true, (20131/100000)⟩, ⟨468, true, (6517/40000)⟩, ⟨456, true, (129179/1000000)⟩, ⟨179, true, (125581/1000000)⟩, ⟨123, true, (389451/1000000)⟩, ⟨59, true, (142867/1000000)⟩, ⟨137, true, (2731/8000)⟩, ⟨25, true, (403761/1000000)⟩, ⟨247, true, (190219/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (121363/200000)⟩, ⟨37, false, (61211/100000)⟩, ⟨139, false, (79892645475239/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (803659633/984390625)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (2546652098509/3921875000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32, 36, 37, 39, 46, 51, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 51, [0, 49, 13, 28, 37], ⟨17, true, (31443/200000)⟩⟩, ⟨.polynomial 10, [62, 49, 7, 54, 37], ⟨149, true, (16379/125000)⟩⟩, ⟨.polynomial 72, [22, 58, 69, 4, 14], ⟨36, true, (29513/250000)⟩⟩, ⟨.polynomial 73, [59, 30, 7, 23, 58, 72, 48], ⟨689, true, (142669/1000000)⟩⟩, ⟨.polynomial 15, [62, 34, 61, 69, 32, 68, 46], ⟨167, true, (78131/500000)⟩⟩, ⟨.polynomial 52, [34, 33, 68, 5, 75, 31, 41], ⟨27, true, (222523/1000000)⟩⟩, ⟨.polynomial 53, [26, 12, 11, 6, 33, 64, 42], ⟨69, true, (16887/62500)⟩⟩, ⟨.polynomial 54, [8, 65, 31, 33, 71, 66, 44], ⟨256, true, (152039/1000000)⟩⟩]
def state36 : List Endpoint := [⟨256, true, (152039/1000000)⟩, ⟨69, true, (16887/62500)⟩, ⟨27, true, (222523/1000000)⟩, ⟨167, true, (78131/500000)⟩, ⟨689, true, (142669/1000000)⟩, ⟨36, true, (29513/250000)⟩, ⟨149, true, (16379/125000)⟩, ⟨17, true, (31443/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 55, [9, 36, 60, 34, 71, 69, 44], ⟨247, true, (9603/50000)⟩⟩, ⟨.polynomial 56, [1, 15, 14, 35, 17, 67, 45], ⟨269, true, (51363/200000)⟩⟩, ⟨.polynomial 23, [85, 34, 83, 74, 39, 13, 51], ⟨46, true, (189717/1000000)⟩⟩, ⟨.polynomial 57, [59, 25, 17, 63, 18, 60, 47], ⟨479, true, (108939/1000000)⟩⟩, ⟨.polynomial 66, [23, 28, 73, 75, 38, 64, 52], ⟨357, true, (16927/100000)⟩⟩, ⟨.polynomial 58, [88, 35, 23, 80, 42, 69, 58], ⟨268, true, (111223/1000000)⟩⟩, ⟨.polynomial 60, [24, 39, 23, 68, 40, 29, 50], ⟨279, true, (34357/200000)⟩⟩, ⟨.polynomial 25, [9, 85, 78], ⟨25, true, (408523/1000000)⟩⟩]
def state37 : List Endpoint := [⟨25, true, (408523/1000000)⟩, ⟨279, true, (34357/200000)⟩, ⟨268, true, (111223/1000000)⟩, ⟨357, true, (16927/100000)⟩, ⟨479, true, (108939/1000000)⟩, ⟨46, true, (189717/1000000)⟩, ⟨269, true, (51363/200000)⟩, ⟨247, true, (9603/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 26, [13, 35, 73], ⟨37, true, (373887/1000000)⟩⟩, ⟨.polynomial 27, [88, 16, 66], ⟨14, true, (68643/200000)⟩⟩, ⟨.polynomial 28, [7, 85, 41], ⟨48, true, (222821/500000)⟩⟩, ⟨.polynomial 29, [40, 83, 22], ⟨234, true, (9777/25000)⟩⟩, ⟨.polynomial 61, [41, 10, 75], ⟨239, true, (483691/1000000)⟩⟩, ⟨.polynomial 62, [85, 7, 44], ⟨248, true, (91787/250000)⟩⟩, ⟨.polynomial 32, [14, 8, 44], ⟨258, true, (116143/250000)⟩⟩, ⟨.polynomial 67, [86, 8, 38], ⟨259, true, (78731/200000)⟩⟩]
def state38 : List Endpoint := [⟨259, true, (78731/200000)⟩, ⟨258, true, (116143/250000)⟩, ⟨248, true, (91787/250000)⟩, ⟨239, true, (483691/1000000)⟩, ⟨234, true, (9777/25000)⟩, ⟨48, true, (222821/500000)⟩, ⟨14, true, (68643/200000)⟩, ⟨37, true, (373887/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 33, [38, 78, 12], ⟨349, true, (17241/40000)⟩⟩, ⟨.polynomial 34, [12, 79, 40], ⟨359, true, (19557/50000)⟩⟩, ⟨.polynomial 35, [84, 83, 21], ⟨137, true, (171131/500000)⟩⟩, ⟨.polynomial 37, [76, 45, 22], ⟨146, true, (387303/1000000)⟩⟩, ⟨.polynomial 68, [4, 74], ⟨59, true, (143783/1000000)⟩⟩, ⟨.polynomial 38, [9], ⟨123, true, (9777/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [76, 93, 100, 24, 11, 8, 81], ⟨478, true, (182769/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [77, 94, 101, 25, 100, 8], ⟨578, true, (165931/1000000)⟩⟩]
def state39 : List Endpoint := [⟨578, true, (165931/1000000)⟩, ⟨478, true, (182769/1000000)⟩, ⟨123, true, (9777/25000)⟩, ⟨59, true, (143783/1000000)⟩, ⟨146, true, (387303/1000000)⟩, ⟨137, true, (171131/500000)⟩, ⟨359, true, (19557/50000)⟩, ⟨349, true, (17241/40000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [77, 34, 52, 29, 100, 38, 80], ⟨169, true, (225131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 20, 103, 16, 101, 39, 81], ⟨179, true, (126351/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [68, 91, 53, 31, 106, 96, 86], ⟨456, true, (64687/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [69, 92, 54, 32, 16, 95, 4], ⟨468, true, (163891/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [70, 93, 55, 33, 105, 67, 4], ⟨568, true, (201517/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [80, 33, 30, 104, 112, 103, 16], ⟨236, true, (67227/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [80, 41, 102, 0, 22, 111, 110], ⟨56, true, (369703/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [81, 42, 103, 1, 33, 22, 110], ⟨67, true, (32961/200000)⟩⟩]
def state40 : List Endpoint := [⟨67, true, (32961/200000)⟩, ⟨56, true, (369703/1000000)⟩, ⟨236, true, (67227/500000)⟩, ⟨568, true, (201517/1000000)⟩, ⟨468, true, (163891/1000000)⟩, ⟨456, true, (64687/500000)⟩, ⟨179, true, (126351/1000000)⟩, ⟨169, true, (225131/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨67, true, (32961/200000)⟩, ⟨56, true, (369703/1000000)⟩, ⟨236, true, (67227/500000)⟩, ⟨568, true, (201517/1000000)⟩, ⟨468, true, (163891/1000000)⟩, ⟨456, true, (64687/500000)⟩, ⟨179, true, (126351/1000000)⟩, ⟨169, true, (225131/1000000)⟩, ⟨123, true, (9777/25000)⟩, ⟨59, true, (143783/1000000)⟩, ⟨146, true, (387303/1000000)⟩, ⟨137, true, (171131/500000)⟩, ⟨359, true, (19557/50000)⟩, ⟨349, true, (17241/40000)⟩, ⟨14, true, (68643/200000)⟩, ⟨25, true, (408523/1000000)⟩, ⟨279, true, (34357/200000)⟩, ⟨357, true, (16927/100000)⟩, ⟨479, true, (108939/1000000)⟩, ⟨269, true, (51363/200000)⟩, ⟨247, true, (9603/50000)⟩, ⟨256, true, (152039/1000000)⟩, ⟨167, true, (78131/500000)⟩, ⟨149, true, (16379/125000)⟩, ⟨13, true, (112837/500000)⟩, ⟨346, true, (41051/250000)⟩, ⟨569, true, (325499/1000000)⟩, ⟨347, true, (114543/500000)⟩, ⟨157, true, (121739/1000000)⟩, ⟨127, true, (133093/500000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (121363/200000)⟩, ⟨37, false, (61211/100000)⟩, ⟨139, false, (79892645475239/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (803659633/984390625)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (2546652098509/3921875000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 22, 24, 25, 27, 28, 30, 31, 32, 35, 38, 40, 43, 45, 54, 56, 57, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [41, 25, 63, 2, 62, 17, 51], ⟨567, true, (103747/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [38, 29, 30, 63, 64, 6, 11], ⟨467, true, (8649/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [38, 50, 13, 29, 26, 16], ⟨17, true, (157967/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [39, 51, 14, 30, 11, 67], ⟨127, true, (266943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [40, 52, 15, 31, 62, 56], ⟨157, true, (15233/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [39, 12, 59, 62, 65, 18], ⟨346, true, (82177/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [40, 13, 60, 63, 64, 18], ⟨356, true, (158527/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [41, 14, 61, 64, 43, 30], ⟨146, false, (300629/500000)⟩⟩]
def state41 : List Endpoint := [⟨146, false, (300629/500000)⟩, ⟨356, true, (158527/1000000)⟩, ⟨346, true, (82177/500000)⟩, ⟨157, true, (15233/125000)⟩, ⟨127, true, (266943/1000000)⟩, ⟨17, true, (157967/1000000)⟩, ⟨467, true, (8649/62500)⟩, ⟨567, true, (103747/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 30, 6, 56, 57, 55, 34], ⟨579, true, (128961/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [41, 31, 8, 4, 70, 69, 3], ⟨347, true, (114623/500000)⟩⟩, ⟨.polynomial 41, [80, 7, 58], ⟨14, true, (343967/1000000)⟩⟩, ⟨.polynomial 69, [54, 12, 77], ⟨568, false, (12931/31250)⟩⟩, ⟨.polynomial 64, [14, 75, 6], ⟨234, true, (6122/15625)⟩⟩, ⟨.polynomial 42, [15, 34, 6], ⟨235, true, (22251/50000)⟩⟩, ⟨.polynomial 70, [16, 33, 68], ⟨239, true, (484269/1000000)⟩⟩, ⟨.polynomial 44, [77, 11, 10], ⟨125, true, (481807/1000000)⟩⟩]
def state42 : List Endpoint := [⟨125, true, (481807/1000000)⟩, ⟨239, true, (484269/1000000)⟩, ⟨235, true, (22251/50000)⟩, ⟨234, true, (6122/15625)⟩, ⟨568, false, (12931/31250)⟩, ⟨14, true, (343967/1000000)⟩, ⟨347, true, (114623/500000)⟩, ⟨579, true, (128961/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 45, [78, 32, 7], ⟨259, true, (196873/500000)⟩⟩, ⟨.polynomial 46, [7, 70, 35], ⟨349, true, (86237/200000)⟩⟩, ⟨.polynomial 47, [35, 71, 9], ⟨359, true, (391231/1000000)⟩⟩, ⟨.polynomial 48, [76, 73, 26], ⟨139, true, (411131/1000000)⟩⟩, ⟨.polynomial 49, [19, 11, 66], ⟨569, true, (81427/250000)⟩⟩, ⟨.polynomial 71, [86, 3, 6, 80, 62], ⟨389, true, (128997/1000000)⟩⟩, ⟨.polynomial 3, [82, 76, 4, 79, 56], ⟨346, true, (82189/500000)⟩⟩, ⟨.polynomial 4, [81, 77, 4, 80, 57], ⟨356, true, (158541/1000000)⟩⟩]
def state43 : List Endpoint := [⟨356, true, (158541/1000000)⟩, ⟨346, true, (82189/500000)⟩, ⟨389, true, (128997/1000000)⟩, ⟨569, true, (81427/250000)⟩, ⟨139, true, (411131/1000000)⟩, ⟨359, true, (391231/1000000)⟩, ⟨349, true, (86237/200000)⟩, ⟨259, true, (196873/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 65, [39, 85, 95, 10, 68], ⟨245, true, (9961/50000)⟩⟩, ⟨.polynomial 6, [98, 85, 14, 33, 64], ⟨13, true, (22711/100000)⟩⟩, ⟨.polynomial 51, [0, 74, 15, 37, 62], ⟨17, true, (158413/1000000)⟩⟩, ⟨.polynomial 10, [87, 74, 7, 79, 62], ⟨149, true, (8223/62500)⟩⟩, ⟨.polynomial 72, [29, 83, 94, 4, 16], ⟨36, true, (118723/1000000)⟩⟩, ⟨.polynomial 73, [84, 38, 7, 30, 83, 97, 73], ⟨689, true, (143303/1000000)⟩⟩, ⟨.polynomial 15, [87, 50, 86, 94, 41, 93, 71], ⟨167, true, (78323/500000)⟩⟩, ⟨.polynomial 52, [46, 42, 93, 5, 100, 39, 66], ⟨27, true, (56279/250000)⟩⟩]
def state44 : List Endpoint := [⟨27, true, (56279/250000)⟩, ⟨167, true, (78323/500000)⟩, ⟨689, true, (143303/1000000)⟩, ⟨36, true, (118723/1000000)⟩, ⟨149, true, (8223/62500)⟩, ⟨17, true, (158413/1000000)⟩, ⟨13, true, (22711/100000)⟩, ⟨245, true, (9961/50000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 53, [33, 12, 11, 6, 41, 89, 67], ⟨69, true, (34133/125000)⟩⟩, ⟨.polynomial 54, [8, 90, 38, 41, 96, 91, 69], ⟨256, true, (152499/1000000)⟩⟩, ⟨.polynomial 55, [9, 45, 85, 42, 96, 94, 69], ⟨247, true, (7717/40000)⟩⟩, ⟨.polynomial 56, [1, 15, 14, 43, 18, 92, 70], ⟨269, true, (64659/250000)⟩⟩, ⟨.polynomial 23, [110, 41, 108, 99, 51, 13, 76], ⟨46, true, (95437/500000)⟩⟩, ⟨.polynomial 57, [84, 27, 17, 88, 18, 85, 72], ⟨479, true, (54729/500000)⟩⟩, ⟨.polynomial 66, [25, 33, 98, 100, 46, 89, 77], ⟨357, true, (169607/1000000)⟩⟩, ⟨.polynomial 58, [113, 42, 25, 105, 54, 94, 83], ⟨268, true, (55973/500000)⟩⟩]
def state45 : List Endpoint := [⟨268, true, (55973/500000)⟩, ⟨357, true, (169607/1000000)⟩, ⟨479, true, (54729/500000)⟩, ⟨46, true, (95437/500000)⟩, ⟨269, true, (64659/250000)⟩, ⟨247, true, (7717/40000)⟩, ⟨256, true, (152499/1000000)⟩, ⟨69, true, (34133/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨268, true, (55973/500000)⟩, ⟨357, true, (169607/1000000)⟩, ⟨479, true, (54729/500000)⟩, ⟨46, true, (95437/500000)⟩, ⟨269, true, (64659/250000)⟩, ⟨247, true, (7717/40000)⟩, ⟨256, true, (152499/1000000)⟩, ⟨69, true, (34133/125000)⟩, ⟨27, true, (56279/250000)⟩, ⟨167, true, (78323/500000)⟩, ⟨689, true, (143303/1000000)⟩, ⟨36, true, (118723/1000000)⟩, ⟨149, true, (8223/62500)⟩, ⟨17, true, (158413/1000000)⟩, ⟨13, true, (22711/100000)⟩, ⟨356, true, (158541/1000000)⟩, ⟨346, true, (82189/500000)⟩, ⟨569, true, (81427/250000)⟩, ⟨139, true, (411131/1000000)⟩, ⟨125, true, (481807/1000000)⟩, ⟨235, true, (22251/50000)⟩, ⟨347, true, (114623/500000)⟩, ⟨579, true, (128961/1000000)⟩, ⟨157, true, (15233/125000)⟩, ⟨127, true, (266943/1000000)⟩, ⟨467, true, (8649/62500)⟩, ⟨67, true, (32961/200000)⟩, ⟨56, true, (369703/1000000)⟩, ⟨236, true, (67227/500000)⟩, ⟨568, true, (201517/1000000)⟩, ⟨468, true, (163891/1000000)⟩, ⟨179, true, (126351/1000000)⟩, ⟨123, true, (9777/25000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (121363/200000)⟩, ⟨37, false, (61211/100000)⟩, ⟨139, false, (79892645475239/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (803659633/984390625)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (2546652098509/3921875000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 24, 26, 30, 31, 35, 36, 38, 40, 41, 42, 43, 44, 46, 48, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 60, [20, 31, 19, 56, 32, 22, 38], ⟨279, true, (86407/500000)⟩⟩, ⟨.polynomial 25, [9, 73, 66], ⟨25, true, (102779/250000)⟩⟩, ⟨.polynomial 26, [13, 28, 61], ⟨37, true, (23533/62500)⟩⟩, ⟨.polynomial 27, [76, 16, 54], ⟨14, true, (344413/1000000)⟩⟩, ⟨.polynomial 28, [7, 73, 34], ⟨48, true, (89553/200000)⟩⟩, ⟨.polynomial 29, [33, 71, 21], ⟨234, true, (48979/125000)⟩⟩, ⟨.polynomial 61, [34, 10, 63], ⟨239, true, (48609/100000)⟩⟩, ⟨.polynomial 62, [73, 7, 37], ⟨248, true, (368837/1000000)⟩⟩]
def state46 : List Endpoint := [⟨248, true, (368837/1000000)⟩, ⟨239, true, (48609/100000)⟩, ⟨234, true, (48979/125000)⟩, ⟨48, true, (89553/200000)⟩, ⟨14, true, (344413/1000000)⟩, ⟨37, true, (23533/62500)⟩, ⟨25, true, (102779/250000)⟩, ⟨279, true, (86407/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 32, [14, 8, 37], ⟨258, true, (232981/500000)⟩⟩, ⟨.polynomial 67, [74, 8, 31], ⟨259, true, (15791/40000)⟩⟩, ⟨.polynomial 33, [31, 66, 12], ⟨349, true, (53963/125000)⟩⟩, ⟨.polynomial 34, [12, 67, 33], ⟨359, true, (24473/62500)⟩⟩, ⟨.polynomial 35, [72, 71, 21], ⟨137, true, (171323/500000)⟩⟩, ⟨.polynomial 37, [64, 38, 22], ⟨146, true, (38803/100000)⟩⟩, ⟨.polynomial 68, [4, 62], ⟨59, true, (2253/15625)⟩⟩, ⟨.polynomial 38, [9], ⟨123, true, (48979/125000)⟩⟩]
def state47 : List Endpoint := [⟨123, true, (48979/125000)⟩, ⟨59, true, (2253/15625)⟩, ⟨146, true, (38803/100000)⟩, ⟨137, true, (171323/500000)⟩, ⟨359, true, (24473/62500)⟩, ⟨349, true, (53963/125000)⟩, ⟨259, true, (15791/40000)⟩, ⟨258, true, (232981/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [64, 81, 88, 24, 11, 8, 69], ⟨478, true, (36663/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [65, 82, 89, 25, 88, 8], ⟨578, true, (166131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 33, 45, 29, 88, 36, 68], ⟨169, true, (113593/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 20, 91, 16, 89, 37, 69], ⟨179, true, (25351/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [56, 79, 46, 31, 94, 84, 74], ⟨456, true, (129473/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [57, 80, 47, 32, 16, 83, 4], ⟨468, true, (164417/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [58, 81, 48, 33, 93, 55, 4], ⟨568, true, (20163/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [68, 33, 30, 92, 100, 91, 16], ⟨236, true, (33677/250000)⟩⟩]
def state48 : List Endpoint := [⟨236, true, (33677/250000)⟩, ⟨568, true, (20163/100000)⟩, ⟨468, true, (164417/1000000)⟩, ⟨456, true, (129473/1000000)⟩, ⟨179, true, (25351/200000)⟩, ⟨169, true, (113593/500000)⟩, ⟨578, true, (166131/1000000)⟩, ⟨478, true, (36663/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [68, 40, 90, 0, 32, 21, 97], ⟨67, true, (165857/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [69, 41, 91, 1, 90, 26, 79], ⟨567, true, (51897/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [67, 4, 26, 92, 24, 100, 97], ⟨56, true, (370391/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [67, 50, 51, 92, 93, 6, 13], ⟨467, true, (138533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [67, 79, 15, 49, 42, 24], ⟨17, true, (79369/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [68, 80, 16, 50, 13, 96], ⟨127, true, (66819/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [69, 81, 17, 51, 91, 85], ⟨157, true, (60959/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [68, 12, 88, 91, 94, 20], ⟨346, true, (164453/1000000)⟩⟩]
def state49 : List Endpoint := [⟨346, true, (164453/1000000)⟩, ⟨157, true, (60959/500000)⟩, ⟨127, true, (66819/250000)⟩, ⟨17, true, (79369/500000)⟩, ⟨467, true, (138533/1000000)⟩, ⟨56, true, (370391/1000000)⟩, ⟨567, true, (51897/500000)⟩, ⟨67, true, (165857/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨346, true, (164453/1000000)⟩, ⟨157, true, (60959/500000)⟩, ⟨127, true, (66819/250000)⟩, ⟨17, true, (79369/500000)⟩, ⟨467, true, (138533/1000000)⟩, ⟨56, true, (370391/1000000)⟩, ⟨567, true, (51897/500000)⟩, ⟨67, true, (165857/1000000)⟩, ⟨236, true, (33677/250000)⟩, ⟨568, true, (20163/100000)⟩, ⟨468, true, (164417/1000000)⟩, ⟨456, true, (129473/1000000)⟩, ⟨179, true, (25351/200000)⟩, ⟨169, true, (113593/500000)⟩, ⟨123, true, (48979/125000)⟩, ⟨59, true, (2253/15625)⟩, ⟨137, true, (171323/500000)⟩, ⟨359, true, (24473/62500)⟩, ⟨25, true, (102779/250000)⟩, ⟨279, true, (86407/500000)⟩, ⟨357, true, (169607/1000000)⟩, ⟨479, true, (54729/500000)⟩, ⟨269, true, (64659/250000)⟩, ⟨247, true, (7717/40000)⟩, ⟨256, true, (152499/1000000)⟩, ⟨167, true, (78323/500000)⟩, ⟨149, true, (8223/62500)⟩, ⟨569, true, (81427/250000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (121363/200000)⟩, ⟨37, false, (61211/100000)⟩, ⟨139, false, (79892645475239/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (803659633/984390625)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (2546652098509/3921875000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 30, 31, 33, 34, 36, 37, 38, 41, 44, 49, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [32, 13, 52, 55, 56, 17], ⟨356, true, (15859/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [33, 14, 53, 56, 35, 27], ⟨146, false, (30059/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 27, 6, 48, 49, 47, 29], ⟨579, true, (64499/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [33, 28, 9, 4, 62, 61, 3], ⟨347, true, (114657/500000)⟩⟩, ⟨.polynomial 41, [72, 7, 50], ⟨14, true, (172369/500000)⟩⟩, ⟨.polynomial 69, [46, 10, 69], ⟨568, false, (25819/62500)⟩⟩, ⟨.polynomial 64, [14, 67, 6], ⟨234, true, (392161/1000000)⟩⟩, ⟨.polynomial 42, [15, 31, 6], ⟨235, true, (445797/1000000)⟩⟩]
def state50 : List Endpoint := [⟨235, true, (445797/1000000)⟩, ⟨234, true, (392161/1000000)⟩, ⟨568, false, (25819/62500)⟩, ⟨14, true, (172369/500000)⟩, ⟨347, true, (114657/500000)⟩, ⟨579, true, (64499/500000)⟩, ⟨146, false, (30059/50000)⟩, ⟨356, true, (15859/100000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 70, [16, 30, 60], ⟨239, true, (60793/125000)⟩⟩, ⟨.polynomial 44, [69, 11, 10], ⟨125, true, (241097/500000)⟩⟩, ⟨.polynomial 45, [70, 29, 7], ⟨259, true, (98703/250000)⟩⟩, ⟨.polynomial 46, [7, 62, 32], ⟨349, true, (107943/250000)⟩⟩, ⟨.polynomial 47, [32, 63, 9], ⟨359, true, (78321/200000)⟩⟩, ⟨.polynomial 48, [68, 65, 26], ⟨139, true, (206593/500000)⟩⟩, ⟨.polynomial 49, [20, 11, 58], ⟨569, true, (10181/31250)⟩⟩, ⟨.polynomial 71, [78, 3, 6, 72, 54], ⟨389, true, (32343/250000)⟩⟩]
def state51 : List Endpoint := [⟨389, true, (32343/250000)⟩, ⟨569, true, (10181/31250)⟩, ⟨139, true, (206593/500000)⟩, ⟨359, true, (78321/200000)⟩, ⟨349, true, (107943/250000)⟩, ⟨259, true, (98703/250000)⟩, ⟨125, true, (241097/500000)⟩, ⟨239, true, (60793/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 3, [74, 68, 4, 71, 48], ⟨346, true, (164463/1000000)⟩⟩, ⟨.polynomial 4, [73, 69, 4, 72, 49], ⟨356, true, (31719/200000)⟩⟩, ⟨.polynomial 65, [36, 77, 87, 10, 60], ⟨245, true, (199833/1000000)⟩⟩, ⟨.polynomial 6, [90, 77, 14, 33, 56], ⟨13, true, (227749/1000000)⟩⟩, ⟨.polynomial 51, [0, 66, 15, 36, 54], ⟨17, true, (39733/250000)⟩⟩, ⟨.polynomial 10, [79, 66, 7, 71, 54], ⟨149, true, (65929/500000)⟩⟩, ⟨.polynomial 72, [27, 75, 86, 4, 16], ⟨36, true, (119087/1000000)⟩⟩, ⟨.polynomial 73, [76, 38, 7, 28, 75, 89, 65], ⟨689, true, (71803/500000)⟩⟩]
def state52 : List Endpoint := [⟨689, true, (71803/500000)⟩, ⟨36, true, (119087/1000000)⟩, ⟨149, true, (65929/500000)⟩, ⟨17, true, (39733/250000)⟩, ⟨13, true, (227749/1000000)⟩, ⟨245, true, (199833/1000000)⟩, ⟨356, true, (31719/200000)⟩, ⟨346, true, (164463/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 15, [79, 47, 78, 86, 40, 85, 63], ⟨167, true, (78411/500000)⟩⟩, ⟨.polynomial 52, [43, 41, 85, 5, 92, 39, 58], ⟨27, true, (226457/1000000)⟩⟩, ⟨.polynomial 53, [31, 12, 11, 6, 41, 81, 59], ⟨69, true, (137279/500000)⟩⟩, ⟨.polynomial 54, [8, 82, 38, 41, 88, 83, 61], ⟨256, true, (152719/1000000)⟩⟩, ⟨.polynomial 55, [9, 44, 77, 42, 88, 86, 61], ⟨247, true, (48333/250000)⟩⟩, ⟨.polynomial 56, [1, 15, 14, 43, 18, 84, 62], ⟨269, true, (259527/1000000)⟩⟩, ⟨.polynomial 23, [102, 41, 100, 91, 48, 13, 68], ⟨46, true, (95749/500000)⟩⟩, ⟨.polynomial 57, [76, 27, 17, 80, 18, 77, 64], ⟨479, true, (109723/1000000)⟩⟩]
def state53 : List Endpoint := [⟨479, true, (109723/1000000)⟩, ⟨46, true, (95749/500000)⟩, ⟨269, true, (259527/1000000)⟩, ⟨247, true, (48333/250000)⟩, ⟨256, true, (152719/1000000)⟩, ⟨69, true, (137279/500000)⟩, ⟨27, true, (226457/1000000)⟩, ⟨167, true, (78411/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 66, [25, 33, 90, 92, 46, 81, 69], ⟨357, true, (1061/6250)⟩⟩, ⟨.polynomial 58, [105, 42, 25, 97, 51, 86, 75], ⟨268, true, (28079/250000)⟩⟩, ⟨.polynomial 60, [26, 46, 24, 85, 48, 31, 67], ⟨279, true, (1733/10000)⟩⟩, ⟨.polynomial 25, [9, 102, 95], ⟨25, true, (412457/1000000)⟩⟩, ⟨.polynomial 26, [13, 43, 90], ⟨37, true, (47243/125000)⟩⟩, ⟨.polynomial 27, [105, 16, 83], ⟨14, true, (86233/250000)⟩⟩, ⟨.polynomial 28, [7, 102, 48], ⟨48, true, (89783/200000)⟩⟩, ⟨.polynomial 29, [47, 100, 22], ⟨234, true, (392171/1000000)⟩⟩]
def state54 : List Endpoint := [⟨234, true, (392171/1000000)⟩, ⟨48, true, (89783/200000)⟩, ⟨14, true, (86233/250000)⟩, ⟨37, true, (47243/125000)⟩, ⟨25, true, (412457/1000000)⟩, ⟨279, true, (1733/10000)⟩, ⟨268, true, (28079/250000)⟩, ⟨357, true, (1061/6250)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨234, true, (392171/1000000)⟩, ⟨48, true, (89783/200000)⟩, ⟨14, true, (86233/250000)⟩, ⟨37, true, (47243/125000)⟩, ⟨25, true, (412457/1000000)⟩, ⟨279, true, (1733/10000)⟩, ⟨268, true, (28079/250000)⟩, ⟨357, true, (1061/6250)⟩, ⟨479, true, (109723/1000000)⟩, ⟨269, true, (259527/1000000)⟩, ⟨247, true, (48333/250000)⟩, ⟨256, true, (152719/1000000)⟩, ⟨69, true, (137279/500000)⟩, ⟨27, true, (226457/1000000)⟩, ⟨167, true, (78411/500000)⟩, ⟨689, true, (71803/500000)⟩, ⟨36, true, (119087/1000000)⟩, ⟨149, true, (65929/500000)⟩, ⟨13, true, (227749/1000000)⟩, ⟨356, true, (31719/200000)⟩, ⟨346, true, (164463/1000000)⟩, ⟨569, true, (10181/31250)⟩, ⟨139, true, (206593/500000)⟩, ⟨347, true, (114657/500000)⟩, ⟨579, true, (64499/500000)⟩, ⟨157, true, (60959/500000)⟩, ⟨127, true, (66819/250000)⟩, ⟨467, true, (138533/1000000)⟩, ⟨56, true, (370391/1000000)⟩, ⟨67, true, (165857/1000000)⟩, ⟨236, true, (33677/250000)⟩, ⟨568, true, (20163/100000)⟩, ⟨468, true, (164417/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (121363/200000)⟩, ⟨37, false, (61211/100000)⟩, ⟨139, false, (79892645475239/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (803659633/984390625)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (2546652098509/3921875000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 25, 26, 36, 37, 41, 42, 44, 45, 47, 48, 49, 50, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 61, [30, 9, 57], ⟨239, true, (97447/200000)⟩⟩, ⟨.polynomial 62, [67, 7, 33], ⟨248, true, (369733/1000000)⟩⟩, ⟨.polynomial 32, [13, 8, 33], ⟨258, true, (93333/200000)⟩⟩, ⟨.polynomial 67, [68, 8, 27], ⟨259, true, (197649/500000)⟩⟩, ⟨.polynomial 33, [27, 60, 12], ⟨349, true, (432037/1000000)⟩⟩, ⟨.polynomial 34, [12, 61, 29], ⟨359, true, (195879/500000)⟩⟩, ⟨.polynomial 35, [66, 65, 20], ⟨137, true, (171411/500000)⟩⟩, ⟨.polynomial 37, [58, 34, 21], ⟨146, true, (77671/200000)⟩⟩]
def state55 : List Endpoint := [⟨146, true, (77671/200000)⟩, ⟨137, true, (171411/500000)⟩, ⟨359, true, (195879/500000)⟩, ⟨349, true, (432037/1000000)⟩, ⟨259, true, (197649/500000)⟩, ⟨258, true, (93333/200000)⟩, ⟨248, true, (369733/1000000)⟩, ⟨239, true, (97447/200000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 68, [4, 56], ⟨59, true, (2256/15625)⟩⟩, ⟨.polynomial 38, [9], ⟨123, true, (392171/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [58, 75, 82, 23, 11, 8, 63], ⟨478, true, (22951/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [59, 76, 83, 24, 82, 8], ⟨578, true, (166231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 31, 40, 28, 82, 34, 62], ⟨169, true, (14269/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 20, 85, 16, 83, 35, 63], ⟨179, true, (126973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [50, 73, 43, 30, 88, 78, 68], ⟨456, true, (5181/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [51, 74, 44, 31, 16, 77, 4], ⟨468, true, (164703/1000000)⟩⟩]
def state56 : List Endpoint := [⟨468, true, (164703/1000000)⟩, ⟨456, true, (5181/40000)⟩, ⟨179, true, (126973/1000000)⟩, ⟨169, true, (14269/62500)⟩, ⟨578, true, (166231/1000000)⟩, ⟨478, true, (22951/125000)⟩, ⟨123, true, (392171/1000000)⟩, ⟨59, true, (2256/15625)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [52, 75, 45, 32, 87, 49, 4], ⟨568, true, (20169/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [62, 32, 29, 86, 94, 85, 16], ⟨236, true, (13483/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [62, 38, 84, 0, 31, 21, 91], ⟨67, true, (20801/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [63, 39, 85, 1, 84, 26, 73], ⟨567, true, (12977/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [61, 4, 26, 86, 24, 94, 91], ⟨56, true, (185391/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [61, 46, 47, 86, 87, 6, 13], ⟨467, true, (69301/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [61, 73, 15, 45, 40, 24], ⟨17, true, (79539/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [62, 74, 16, 46, 13, 90], ⟨127, true, (66857/250000)⟩⟩]
def state57 : List Endpoint := [⟨127, true, (66857/250000)⟩, ⟨17, true, (79539/500000)⟩, ⟨467, true, (69301/500000)⟩, ⟨56, true, (185391/500000)⟩, ⟨567, true, (12977/125000)⟩, ⟨67, true, (20801/125000)⟩, ⟨236, true, (13483/100000)⟩, ⟨568, true, (20169/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [63, 75, 17, 47, 85, 79], ⟨157, true, (121943/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [62, 12, 82, 85, 88, 20], ⟨346, true, (82251/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [63, 13, 83, 86, 87, 20], ⟨356, true, (79309/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [64, 14, 84, 87, 66, 44], ⟨146, false, (300569/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 42, 6, 79, 80, 78, 49], ⟨579, true, (64507/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [64, 43, 9, 4, 93, 92, 3], ⟨347, true, (114673/500000)⟩⟩, ⟨.polynomial 41, [103, 7, 81], ⟨14, true, (172539/500000)⟩⟩, ⟨.polynomial 69, [77, 10, 100], ⟨568, false, (412713/1000000)⟩⟩]
def state58 : List Endpoint := [⟨568, false, (412713/1000000)⟩, ⟨14, true, (172539/500000)⟩, ⟨347, true, (114673/500000)⟩, ⟨579, true, (64507/500000)⟩, ⟨146, false, (300569/500000)⟩, ⟨356, true, (79309/500000)⟩, ⟨346, true, (82251/500000)⟩, ⟨157, true, (121943/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨568, false, (412713/1000000)⟩, ⟨14, true, (172539/500000)⟩, ⟨347, true, (114673/500000)⟩, ⟨579, true, (64507/500000)⟩, ⟨356, true, (79309/500000)⟩, ⟨346, true, (82251/500000)⟩, ⟨157, true, (121943/1000000)⟩, ⟨127, true, (66857/250000)⟩, ⟨467, true, (69301/500000)⟩, ⟨56, true, (185391/500000)⟩, ⟨567, true, (12977/125000)⟩, ⟨67, true, (20801/125000)⟩, ⟨236, true, (13483/100000)⟩, ⟨568, true, (20169/100000)⟩, ⟨468, true, (164703/1000000)⟩, ⟨456, true, (5181/40000)⟩, ⟨179, true, (126973/1000000)⟩, ⟨169, true, (14269/62500)⟩, ⟨123, true, (392171/1000000)⟩, ⟨59, true, (2256/15625)⟩, ⟨137, true, (171411/500000)⟩, ⟨25, true, (412457/1000000)⟩, ⟨279, true, (1733/10000)⟩, ⟨357, true, (1061/6250)⟩, ⟨479, true, (109723/1000000)⟩, ⟨269, true, (259527/1000000)⟩, ⟨247, true, (48333/250000)⟩, ⟨256, true, (152719/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (121363/200000)⟩, ⟨37, false, (61211/100000)⟩, ⟨139, false, (79892645475239/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (803659633/984390625)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (2546652098509/3921875000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25, 36, 37, 39, 40, 41, 42, 43, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 64, [12, 61, 5], ⟨234, true, (98083/250000)⟩⟩, ⟨.polynomial 42, [13, 28, 5], ⟨235, true, (446167/1000000)⟩⟩, ⟨.polynomial 70, [14, 27, 54], ⟨239, true, (487357/1000000)⟩⟩, ⟨.polynomial 44, [63, 10, 9], ⟨125, true, (482371/1000000)⟩⟩, ⟨.polynomial 45, [64, 26, 7], ⟨259, true, (197657/500000)⟩⟩, ⟨.polynomial 46, [7, 56, 29], ⟨349, true, (432069/1000000)⟩⟩, ⟨.polynomial 47, [29, 57, 9], ⟨359, true, (195887/500000)⟩⟩, ⟨.polynomial 48, [62, 59, 24], ⟨139, true, (12947/31250)⟩⟩]
def state59 : List Endpoint := [⟨139, true, (12947/31250)⟩, ⟨359, true, (195887/500000)⟩, ⟨349, true, (432069/1000000)⟩, ⟨259, true, (197657/500000)⟩, ⟨125, true, (482371/1000000)⟩, ⟨239, true, (487357/1000000)⟩, ⟨235, true, (446167/1000000)⟩, ⟨234, true, (98083/250000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 49, [18, 11, 52], ⟨569, true, (32583/100000)⟩⟩, ⟨.polynomial 71, [72, 3, 6, 66, 48], ⟨389, true, (129557/1000000)⟩⟩, ⟨.polynomial 3, [68, 62, 4, 65, 42], ⟨346, true, (164507/1000000)⟩⟩, ⟨.polynomial 4, [67, 63, 4, 66, 43], ⟨356, true, (7931/50000)⟩⟩, ⟨.polynomial 65, [33, 71, 81, 10, 54], ⟨245, true, (200139/1000000)⟩⟩, ⟨.polynomial 6, [84, 71, 14, 31, 50], ⟨13, true, (45607/200000)⟩⟩, ⟨.polynomial 51, [0, 60, 15, 34, 48], ⟨17, true, (31833/200000)⟩⟩, ⟨.polynomial 10, [73, 60, 7, 65, 48], ⟨149, true, (26403/200000)⟩⟩]
def state60 : List Endpoint := [⟨149, true, (26403/200000)⟩, ⟨17, true, (31833/200000)⟩, ⟨13, true, (45607/200000)⟩, ⟨245, true, (200139/1000000)⟩, ⟨356, true, (7931/50000)⟩, ⟨346, true, (164507/1000000)⟩, ⟨389, true, (129557/1000000)⟩, ⟨569, true, (32583/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 72, [25, 69, 80, 4, 16], ⟨36, true, (59647/500000)⟩⟩, ⟨.polynomial 73, [70, 36, 7, 26, 69, 83, 59], ⟨689, true, (71881/500000)⟩⟩, ⟨.polynomial 15, [73, 44, 72, 80, 38, 79, 57], ⟨167, true, (19613/125000)⟩⟩, ⟨.polynomial 52, [40, 39, 79, 5, 86, 37, 52], ⟨27, true, (22713/100000)⟩⟩, ⟨.polynomial 53, [29, 12, 11, 6, 39, 75, 53], ⟨69, true, (34419/125000)⟩⟩, ⟨.polynomial 54, [8, 76, 36, 39, 82, 77, 55], ⟨256, true, (6113/40000)⟩⟩, ⟨.polynomial 55, [9, 42, 71, 40, 82, 80, 55], ⟨247, true, (193527/1000000)⟩⟩, ⟨.polynomial 56, [1, 15, 14, 41, 18, 78, 56], ⟨269, true, (259969/1000000)⟩⟩]
def state61 : List Endpoint := [⟨269, true, (259969/1000000)⟩, ⟨247, true, (193527/1000000)⟩, ⟨256, true, (6113/40000)⟩, ⟨69, true, (34419/125000)⟩, ⟨27, true, (22713/100000)⟩, ⟨167, true, (19613/125000)⟩, ⟨689, true, (71881/500000)⟩, ⟨36, true, (59647/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 23, [96, 39, 94, 85, 45, 13, 62], ⟨46, true, (95911/500000)⟩⟩, ⟨.polynomial 57, [70, 27, 17, 74, 18, 71, 58], ⟨479, true, (109863/1000000)⟩⟩, ⟨.polynomial 66, [25, 32, 84, 86, 44, 75, 63], ⟨357, true, (169831/1000000)⟩⟩, ⟨.polynomial 58, [99, 40, 25, 91, 48, 80, 69], ⟨268, true, (14063/125000)⟩⟩, ⟨.polynomial 60, [26, 44, 24, 79, 46, 31, 61], ⟨279, true, (8677/50000)⟩⟩, ⟨.polynomial 25, [9, 96, 89], ⟨25, true, (41313/100000)⟩⟩, ⟨.polynomial 26, [13, 41, 84], ⟨37, true, (189351/500000)⟩⟩, ⟨.polynomial 27, [99, 16, 77], ⟨14, true, (69033/200000)⟩⟩]
def state62 : List Endpoint := [⟨14, true, (69033/200000)⟩, ⟨37, true, (189351/500000)⟩, ⟨25, true, (41313/100000)⟩, ⟨279, true, (8677/50000)⟩, ⟨268, true, (14063/125000)⟩, ⟨357, true, (169831/1000000)⟩, ⟨479, true, (109863/1000000)⟩, ⟨46, true, (95911/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 28, [7, 96, 46], ⟨48, true, (17981/40000)⟩⟩, ⟨.polynomial 29, [45, 94, 22], ⟨234, true, (392337/1000000)⟩⟩, ⟨.polynomial 61, [46, 10, 86], ⟨239, true, (487799/1000000)⟩⟩, ⟨.polynomial 62, [96, 7, 49], ⟨248, true, (370207/1000000)⟩⟩, ⟨.polynomial 32, [14, 8, 49], ⟨258, true, (467019/1000000)⟩⟩, ⟨.polynomial 67, [97, 8, 40], ⟨259, true, (197777/500000)⟩⟩, ⟨.polynomial 33, [40, 89, 12], ⟨349, true, (432209/1000000)⟩⟩, ⟨.polynomial 34, [12, 90, 42], ⟨359, true, (78369/200000)⟩⟩]
def state63 : List Endpoint := [⟨359, true, (78369/200000)⟩, ⟨349, true, (432209/1000000)⟩, ⟨259, true, (197777/500000)⟩, ⟨258, true, (467019/1000000)⟩, ⟨248, true, (370207/1000000)⟩, ⟨239, true, (487799/1000000)⟩, ⟨234, true, (392337/1000000)⟩, ⟨48, true, (17981/40000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨359, true, (78369/200000)⟩, ⟨349, true, (432209/1000000)⟩, ⟨259, true, (197777/500000)⟩, ⟨258, true, (467019/1000000)⟩, ⟨248, true, (370207/1000000)⟩, ⟨239, true, (487799/1000000)⟩, ⟨234, true, (392337/1000000)⟩, ⟨48, true, (17981/40000)⟩, ⟨14, true, (69033/200000)⟩, ⟨37, true, (189351/500000)⟩, ⟨25, true, (41313/100000)⟩, ⟨279, true, (8677/50000)⟩, ⟨268, true, (14063/125000)⟩, ⟨357, true, (169831/1000000)⟩, ⟨479, true, (109863/1000000)⟩, ⟨269, true, (259969/1000000)⟩, ⟨247, true, (193527/1000000)⟩, ⟨256, true, (6113/40000)⟩, ⟨69, true, (34419/125000)⟩, ⟨27, true, (22713/100000)⟩, ⟨167, true, (19613/125000)⟩, ⟨689, true, (71881/500000)⟩, ⟨36, true, (59647/500000)⟩, ⟨149, true, (26403/200000)⟩, ⟨13, true, (45607/200000)⟩, ⟨356, true, (7931/50000)⟩, ⟨346, true, (164507/1000000)⟩, ⟨569, true, (32583/100000)⟩, ⟨139, true, (12947/31250)⟩, ⟨347, true, (114673/500000)⟩, ⟨157, true, (121943/1000000)⟩, ⟨127, true, (66857/250000)⟩, ⟨467, true, (69301/500000)⟩, ⟨56, true, (185391/500000)⟩, ⟨67, true, (20801/125000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (121363/200000)⟩, ⟨37, false, (61211/100000)⟩, ⟨139, false, (79892645475239/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (803659633/984390625)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (2546652098509/3921875000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 31, 32, 42, 46, 47, 48, 49, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 35, [62, 61, 20], ⟨137, true, (42863/125000)⟩⟩, ⟨.polynomial 37, [54, 33, 21], ⟨146, true, (194253/500000)⟩⟩, ⟨.polynomial 68, [4, 52], ⟨59, true, (144477/1000000)⟩⟩, ⟨.polynomial 38, [9], ⟨123, true, (392337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [54, 71, 78, 23, 11, 8, 59], ⟨478, true, (183763/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [55, 72, 79, 24, 78, 8], ⟨578, true, (83141/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [55, 31, 39, 28, 78, 34, 58], ⟨169, true, (5723/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 20, 81, 16, 79, 35, 59], ⟨179, true, (127091/1000000)⟩⟩]
def state64 : List Endpoint := [⟨179, true, (127091/1000000)⟩, ⟨169, true, (5723/25000)⟩, ⟨578, true, (83141/500000)⟩, ⟨478, true, (183763/1000000)⟩, ⟨123, true, (392337/1000000)⟩, ⟨59, true, (144477/1000000)⟩, ⟨146, true, (194253/500000)⟩, ⟨137, true, (42863/125000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [46, 69, 42, 30, 84, 74, 64], ⟨456, true, (8097/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [47, 70, 43, 31, 16, 73, 4], ⟨468, true, (20607/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [48, 71, 44, 32, 83, 45, 4], ⟨568, true, (201723/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [58, 32, 29, 82, 90, 81, 16], ⟨236, true, (134889/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 38, 80, 0, 31, 21, 87], ⟨67, true, (166691/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [59, 39, 81, 1, 80, 26, 69], ⟨567, true, (51913/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [57, 4, 26, 82, 24, 90, 87], ⟨56, true, (370981/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [57, 45, 46, 82, 83, 6, 13], ⟨467, true, (27727/200000)⟩⟩]
def state65 : List Endpoint := [⟨467, true, (27727/200000)⟩, ⟨56, true, (370981/1000000)⟩, ⟨567, true, (51913/500000)⟩, ⟨67, true, (166691/1000000)⟩, ⟨236, true, (134889/1000000)⟩, ⟨568, true, (201723/1000000)⟩, ⟨468, true, (20607/125000)⟩, ⟨456, true, (8097/62500)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [57, 69, 15, 45, 40, 24], ⟨17, true, (159231/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [58, 70, 16, 46, 13, 86], ⟨127, true, (267499/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [59, 71, 17, 47, 81, 75], ⟨157, true, (60977/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [58, 12, 78, 81, 84, 20], ⟨346, true, (164527/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [59, 13, 79, 82, 83, 20], ⟨356, true, (15863/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [60, 14, 80, 83, 62, 44], ⟨146, false, (120223/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 42, 6, 75, 76, 74, 49], ⟨579, true, (129021/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [60, 43, 9, 4, 89, 88, 3], ⟨347, true, (229361/1000000)⟩⟩]
def state66 : List Endpoint := [⟨347, true, (229361/1000000)⟩, ⟨579, true, (129021/1000000)⟩, ⟨146, false, (120223/200000)⟩, ⟨356, true, (15863/100000)⟩, ⟨346, true, (164527/1000000)⟩, ⟨157, true, (60977/500000)⟩, ⟨127, true, (267499/1000000)⟩, ⟨17, true, (159231/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨347, true, (229361/1000000)⟩, ⟨579, true, (129021/1000000)⟩, ⟨356, true, (15863/100000)⟩, ⟨346, true, (164527/1000000)⟩, ⟨157, true, (60977/500000)⟩, ⟨127, true, (267499/1000000)⟩, ⟨17, true, (159231/1000000)⟩, ⟨467, true, (27727/200000)⟩, ⟨56, true, (370981/1000000)⟩, ⟨567, true, (51913/500000)⟩, ⟨67, true, (166691/1000000)⟩, ⟨236, true, (134889/1000000)⟩, ⟨568, true, (201723/1000000)⟩, ⟨468, true, (20607/125000)⟩, ⟨456, true, (8097/62500)⟩, ⟨179, true, (127091/1000000)⟩, ⟨169, true, (5723/25000)⟩, ⟨123, true, (392337/1000000)⟩, ⟨59, true, (144477/1000000)⟩, ⟨137, true, (42863/125000)⟩, ⟨25, true, (41313/100000)⟩, ⟨279, true, (8677/50000)⟩, ⟨357, true, (169831/1000000)⟩, ⟨479, true, (109863/1000000)⟩, ⟨269, true, (259969/1000000)⟩, ⟨247, true, (193527/1000000)⟩, ⟨256, true, (6113/40000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (121363/200000)⟩, ⟨37, false, (61211/100000)⟩, ⟨139, false, (79892645475239/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (803659633/984390625)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (2546652098509/3921875000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 34, 35, 37, 38, 39, 40, 41, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 41, [66, 6, 44], ⟨14, true, (345231/1000000)⟩⟩, ⟨.polynomial 69, [40, 9, 63], ⟨568, false, (206257/500000)⟩⟩, ⟨.polynomial 64, [13, 61, 5], ⟨234, true, (12263/31250)⟩⟩, ⟨.polynomial 42, [14, 29, 5], ⟨235, true, (55793/125000)⟩⟩, ⟨.polynomial 70, [15, 28, 54], ⟨239, true, (243929/500000)⟩⟩, ⟨.polynomial 44, [63, 10, 9], ⟨125, true, (482453/1000000)⟩⟩, ⟨.polynomial 45, [64, 27, 7], ⟨259, true, (395561/1000000)⟩⟩, ⟨.polynomial 46, [7, 56, 30], ⟨349, true, (13507/31250)⟩⟩]
def state67 : List Endpoint := [⟨349, true, (13507/31250)⟩, ⟨259, true, (395561/1000000)⟩, ⟨125, true, (482453/1000000)⟩, ⟨239, true, (243929/500000)⟩, ⟨235, true, (55793/125000)⟩, ⟨234, true, (12263/31250)⟩, ⟨568, false, (206257/500000)⟩, ⟨14, true, (345231/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 47, [30, 57, 9], ⟨359, true, (97963/250000)⟩⟩, ⟨.polynomial 48, [62, 59, 25], ⟨139, true, (10373/25000)⟩⟩, ⟨.polynomial 49, [19, 11, 52], ⟨569, true, (325847/1000000)⟩⟩, ⟨.polynomial 71, [72, 3, 6, 66, 48], ⟨389, true, (129649/1000000)⟩⟩, ⟨.polynomial 3, [68, 62, 4, 65, 43], ⟨346, true, (164529/1000000)⟩⟩, ⟨.polynomial 4, [67, 63, 4, 66, 44], ⟨356, true, (158631/1000000)⟩⟩, ⟨.polynomial 65, [34, 71, 81, 10, 54], ⟨245, true, (200291/1000000)⟩⟩, ⟨.polynomial 6, [84, 71, 14, 32, 50], ⟨13, true, (228169/1000000)⟩⟩]
def state68 : List Endpoint := [⟨13, true, (228169/1000000)⟩, ⟨245, true, (200291/1000000)⟩, ⟨356, true, (158631/1000000)⟩, ⟨346, true, (164529/1000000)⟩, ⟨389, true, (129649/1000000)⟩, ⟨569, true, (325847/1000000)⟩, ⟨139, true, (10373/25000)⟩, ⟨359, true, (97963/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 51, [0, 60, 15, 35, 49], ⟨17, true, (159271/1000000)⟩⟩, ⟨.polynomial 10, [73, 60, 7, 65, 49], ⟨149, true, (66051/500000)⟩⟩, ⟨.polynomial 72, [26, 69, 80, 4, 16], ⟨36, true, (119399/1000000)⟩⟩, ⟨.polynomial 73, [70, 37, 7, 27, 69, 83, 59], ⟨689, true, (899/6250)⟩⟩, ⟨.polynomial 15, [73, 45, 72, 80, 39, 79, 57], ⟨167, true, (156943/1000000)⟩⟩, ⟨.polynomial 52, [41, 40, 79, 5, 86, 38, 53], ⟨27, true, (28433/125000)⟩⟩, ⟨.polynomial 53, [30, 12, 11, 6, 40, 75, 54], ⟨69, true, (275771/1000000)⟩⟩, ⟨.polynomial 54, [8, 76, 37, 40, 82, 77, 56], ⟨256, true, (76439/500000)⟩⟩]
def state69 : List Endpoint := [⟨256, true, (76439/500000)⟩, ⟨69, true, (275771/1000000)⟩, ⟨27, true, (28433/125000)⟩, ⟨167, true, (156943/1000000)⟩, ⟨689, true, (899/6250)⟩, ⟨36, true, (119399/1000000)⟩, ⟨149, true, (66051/500000)⟩, ⟨17, true, (159271/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 55, [9, 43, 71, 41, 82, 80, 56], ⟨247, true, (193623/1000000)⟩⟩, ⟨.polynomial 56, [1, 15, 14, 42, 18, 78, 57], ⟨269, true, (260197/1000000)⟩⟩, ⟨.polynomial 23, [96, 40, 94, 85, 46, 13, 62], ⟨46, true, (11999/62500)⟩⟩, ⟨.polynomial 57, [70, 27, 17, 74, 18, 71, 59], ⟨479, true, (54969/500000)⟩⟩, ⟨.polynomial 66, [25, 32, 84, 86, 45, 75, 63], ⟨357, true, (33973/200000)⟩⟩, ⟨.polynomial 58, [99, 41, 25, 91, 49, 80, 69], ⟨268, true, (112597/1000000)⟩⟩, ⟨.polynomial 60, [26, 45, 24, 79, 47, 31, 62], ⟨279, true, (86831/500000)⟩⟩, ⟨.polynomial 25, [9, 96, 89], ⟨25, true, (51683/125000)⟩⟩]
def state70 : List Endpoint := [⟨25, true, (51683/125000)⟩, ⟨279, true, (86831/500000)⟩, ⟨268, true, (112597/1000000)⟩, ⟨357, true, (33973/200000)⟩, ⟨479, true, (54969/500000)⟩, ⟨46, true, (11999/62500)⟩, ⟨269, true, (260197/1000000)⟩, ⟨247, true, (193623/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 26, [13, 42, 84], ⟨37, true, (37909/100000)⟩⟩, ⟨.polynomial 27, [99, 16, 77], ⟨14, true, (345271/1000000)⟩⟩, ⟨.polynomial 28, [7, 96, 47], ⟨48, true, (5623/12500)⟩⟩, ⟨.polynomial 29, [46, 94, 22], ⟨234, true, (196209/500000)⟩⟩, ⟨.polynomial 61, [47, 10, 86], ⟨239, true, (244043/500000)⟩⟩, ⟨.polynomial 62, [96, 7, 50], ⟨248, true, (370453/1000000)⟩⟩, ⟨.polynomial 33, [38, 87, 10], ⟨349, true, (432299/1000000)⟩⟩, ⟨.polynomial 34, [10, 88, 40], ⟨359, true, (195943/500000)⟩⟩]
def state71 : List Endpoint := [⟨359, true, (195943/500000)⟩, ⟨349, true, (432299/1000000)⟩, ⟨248, true, (370453/1000000)⟩, ⟨239, true, (244043/500000)⟩, ⟨234, true, (196209/500000)⟩, ⟨48, true, (5623/12500)⟩, ⟨14, true, (345271/1000000)⟩, ⟨37, true, (37909/100000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨359, true, (195943/500000)⟩, ⟨349, true, (432299/1000000)⟩, ⟨248, true, (370453/1000000)⟩, ⟨239, true, (244043/500000)⟩, ⟨234, true, (196209/500000)⟩, ⟨48, true, (5623/12500)⟩, ⟨14, true, (345271/1000000)⟩, ⟨37, true, (37909/100000)⟩, ⟨25, true, (51683/125000)⟩, ⟨279, true, (86831/500000)⟩, ⟨357, true, (33973/200000)⟩, ⟨479, true, (54969/500000)⟩, ⟨247, true, (193623/1000000)⟩, ⟨256, true, (76439/500000)⟩, ⟨69, true, (275771/1000000)⟩, ⟨27, true, (28433/125000)⟩, ⟨167, true, (156943/1000000)⟩, ⟨689, true, (899/6250)⟩, ⟨36, true, (119399/1000000)⟩, ⟨149, true, (66051/500000)⟩, ⟨13, true, (228169/1000000)⟩, ⟨356, true, (158631/1000000)⟩, ⟨346, true, (164529/1000000)⟩, ⟨569, true, (325847/1000000)⟩, ⟨139, true, (10373/25000)⟩, ⟨347, true, (229361/1000000)⟩, ⟨157, true, (60977/500000)⟩, ⟨127, true, (267499/1000000)⟩, ⟨467, true, (27727/200000)⟩, ⟨56, true, (370981/1000000)⟩, ⟨67, true, (166691/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (121363/200000)⟩, ⟨37, false, (61211/100000)⟩, ⟨139, false, (79892645475239/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (803659633/984390625)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (2546652098509/3921875000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 29, 30, 40, 44, 45, 47, 48, 50, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 35, [55, 54, 16], ⟨137, true, (342943/1000000)⟩⟩, ⟨.polynomial 37, [48, 29, 17], ⟨146, true, (194289/500000)⟩⟩, ⟨.polynomial 38, [6], ⟨123, true, (196209/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [47, 63, 70, 18, 8, 5, 52], ⟨478, true, (45961/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [47, 25, 33, 22, 69, 28, 50], ⟨169, true, (114627/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [39, 59, 35, 23, 74, 64, 55], ⟨456, true, (129567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [40, 60, 36, 24, 11, 63, 2], ⟨468, true, (20617/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [49, 24, 21, 71, 79, 70, 10], ⟨236, true, (3373/25000)⟩⟩]
def state72 : List Endpoint := [⟨236, true, (3373/25000)⟩, ⟨468, true, (20617/125000)⟩, ⟨456, true, (129567/1000000)⟩, ⟨169, true, (114627/500000)⟩, ⟨478, true, (45961/250000)⟩, ⟨123, true, (196209/500000)⟩, ⟨146, true, (194289/500000)⟩, ⟨137, true, (342943/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [49, 30, 69, 0, 23, 15, 76], ⟨67, true, (166833/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [50, 31, 70, 1, 69, 19, 59], ⟨567, true, (103831/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [48, 36, 37, 70, 71, 4, 8], ⟨467, true, (138651/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [48, 58, 10, 36, 31, 17], ⟨17, true, (79651/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [49, 59, 11, 37, 68, 63], ⟨157, true, (3049/25000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [48, 8, 66, 68, 71, 14], ⟨346, true, (8227/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [49, 9, 67, 69, 70, 14], ⟨356, true, (39659/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [50, 10, 68, 70, 52, 34], ⟨146, false, (300551/500000)⟩⟩]
def state73 : List Endpoint := [⟨146, false, (300551/500000)⟩, ⟨356, true, (39659/250000)⟩, ⟨346, true, (8227/50000)⟩, ⟨157, true, (3049/25000)⟩, ⟨17, true, (79651/500000)⟩, ⟨467, true, (138651/1000000)⟩, ⟨567, true, (103831/1000000)⟩, ⟨67, true, (166833/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨146, false, (300551/500000)⟩, ⟨356, true, (39659/250000)⟩, ⟨346, true, (8227/50000)⟩, ⟨157, true, (3049/25000)⟩, ⟨17, true, (79651/500000)⟩, ⟨467, true, (138651/1000000)⟩, ⟨567, true, (103831/1000000)⟩, ⟨67, true, (166833/1000000)⟩, ⟨236, true, (3373/25000)⟩, ⟨468, true, (20617/125000)⟩, ⟨456, true, (129567/1000000)⟩, ⟨169, true, (114627/500000)⟩, ⟨123, true, (196209/500000)⟩, ⟨137, true, (342943/1000000)⟩, ⟨25, true, (51683/125000)⟩, ⟨279, true, (86831/500000)⟩, ⟨479, true, (54969/500000)⟩, ⟨247, true, (193623/1000000)⟩, ⟨256, true, (76439/500000)⟩, ⟨167, true, (156943/1000000)⟩, ⟨569, true, (325847/1000000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨156, false, (121363/200000)⟩, ⟨139, false, (79892645475239/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 24, 25, 27, 28, 29, 32, 39, 47, 48, 49, 51, 52, 53, 55, 56, 57, 59, 61, 62, 63, 64, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 84, 85, 86, 87, 88] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 19, 5, 33, 34, 32, 20], ⟨579, true, (5161/40000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [24, 20, 7, 4, 43, 42, 3], ⟨347, true, (229369/1000000)⟩⟩, ⟨.polynomial 41, [50, 6, 35], ⟨14, true, (172651/500000)⟩⟩, ⟨.polynomial 42, [11, 21, 4], ⟨235, true, (223217/500000)⟩⟩, ⟨.polynomial 45, [47, 19, 3], ⟨259, true, (395687/1000000)⟩⟩, ⟨.polynomial 46, [3, 40, 21], ⟨349, true, (432307/1000000)⟩⟩, ⟨.polynomial 48, [44, 42, 17], ⟨139, true, (207627/500000)⟩⟩, ⟨.polynomial 49, [13, 6, 38], ⟨569, true, (10183/31250)⟩⟩]
def state74 : List Endpoint := [⟨569, true, (10183/31250)⟩, ⟨139, true, (207627/500000)⟩, ⟨349, true, (432307/1000000)⟩, ⟨259, true, (395687/1000000)⟩, ⟨235, true, (223217/500000)⟩, ⟨14, true, (172651/500000)⟩, ⟨347, true, (229369/1000000)⟩, ⟨579, true, (5161/40000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 3, [49, 44, 2, 46, 32], ⟨346, true, (164541/1000000)⟩⟩, ⟨.polynomial 65, [23, 51, 58, 5, 39], ⟨245, true, (100183/500000)⟩⟩, ⟨.polynomial 6, [61, 51, 7, 22, 37], ⟨13, true, (28529/125000)⟩⟩, ⟨.polynomial 51, [0, 44, 8, 24, 37], ⟨17, true, (159321/1000000)⟩⟩, ⟨.polynomial 15, [50, 29, 49, 57, 25, 56, 41], ⟨167, true, (78481/500000)⟩⟩, ⟨.polynomial 54, [3, 51, 23, 25, 57, 52, 39], ⟨256, true, (30581/200000)⟩⟩, ⟨.polynomial 56, [0, 7, 6, 26, 9, 52, 39], ⟨269, true, (52063/200000)⟩⟩, ⟨.polynomial 23, [67, 25, 65, 59, 29, 6, 43], ⟨46, true, (96033/500000)⟩⟩]
def state75 : List Endpoint := [⟨46, true, (96033/500000)⟩, ⟨269, true, (52063/200000)⟩, ⟨256, true, (30581/200000)⟩, ⟨167, true, (78481/500000)⟩, ⟨17, true, (159321/1000000)⟩, ⟨13, true, (28529/125000)⟩, ⟨245, true, (100183/500000)⟩, ⟨346, true, (164541/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨46, true, (96033/500000)⟩, ⟨269, true, (52063/200000)⟩, ⟨167, true, (78481/500000)⟩, ⟨17, true, (159321/1000000)⟩, ⟨346, true, (164541/1000000)⟩, ⟨569, true, (10183/31250)⟩, ⟨139, true, (207627/500000)⟩, ⟨347, true, (229369/1000000)⟩, ⟨567, true, (103831/1000000)⟩, ⟨67, true, (166833/1000000)⟩, ⟨236, true, (3373/25000)⟩, ⟨468, true, (20617/125000)⟩, ⟨358, true, (1528/15625)⟩, ⟨38, true, (1528/15625)⟩, ⟨134, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (577347/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 3, 4, 7, 8, 9, 14, 22, 23, 24, 25, 37, 38, 42, 46, 49, 52, 53, 54, 56, 57, 59, 60, 61, 62, 63, 64] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 74, [12, 9, 26, 18, 13, 8, 15], ⟨678, true, (20767/200000)⟩⟩, ⟨.polynomial 27, [28, 4, 17], ⟨14, true, (345321/1000000)⟩⟩, ⟨.polynomial 28, [2, 27, 13], ⟨48, true, (225001/500000)⟩⟩, ⟨.polynomial 75, [12, 28, 2], ⟨78, true, (90917/250000)⟩⟩, ⟨.polynomial 29, [14, 27, 8], ⟨234, true, (392461/1000000)⟩⟩, ⟨.polynomial 61, [15, 6, 22], ⟨239, true, (97647/200000)⟩⟩, ⟨.polynomial 35, [25, 24, 8], ⟨137, true, (171481/500000)⟩⟩, ⟨.polynomial 38, [2], ⟨123, true, (392461/1000000)⟩⟩]
def state76 : List Endpoint := [⟨123, true, (392461/1000000)⟩, ⟨137, true, (171481/500000)⟩, ⟨239, true, (97647/200000)⟩, ⟨234, true, (392461/1000000)⟩, ⟨78, true, (90917/250000)⟩, ⟨48, true, (225001/500000)⟩, ⟨14, true, (345321/1000000)⟩, ⟨678, true, (20767/200000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [22, 24, 1, 15, 0, 32], ⟨127, true, (267551/1000000)⟩⟩]
def state77 : List Endpoint := [⟨127, true, (267551/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-225001/500000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-345321/1000000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-97647/200000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-207627/500000),[])]
def factor6 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-10183/31250),[])]
def factor7 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-90917/250000),[])]
def factor10 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-267551/1000000),[])]
def factor11 : Polynomial := [(1,[5]),(-1,[3])]
def factor12 : Polynomial := [(1,[4]),(-1,[3])]
def factor13 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (225001/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((225001/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (345321/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((345321/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (97647/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((97647/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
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
  · have he := hb (⟨139, true, (207627/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((207627/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (10183/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((10183/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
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
  · have he := hb (⟨78, true, (90917/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((90917/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (267551/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((267551/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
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

def terminalBox : Box := [((31/251),(265587/500000)), ((31/251),(19413/50000)), ((30587/50000),(220/251)), ((289087/500000),(220/251)), ((289087/500000),(220/251)), ((289087/500000),(220/251)), ((89223/200000),(13869/20000)), ((43301/200000),(2899/6250)), ((63671/200000),(677789/1000000)), ((487173/1000000),(156699/200000)), ((772553/1000000),1), ((31/251),(426493/1000000)), ((31/251),(230297/500000)), ((748113/1000000),1)]

def box0 : Box := [((31/251),(265587/500000)), ((31/251),(19413/50000)), ((30587/50000),(220/251)), ((289087/500000),(220/251)), ((577347/1000000),(220/251)), ((577347/1000000),(220/251)), ((89223/200000),(173383/250000)), ((43301/200000),(231961/500000)), ((309751/1000000),(169539/250000)), ((97123/200000),(156699/200000)), ((772553/1000000),1), ((31/251),(426493/1000000)), ((31/251),(230297/500000)), ((74747/100000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(426493/1000000)⟩, ⟨1,0,false,(265587/500000)⟩, ⟨2,1,false,(19413/50000)⟩, ⟨2,2,true,(30587/50000)⟩, ⟨3,10,true,(772553/1000000)⟩, ⟨4,3,true,(289087/500000)⟩, ⟨5,13,true,(74747/100000)⟩, ⟨6,12,false,(230297/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨7,8,false,(677789/1000000)⟩, ⟨8,6,false,(13869/20000)⟩, ⟨9,9,true,(487173/1000000)⟩, ⟨10,8,true,(63671/200000)⟩, ⟨11,5,true,(289087/500000)⟩, ⟨12,4,true,(289087/500000)⟩, ⟨5,13,true,(748113/1000000)⟩, ⟨13,7,false,(2899/6250)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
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
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hCPS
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
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  exact coordinate_bounds p hbox hs hstate77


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
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmmpmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hCPS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmpmmpm
