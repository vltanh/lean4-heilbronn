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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmpmmmm

/-! The scalar contradiction of the BC/FS route Rpmmpmmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmmmm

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-396872919/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-27686419111/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((1287193343/20000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-120029747857/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-126021545173/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-24281198609/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-2950065023/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-24089645833/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6938956943/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-52026128043/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((11407757219/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((25256973387/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((41408173777/62500000000))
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

def seeds : List Endpoint := [⟨149, false, (91349771897/200000000000)⟩, ⟨145, false, (93165285413/200000000000)⟩, ⟨139, false, (41408173777/62500000000)⟩, ⟨359, false, (186491/250000)⟩, ⟨135, false, (869851/1000000)⟩, ⟨346, false, (399858170739/1000000000000)⟩, ⟨134, false, (417119561/488281250)⟩, ⟨249, false, (876113/1000000)⟩, ⟨245, false, (40510622039/62500000000)⟩, ⟨239, false, (186491/250000)⟩, ⟨237, false, (163242845449/250000000000)⟩, ⟨235, false, (186491/250000)⟩, ⟨234, false, (78254047983/125000000000)⟩, ⟨89, false, (875339876113/1000000000000)⟩, ⟨59, false, (8162151597/12500000000)⟩, ⟨15, false, (65297105017/100000000000)⟩, ⟨48, false, (142913/200000)⟩, ⟨14, false, (75067/100000)⟩, ⟨37, false, (732733230329/1000000000000)⟩, ⟨35, false, (869851/1000000)⟩, ⟨34, false, (393938116323/500000000000)⟩, ⟨25, false, (7682643621/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (204523035093/1000000000000)⟩, ⟨134, true, (106834714587/200000000000)⟩, ⟨345, true, (130149/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (2830215637/7812500000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4362795033/8000000000)⟩, ⟨245, true, (51011227631/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (120029747857/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14251054211/25000000000)⟩, ⟨34, true, (22612017077/62500000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8662063/48828125)⟩, ⟨24, true, (175001358563/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (91349771897/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((91349771897/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (93165285413/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((93165285413/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (41408173777/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((41408173777/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (186491/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((186491/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (869851/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((869851/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,6) true (399858170739/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((399858170739/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (417119561/488281250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((417119561/488281250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (876113/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((876113/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (40510622039/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((40510622039/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (186491/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((186491/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (163242845449/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((163242845449/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (186491/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((186491/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (78254047983/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((78254047983/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (875339876113/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((875339876113/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (8162151597/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((8162151597/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (65297105017/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((65297105017/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (142913/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((142913/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (75067/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((75067/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (732733230329/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((732733230329/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (869851/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((869851/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (393938116323/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((393938116323/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (7682643621/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((7682643621/12500000000))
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
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (204523035093/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-204523035093/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (106834714587/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-106834714587/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (130149/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-130149/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (2830215637/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-2830215637/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (4362795033/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-4362795033/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (51011227631/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-51011227631/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (120029747857/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-120029747857/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (14251054211/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-14251054211/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (22612017077/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-22612017077/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (8662063/48828125) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-8662063/48828125))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (175001358563/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-175001358563/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(-1,[37, 157]), (-1,[57, 137]), (1,[17, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 3 4 6
def clause : Clause := [[(1,[234, 56]), (-1,[346, 25]), (-1,[246, 35]), (-1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(-1,[36, 247]), (-1,[367, 24]), (1,[67, 234]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (-1,[369, 24]), (1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 9 2 4 6 8
def clause : Clause := [[(-1,[246, 389]), (1,[468, 239]), (-1,[268, 349]), (-1,[248, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(-1,[124, 469]), (-1,[246, 149]), (1,[249, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (-1,[469, 123]), (1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (-1,[246, 39]), (1,[46, 239]), (-1,[26, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (1,[146, 279]), (-1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 4 3 6 8 9
def clause : Clause := [[(-1,[368, 249]), (1,[689, 234]), (-1,[389, 246]), (-1,[369, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.1
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [62, 56, 35], ⟨39, true, (306029/1000000)⟩⟩, ⟨.polynomial 1, [45, 35, 29], ⟨349, true, (390523/1000000)⟩⟩, ⟨.polynomial 2, [6, 41, 29], ⟨357, false, (497851/1000000)⟩⟩, ⟨.polynomial 3, [73, 63, 70, 66, 24], ⟨13, true, (16059/125000)⟩⟩, ⟨.polynomial 4, [49, 39, 2, 44, 6], ⟨346, true, (649/5000)⟩⟩, ⟨.polynomial 5, [48, 40, 3, 41, 10], ⟨389, true, (56229/500000)⟩⟩, ⟨.polynomial 6, [48, 41, 47, 46, 8], ⟨356, true, (6829/50000)⟩⟩, ⟨.polynomial 7, [62, 36, 58, 5, 13], ⟨249, true, (13617/40000)⟩⟩]
def state0 : List Endpoint := [⟨249, true, (13617/40000)⟩, ⟨356, true, (6829/50000)⟩, ⟨389, true, (56229/500000)⟩, ⟨346, true, (649/5000)⟩, ⟨13, true, (16059/125000)⟩, ⟨357, false, (497851/1000000)⟩, ⟨349, true, (390523/1000000)⟩, ⟨39, true, (306029/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [59, 39, 57, 41, 16], ⟨148, true, (9917/50000)⟩⟩, ⟨.polynomial 9, [60, 37, 1, 39, 9], ⟨247, true, (36071/200000)⟩⟩, ⟨.polynomial 10, [73, 43, 70, 56, 14], ⟨45, true, (112291/500000)⟩⟩, ⟨.polynomial 11, [74, 38, 70, 53, 26], ⟨357, true, (2813/15625)⟩⟩, ⟨.polynomial 12, [79, 41, 70, 63, 29], ⟨129, true, (6383/62500)⟩⟩, ⟨.polynomial 13, [64, 40, 61, 43, 14], ⟨127, true, (181201/1000000)⟩⟩, ⟨.polynomial 14, [75, 41, 73, 53, 11], ⟨17, true, (26059/250000)⟩⟩, ⟨.polynomial 15, [10, 83, 65, 78, 69, 4, 27], ⟨56, true, (77413/500000)⟩⟩]
def state1 : List Endpoint := [⟨56, true, (77413/500000)⟩, ⟨17, true, (26059/250000)⟩, ⟨127, true, (181201/1000000)⟩, ⟨129, true, (6383/62500)⟩, ⟨357, true, (2813/15625)⟩, ⟨45, true, (112291/500000)⟩, ⟨247, true, (36071/200000)⟩, ⟨148, true, (9917/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [62, 1, 49, 77, 61, 75, 20], ⟨47, true, (81097/500000)⟩⟩, ⟨.polynomial 17, [79, 7, 54, 86, 78, 67, 29], ⟨67, true, (23559/250000)⟩⟩, ⟨.polynomial 18, [80, 10, 53, 87, 17, 68, 30], ⟨69, true, (12203/100000)⟩⟩, ⟨.polynomial 19, [59, 9, 56, 70, 58, 69, 31], ⟨167, true, (149253/1000000)⟩⟩, ⟨.polynomial 20, [60, 12, 55, 71, 58, 70, 32], ⟨169, true, (21629/125000)⟩⟩, ⟨.polynomial 21, [67, 87, 10, 75, 84, 71, 41], ⟨256, true, (109159/1000000)⟩⟩, ⟨.polynomial 22, [64, 88, 82, 76, 18, 0, 41], ⟨126, true, (2403/20000)⟩⟩, ⟨.polynomial 23, [69, 0, 56, 77, 65, 73, 29], ⟨256, true, (124231/1000000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (124231/1000000)⟩, ⟨126, true, (2403/20000)⟩, ⟨256, true, (109159/1000000)⟩, ⟨169, true, (21629/125000)⟩, ⟨167, true, (149253/1000000)⟩, ⟨69, true, (12203/100000)⟩, ⟨67, true, (23559/250000)⟩, ⟨47, true, (81097/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [93, 17, 74, 87, 90, 70, 35], ⟨46, true, (59667/500000)⟩⟩, ⟨.polynomial 25, [76, 18, 2, 71, 75, 67, 36], ⟨146, true, (207333/1000000)⟩⟩, ⟨.polynomial 26, [86, 60, 53, 25, 85, 64, 29], ⟨17, true, (107719/1000000)⟩⟩, ⟨.polynomial 27, [77, 21, 74, 25, 76, 62, 36], ⟨468, true, (9749/100000)⟩⟩, ⟨.polynomial 28, [97, 55, 79, 87, 95, 60, 45], ⟨257, true, (20153/200000)⟩⟩, ⟨.polynomial 29, [75, 9, 62, 66, 74, 54, 33], ⟨467, true, (109271/1000000)⟩⟩, ⟨.polynomial 30, [93, 53, 90, 64, 26, 54, 34], ⟨79, true, (10451/100000)⟩⟩, ⟨.polynomial 31, [93, 12, 66], ⟨39, true, (30803/100000)⟩⟩]
def state3 : List Endpoint := [⟨39, true, (30803/100000)⟩, ⟨79, true, (10451/100000)⟩, ⟨467, true, (109271/1000000)⟩, ⟨257, true, (20153/200000)⟩, ⟨468, true, (9749/100000)⟩, ⟨17, true, (107719/1000000)⟩, ⟨146, true, (207333/1000000)⟩, ⟨46, true, (59667/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [7, 89, 4], ⟨48, true, (4841/15625)⟩⟩, ⟨.polynomial 33, [16, 2, 61], ⟨49, true, (44963/125000)⟩⟩, ⟨.polynomial 34, [93, 7, 61], ⟨15, true, (293719/1000000)⟩⟩, ⟨.polynomial 35, [89, 85, 30], ⟨234, true, (1579/5000)⟩⟩, ⟨.polynomial 36, [86, 83, 8], ⟨248, true, (28349/100000)⟩⟩, ⟨.polynomial 37, [8, 23, 64], ⟨125, true, (187483/500000)⟩⟩, ⟨.polynomial 38, [26, 72, 62], ⟨359, true, (22877/62500)⟩⟩, ⟨.polynomial 39, [79, 76, 19], ⟨137, true, (335253/1000000)⟩⟩]
def state4 : List Endpoint := [⟨137, true, (335253/1000000)⟩, ⟨359, true, (22877/62500)⟩, ⟨125, true, (187483/500000)⟩, ⟨248, true, (28349/100000)⟩, ⟨234, true, (1579/5000)⟩, ⟨15, true, (293719/1000000)⟩, ⟨49, true, (44963/125000)⟩, ⟨48, true, (4841/15625)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨137, true, (335253/1000000)⟩, ⟨359, true, (22877/62500)⟩, ⟨125, true, (187483/500000)⟩, ⟨248, true, (28349/100000)⟩, ⟨234, true, (1579/5000)⟩, ⟨15, true, (293719/1000000)⟩, ⟨49, true, (44963/125000)⟩, ⟨48, true, (4841/15625)⟩, ⟨39, true, (30803/100000)⟩, ⟨79, true, (10451/100000)⟩, ⟨467, true, (109271/1000000)⟩, ⟨257, true, (20153/200000)⟩, ⟨17, true, (107719/1000000)⟩, ⟨146, true, (207333/1000000)⟩, ⟨46, true, (59667/500000)⟩, ⟨256, true, (124231/1000000)⟩, ⟨126, true, (2403/20000)⟩, ⟨169, true, (21629/125000)⟩, ⟨167, true, (149253/1000000)⟩, ⟨67, true, (23559/250000)⟩, ⟨56, true, (77413/500000)⟩, ⟨129, true, (6383/62500)⟩, ⟨357, true, (2813/15625)⟩, ⟨45, true, (112291/500000)⟩, ⟨148, true, (9917/50000)⟩, ⟨356, true, (6829/50000)⟩, ⟨346, true, (649/5000)⟩, ⟨149, false, (91349771897/200000000000)⟩, ⟨145, false, (93165285413/200000000000)⟩, ⟨139, false, (41408173777/62500000000)⟩, ⟨135, false, (869851/1000000)⟩, ⟨249, false, (876113/1000000)⟩, ⟨239, false, (186491/250000)⟩, ⟨237, false, (163242845449/250000000000)⟩, ⟨235, false, (186491/250000)⟩, ⟨234, false, (78254047983/125000000000)⟩, ⟨89, false, (875339876113/1000000000000)⟩, ⟨59, false, (8162151597/12500000000)⟩, ⟨15, false, (65297105017/100000000000)⟩, ⟨48, false, (142913/200000)⟩, ⟨37, false, (732733230329/1000000000000)⟩, ⟨35, false, (869851/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106834714587/200000000000)⟩, ⟨345, true, (130149/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4362795033/8000000000)⟩, ⟨245, true, (51011227631/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (14251054211/25000000000)⟩, ⟨34, true, (22612017077/62500000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8662063/48828125)⟩, ⟨24, true, (175001358563/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 22, 24, 27, 28, 29, 31, 33, 35, 40, 41, 42, 44, 47, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 80, 82, 83, 85, 86, 87, 90, 91, 92, 93, 97, 98, 99, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [57, 54, 17], ⟨139, true, (44879/125000)⟩⟩, ⟨.polynomial 41, [11, 48, 43], ⟨469, true, (295271/1000000)⟩⟩, ⟨.polynomial 42, [6], ⟨123, true, (1579/5000)⟩⟩, ⟨.polynomial 43, [8], ⟨13, true, (293719/1000000)⟩⟩, ⟨.polynomial 44, [56], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [46, 30, 25, 75, 12, 64, 55], ⟨468, true, (31761/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [46, 62, 25, 76, 29, 67, 57], ⟨456, true, (57239/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [46, 1, 74, 21, 85, 11, 73], ⟨236, true, (121997/1000000)⟩⟩]
def state5 : List Endpoint := [⟨236, true, (121997/1000000)⟩, ⟨456, true, (57239/500000)⟩, ⟨468, true, (31761/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (293719/1000000)⟩, ⟨123, true, (1579/5000)⟩, ⟨469, true, (295271/1000000)⟩, ⟨139, true, (44879/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [46, 54, 20, 77, 85, 73, 72], ⟨247, true, (232539/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [47, 55, 21, 78, 83, 24, 25], ⟨267, true, (51009/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [48, 56, 22, 79, 82, 71, 70], ⟨347, true, (55171/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [49, 57, 23, 80, 7, 41], ⟨137, false, (7253/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [50, 58, 24, 81, 19, 62, 36], ⟨478, true, (34721/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [50, 57, 22, 82, 27, 6, 11], ⟨467, true, (140919/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [49, 40, 77, 6, 87, 22, 20], ⟨69, true, (176917/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [50, 41, 78, 7, 17, 73, 67], ⟨156, true, (360547/1000000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (360547/1000000)⟩, ⟨69, true, (176917/1000000)⟩, ⟨467, true, (140919/1000000)⟩, ⟨478, true, (34721/250000)⟩, ⟨137, false, (7253/12500)⟩, ⟨347, true, (55171/250000)⟩, ⟨267, true, (51009/500000)⟩, ⟨247, true, (232539/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [51, 42, 79, 8, 27, 38, 67], ⟨567, true, (53769/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [52, 43, 80, 9, 38, 16, 65], ⟨169, true, (174759/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [51, 74, 8, 10, 21, 77, 5], ⟨468, true, (128703/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 32, 76, 45, 97, 96, 94], ⟨26, true, (103577/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [50, 4, 77, 45, 91, 16], ⟨36, true, (13383/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [51, 67, 21, 43, 17, 26], ⟨17, true, (72303/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [10, 40, 78, 79, 83, 74, 73], ⟨456, true, (132367/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [11, 41, 79, 80, 18, 72], ⟨146, false, (474973/1000000)⟩⟩]
def state7 : List Endpoint := [⟨146, false, (474973/1000000)⟩, ⟨456, true, (132367/1000000)⟩, ⟨17, true, (72303/500000)⟩, ⟨36, true, (13383/125000)⟩, ⟨26, true, (103577/1000000)⟩, ⟨468, true, (128703/1000000)⟩, ⟨169, true, (174759/1000000)⟩, ⟨567, true, (53769/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨146, false, (474973/1000000)⟩, ⟨456, true, (132367/1000000)⟩, ⟨17, true, (72303/500000)⟩, ⟨36, true, (13383/125000)⟩, ⟨26, true, (103577/1000000)⟩, ⟨468, true, (128703/1000000)⟩, ⟨169, true, (174759/1000000)⟩, ⟨567, true, (53769/500000)⟩, ⟨69, true, (176917/1000000)⟩, ⟨467, true, (140919/1000000)⟩, ⟨347, true, (55171/250000)⟩, ⟨247, true, (232539/1000000)⟩, ⟨236, true, (121997/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (293719/1000000)⟩, ⟨123, true, (1579/5000)⟩, ⟨137, true, (335253/1000000)⟩, ⟨359, true, (22877/62500)⟩, ⟨49, true, (44963/125000)⟩, ⟨357, true, (2813/15625)⟩, ⟨346, true, (649/5000)⟩, ⟨149, false, (91349771897/200000000000)⟩, ⟨145, false, (93165285413/200000000000)⟩, ⟨139, false, (41408173777/62500000000)⟩, ⟨135, false, (869851/1000000)⟩, ⟨249, false, (876113/1000000)⟩, ⟨239, false, (186491/250000)⟩, ⟨235, false, (186491/250000)⟩, ⟨234, false, (78254047983/125000000000)⟩, ⟨89, false, (875339876113/1000000000000)⟩, ⟨59, false, (8162151597/12500000000)⟩, ⟨15, false, (65297105017/100000000000)⟩, ⟨35, false, (869851/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106834714587/200000000000)⟩, ⟨345, true, (130149/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4362795033/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (14251054211/25000000000)⟩, ⟨34, true, (22612017077/62500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8662063/48828125)⟩, ⟨24, true, (175001358563/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 15, 16, 19, 20, 21, 24, 25, 30, 46, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 99, 100, 101, 102] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [23, 6, 45, 48, 49, 17], ⟨356, true, (148797/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 38, 41, 43, 62, 61, 15], ⟨37, true, (90619/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [23, 36, 40, 42, 15, 25], ⟨137, false, (56229/100000)⟩⟩, ⟨.polynomial 0, [6, 11, 48], ⟨39, true, (376981/1000000)⟩⟩, ⟨.polynomial 45, [63, 6, 41], ⟨15, true, (165303/500000)⟩⟩, ⟨.polynomial 46, [17, 59, 25], ⟨234, true, (344797/1000000)⟩⟩, ⟨.polynomial 47, [60, 59, 11], ⟨248, true, (314703/1000000)⟩⟩, ⟨.polynomial 1, [17, 51, 45], ⟨349, true, (101671/250000)⟩⟩]
def state8 : List Endpoint := [⟨349, true, (101671/250000)⟩, ⟨248, true, (314703/1000000)⟩, ⟨234, true, (344797/1000000)⟩, ⟨15, true, (165303/500000)⟩, ⟨39, true, (376981/1000000)⟩, ⟨137, false, (56229/100000)⟩, ⟨37, true, (90619/250000)⟩, ⟨356, true, (148797/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [56, 53, 14], ⟨139, true, (360759/1000000)⟩⟩, ⟨.polynomial 49, [18, 47, 42], ⟨469, true, (326919/1000000)⟩⟩, ⟨.polynomial 50, [70, 58, 24, 9, 34], ⟨36, true, (111189/1000000)⟩⟩, ⟨.polynomial 4, [62, 56, 3, 59, 34], ⟨346, true, (33017/250000)⟩⟩, ⟨.polynomial 51, [6, 55, 67, 64, 25], ⟨245, true, (46373/200000)⟩⟩, ⟨.polynomial 7, [7, 52, 68, 5, 26], ⟨249, true, (44103/100000)⟩⟩, ⟨.polynomial 52, [69, 4, 68, 53, 39], ⟨146, true, (233111/1000000)⟩⟩, ⟨.polynomial 10, [75, 58, 10, 67, 39], ⟨45, true, (232303/1000000)⟩⟩]
def state9 : List Endpoint := [⟨45, true, (232303/1000000)⟩, ⟨146, true, (233111/1000000)⟩, ⟨249, true, (44103/100000)⟩, ⟨245, true, (46373/200000)⟩, ⟨346, true, (33017/250000)⟩, ⟨36, true, (111189/1000000)⟩, ⟨469, true, (326919/1000000)⟩, ⟨139, true, (360759/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [30, 53, 11, 32, 40], ⟨17, true, (158823/1000000)⟩⟩, ⟨.polynomial 54, [32, 2, 72, 65, 30], ⟨126, true, (86223/500000)⟩⟩, ⟨.polynomial 16, [70, 1, 61, 16, 69, 77, 42], ⟨47, true, (12321/62500)⟩⟩, ⟨.polynomial 19, [67, 30, 66, 74, 35, 73, 47], ⟨167, true, (82681/500000)⟩⟩, ⟨.polynomial 20, [68, 6, 65, 75, 11, 74, 48], ⟨169, true, (200123/1000000)⟩⟩, ⟨.polynomial 24, [85, 20, 75, 81, 25, 73, 48], ⟨46, true, (62023/500000)⟩⟩, ⟨.polynomial 55, [0, 13, 12, 36, 40, 70, 35], ⟨69, true, (60411/250000)⟩⟩, ⟨.polynomial 56, [10, 71, 24, 38, 77, 72, 36], ⟨256, true, (88701/500000)⟩⟩]
def state10 : List Endpoint := [⟨256, true, (88701/500000)⟩, ⟨69, true, (60411/250000)⟩, ⟨46, true, (62023/500000)⟩, ⟨169, true, (200123/1000000)⟩, ⟨167, true, (82681/500000)⟩, ⟨47, true, (12321/62500)⟩, ⟨126, true, (86223/500000)⟩, ⟨17, true, (158823/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [78, 15, 14, 39, 10, 72, 37], ⟨269, true, (61653/250000)⟩⟩, ⟨.polynomial 58, [89, 70, 79, 21, 29, 17, 51], ⟨46, true, (31321/250000)⟩⟩, ⟨.polynomial 59, [76, 1, 19, 71, 82, 16, 54], ⟨689, true, (131951/1000000)⟩⟩, ⟨.polynomial 30, [87, 61, 22, 71, 41, 62, 51], ⟨79, true, (25539/200000)⟩⟩, ⟨.polynomial 60, [83, 61, 10, 66, 82, 62, 28], ⟨279, true, (79377/500000)⟩⟩, ⟨.polynomial 61, [18, 3, 17], ⟨34, true, (368541/1000000)⟩⟩, ⟨.polynomial 33, [11, 2, 68], ⟨49, true, (417831/1000000)⟩⟩, ⟨.polynomial 34, [90, 14, 68], ⟨15, true, (344823/1000000)⟩⟩]
def state11 : List Endpoint := [⟨15, true, (344823/1000000)⟩, ⟨49, true, (417831/1000000)⟩, ⟨34, true, (368541/1000000)⟩, ⟨279, true, (79377/500000)⟩, ⟨79, true, (25539/200000)⟩, ⟨689, true, (131951/1000000)⟩, ⟨46, true, (31321/250000)⟩, ⟨269, true, (61653/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 35, [44, 86, 20], ⟨234, true, (69413/200000)⟩⟩, ⟨.polynomial 62, [45, 8, 78], ⟨239, true, (461609/1000000)⟩⟩, ⟨.polynomial 39, [82, 81, 14], ⟨137, true, (175681/500000)⟩⟩, ⟨.polynomial 40, [83, 80, 14], ⟨139, true, (386123/1000000)⟩⟩, ⟨.polynomial 63, [73, 43, 16], ⟨156, true, (3659/10000)⟩⟩, ⟨.polynomial 42, [4], ⟨123, true, (69413/200000)⟩⟩, ⟨.polynomial 43, [6], ⟨13, true, (344823/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [70, 76, 22, 98, 103, 26, 94], ⟨247, true, (241579/1000000)⟩⟩]
def state12 : List Endpoint := [⟨247, true, (241579/1000000)⟩, ⟨13, true, (344823/1000000)⟩, ⟨123, true, (69413/200000)⟩, ⟨156, true, (3659/10000)⟩, ⟨139, true, (386123/1000000)⟩, ⟨137, true, (175681/500000)⟩, ⟨239, true, (461609/1000000)⟩, ⟨234, true, (69413/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨247, true, (241579/1000000)⟩, ⟨13, true, (344823/1000000)⟩, ⟨123, true, (69413/200000)⟩, ⟨156, true, (3659/10000)⟩, ⟨139, true, (386123/1000000)⟩, ⟨137, true, (175681/500000)⟩, ⟨239, true, (461609/1000000)⟩, ⟨15, true, (344823/1000000)⟩, ⟨49, true, (417831/1000000)⟩, ⟨34, true, (368541/1000000)⟩, ⟨279, true, (79377/500000)⟩, ⟨79, true, (25539/200000)⟩, ⟨689, true, (131951/1000000)⟩, ⟨46, true, (31321/250000)⟩, ⟨269, true, (61653/250000)⟩, ⟨256, true, (88701/500000)⟩, ⟨69, true, (60411/250000)⟩, ⟨167, true, (82681/500000)⟩, ⟨17, true, (158823/1000000)⟩, ⟨45, true, (232303/1000000)⟩, ⟨346, true, (33017/250000)⟩, ⟨469, true, (326919/1000000)⟩, ⟨248, true, (314703/1000000)⟩, ⟨137, false, (56229/100000)⟩, ⟨356, true, (148797/1000000)⟩, ⟨456, true, (132367/1000000)⟩, ⟨26, true, (103577/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (2813/15625)⟩, ⟨149, false, (91349771897/200000000000)⟩, ⟨145, false, (93165285413/200000000000)⟩, ⟨139, false, (41408173777/62500000000)⟩, ⟨135, false, (869851/1000000)⟩, ⟨239, false, (186491/250000)⟩, ⟨235, false, (186491/250000)⟩, ⟨234, false, (78254047983/125000000000)⟩, ⟨89, false, (875339876113/1000000000000)⟩, ⟨59, false, (8162151597/12500000000)⟩, ⟨15, false, (65297105017/100000000000)⟩, ⟨35, false, (869851/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106834714587/200000000000)⟩, ⟨345, true, (130149/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4362795033/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (14251054211/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8662063/48828125)⟩, ⟨24, true, (175001358563/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 23, 24, 28, 30, 33, 37, 39, 41, 44, 53, 59, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [38, 44, 18, 66, 9, 59, 58], ⟨347, true, (44329/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [38, 43, 12, 67, 14, 26, 22], ⟨467, true, (155387/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [38, 14, 18, 66, 73, 65, 8], ⟨236, true, (66081/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [38, 23, 64, 0, 72, 70, 22], ⟨56, true, (123659/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [38, 28, 19, 1, 26, 61, 52], ⟨468, true, (68611/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [37, 8, 60, 29, 72, 6], ⟨36, true, (119931/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [38, 50, 11, 34, 7, 13], ⟨17, true, (22019/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [30, 24, 61, 62, 66, 57, 56], ⟨456, true, (4209/31250)⟩⟩]
def state13 : List Endpoint := [⟨456, true, (4209/31250)⟩, ⟨17, true, (22019/125000)⟩, ⟨36, true, (119931/1000000)⟩, ⟨468, true, (68611/500000)⟩, ⟨56, true, (123659/500000)⟩, ⟨236, true, (66081/500000)⟩, ⟨467, true, (155387/1000000)⟩, ⟨347, true, (44329/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [31, 25, 62, 63, 35, 55], ⟨146, false, (467119/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [39, 53, 56, 58, 18, 76, 10], ⟨37, true, (197261/500000)⟩⟩, ⟨.polynomial 0, [4, 26, 62], ⟨39, true, (18183/40000)⟩⟩, ⟨.polynomial 45, [77, 4, 55], ⟨15, true, (45269/125000)⟩⟩, ⟨.polynomial 46, [9, 73, 32], ⟨234, true, (35723/100000)⟩⟩, ⟨.polynomial 64, [10, 27, 65], ⟨239, true, (235887/500000)⟩⟩, ⟨.polynomial 47, [75, 74, 9], ⟨248, true, (161611/500000)⟩⟩, ⟨.polynomial 65, [15, 25, 60], ⟨249, true, (493333/1000000)⟩⟩]
def state14 : List Endpoint := [⟨249, true, (493333/1000000)⟩, ⟨248, true, (161611/500000)⟩, ⟨239, true, (235887/500000)⟩, ⟨234, true, (35723/100000)⟩, ⟨15, true, (45269/125000)⟩, ⟨39, true, (18183/40000)⟩, ⟨37, true, (197261/500000)⟩, ⟨146, false, (467119/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 1, [15, 67, 61], ⟨349, true, (81529/200000)⟩⟩, ⟨.polynomial 49, [15, 62, 57], ⟨469, true, (341387/1000000)⟩⟩, ⟨.polynomial 66, [19, 72, 8, 73, 41], ⟨36, true, (30571/250000)⟩⟩, ⟨.polynomial 67, [82, 2, 5, 76, 54], ⟨389, true, (130641/1000000)⟩⟩, ⟨.polynomial 4, [78, 72, 3, 75, 51], ⟨346, true, (132203/1000000)⟩⟩, ⟨.polynomial 51, [8, 71, 83, 80, 48], ⟨245, true, (59169/250000)⟩⟩, ⟨.polynomial 10, [89, 72, 10, 81, 54], ⟨45, true, (237023/1000000)⟩⟩, ⟨.polynomial 53, [24, 67, 11, 28, 55], ⟨17, true, (11447/62500)⟩⟩]
def state15 : List Endpoint := [⟨17, true, (11447/62500)⟩, ⟨45, true, (237023/1000000)⟩, ⟨245, true, (59169/250000)⟩, ⟨346, true, (132203/1000000)⟩, ⟨389, true, (130641/1000000)⟩, ⟨36, true, (30571/250000)⟩, ⟨469, true, (341387/1000000)⟩, ⟨349, true, (81529/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 16, [83, 0, 74, 14, 82, 90, 56], ⟨47, true, (42211/200000)⟩⟩, ⟨.polynomial 19, [80, 25, 79, 87, 30, 86, 60], ⟨167, true, (84549/500000)⟩⟩, ⟨.polynomial 20, [81, 10, 78, 88, 30, 87, 61], ⟨169, true, (211661/1000000)⟩⟩, ⟨.polynomial 68, [80, 11, 7, 88, 79, 12, 62], ⟨689, true, (14071/100000)⟩⟩, ⟨.polynomial 22, [84, 54, 16, 25, 29, 43, 67], ⟨126, true, (103993/500000)⟩⟩, ⟨.polynomial 55, [42, 33, 11, 30, 37, 84, 56], ⟨69, true, (284259/1000000)⟩⟩, ⟨.polynomial 56, [8, 85, 22, 32, 91, 86, 57], ⟨256, true, (184879/1000000)⟩⟩, ⟨.polynomial 57, [92, 35, 13, 33, 15, 86, 58], ⟨269, true, (27777/100000)⟩⟩]
def state16 : List Endpoint := [⟨269, true, (27777/100000)⟩, ⟨256, true, (184879/1000000)⟩, ⟨69, true, (284259/1000000)⟩, ⟨126, true, (103993/500000)⟩, ⟨689, true, (14071/100000)⟩, ⟨169, true, (211661/1000000)⟩, ⟨167, true, (84549/500000)⟩, ⟨47, true, (42211/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨269, true, (27777/100000)⟩, ⟨256, true, (184879/1000000)⟩, ⟨69, true, (284259/1000000)⟩, ⟨126, true, (103993/500000)⟩, ⟨689, true, (14071/100000)⟩, ⟨169, true, (211661/1000000)⟩, ⟨167, true, (84549/500000)⟩, ⟨47, true, (42211/200000)⟩, ⟨17, true, (11447/62500)⟩, ⟨45, true, (237023/1000000)⟩, ⟨245, true, (59169/250000)⟩, ⟨346, true, (132203/1000000)⟩, ⟨36, true, (30571/250000)⟩, ⟨469, true, (341387/1000000)⟩, ⟨349, true, (81529/200000)⟩, ⟨15, true, (45269/125000)⟩, ⟨39, true, (18183/40000)⟩, ⟨37, true, (197261/500000)⟩, ⟨146, false, (467119/1000000)⟩, ⟨456, true, (4209/31250)⟩, ⟨468, true, (68611/500000)⟩, ⟨56, true, (123659/500000)⟩, ⟨236, true, (66081/500000)⟩, ⟨13, true, (344823/1000000)⟩, ⟨137, false, (56229/100000)⟩, ⟨356, true, (148797/1000000)⟩, ⟨26, true, (103577/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (2813/15625)⟩, ⟨149, false, (91349771897/200000000000)⟩, ⟨145, false, (93165285413/200000000000)⟩, ⟨139, false, (41408173777/62500000000)⟩, ⟨135, false, (869851/1000000)⟩, ⟨239, false, (186491/250000)⟩, ⟨235, false, (186491/250000)⟩, ⟨234, false, (78254047983/125000000000)⟩, ⟨89, false, (875339876113/1000000000000)⟩, ⟨59, false, (8162151597/12500000000)⟩, ⟨15, false, (65297105017/100000000000)⟩, ⟨35, false, (869851/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106834714587/200000000000)⟩, ⟨345, true, (130149/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4362795033/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (14251054211/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8662063/48828125)⟩, ⟨24, true, (175001358563/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 20, 21, 22, 23, 24, 27, 28, 29, 33, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 58, [70, 52, 61, 16, 26, 14, 33], ⟨46, true, (135091/1000000)⟩⟩, ⟨.polynomial 30, [68, 42, 16, 52, 24, 43, 33], ⟨79, true, (34133/250000)⟩⟩, ⟨.polynomial 60, [64, 42, 5, 47, 63, 43, 20], ⟨279, true, (168499/1000000)⟩⟩, ⟨.polynomial 61, [15, 2, 14], ⟨34, true, (194789/500000)⟩⟩, ⟨.polynomial 32, [3, 68, 24], ⟨48, true, (365313/1000000)⟩⟩, ⟨.polynomial 33, [12, 3, 50], ⟨49, true, (440587/1000000)⟩⟩, ⟨.polynomial 34, [72, 14, 50], ⟨15, true, (5768/15625)⟩⟩, ⟨.polynomial 35, [29, 68, 18], ⟨234, true, (71473/200000)⟩⟩]
def state17 : List Endpoint := [⟨234, true, (71473/200000)⟩, ⟨15, true, (5768/15625)⟩, ⟨49, true, (440587/1000000)⟩, ⟨48, true, (365313/1000000)⟩, ⟨34, true, (194789/500000)⟩, ⟨279, true, (168499/1000000)⟩, ⟨79, true, (34133/250000)⟩, ⟨46, true, (135091/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 62, [30, 8, 60], ⟨239, true, (125733/250000)⟩⟩, ⟨.polynomial 39, [64, 63, 15], ⟨137, true, (177549/500000)⟩⟩, ⟨.polynomial 40, [65, 62, 15], ⟨139, true, (397661/1000000)⟩⟩, ⟨.polynomial 42, [3], ⟨123, true, (71473/200000)⟩⟩, ⟨.polynomial 43, [5], ⟨13, true, (5768/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [52, 38, 34, 25, 8, 70, 61], ⟨468, true, (139581/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [52, 58, 22, 80, 84, 24, 76], ⟨247, true, (245047/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [53, 59, 23, 81, 11, 74, 73], ⟨347, true, (224641/1000000)⟩⟩]
def state18 : List Endpoint := [⟨347, true, (224641/1000000)⟩, ⟨247, true, (245047/1000000)⟩, ⟨468, true, (139581/1000000)⟩, ⟨13, true, (5768/15625)⟩, ⟨123, true, (71473/200000)⟩, ⟨139, true, (397661/1000000)⟩, ⟨137, true, (177549/500000)⟩, ⟨239, true, (125733/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [53, 58, 14, 82, 15, 35, 29], ⟨467, true, (20523/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [53, 21, 19, 81, 88, 80, 8], ⟨236, true, (17069/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [53, 29, 79, 0, 87, 85, 27], ⟨56, true, (248733/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [51, 63, 9, 47, 6, 12], ⟨17, true, (95083/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [44, 26, 74, 75, 7, 37], ⟨36, true, (126307/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [45, 27, 75, 76, 80, 71, 70], ⟨456, true, (26987/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 66, 69, 71, 18, 89, 9], ⟨37, true, (51667/125000)⟩⟩, ⟨.polynomial 69, [2, 22, 34], ⟨34, true, (393601/1000000)⟩⟩]
def state19 : List Endpoint := [⟨34, true, (393601/1000000)⟩, ⟨37, true, (51667/125000)⟩, ⟨456, true, (26987/200000)⟩, ⟨36, true, (126307/1000000)⟩, ⟨17, true, (95083/500000)⟩, ⟨56, true, (248733/1000000)⟩, ⟨236, true, (17069/125000)⟩, ⟨467, true, (20523/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 0, [3, 26, 76], ⟨39, true, (251783/500000)⟩⟩, ⟨.polynomial 45, [91, 5, 69], ⟨15, true, (188083/500000)⟩⟩, ⟨.polynomial 46, [8, 87, 37], ⟨234, true, (72351/200000)⟩⟩, ⟨.polynomial 64, [9, 27, 79], ⟨239, true, (253661/500000)⟩⟩, ⟨.polynomial 47, [89, 88, 14], ⟨248, true, (325581/1000000)⟩⟩, ⟨.polynomial 65, [14, 26, 74], ⟨249, true, (253273/500000)⟩⟩, ⟨.polynomial 1, [14, 81, 75], ⟨349, true, (410641/1000000)⟩⟩, ⟨.polynomial 49, [14, 76, 71], ⟨469, true, (43773/125000)⟩⟩]
def state20 : List Endpoint := [⟨469, true, (43773/125000)⟩, ⟨349, true, (410641/1000000)⟩, ⟨249, true, (253273/500000)⟩, ⟨248, true, (325581/1000000)⟩, ⟨239, true, (253661/500000)⟩, ⟨234, true, (72351/200000)⟩, ⟨15, true, (188083/500000)⟩, ⟨39, true, (251783/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨469, true, (43773/125000)⟩, ⟨349, true, (410641/1000000)⟩, ⟨249, true, (253273/500000)⟩, ⟨248, true, (325581/1000000)⟩, ⟨239, true, (253661/500000)⟩, ⟨234, true, (72351/200000)⟩, ⟨15, true, (188083/500000)⟩, ⟨39, true, (251783/500000)⟩, ⟨34, true, (393601/1000000)⟩, ⟨37, true, (51667/125000)⟩, ⟨456, true, (26987/200000)⟩, ⟨56, true, (248733/1000000)⟩, ⟨236, true, (17069/125000)⟩, ⟨247, true, (245047/1000000)⟩, ⟨468, true, (139581/1000000)⟩, ⟨13, true, (5768/15625)⟩, ⟨123, true, (71473/200000)⟩, ⟨139, true, (397661/1000000)⟩, ⟨137, true, (177549/500000)⟩, ⟨49, true, (440587/1000000)⟩, ⟨46, true, (135091/1000000)⟩, ⟨256, true, (184879/1000000)⟩, ⟨146, false, (467119/1000000)⟩, ⟨137, false, (56229/100000)⟩, ⟨356, true, (148797/1000000)⟩, ⟨26, true, (103577/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (2813/15625)⟩, ⟨149, false, (91349771897/200000000000)⟩, ⟨145, false, (93165285413/200000000000)⟩, ⟨139, false, (41408173777/62500000000)⟩, ⟨135, false, (869851/1000000)⟩, ⟨239, false, (186491/250000)⟩, ⟨235, false, (186491/250000)⟩, ⟨234, false, (78254047983/125000000000)⟩, ⟨89, false, (875339876113/1000000000000)⟩, ⟨59, false, (8162151597/12500000000)⟩, ⟨15, false, (65297105017/100000000000)⟩, ⟨35, false, (869851/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106834714587/200000000000)⟩, ⟨345, true, (130149/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4362795033/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (14251054211/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8662063/48828125)⟩, ⟨24, true, (175001358563/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 20, 21, 22, 26, 31, 33, 50, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 66, [15, 53, 9, 54, 23], ⟨36, true, (129419/1000000)⟩⟩, ⟨.polynomial 67, [63, 2, 5, 57, 35], ⟨389, true, (136367/1000000)⟩⟩, ⟨.polynomial 4, [59, 53, 3, 56, 32], ⟨346, true, (8289/62500)⟩⟩, ⟨.polynomial 51, [8, 52, 64, 61, 29], ⟨245, true, (238427/1000000)⟩⟩, ⟨.polynomial 10, [70, 53, 10, 62, 35], ⟨45, true, (2989/12500)⟩⟩, ⟨.polynomial 70, [20, 54, 11, 62, 36], ⟨14, true, (174703/500000)⟩⟩, ⟨.polynomial 53, [21, 49, 12, 24, 37], ⟨17, true, (193029/1000000)⟩⟩, ⟨.polynomial 16, [65, 0, 56, 16, 64, 72, 38], ⟨47, true, (218567/1000000)⟩⟩]
def state21 : List Endpoint := [⟨47, true, (218567/1000000)⟩, ⟨17, true, (193029/1000000)⟩, ⟨14, true, (174703/500000)⟩, ⟨45, true, (2989/12500)⟩, ⟨245, true, (238427/1000000)⟩, ⟨346, true, (8289/62500)⟩, ⟨389, true, (136367/1000000)⟩, ⟨36, true, (129419/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 19, [62, 21, 61, 69, 26, 68, 42], ⟨167, true, (21271/125000)⟩⟩, ⟨.polynomial 20, [63, 11, 60, 70, 26, 69, 43], ⟨169, true, (107669/500000)⟩⟩, ⟨.polynomial 68, [62, 12, 8, 70, 61, 13, 44], ⟨689, true, (71937/500000)⟩⟩, ⟨.polynomial 22, [66, 36, 17, 23, 26, 32, 49], ⟨126, true, (220149/1000000)⟩⟩, ⟨.polynomial 55, [32, 29, 12, 27, 31, 66, 38], ⟨69, true, (38829/125000)⟩⟩, ⟨.polynomial 56, [9, 67, 23, 29, 73, 68, 39], ⟨256, true, (11697/62500)⟩⟩, ⟨.polynomial 57, [74, 31, 14, 30, 16, 68, 40], ⟨269, true, (1451/5000)⟩⟩, ⟨.polynomial 58, [84, 66, 75, 22, 40, 16, 47], ⟨46, true, (28323/200000)⟩⟩]
def state22 : List Endpoint := [⟨46, true, (28323/200000)⟩, ⟨269, true, (1451/5000)⟩, ⟨256, true, (11697/62500)⟩, ⟨69, true, (38829/125000)⟩, ⟨126, true, (220149/1000000)⟩, ⟨689, true, (71937/500000)⟩, ⟨169, true, (107669/500000)⟩, ⟨167, true, (21271/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 71, [24, 56, 10, 66, 31, 60, 42], ⟨79, true, (71727/500000)⟩⟩, ⟨.polynomial 60, [78, 56, 5, 61, 77, 57, 39], ⟨279, true, (4273/25000)⟩⟩, ⟨.polynomial 61, [17, 2, 15], ⟨34, true, (201829/500000)⟩⟩, ⟨.polynomial 32, [3, 82, 33], ⟨48, true, (93549/250000)⟩⟩, ⟨.polynomial 33, [12, 3, 64], ⟨49, true, (455021/1000000)⟩⟩, ⟨.polynomial 34, [86, 14, 64], ⟨15, true, (379029/1000000)⟩⟩, ⟨.polynomial 35, [34, 82, 19], ⟨234, true, (5659/15625)⟩⟩, ⟨.polynomial 62, [35, 8, 74], ⟨239, true, (64969/125000)⟩⟩]
def state23 : List Endpoint := [⟨239, true, (64969/125000)⟩, ⟨234, true, (5659/15625)⟩, ⟨15, true, (379029/1000000)⟩, ⟨49, true, (455021/1000000)⟩, ⟨48, true, (93549/250000)⟩, ⟨34, true, (201829/500000)⟩, ⟨279, true, (4273/25000)⟩, ⟨79, true, (71727/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 39, [78, 77, 15], ⟨137, true, (44521/125000)⟩⟩, ⟨.polynomial 40, [79, 76, 15], ⟨139, true, (200669/500000)⟩⟩, ⟨.polynomial 42, [3], ⟨123, true, (5659/15625)⟩⟩, ⟨.polynomial 43, [5], ⟨13, true, (379029/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [66, 52, 39, 27, 8, 84, 75], ⟨468, true, (141101/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [66, 72, 22, 94, 98, 25, 90], ⟨247, true, (123249/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [67, 73, 23, 95, 11, 88, 87], ⟨347, true, (226647/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [67, 72, 14, 96, 15, 41, 31], ⟨467, true, (166543/1000000)⟩⟩]
def state24 : List Endpoint := [⟨467, true, (166543/1000000)⟩, ⟨347, true, (226647/1000000)⟩, ⟨247, true, (123249/500000)⟩, ⟨468, true, (141101/1000000)⟩, ⟨13, true, (379029/1000000)⟩, ⟨123, true, (5659/15625)⟩, ⟨139, true, (200669/500000)⟩, ⟨137, true, (44521/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨467, true, (166543/1000000)⟩, ⟨347, true, (226647/1000000)⟩, ⟨247, true, (123249/500000)⟩, ⟨468, true, (141101/1000000)⟩, ⟨13, true, (379029/1000000)⟩, ⟨123, true, (5659/15625)⟩, ⟨139, true, (200669/500000)⟩, ⟨137, true, (44521/125000)⟩, ⟨239, true, (64969/125000)⟩, ⟨15, true, (379029/1000000)⟩, ⟨49, true, (455021/1000000)⟩, ⟨34, true, (201829/500000)⟩, ⟨279, true, (4273/25000)⟩, ⟨46, true, (28323/200000)⟩, ⟨269, true, (1451/5000)⟩, ⟨256, true, (11697/62500)⟩, ⟨69, true, (38829/125000)⟩, ⟨689, true, (71937/500000)⟩, ⟨167, true, (21271/125000)⟩, ⟨45, true, (2989/12500)⟩, ⟨346, true, (8289/62500)⟩, ⟨37, true, (51667/125000)⟩, ⟨146, false, (467119/1000000)⟩, ⟨137, false, (56229/100000)⟩, ⟨356, true, (148797/1000000)⟩, ⟨26, true, (103577/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (2813/15625)⟩, ⟨149, false, (91349771897/200000000000)⟩, ⟨145, false, (93165285413/200000000000)⟩, ⟨139, false, (41408173777/62500000000)⟩, ⟨135, false, (869851/1000000)⟩, ⟨239, false, (186491/250000)⟩, ⟨235, false, (186491/250000)⟩, ⟨234, false, (78254047983/125000000000)⟩, ⟨89, false, (875339876113/1000000000000)⟩, ⟨59, false, (8162151597/12500000000)⟩, ⟨15, false, (65297105017/100000000000)⟩, ⟨35, false, (869851/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106834714587/200000000000)⟩, ⟨345, true, (130149/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4362795033/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (14251054211/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8662063/48828125)⟩, ⟨24, true, (175001358563/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 16, 17, 18, 19, 21, 23, 27, 29, 41, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [35, 17, 16, 63, 70, 62, 8], ⟨236, true, (6917/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [35, 21, 61, 0, 69, 67, 20], ⟨56, true, (249367/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [33, 45, 9, 29, 6, 11], ⟨17, true, (4893/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [26, 21, 56, 57, 7, 24], ⟨36, true, (131053/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [27, 22, 57, 58, 62, 53, 52], ⟨456, true, (67503/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [34, 48, 51, 53, 16, 71, 9], ⟨37, true, (1319/3125)⟩⟩, ⟨.polynomial 69, [2, 19, 26], ⟨34, true, (101323/250000)⟩⟩, ⟨.polynomial 0, [3, 23, 58], ⟨39, true, (106937/200000)⟩⟩]
def state25 : List Endpoint := [⟨39, true, (106937/200000)⟩, ⟨34, true, (101323/250000)⟩, ⟨37, true, (1319/3125)⟩, ⟨456, true, (67503/500000)⟩, ⟨36, true, (131053/1000000)⟩, ⟨17, true, (4893/25000)⟩, ⟨56, true, (249367/1000000)⟩, ⟨236, true, (6917/50000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 45, [73, 5, 51], ⟨15, true, (9543/25000)⟩⟩, ⟨.polynomial 46, [8, 69, 29], ⟨234, true, (90991/250000)⟩⟩, ⟨.polynomial 64, [9, 24, 61], ⟨239, true, (26077/50000)⟩⟩, ⟨.polynomial 47, [71, 70, 14], ⟨248, true, (327101/1000000)⟩⟩, ⟨.polynomial 65, [14, 24, 56], ⟨249, true, (255209/500000)⟩⟩, ⟨.polynomial 1, [14, 63, 57], ⟨349, true, (412647/1000000)⟩⟩, ⟨.polynomial 49, [14, 58, 53], ⟨469, true, (352543/1000000)⟩⟩, ⟨.polynomial 66, [19, 68, 9, 69, 38], ⟨36, true, (132499/1000000)⟩⟩]
def state26 : List Endpoint := [⟨36, true, (132499/1000000)⟩, ⟨469, true, (352543/1000000)⟩, ⟨349, true, (412647/1000000)⟩, ⟨249, true, (255209/500000)⟩, ⟨248, true, (327101/1000000)⟩, ⟨239, true, (26077/50000)⟩, ⟨234, true, (90991/250000)⟩, ⟨15, true, (9543/25000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 67, [78, 2, 5, 72, 50], ⟨389, true, (138777/1000000)⟩⟩, ⟨.polynomial 4, [74, 68, 3, 71, 47], ⟨346, true, (26581/200000)⟩⟩, ⟨.polynomial 51, [8, 67, 79, 76, 44], ⟨245, true, (119641/500000)⟩⟩, ⟨.polynomial 10, [85, 68, 10, 77, 50], ⟨45, true, (239951/1000000)⟩⟩, ⟨.polynomial 70, [24, 69, 11, 77, 51], ⟨14, true, (22249/62500)⟩⟩, ⟨.polynomial 53, [25, 64, 12, 28, 52], ⟨17, true, (98411/500000)⟩⟩, ⟨.polynomial 16, [80, 0, 71, 16, 79, 87, 53], ⟨47, true, (221939/1000000)⟩⟩, ⟨.polynomial 19, [77, 25, 76, 84, 30, 83, 57], ⟨167, true, (85271/500000)⟩⟩]
def state27 : List Endpoint := [⟨167, true, (85271/500000)⟩, ⟨47, true, (221939/1000000)⟩, ⟨17, true, (98411/500000)⟩, ⟨14, true, (22249/62500)⟩, ⟨45, true, (239951/1000000)⟩, ⟨245, true, (119641/500000)⟩, ⟨346, true, (26581/200000)⟩, ⟨389, true, (138777/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 20, [78, 11, 75, 85, 30, 84, 58], ⟨169, true, (216459/1000000)⟩⟩, ⟨.polynomial 68, [77, 12, 8, 85, 76, 13, 59], ⟨689, true, (145033/1000000)⟩⟩, ⟨.polynomial 22, [81, 51, 17, 25, 30, 41, 64], ⟨126, true, (44979/200000)⟩⟩, ⟨.polynomial 55, [40, 33, 12, 31, 37, 81, 53], ⟨69, true, (80713/250000)⟩⟩, ⟨.polynomial 56, [9, 82, 23, 33, 88, 83, 54], ⟨256, true, (94099/500000)⟩⟩, ⟨.polynomial 57, [89, 35, 14, 34, 16, 83, 55], ⟨269, true, (36837/125000)⟩⟩, ⟨.polynomial 58, [99, 81, 90, 22, 55, 16, 62], ⟨46, true, (145773/1000000)⟩⟩, ⟨.polynomial 71, [24, 71, 10, 81, 35, 75, 57], ⟨79, true, (29417/200000)⟩⟩]
def state28 : List Endpoint := [⟨79, true, (29417/200000)⟩, ⟨46, true, (145773/1000000)⟩, ⟨269, true, (36837/125000)⟩, ⟨256, true, (94099/500000)⟩, ⟨69, true, (80713/250000)⟩, ⟨126, true, (44979/200000)⟩, ⟨689, true, (145033/1000000)⟩, ⟨169, true, (216459/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨79, true, (29417/200000)⟩, ⟨46, true, (145773/1000000)⟩, ⟨269, true, (36837/125000)⟩, ⟨256, true, (94099/500000)⟩, ⟨69, true, (80713/250000)⟩, ⟨126, true, (44979/200000)⟩, ⟨689, true, (145033/1000000)⟩, ⟨169, true, (216459/1000000)⟩, ⟨167, true, (85271/500000)⟩, ⟨47, true, (221939/1000000)⟩, ⟨17, true, (98411/500000)⟩, ⟨45, true, (239951/1000000)⟩, ⟨245, true, (119641/500000)⟩, ⟨346, true, (26581/200000)⟩, ⟨36, true, (132499/1000000)⟩, ⟨469, true, (352543/1000000)⟩, ⟨37, true, (1319/3125)⟩, ⟨456, true, (67503/500000)⟩, ⟨56, true, (249367/1000000)⟩, ⟨236, true, (6917/50000)⟩, ⟨468, true, (141101/1000000)⟩, ⟨146, false, (467119/1000000)⟩, ⟨137, false, (56229/100000)⟩, ⟨356, true, (148797/1000000)⟩, ⟨26, true, (103577/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (2813/15625)⟩, ⟨149, false, (91349771897/200000000000)⟩, ⟨145, false, (93165285413/200000000000)⟩, ⟨139, false, (41408173777/62500000000)⟩, ⟨135, false, (869851/1000000)⟩, ⟨239, false, (186491/250000)⟩, ⟨235, false, (186491/250000)⟩, ⟨234, false, (78254047983/125000000000)⟩, ⟨89, false, (875339876113/1000000000000)⟩, ⟨59, false, (8162151597/12500000000)⟩, ⟨15, false, (65297105017/100000000000)⟩, ⟨35, false, (869851/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106834714587/200000000000)⟩, ⟨345, true, (130149/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4362795033/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (14251054211/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8662063/48828125)⟩, ⟨24, true, (175001358563/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 26, 27, 30, 31, 35, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 60, [60, 38, 5, 43, 59, 39, 21], ⟨279, true, (34373/200000)⟩⟩, ⟨.polynomial 61, [15, 2, 14], ⟨34, true, (411177/1000000)⟩⟩, ⟨.polynomial 32, [3, 64, 22], ⟨48, true, (189937/500000)⟩⟩, ⟨.polynomial 33, [12, 3, 46], ⟨49, true, (57753/125000)⟩⟩, ⟨.polynomial 34, [68, 14, 46], ⟨15, true, (191411/500000)⟩⟩, ⟨.polynomial 35, [24, 64, 18], ⟨234, true, (72849/200000)⟩⟩, ⟨.polynomial 62, [25, 8, 56], ⟨239, true, (131509/250000)⟩⟩, ⟨.polynomial 39, [60, 59, 15], ⟨137, true, (178271/500000)⟩⟩]
def state29 : List Endpoint := [⟨137, true, (178271/500000)⟩, ⟨239, true, (131509/250000)⟩, ⟨234, true, (72849/200000)⟩, ⟨15, true, (191411/500000)⟩, ⟨49, true, (57753/125000)⟩, ⟨48, true, (189937/500000)⟩, ⟨34, true, (411177/1000000)⟩, ⟨279, true, (34373/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 40, [61, 58, 15], ⟨139, true, (402459/1000000)⟩⟩, ⟨.polynomial 42, [3], ⟨123, true, (72849/200000)⟩⟩, ⟨.polynomial 43, [5], ⟨13, true, (191411/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [48, 34, 29, 25, 8, 66, 57], ⟨468, true, (17759/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [48, 54, 22, 76, 80, 24, 72], ⟨247, true, (61781/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [49, 55, 23, 77, 11, 70, 69], ⟨347, true, (113859/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [49, 54, 14, 78, 15, 31, 29], ⟨467, true, (83761/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [49, 21, 19, 77, 84, 76, 8], ⟨236, true, (139007/1000000)⟩⟩]
def state30 : List Endpoint := [⟨236, true, (139007/1000000)⟩, ⟨467, true, (83761/500000)⟩, ⟨347, true, (113859/500000)⟩, ⟨247, true, (61781/250000)⟩, ⟨468, true, (17759/125000)⟩, ⟨13, true, (191411/500000)⟩, ⟨123, true, (72849/200000)⟩, ⟨139, true, (402459/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [49, 29, 75, 0, 83, 81, 27], ⟨56, true, (249617/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [47, 59, 9, 43, 6, 12], ⟨17, true, (197843/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [40, 26, 70, 71, 7, 34], ⟨36, true, (66563/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [41, 27, 71, 72, 76, 67, 66], ⟨456, true, (13503/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [48, 62, 65, 67, 18, 85, 9], ⟨37, true, (21293/50000)⟩⟩, ⟨.polynomial 69, [2, 22, 34], ⟨34, true, (102951/250000)⟩⟩, ⟨.polynomial 0, [3, 26, 72], ⟨39, true, (274489/500000)⟩⟩, ⟨.polynomial 45, [87, 5, 65], ⟨15, true, (383843/1000000)⟩⟩]
def state31 : List Endpoint := [⟨15, true, (383843/1000000)⟩, ⟨39, true, (274489/500000)⟩, ⟨34, true, (102951/250000)⟩, ⟨37, true, (21293/50000)⟩, ⟨456, true, (13503/100000)⟩, ⟨36, true, (66563/500000)⟩, ⟨17, true, (197843/1000000)⟩, ⟨56, true, (249617/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 46, [8, 83, 37], ⟨234, true, (22807/62500)⟩⟩, ⟨.polynomial 64, [9, 27, 75], ⟨239, true, (526703/1000000)⟩⟩, ⟨.polynomial 47, [85, 84, 14], ⟨248, true, (41009/125000)⟩⟩, ⟨.polynomial 65, [14, 26, 70], ⟨249, true, (511989/1000000)⟩⟩, ⟨.polynomial 1, [14, 77, 71], ⟨349, true, (206859/500000)⟩⟩, ⟨.polynomial 49, [14, 72, 67], ⟨469, true, (176761/500000)⟩⟩, ⟨.polynomial 66, [19, 82, 9, 83, 52], ⟨36, true, (16719/125000)⟩⟩, ⟨.polynomial 67, [92, 2, 5, 86, 64], ⟨389, true, (139703/1000000)⟩⟩]
def state32 : List Endpoint := [⟨389, true, (139703/1000000)⟩, ⟨36, true, (16719/125000)⟩, ⟨469, true, (176761/500000)⟩, ⟨349, true, (206859/500000)⟩, ⟨249, true, (511989/1000000)⟩, ⟨248, true, (41009/125000)⟩, ⟨239, true, (526703/1000000)⟩, ⟨234, true, (22807/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 4, [88, 82, 3, 85, 61], ⟨346, true, (2079/15625)⟩⟩, ⟨.polynomial 51, [8, 81, 93, 90, 58], ⟨245, true, (239649/1000000)⟩⟩, ⟨.polynomial 10, [99, 82, 10, 91, 64], ⟨45, true, (240269/1000000)⟩⟩, ⟨.polynomial 70, [24, 83, 11, 91, 65], ⟨14, true, (71701/200000)⟩⟩, ⟨.polynomial 53, [25, 78, 12, 28, 66], ⟨17, true, (99131/500000)⟩⟩, ⟨.polynomial 16, [94, 0, 85, 16, 93, 101, 67], ⟨47, true, (223367/1000000)⟩⟩, ⟨.polynomial 19, [91, 25, 90, 98, 30, 97, 71], ⟨167, true, (170691/1000000)⟩⟩, ⟨.polynomial 20, [92, 11, 89, 99, 30, 98, 72], ⟨169, true, (216859/1000000)⟩⟩]
def state33 : List Endpoint := [⟨169, true, (216859/1000000)⟩, ⟨167, true, (170691/1000000)⟩, ⟨47, true, (223367/1000000)⟩, ⟨17, true, (99131/500000)⟩, ⟨14, true, (71701/200000)⟩, ⟨45, true, (240269/1000000)⟩, ⟨245, true, (239649/1000000)⟩, ⟨346, true, (2079/15625)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨169, true, (216859/1000000)⟩, ⟨167, true, (170691/1000000)⟩, ⟨47, true, (223367/1000000)⟩, ⟨17, true, (99131/500000)⟩, ⟨14, true, (71701/200000)⟩, ⟨45, true, (240269/1000000)⟩, ⟨245, true, (239649/1000000)⟩, ⟨346, true, (2079/15625)⟩, ⟨389, true, (139703/1000000)⟩, ⟨36, true, (16719/125000)⟩, ⟨469, true, (176761/500000)⟩, ⟨349, true, (206859/500000)⟩, ⟨249, true, (511989/1000000)⟩, ⟨248, true, (41009/125000)⟩, ⟨15, true, (383843/1000000)⟩, ⟨39, true, (274489/500000)⟩, ⟨34, true, (102951/250000)⟩, ⟨37, true, (21293/50000)⟩, ⟨456, true, (13503/100000)⟩, ⟨56, true, (249617/1000000)⟩, ⟨236, true, (139007/1000000)⟩, ⟨468, true, (17759/125000)⟩, ⟨13, true, (191411/500000)⟩, ⟨123, true, (72849/200000)⟩, ⟨139, true, (402459/1000000)⟩, ⟨49, true, (57753/125000)⟩, ⟨46, true, (145773/1000000)⟩, ⟨256, true, (94099/500000)⟩, ⟨146, false, (467119/1000000)⟩, ⟨137, false, (56229/100000)⟩, ⟨356, true, (148797/1000000)⟩, ⟨26, true, (103577/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (2813/15625)⟩, ⟨149, false, (91349771897/200000000000)⟩, ⟨145, false, (93165285413/200000000000)⟩, ⟨139, false, (41408173777/62500000000)⟩, ⟨135, false, (869851/1000000)⟩, ⟨239, false, (186491/250000)⟩, ⟨235, false, (186491/250000)⟩, ⟨234, false, (78254047983/125000000000)⟩, ⟨89, false, (875339876113/1000000000000)⟩, ⟨59, false, (8162151597/12500000000)⟩, ⟨15, false, (65297105017/100000000000)⟩, ⟨35, false, (869851/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106834714587/200000000000)⟩, ⟨345, true, (130149/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4362795033/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (14251054211/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8662063/48828125)⟩, ⟨24, true, (175001358563/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 23, 24, 28, 29, 30, 31, 36, 41, 43, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 68, [58, 12, 8, 66, 57, 13, 40], ⟨689, true, (36387/250000)⟩⟩, ⟨.polynomial 22, [62, 32, 15, 21, 23, 28, 45], ⟨126, true, (226803/1000000)⟩⟩, ⟨.polynomial 55, [28, 26, 12, 24, 27, 62, 34], ⟨69, true, (328671/1000000)⟩⟩, ⟨.polynomial 56, [9, 63, 21, 26, 69, 64, 35], ⟨256, true, (37729/200000)⟩⟩, ⟨.polynomial 57, [70, 28, 14, 27, 16, 64, 36], ⟨269, true, (296549/1000000)⟩⟩, ⟨.polynomial 58, [80, 62, 71, 20, 36, 16, 43], ⟨46, true, (147703/1000000)⟩⟩, ⟨.polynomial 71, [22, 52, 10, 62, 28, 56, 38], ⟨79, true, (148739/1000000)⟩⟩, ⟨.polynomial 60, [74, 52, 5, 57, 73, 53, 35], ⟨279, true, (34449/200000)⟩⟩]
def state34 : List Endpoint := [⟨279, true, (34449/200000)⟩, ⟨79, true, (148739/1000000)⟩, ⟨46, true, (147703/1000000)⟩, ⟨269, true, (296549/1000000)⟩, ⟨256, true, (37729/200000)⟩, ⟨69, true, (328671/1000000)⟩, ⟨126, true, (226803/1000000)⟩, ⟨689, true, (36387/250000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 61, [17, 2, 15], ⟨34, true, (414511/1000000)⟩⟩, ⟨.polynomial 32, [3, 78, 30], ⟨48, true, (15311/40000)⟩⟩, ⟨.polynomial 33, [12, 3, 60], ⟨49, true, (232553/500000)⟩⟩, ⟨.polynomial 34, [82, 14, 60], ⟨15, true, (192131/500000)⟩⟩, ⟨.polynomial 35, [32, 78, 19], ⟨234, true, (365063/1000000)⟩⟩, ⟨.polynomial 62, [33, 8, 70], ⟨239, true, (132139/250000)⟩⟩, ⟨.polynomial 39, [74, 73, 15], ⟨137, true, (356691/1000000)⟩⟩, ⟨.polynomial 40, [75, 72, 15], ⟨139, true, (402859/1000000)⟩⟩]
def state35 : List Endpoint := [⟨139, true, (402859/1000000)⟩, ⟨137, true, (356691/1000000)⟩, ⟨239, true, (132139/250000)⟩, ⟨234, true, (365063/1000000)⟩, ⟨15, true, (192131/500000)⟩, ⟨49, true, (232553/500000)⟩, ⟨48, true, (15311/40000)⟩, ⟨34, true, (414511/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 42, [3], ⟨123, true, (365063/1000000)⟩⟩, ⟨.polynomial 43, [5], ⟨13, true, (192131/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [62, 48, 37, 27, 8, 80, 71], ⟨468, true, (142569/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [62, 68, 22, 90, 94, 25, 86], ⟨247, true, (247377/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [63, 69, 23, 91, 11, 84, 83], ⟨347, true, (228193/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [63, 68, 14, 92, 15, 39, 31], ⟨467, true, (167953/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [63, 21, 19, 91, 98, 90, 8], ⟨236, true, (5571/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [63, 30, 89, 0, 97, 95, 28], ⟨56, true, (124857/500000)⟩⟩]
def state36 : List Endpoint := [⟨56, true, (124857/500000)⟩, ⟨236, true, (5571/40000)⟩, ⟨467, true, (167953/1000000)⟩, ⟨347, true, (228193/1000000)⟩, ⟨247, true, (247377/1000000)⟩, ⟨468, true, (142569/1000000)⟩, ⟨13, true, (192131/500000)⟩, ⟨123, true, (365063/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [61, 73, 9, 57, 6, 12], ⟨17, true, (198653/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [54, 26, 84, 85, 7, 42], ⟨36, true, (13399/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [55, 27, 85, 86, 90, 81, 80], ⟨456, true, (422/3125)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [62, 76, 79, 81, 18, 99, 9], ⟨37, true, (427391/1000000)⟩⟩, ⟨.polynomial 69, [2, 22, 35], ⟨34, true, (414749/1000000)⟩⟩, ⟨.polynomial 0, [3, 26, 86], ⟨39, true, (555661/1000000)⟩⟩, ⟨.polynomial 45, [101, 5, 79], ⟨15, true, (384653/1000000)⟩⟩, ⟨.polynomial 46, [8, 97, 38], ⟨234, true, (365331/1000000)⟩⟩]
def state37 : List Endpoint := [⟨234, true, (365331/1000000)⟩, ⟨15, true, (384653/1000000)⟩, ⟨39, true, (555661/1000000)⟩, ⟨34, true, (414749/1000000)⟩, ⟨37, true, (427391/1000000)⟩, ⟨456, true, (422/3125)⟩, ⟨36, true, (13399/100000)⟩, ⟨17, true, (198653/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨234, true, (365331/1000000)⟩, ⟨15, true, (384653/1000000)⟩, ⟨39, true, (555661/1000000)⟩, ⟨34, true, (414749/1000000)⟩, ⟨37, true, (427391/1000000)⟩, ⟨456, true, (422/3125)⟩, ⟨56, true, (124857/500000)⟩, ⟨236, true, (5571/40000)⟩, ⟨467, true, (167953/1000000)⟩, ⟨347, true, (228193/1000000)⟩, ⟨247, true, (247377/1000000)⟩, ⟨468, true, (142569/1000000)⟩, ⟨13, true, (192131/500000)⟩, ⟨123, true, (365063/1000000)⟩, ⟨139, true, (402859/1000000)⟩, ⟨137, true, (356691/1000000)⟩, ⟨49, true, (232553/500000)⟩, ⟨279, true, (34449/200000)⟩, ⟨46, true, (147703/1000000)⟩, ⟨269, true, (296549/1000000)⟩, ⟨256, true, (37729/200000)⟩, ⟨146, false, (467119/1000000)⟩, ⟨137, false, (56229/100000)⟩, ⟨356, true, (148797/1000000)⟩, ⟨26, true, (103577/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (2813/15625)⟩, ⟨149, false, (91349771897/200000000000)⟩, ⟨145, false, (93165285413/200000000000)⟩, ⟨139, false, (41408173777/62500000000)⟩, ⟨135, false, (869851/1000000)⟩, ⟨239, false, (186491/250000)⟩, ⟨235, false, (186491/250000)⟩, ⟨234, false, (78254047983/125000000000)⟩, ⟨89, false, (875339876113/1000000000000)⟩, ⟨59, false, (8162151597/12500000000)⟩, ⟨15, false, (65297105017/100000000000)⟩, ⟨35, false, (869851/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106834714587/200000000000)⟩, ⟨345, true, (130149/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4362795033/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (14251054211/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8662063/48828125)⟩, ⟨24, true, (175001358563/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 24, 26, 27, 28, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 64, [7, 19, 50], ⟨239, true, (66103/125000)⟩⟩, ⟨.polynomial 47, [60, 59, 12], ⟨248, true, (328569/1000000)⟩⟩, ⟨.polynomial 65, [12, 19, 45], ⟨249, true, (256311/500000)⟩⟩, ⟨.polynomial 1, [12, 52, 46], ⟨349, true, (414193/1000000)⟩⟩, ⟨.polynomial 49, [12, 47, 42], ⟨469, true, (353953/1000000)⟩⟩, ⟨.polynomial 66, [17, 57, 9, 58, 27], ⟨36, true, (134243/1000000)⟩⟩, ⟨.polynomial 67, [67, 2, 5, 61, 39], ⟨389, true, (140089/1000000)⟩⟩, ⟨.polynomial 4, [63, 57, 3, 60, 36], ⟨346, true, (133123/1000000)⟩⟩]
def state38 : List Endpoint := [⟨346, true, (133123/1000000)⟩, ⟨389, true, (140089/1000000)⟩, ⟨36, true, (134243/1000000)⟩, ⟨469, true, (353953/1000000)⟩, ⟨349, true, (414193/1000000)⟩, ⟨249, true, (256311/500000)⟩, ⟨248, true, (328569/1000000)⟩, ⟨239, true, (66103/125000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 51, [8, 56, 68, 65, 33], ⟨245, true, (239811/1000000)⟩⟩, ⟨.polynomial 10, [74, 57, 10, 66, 39], ⟨45, true, (24039/100000)⟩⟩, ⟨.polynomial 70, [22, 58, 11, 66, 40], ⟨14, true, (44933/125000)⟩⟩, ⟨.polynomial 53, [23, 53, 12, 26, 41], ⟨17, true, (99407/500000)⟩⟩, ⟨.polynomial 16, [69, 0, 60, 16, 68, 76, 42], ⟨47, true, (223941/1000000)⟩⟩, ⟨.polynomial 19, [66, 23, 65, 73, 28, 72, 46], ⟨167, true, (170751/1000000)⟩⟩, ⟨.polynomial 20, [67, 11, 64, 74, 28, 73, 47], ⟨169, true, (217013/1000000)⟩⟩, ⟨.polynomial 68, [66, 12, 8, 74, 65, 13, 48], ⟨689, true, (145773/1000000)⟩⟩]
def state39 : List Endpoint := [⟨689, true, (145773/1000000)⟩, ⟨169, true, (217013/1000000)⟩, ⟨167, true, (170751/1000000)⟩, ⟨47, true, (223941/1000000)⟩, ⟨17, true, (99407/500000)⟩, ⟨14, true, (44933/125000)⟩, ⟨45, true, (24039/100000)⟩, ⟨245, true, (239811/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 22, [70, 40, 17, 23, 28, 36, 53], ⟨126, true, (5689/25000)⟩⟩, ⟨.polynomial 55, [35, 31, 12, 29, 33, 70, 42], ⟨69, true, (331163/1000000)⟩⟩, ⟨.polynomial 56, [9, 71, 23, 31, 77, 72, 43], ⟨256, true, (23603/125000)⟩⟩, ⟨.polynomial 57, [78, 33, 14, 32, 16, 72, 44], ⟨269, true, (148651/500000)⟩⟩, ⟨.polynomial 58, [88, 70, 79, 22, 44, 16, 51], ⟨46, true, (74301/500000)⟩⟩, ⟨.polynomial 71, [24, 60, 10, 70, 33, 64, 46], ⟨79, true, (37357/250000)⟩⟩, ⟨.polynomial 60, [82, 60, 5, 65, 81, 61, 43], ⟨279, true, (43099/250000)⟩⟩, ⟨.polynomial 61, [17, 2, 15], ⟨34, true, (12999/31250)⟩⟩]
def state40 : List Endpoint := [⟨34, true, (12999/31250)⟩, ⟨279, true, (43099/250000)⟩, ⟨79, true, (37357/250000)⟩, ⟨46, true, (74301/500000)⟩, ⟨269, true, (148651/500000)⟩, ⟨256, true, (23603/125000)⟩, ⟨69, true, (331163/1000000)⟩, ⟨126, true, (5689/25000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 32, [3, 86, 35], ⟨48, true, (384171/1000000)⟩⟩, ⟨.polynomial 33, [12, 3, 68], ⟨49, true, (466369/1000000)⟩⟩, ⟨.polynomial 34, [90, 14, 68], ⟨15, true, (192407/500000)⟩⟩, ⟨.polynomial 35, [34, 86, 19], ⟨234, true, (182699/500000)⟩⟩, ⟨.polynomial 62, [35, 8, 78], ⟨239, true, (529577/1000000)⟩⟩, ⟨.polynomial 39, [82, 81, 15], ⟨137, true, (356751/1000000)⟩⟩, ⟨.polynomial 40, [83, 80, 15], ⟨139, true, (403013/1000000)⟩⟩, ⟨.polynomial 42, [3], ⟨123, true, (182699/500000)⟩⟩]
def state41 : List Endpoint := [⟨123, true, (182699/500000)⟩, ⟨139, true, (403013/1000000)⟩, ⟨137, true, (356751/1000000)⟩, ⟨239, true, (529577/1000000)⟩, ⟨234, true, (182699/500000)⟩, ⟨15, true, (192407/500000)⟩, ⟨49, true, (466369/1000000)⟩, ⟨48, true, (384171/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 43, [5], ⟨13, true, (192407/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [70, 56, 39, 27, 8, 88, 79], ⟨468, true, (142807/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [70, 76, 22, 98, 102, 25, 94], ⟨247, true, (247481/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [71, 77, 23, 99, 11, 92, 91], ⟨347, true, (571/2500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [71, 76, 14, 100, 15, 41, 31], ⟨467, true, (3363/20000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [71, 21, 19, 99, 106, 98, 8], ⟨236, true, (139383/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [71, 30, 97, 0, 105, 103, 28], ⟨56, true, (31219/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [71, 62, 20, 1, 105, 6, 12], ⟨16, true, (221391/1000000)⟩⟩]
def state42 : List Endpoint := [⟨16, true, (221391/1000000)⟩, ⟨56, true, (31219/125000)⟩, ⟨236, true, (139383/1000000)⟩, ⟨467, true, (3363/20000)⟩, ⟨347, true, (571/2500)⟩, ⟨247, true, (247481/1000000)⟩, ⟨468, true, (142807/1000000)⟩, ⟨13, true, (192407/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨16, true, (221391/1000000)⟩, ⟨56, true, (31219/125000)⟩, ⟨236, true, (139383/1000000)⟩, ⟨467, true, (3363/20000)⟩, ⟨347, true, (571/2500)⟩, ⟨247, true, (247481/1000000)⟩, ⟨468, true, (142807/1000000)⟩, ⟨13, true, (192407/500000)⟩, ⟨123, true, (182699/500000)⟩, ⟨139, true, (403013/1000000)⟩, ⟨137, true, (356751/1000000)⟩, ⟨15, true, (192407/500000)⟩, ⟨49, true, (466369/1000000)⟩, ⟨34, true, (12999/31250)⟩, ⟨279, true, (43099/250000)⟩, ⟨46, true, (74301/500000)⟩, ⟨269, true, (148651/500000)⟩, ⟨256, true, (23603/125000)⟩, ⟨69, true, (331163/1000000)⟩, ⟨167, true, (170751/1000000)⟩, ⟨346, true, (133123/1000000)⟩, ⟨37, true, (427391/1000000)⟩, ⟨146, false, (467119/1000000)⟩, ⟨137, false, (56229/100000)⟩, ⟨356, true, (148797/1000000)⟩, ⟨26, true, (103577/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (2813/15625)⟩, ⟨149, false, (91349771897/200000000000)⟩, ⟨145, false, (93165285413/200000000000)⟩, ⟨139, false, (41408173777/62500000000)⟩, ⟨135, false, (869851/1000000)⟩, ⟨239, false, (186491/250000)⟩, ⟨235, false, (186491/250000)⟩, ⟨234, false, (78254047983/125000000000)⟩, ⟨89, false, (875339876113/1000000000000)⟩, ⟨59, false, (8162151597/12500000000)⟩, ⟨15, false, (65297105017/100000000000)⟩, ⟨35, false, (869851/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106834714587/200000000000)⟩, ⟨345, true, (130149/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4362795033/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (14251054211/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8662063/48828125)⟩, ⟨24, true, (175001358563/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 17, 19, 20, 21, 22, 26, 32, 44, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [31, 43, 10, 27, 7, 11], ⟨17, true, (39793/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [24, 20, 54, 55, 8, 22], ⟨36, true, (67167/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [25, 21, 55, 56, 60, 51, 50], ⟨456, true, (33761/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [32, 46, 49, 51, 16, 69, 10], ⟨37, true, (428013/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [32, 44, 48, 50, 19, 4, 22], ⟨67, true, (100297/500000)⟩⟩, ⟨.polynomial 69, [3, 20, 25], ⟨34, true, (416059/1000000)⟩⟩, ⟨.polynomial 0, [4, 24, 57], ⟨39, true, (558497/1000000)⟩⟩, ⟨.polynomial 45, [72, 6, 50], ⟨15, true, (76993/200000)⟩⟩]
def state43 : List Endpoint := [⟨15, true, (76993/200000)⟩, ⟨39, true, (558497/1000000)⟩, ⟨34, true, (416059/1000000)⟩, ⟨67, true, (100297/500000)⟩, ⟨37, true, (428013/1000000)⟩, ⟨456, true, (33761/250000)⟩, ⟨36, true, (67167/500000)⟩, ⟨17, true, (39793/200000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 46, [10, 68, 28], ⟨234, true, (182753/500000)⟩⟩, ⟨.polynomial 64, [11, 25, 60], ⟨239, true, (105937/200000)⟩⟩, ⟨.polynomial 47, [70, 69, 16], ⟨248, true, (328807/1000000)⟩⟩, ⟨.polynomial 65, [16, 25, 55], ⟨249, true, (512877/1000000)⟩⟩, ⟨.polynomial 1, [16, 62, 56], ⟨349, true, (259/625)⟩⟩, ⟨.polynomial 49, [16, 57, 52], ⟨469, true, (7083/20000)⟩⟩, ⟨.polynomial 66, [21, 67, 10, 68, 37], ⟨36, true, (134437/1000000)⟩⟩, ⟨.polynomial 67, [77, 2, 5, 71, 49], ⟨389, true, (17531/125000)⟩⟩]
def state44 : List Endpoint := [⟨389, true, (17531/125000)⟩, ⟨36, true, (134437/1000000)⟩, ⟨469, true, (7083/20000)⟩, ⟨349, true, (259/625)⟩, ⟨249, true, (512877/1000000)⟩, ⟨248, true, (328807/1000000)⟩, ⟨239, true, (105937/200000)⟩, ⟨234, true, (182753/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 4, [73, 67, 3, 70, 46], ⟨346, true, (4161/31250)⟩⟩, ⟨.polynomial 51, [8, 66, 78, 75, 43], ⟨245, true, (239879/1000000)⟩⟩, ⟨.polynomial 10, [84, 67, 10, 76, 49], ⟨45, true, (240437/1000000)⟩⟩, ⟨.polynomial 70, [26, 68, 11, 76, 50], ⟨14, true, (359833/1000000)⟩⟩, ⟨.polynomial 53, [27, 63, 12, 30, 51], ⟨17, true, (199027/1000000)⟩⟩, ⟨.polynomial 16, [79, 0, 70, 17, 78, 86, 52], ⟨47, true, (56043/250000)⟩⟩, ⟨.polynomial 19, [76, 27, 75, 83, 32, 82, 56], ⟨167, true, (6831/40000)⟩⟩, ⟨.polynomial 20, [77, 11, 74, 84, 32, 83, 57], ⟨169, true, (217073/1000000)⟩⟩]
def state45 : List Endpoint := [⟨169, true, (217073/1000000)⟩, ⟨167, true, (6831/40000)⟩, ⟨47, true, (56043/250000)⟩, ⟨17, true, (199027/1000000)⟩, ⟨14, true, (359833/1000000)⟩, ⟨45, true, (240437/1000000)⟩, ⟨245, true, (239879/1000000)⟩, ⟨346, true, (4161/31250)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 68, [76, 12, 8, 84, 75, 13, 58], ⟨689, true, (14587/100000)⟩⟩, ⟨.polynomial 22, [80, 50, 17, 27, 32, 42, 63], ⟨126, true, (227857/1000000)⟩⟩, ⟨.polynomial 55, [41, 35, 12, 33, 38, 80, 52], ⟨69, true, (83059/250000)⟩⟩, ⟨.polynomial 56, [9, 81, 24, 35, 87, 82, 53], ⟨256, true, (94449/500000)⟩⟩, ⟨.polynomial 57, [88, 37, 14, 36, 16, 82, 54], ⟨269, true, (297619/1000000)⟩⟩, ⟨.polynomial 58, [98, 80, 89, 22, 54, 16, 61], ⟨46, true, (29797/200000)⟩⟩, ⟨.polynomial 71, [24, 70, 10, 80, 37, 74, 56], ⟨79, true, (37429/250000)⟩⟩, ⟨.polynomial 60, [92, 70, 5, 75, 91, 71, 53], ⟨279, true, (34491/200000)⟩⟩]
def state46 : List Endpoint := [⟨279, true, (34491/200000)⟩, ⟨79, true, (37429/250000)⟩, ⟨46, true, (29797/200000)⟩, ⟨269, true, (297619/1000000)⟩, ⟨256, true, (94449/500000)⟩, ⟨69, true, (83059/250000)⟩, ⟨126, true, (227857/1000000)⟩, ⟨689, true, (14587/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨279, true, (34491/200000)⟩, ⟨79, true, (37429/250000)⟩, ⟨46, true, (29797/200000)⟩, ⟨269, true, (297619/1000000)⟩, ⟨256, true, (94449/500000)⟩, ⟨69, true, (83059/250000)⟩, ⟨689, true, (14587/100000)⟩, ⟨169, true, (217073/1000000)⟩, ⟨167, true, (6831/40000)⟩, ⟨47, true, (56043/250000)⟩, ⟨17, true, (199027/1000000)⟩, ⟨45, true, (240437/1000000)⟩, ⟨245, true, (239879/1000000)⟩, ⟨346, true, (4161/31250)⟩, ⟨36, true, (134437/1000000)⟩, ⟨469, true, (7083/20000)⟩, ⟨67, true, (100297/500000)⟩, ⟨456, true, (33761/250000)⟩, ⟨56, true, (31219/125000)⟩, ⟨236, true, (139383/1000000)⟩, ⟨468, true, (142807/1000000)⟩, ⟨146, false, (467119/1000000)⟩, ⟨137, false, (56229/100000)⟩, ⟨356, true, (148797/1000000)⟩, ⟨26, true, (103577/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (2813/15625)⟩, ⟨149, false, (91349771897/200000000000)⟩, ⟨139, false, (41408173777/62500000000)⟩, ⟨135, false, (869851/1000000)⟩, ⟨239, false, (186491/250000)⟩, ⟨235, false, (186491/250000)⟩, ⟨234, false, (78254047983/125000000000)⟩, ⟨89, false, (875339876113/1000000000000)⟩, ⟨59, false, (8162151597/12500000000)⟩, ⟨15, false, (65297105017/100000000000)⟩, ⟨35, false, (869851/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106834714587/200000000000)⟩, ⟨345, true, (130149/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4362795033/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (14251054211/25000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8662063/48828125)⟩, ⟨24, true, (175001358563/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 27, 29, 33, 34, 38, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 61, [14, 2, 13], ⟨34, true, (208287/500000)⟩⟩, ⟨.polynomial 72, [15, 17, 52], ⟨37, true, (428031/1000000)⟩⟩, ⟨.polynomial 32, [4, 63, 22], ⟨48, true, (48099/125000)⟩⟩, ⟨.polynomial 33, [12, 4, 45], ⟨49, true, (58361/125000)⟩⟩, ⟨.polynomial 34, [67, 14, 45], ⟨15, true, (385027/1000000)⟩⟩, ⟨.polynomial 35, [24, 63, 18], ⟨234, true, (73107/200000)⟩⟩, ⟨.polynomial 62, [25, 9, 55], ⟨239, true, (265001/500000)⟩⟩, ⟨.polynomial 39, [59, 58, 15], ⟨137, true, (14271/40000)⟩⟩]
def state47 : List Endpoint := [⟨137, true, (14271/40000)⟩, ⟨239, true, (265001/500000)⟩, ⟨234, true, (73107/200000)⟩, ⟨15, true, (385027/1000000)⟩, ⟨49, true, (58361/125000)⟩, ⟨48, true, (48099/125000)⟩, ⟨37, true, (428031/1000000)⟩, ⟨34, true, (208287/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 40, [60, 57, 15], ⟨139, true, (403073/1000000)⟩⟩, ⟨.polynomial 42, [3], ⟨123, true, (73107/200000)⟩⟩, ⟨.polynomial 43, [5], ⟨13, true, (385027/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [47, 34, 29, 25, 8, 65, 56], ⟨468, true, (71457/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [47, 53, 22, 75, 79, 24, 71], ⟨247, true, (247523/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [48, 54, 23, 76, 12, 69, 68], ⟨347, true, (114243/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [48, 53, 15, 77, 16, 31, 29], ⟨467, true, (33647/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [48, 21, 20, 76, 83, 75, 8], ⟨236, true, (139429/1000000)⟩⟩]
def state48 : List Endpoint := [⟨236, true, (139429/1000000)⟩, ⟨467, true, (33647/200000)⟩, ⟨347, true, (114243/500000)⟩, ⟨247, true, (247523/1000000)⟩, ⟨468, true, (71457/500000)⟩, ⟨13, true, (385027/1000000)⟩, ⟨123, true, (73107/200000)⟩, ⟨139, true, (403073/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [48, 29, 74, 0, 82, 80, 27], ⟨56, true, (249767/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [48, 40, 21, 1, 82, 6, 12], ⟨16, true, (55383/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [47, 59, 10, 44, 7, 13], ⟨17, true, (99543/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [41, 27, 70, 71, 8, 17], ⟨36, true, (5379/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [42, 28, 71, 72, 76, 67, 66], ⟨456, true, (67523/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [48, 59, 63, 65, 23, 3, 26], ⟨67, true, (50267/250000)⟩⟩, ⟨.polynomial 69, [2, 24, 35], ⟨34, true, (104153/250000)⟩⟩, ⟨.polynomial 73, [3, 1, 74], ⟨37, true, (428543/1000000)⟩⟩]
def state49 : List Endpoint := [⟨37, true, (428543/1000000)⟩, ⟨34, true, (104153/250000)⟩, ⟨67, true, (50267/250000)⟩, ⟨456, true, (67523/500000)⟩, ⟨36, true, (5379/40000)⟩, ⟨17, true, (99543/500000)⟩, ⟨16, true, (55383/250000)⟩, ⟨56, true, (249767/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 0, [4, 29, 73], ⟨39, true, (559711/1000000)⟩⟩, ⟨.polynomial 45, [88, 6, 66], ⟨15, true, (192543/500000)⟩⟩, ⟨.polynomial 46, [10, 84, 39], ⟨234, true, (365581/1000000)⟩⟩, ⟨.polynomial 64, [11, 30, 76], ⟨239, true, (8282/15625)⟩⟩, ⟨.polynomial 47, [86, 85, 16], ⟨248, true, (164457/500000)⟩⟩, ⟨.polynomial 65, [16, 29, 71], ⟨249, true, (256489/500000)⟩⟩, ⟨.polynomial 1, [16, 78, 72], ⟨349, true, (207243/500000)⟩⟩, ⟨.polynomial 49, [16, 73, 68], ⟨469, true, (70847/200000)⟩⟩]
def state50 : List Endpoint := [⟨469, true, (70847/200000)⟩, ⟨349, true, (207243/500000)⟩, ⟨249, true, (256489/500000)⟩, ⟨248, true, (164457/500000)⟩, ⟨239, true, (8282/15625)⟩, ⟨234, true, (365581/1000000)⟩, ⟨15, true, (192543/500000)⟩, ⟨39, true, (559711/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨469, true, (70847/200000)⟩, ⟨349, true, (207243/500000)⟩, ⟨249, true, (256489/500000)⟩, ⟨248, true, (164457/500000)⟩, ⟨239, true, (8282/15625)⟩, ⟨234, true, (365581/1000000)⟩, ⟨15, true, (192543/500000)⟩, ⟨39, true, (559711/1000000)⟩, ⟨37, true, (428543/1000000)⟩, ⟨34, true, (104153/250000)⟩, ⟨67, true, (50267/250000)⟩, ⟨456, true, (67523/500000)⟩, ⟨56, true, (249767/1000000)⟩, ⟨236, true, (139429/1000000)⟩, ⟨247, true, (247523/1000000)⟩, ⟨468, true, (71457/500000)⟩, ⟨13, true, (385027/1000000)⟩, ⟨123, true, (73107/200000)⟩, ⟨139, true, (403073/1000000)⟩, ⟨137, true, (14271/40000)⟩, ⟨49, true, (58361/125000)⟩, ⟨46, true, (29797/200000)⟩, ⟨256, true, (94449/500000)⟩, ⟨146, false, (467119/1000000)⟩, ⟨137, false, (56229/100000)⟩, ⟨356, true, (148797/1000000)⟩, ⟨26, true, (103577/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (2813/15625)⟩, ⟨139, false, (41408173777/62500000000)⟩, ⟨135, false, (869851/1000000)⟩, ⟨239, false, (186491/250000)⟩, ⟨234, false, (78254047983/125000000000)⟩, ⟨89, false, (875339876113/1000000000000)⟩, ⟨59, false, (8162151597/12500000000)⟩, ⟨15, false, (65297105017/100000000000)⟩, ⟨35, false, (869851/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106834714587/200000000000)⟩, ⟨345, true, (130149/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4362795033/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (175001358563/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 19, 20, 21, 22, 23, 24, 28, 34, 36, 53, 54, 55, 56, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 99, 100] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 66, [16, 50, 8, 51, 24], ⟨36, true, (841/6250)⟩⟩, ⟨.polynomial 67, [59, 2, 5, 54, 33], ⟨389, true, (70157/500000)⟩⟩, ⟨.polynomial 4, [56, 50, 3, 53, 31], ⟨346, true, (33291/250000)⟩⟩, ⟨.polynomial 51, [8, 49, 60, 58, 30], ⟨245, true, (59977/250000)⟩⟩, ⟨.polynomial 70, [20, 50, 10, 58, 34], ⟨14, true, (14399/40000)⟩⟩, ⟨.polynomial 53, [21, 46, 11, 24, 35], ⟨17, true, (19911/100000)⟩⟩, ⟨.polynomial 19, [57, 20, 56, 63, 25, 62, 38], ⟨167, true, (34157/200000)⟩⟩, ⟨.polynomial 20, [58, 9, 55, 64, 25, 63, 39], ⟨169, true, (217097/1000000)⟩⟩]
def state51 : List Endpoint := [⟨169, true, (217097/1000000)⟩, ⟨167, true, (34157/200000)⟩, ⟨17, true, (19911/100000)⟩, ⟨14, true, (14399/40000)⟩, ⟨245, true, (59977/250000)⟩, ⟨346, true, (33291/250000)⟩, ⟨389, true, (70157/500000)⟩, ⟨36, true, (841/6250)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 68, [57, 10, 6, 64, 56, 11, 40], ⟨689, true, (145911/1000000)⟩⟩, ⟨.polynomial 22, [61, 35, 15, 22, 25, 31, 45], ⟨126, true, (28497/125000)⟩⟩, ⟨.polynomial 55, [31, 28, 10, 26, 30, 61, 37], ⟨69, true, (8317/25000)⟩⟩, ⟨.polynomial 56, [7, 62, 22, 28, 67, 63, 38], ⟨256, true, (2952/15625)⟩⟩, ⟨.polynomial 57, [68, 30, 12, 29, 14, 63, 39], ⟨269, true, (1191/4000)⟩⟩, ⟨.polynomial 58, [76, 61, 69, 20, 39, 14, 44], ⟨46, true, (37287/250000)⟩⟩, ⟨.polynomial 71, [23, 52, 9, 61, 30, 56, 41], ⟨79, true, (149833/1000000)⟩⟩, ⟨.polynomial 60, [72, 52, 5, 57, 71, 53, 38], ⟨279, true, (172479/1000000)⟩⟩]
def state52 : List Endpoint := [⟨279, true, (172479/1000000)⟩, ⟨79, true, (149833/1000000)⟩, ⟨46, true, (37287/250000)⟩, ⟨269, true, (1191/4000)⟩, ⟨256, true, (2952/15625)⟩, ⟨69, true, (8317/25000)⟩, ⟨126, true, (28497/125000)⟩, ⟨689, true, (145911/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 61, [15, 2, 13], ⟨34, true, (52109/125000)⟩⟩, ⟨.polynomial 72, [16, 27, 67], ⟨37, true, (107157/250000)⟩⟩, ⟨.polynomial 32, [4, 77, 33], ⟨48, true, (192531/500000)⟩⟩, ⟨.polynomial 34, [80, 13, 60], ⟨15, true, (38511/100000)⟩⟩, ⟨.polynomial 35, [33, 76, 17], ⟨234, true, (365593/1000000)⟩⟩, ⟨.polynomial 62, [34, 8, 69], ⟨239, true, (530179/1000000)⟩⟩, ⟨.polynomial 39, [73, 72, 15], ⟨137, true, (71357/200000)⟩⟩, ⟨.polynomial 40, [74, 71, 15], ⟨139, true, (403097/1000000)⟩⟩]
def state53 : List Endpoint := [⟨139, true, (403097/1000000)⟩, ⟨137, true, (71357/200000)⟩, ⟨239, true, (530179/1000000)⟩, ⟨234, true, (365593/1000000)⟩, ⟨15, true, (38511/100000)⟩, ⟨48, true, (192531/500000)⟩, ⟨37, true, (107157/250000)⟩, ⟨34, true, (52109/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 42, [3], ⟨123, true, (365593/1000000)⟩⟩, ⟨.polynomial 43, [5], ⟨13, true, (38511/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [62, 51, 38, 25, 7, 79, 71], ⟨468, true, (1787/12500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [62, 68, 21, 88, 90, 23, 84], ⟨247, true, (12377/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [63, 69, 22, 89, 11, 83, 82], ⟨347, true, (228529/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [63, 68, 14, 90, 15, 40, 29], ⟨467, true, (10517/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [63, 21, 19, 89, 94, 88, 8], ⟨236, true, (139447/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [61, 72, 8, 59, 5, 11], ⟨17, true, (199133/1000000)⟩⟩]
def state54 : List Endpoint := [⟨17, true, (199133/1000000)⟩, ⟨236, true, (139447/1000000)⟩, ⟨467, true, (10517/62500)⟩, ⟨347, true, (228529/1000000)⟩, ⟨247, true, (12377/50000)⟩, ⟨468, true, (1787/12500)⟩, ⟨13, true, (38511/100000)⟩, ⟨123, true, (365593/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨17, true, (199133/1000000)⟩, ⟨236, true, (139447/1000000)⟩, ⟨467, true, (10517/62500)⟩, ⟨347, true, (228529/1000000)⟩, ⟨247, true, (12377/50000)⟩, ⟨468, true, (1787/12500)⟩, ⟨13, true, (38511/100000)⟩, ⟨123, true, (365593/1000000)⟩, ⟨139, true, (403097/1000000)⟩, ⟨137, true, (71357/200000)⟩, ⟨37, true, (107157/250000)⟩, ⟨279, true, (172479/1000000)⟩, ⟨46, true, (37287/250000)⟩, ⟨256, true, (2952/15625)⟩, ⟨69, true, (8317/25000)⟩, ⟨167, true, (34157/200000)⟩, ⟨346, true, (33291/250000)⟩, ⟨456, true, (67523/500000)⟩, ⟨146, false, (467119/1000000)⟩, ⟨137, false, (56229/100000)⟩, ⟨356, true, (148797/1000000)⟩, ⟨26, true, (103577/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (2813/15625)⟩, ⟨135, false, (869851/1000000)⟩, ⟨239, false, (186491/250000)⟩, ⟨234, false, (78254047983/125000000000)⟩, ⟨35, false, (869851/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106834714587/200000000000)⟩, ⟨345, true, (130149/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4362795033/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (175001358563/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 16, 18, 20, 21, 25, 29, 43, 55, 56, 57, 58, 59, 60, 62, 63, 64, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [19, 15, 39, 40, 6, 10], ⟨36, true, (33647/250000)⟩⟩, ⟨.polynomial 69, [0, 13, 17], ⟨34, true, (4169/10000)⟩⟩, ⟨.polynomial 0, [1, 16, 40], ⟨39, true, (140067/250000)⟩⟩, ⟨.polynomial 45, [53, 3, 35], ⟨15, true, (385133/1000000)⟩⟩, ⟨.polynomial 46, [5, 49, 20], ⟨234, true, (365611/1000000)⟩⟩, ⟨.polynomial 65, [9, 16, 38], ⟨249, true, (513019/1000000)⟩⟩, ⟨.polynomial 1, [9, 43, 39], ⟨349, true, (414529/1000000)⟩⟩, ⟨.polynomial 49, [9, 40, 35], ⟨469, true, (11071/31250)⟩⟩]
def state55 : List Endpoint := [⟨469, true, (11071/31250)⟩, ⟨349, true, (414529/1000000)⟩, ⟨249, true, (513019/1000000)⟩, ⟨234, true, (365611/1000000)⟩, ⟨15, true, (385133/1000000)⟩, ⟨39, true, (140067/250000)⟩, ⟨34, true, (4169/10000)⟩, ⟨36, true, (33647/250000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 51, [3, 44, 54, 52, 30], ⟨245, true, (239919/1000000)⟩⟩, ⟨.polynomial 70, [15, 45, 5, 52, 33], ⟨14, true, (360031/1000000)⟩⟩, ⟨.polynomial 53, [16, 42, 6, 19, 34], ⟨17, true, (199143/1000000)⟩⟩, ⟨.polynomial 19, [51, 15, 50, 57, 20, 56, 37], ⟨167, true, (170789/1000000)⟩⟩, ⟨.polynomial 22, [53, 33, 8, 13, 18, 25, 39], ⟨126, true, (228023/1000000)⟩⟩, ⟨.polynomial 56, [4, 53, 30, 20, 58, 54, 35], ⟨256, true, (9447/50000)⟩⟩, ⟨.polynomial 57, [59, 22, 6, 21, 8, 54, 36], ⟨269, true, (148903/500000)⟩⟩, ⟨.polynomial 58, [67, 53, 60, 12, 36, 8, 40], ⟨46, true, (149223/1000000)⟩⟩]
def state56 : List Endpoint := [⟨46, true, (149223/1000000)⟩, ⟨269, true, (148903/500000)⟩, ⟨256, true, (9447/50000)⟩, ⟨126, true, (228023/1000000)⟩, ⟨167, true, (170789/1000000)⟩, ⟨17, true, (199143/1000000)⟩, ⟨14, true, (360031/1000000)⟩, ⟨245, true, (239919/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨46, true, (149223/1000000)⟩, ⟨269, true, (148903/500000)⟩, ⟨256, true, (9447/50000)⟩, ⟨126, true, (228023/1000000)⟩, ⟨167, true, (170789/1000000)⟩, ⟨17, true, (199143/1000000)⟩, ⟨14, true, (360031/1000000)⟩, ⟨34, true, (4169/10000)⟩, ⟨236, true, (139447/1000000)⟩, ⟨468, true, (1787/12500)⟩, ⟨13, true, (38511/100000)⟩, ⟨146, false, (467119/1000000)⟩, ⟨356, true, (148797/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (2813/15625)⟩, ⟨135, false, (869851/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4362795033/8000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 14, 17, 21, 22, 34, 36, 38, 39, 40, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 61, 62, 63, 64, 65, 66, 67, 69] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 71, [7, 17, 6, 24, 10, 21, 13], ⟨79, true, (2342/15625)⟩⟩, ⟨.polynomial 60, [32, 17, 4, 22, 31, 18, 12], ⟨279, true, (21561/125000)⟩⟩, ⟨.polynomial 32, [2, 35, 11], ⟨48, true, (385183/1000000)⟩⟩, ⟨.polynomial 34, [38, 8, 23], ⟨15, true, (385143/1000000)⟩⟩, ⟨.polynomial 74, [39, 3, 22], ⟨59, true, (20993/62500)⟩⟩, ⟨.polynomial 75, [13, 7, 17], ⟨235, true, (7456/15625)⟩⟩, ⟨.polynomial 62, [14, 7, 31], ⟨239, true, (530253/1000000)⟩⟩, ⟨.polynomial 39, [34, 33, 11], ⟨137, true, (356789/1000000)⟩⟩]
def state57 : List Endpoint := [⟨137, true, (356789/1000000)⟩, ⟨239, true, (530253/1000000)⟩, ⟨235, true, (7456/15625)⟩, ⟨59, true, (20993/62500)⟩, ⟨15, true, (385143/1000000)⟩, ⟨48, true, (385183/1000000)⟩, ⟨279, true, (21561/125000)⟩, ⟨79, true, (2342/15625)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 43, [4], ⟨13, true, (385143/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [24, 29, 1, 23, 0, 5], ⟨17, true, (12447/62500)⟩⟩]
def state58 : List Endpoint := [⟨17, true, (12447/62500)⟩, ⟨13, true, (385143/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-385143/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-385183/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-20993/62500),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-7456/15625),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-530253/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor8 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-279/1000),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-12447/62500),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-21561/125000),[])]
def factor12 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) :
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
  · have he := hb (⟨13, true, (385143/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((385143/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (385183/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((385183/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (20993/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((20993/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (7456/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((7456/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (530253/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((530253/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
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
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (12447/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((12447/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (21561/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((21561/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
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
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((126089/1000000),(427073/1000000)), ((124359/1000000),(16583/50000)), ((163653/250000),(43091/50000)), ((106533/200000),(799123/1000000)), ((113771/200000),(43091/50000)), ((114587/200000),(218473/250000)), ((120201/250000),(42793/62500)), ((21909/100000),(405817/1000000)), ((296847/1000000),(315567/500000)), ((80057/125000),(218477/250000)), ((825413/1000000),1), ((31523/250000),(82857/200000)), ((124359/1000000),(477563/1000000)), ((832683/1000000),1)]

def box0 : Box := [((12467/100000),(216281/500000)), ((123887/1000000),(169799/500000)), ((601071/1000000),(869851/1000000)), ((531009/1000000),(419613/500000)), ((553151/1000000),(869851/1000000)), ((283719/500000),(87533/100000)), ((46193/100000),(347813/500000)), ((10883/50000),(441957/1000000)), ((251293/1000000),(25591/40000)), ((632741/1000000),(875339/1000000)), ((756193/1000000),1), ((124661/1000000),(454043/1000000)), ((123887/1000000),(121531/250000)), ((18139/25000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(12467/100000)⟩, ⟨1,0,false,(216281/500000)⟩, ⟨1,5,true,(283719/500000)⟩, ⟨2,11,false,(454043/1000000)⟩, ⟨3,12,false,(121531/250000)⟩, ⟨4,1,false,(392667/1000000)⟩, ⟨4,2,true,(601071/1000000)⟩, ⟨5,1,false,(169799/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((12467/100000),(216281/500000)), ((123887/1000000),(169799/500000)), ((32707/50000),(869851/1000000)), ((531009/1000000),(802193/1000000)), ((559947/1000000),(869851/1000000)), ((283719/500000),(87533/100000)), ((46193/100000),(347813/500000)), ((10883/50000),(441957/1000000)), ((2371/8000),(25591/40000)), ((637131/1000000),(875339/1000000)), ((816331/1000000),1), ((124661/1000000),(454043/1000000)), ((123887/1000000),(121531/250000)), ((103591/125000),1)]
def cutGroup1 : List Cut := [⟨5,2,true,(32707/50000)⟩, ⟨6,10,true,(816331/1000000)⟩, ⟨7,3,false,(802193/1000000)⟩, ⟨8,4,true,(559947/1000000)⟩, ⟨9,13,true,(103591/125000)⟩, ⟨10,8,true,(132651/500000)⟩, ⟨11,8,true,(2371/8000)⟩, ⟨12,9,true,(637131/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((12467/100000),(216281/500000)), ((123887/1000000),(169799/500000)), ((32707/50000),(431369/500000)), ((531009/1000000),(802193/1000000)), ((559947/1000000),(431369/500000)), ((283719/500000),(874129/1000000)), ((14923/31250),(693329/1000000)), ((10883/50000),(8347/20000)), ((2371/8000),(25589/40000)), ((637131/1000000),(875339/1000000)), ((816331/1000000),1), ((124661/1000000),(454043/1000000)), ((124089/1000000),(121531/250000)), ((103591/125000),1)]
def cutGroup2 : List Cut := [⟨13,8,false,(25589/40000)⟩, ⟨14,6,true,(14923/31250)⟩, ⟨14,7,false,(8347/20000)⟩, ⟨15,6,false,(693329/1000000)⟩, ⟨16,2,false,(431369/500000)⟩, ⟨17,4,false,(431369/500000)⟩, ⟨18,5,false,(874129/1000000)⟩, ⟨19,12,true,(124089/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((25181/200000),(42771/100000)), ((62147/500000),(169799/500000)), ((32707/50000),(431369/500000)), ((33259/62500),(802193/1000000)), ((559947/1000000),(431369/500000)), ((143081/250000),(874129/1000000)), ((14923/31250),(693329/1000000)), ((10883/50000),(8347/20000)), ((2371/8000),(25589/40000)), ((637131/1000000),(875339/1000000)), ((816331/1000000),1), ((124661/1000000),(41701/100000)), ((124089/1000000),(478469/1000000)), ((103591/125000),1)]
def cutGroup3 : List Cut := [⟨20,1,true,(124089/1000000)⟩, ⟨21,3,true,(33259/62500)⟩, ⟨0,0,true,(25181/200000)⟩, ⟨22,1,true,(62147/500000)⟩, ⟨1,0,false,(42771/100000)⟩, ⟨1,5,true,(143081/250000)⟩, ⟨2,11,false,(41701/100000)⟩, ⟨3,12,false,(478469/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((25181/200000),(42771/100000)), ((62147/500000),(66497/200000)), ((654547/1000000),(431239/500000)), ((33259/62500),(199867/250000)), ((284051/500000),(431369/500000)), ((143081/250000),(874129/1000000)), ((14923/31250),(693329/1000000)), ((10883/50000),(8347/20000)), ((2371/8000),(25589/40000)), ((637131/1000000),(875339/1000000)), ((824713/1000000),1), ((6297/50000),(41701/100000)), ((62147/500000),(478469/1000000)), ((103591/125000),1)]
def cutGroup4 : List Cut := [⟨23,12,true,(62147/500000)⟩, ⟨24,11,true,(6297/50000)⟩, ⟨5,1,false,(66497/200000)⟩, ⟨5,2,true,(654547/1000000)⟩, ⟨6,2,false,(431239/500000)⟩, ⟨6,10,true,(824713/1000000)⟩, ⟨7,3,false,(199867/250000)⟩, ⟨8,4,true,(284051/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((25181/200000),(42771/100000)), ((62147/500000),(66497/200000)), ((654547/1000000),(431239/500000)), ((33259/62500),(199867/250000)), ((284051/500000),(431369/500000)), ((143081/250000),(43703/50000)), ((240209/500000),(693329/1000000)), ((218921/1000000),(8347/20000)), ((148391/500000),(632039/1000000)), ((639619/1000000),(43703/50000)), ((824713/1000000),1), ((6297/50000),(41701/100000)), ((62147/500000),(478469/1000000)), ((832099/1000000),1)]
def cutGroup5 : List Cut := [⟨9,13,true,(832099/1000000)⟩, ⟨25,5,false,(43703/50000)⟩, ⟨26,9,false,(43703/50000)⟩, ⟨11,8,true,(148391/500000)⟩, ⟨12,9,true,(639619/1000000)⟩, ⟨13,8,false,(632039/1000000)⟩, ⟨27,7,true,(218921/1000000)⟩, ⟨14,6,true,(240209/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((3937/31250),(42771/100000)), ((62147/500000),(66497/200000)), ((654547/1000000),(861913/1000000)), ((33259/62500),(199867/250000)), ((284051/500000),(861913/1000000)), ((143081/250000),(873919/1000000)), ((240209/500000),(685411/1000000)), ((218921/1000000),(25831/62500)), ((148391/500000),(632039/1000000)), ((639619/1000000),(43703/50000)), ((824713/1000000),1), ((3937/31250),(41701/100000)), ((62147/500000),(478469/1000000)), ((832099/1000000),1)]
def cutGroup6 : List Cut := [⟨14,7,false,(25831/62500)⟩, ⟨15,6,false,(685411/1000000)⟩, ⟨28,4,false,(431239/500000)⟩, ⟨29,0,true,(3937/31250)⟩, ⟨30,11,true,(3937/31250)⟩, ⟨16,2,false,(861913/1000000)⟩, ⟨17,4,false,(861913/1000000)⟩, ⟨18,5,false,(873919/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126089/1000000),(427073/1000000)), ((124359/1000000),(66497/200000)), ((654547/1000000),(861913/1000000)), ((33289/62500),(199867/250000)), ((284051/500000),(861913/1000000)), ((114587/200000),(873919/1000000)), ((240209/500000),(685411/1000000)), ((218921/1000000),(25831/62500)), ((148391/500000),(632039/1000000)), ((639619/1000000),(43703/50000)), ((824713/1000000),1), ((3937/31250),(82857/200000)), ((62171/500000),(478469/1000000)), ((832099/1000000),1)]
def cutGroup7 : List Cut := [⟨19,12,true,(62171/500000)⟩, ⟨20,1,true,(62171/500000)⟩, ⟨21,3,true,(33289/62500)⟩, ⟨0,0,true,(126089/1000000)⟩, ⟨22,1,true,(124359/1000000)⟩, ⟨1,0,false,(427073/1000000)⟩, ⟨1,5,true,(114587/200000)⟩, ⟨2,11,false,(82857/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((126089/1000000),(427073/1000000)), ((124359/1000000),(16583/50000)), ((163653/250000),(86189/100000)), ((33289/62500),(799123/1000000)), ((284051/500000),(861913/1000000)), ((114587/200000),(873919/1000000)), ((240209/500000),(685411/1000000)), ((218921/1000000),(25831/62500)), ((148391/500000),(632039/1000000)), ((639619/1000000),(43703/50000)), ((825413/1000000),1), ((31523/250000),(82857/200000)), ((124359/1000000),(477563/1000000)), ((832099/1000000),1)]
def cutGroup8 : List Cut := [⟨3,12,false,(477563/1000000)⟩, ⟨23,12,true,(124359/1000000)⟩, ⟨24,11,true,(31523/250000)⟩, ⟨5,1,false,(16583/50000)⟩, ⟨5,2,true,(163653/250000)⟩, ⟨6,2,false,(86189/100000)⟩, ⟨6,10,true,(825413/1000000)⟩, ⟨7,3,false,(799123/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((126089/1000000),(427073/1000000)), ((124359/1000000),(16583/50000)), ((163653/250000),(86189/100000)), ((33289/62500),(799123/1000000)), ((113771/200000),(861913/1000000)), ((114587/200000),(218477/250000)), ((240209/500000),(685411/1000000)), ((21909/100000),(25831/62500)), ((296847/1000000),(315567/500000)), ((80057/125000),(218477/250000)), ((825413/1000000),1), ((31523/250000),(82857/200000)), ((124359/1000000),(477563/1000000)), ((832683/1000000),1)]
def cutGroup9 : List Cut := [⟨8,4,true,(113771/200000)⟩, ⟨9,13,true,(832683/1000000)⟩, ⟨25,5,false,(218477/250000)⟩, ⟨26,9,false,(218477/250000)⟩, ⟨11,8,true,(296847/1000000)⟩, ⟨12,9,true,(80057/125000)⟩, ⟨13,8,false,(315567/500000)⟩, ⟨27,7,true,(21909/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨14,6,true,(120201/250000)⟩, ⟨14,7,false,(405817/1000000)⟩, ⟨15,6,false,(42793/62500)⟩, ⟨28,4,false,(86189/100000)⟩, ⟨16,2,false,(43091/50000)⟩, ⟨17,4,false,(43091/50000)⟩, ⟨18,5,false,(218473/250000)⟩, ⟨21,3,true,(106533/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCPS hEQS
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  exact coordinate_bounds p hbox hs hstate58


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-815453051/31250000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-266458411227/1000000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((214304047/10000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-6176946417/31250000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-35985036323/200000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-155833973971/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((825049259/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-123525943/781250000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-11154429999/62500000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((15708395781/200000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-96079742639/500000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-5027167631/31250000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-204860067/4000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((5519051249/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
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
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((128333143141/200000000000))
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

def seeds : List Endpoint := [⟨149, false, (44629646201/100000000000)⟩, ⟨145, false, (2308852457/5000000000)⟩, ⟨139, false, (128333143141/200000000000)⟩, ⟨359, false, (737461/1000000)⟩, ⟨135, false, (43091/50000)⟩, ⟨346, false, (90138610507/250000000000)⟩, ⟨239, false, (737461/1000000)⟩, ⟨235, false, (737461/1000000)⟩, ⟨234, false, (589322046703/1000000000000)⟩, ⟨89, false, (873910626923/1000000000000)⟩, ⟨59, false, (644475279971/1000000000000)⟩, ⟨15, false, (32223579073/50000000000)⟩, ⟨48, false, (673031/1000000)⟩, ⟨14, false, (747803/1000000)⟩, ⟨39, false, (813369419127/1000000000000)⟩, ⟨35, false, (43091/50000)⟩, ⟨34, false, (747713131/1000000000)⟩, ⟨25, false, (6975962771/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (21137656827/100000000000)⟩, ⟨134, true, (2691147543/5000000000)⟩, ⟨345, true, (6909/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (123525943/781250000)⟩, ⟨249, true, (439920913151/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2797895259/5000000000)⟩, ⟨245, true, (3058461879/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (6176946417/31250000000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (44776179871/250000000000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (252286869/1000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (617987500739/1000000000000)⟩, ⟨34, true, (191522719/488281250)⟩, ⟨28, true, (52037936417/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11275316009/62500000000)⟩, ⟨24, true, (11040649049/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (44629646201/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((44629646201/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (2308852457/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((2308852457/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (128333143141/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((128333143141/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (737461/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((737461/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (43091/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((43091/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,6) true (90138610507/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((90138610507/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (737461/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((737461/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (737461/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((737461/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (589322046703/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((589322046703/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (873910626923/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((873910626923/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (644475279971/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((644475279971/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (32223579073/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((32223579073/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (673031/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((673031/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (747803/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((747803/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (813369419127/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((813369419127/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (43091/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((43091/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (747713131/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((747713131/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (6975962771/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((6975962771/12500000000))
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
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (21137656827/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-21137656827/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (2691147543/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-2691147543/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (6909/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-6909/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,6) false (123525943/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-123525943/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (439920913151/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-439920913151/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (2797895259/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-2797895259/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (3058461879/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-3058461879/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (6176946417/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-6176946417/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (44776179871/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-44776179871/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (252286869/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-252286869/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (617987500739/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-617987500739/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (191522719/488281250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-191522719/488281250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (52037936417/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-52037936417/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (11275316009/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-11275316009/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (11040649049/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-11040649049/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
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
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,7⟩
def clause : Clause := [[(-1,[13, 157]), (-1,[15, 137]), (1,[17, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 9 2 4 6 8
def clause : Clause := [[(-1,[246, 389]), (1,[468, 239]), (-1,[268, 349]), (-1,[248, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (-1,[469, 123]), (1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (1,[146, 279]), (-1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 2 4 3 6 8 9
def clause : Clause := [[(-1,[368, 249]), (1,[689, 234]), (-1,[389, 246]), (-1,[369, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 9 0 2 4 6
def clause : Clause := [[(-1,[24, 369]), (-1,[246, 39]), (1,[46, 239]), (-1,[26, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(-1,[26, 389]), (1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(-1,[13, 369]), (1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    signed_clause hs C27.terms (by simpa [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.1
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.2
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [60, 53, 32], ⟨39, true, (191831/500000)⟩⟩, ⟨.polynomial 1, [42, 32, 25], ⟨349, true, (6209/15625)⟩⟩, ⟨.polynomial 2, [70, 59, 67, 63, 19], ⟨13, true, (149477/1000000)⟩⟩, ⟨.polynomial 3, [45, 35, 1, 40, 5], ⟨346, true, (67801/500000)⟩⟩, ⟨.polynomial 4, [44, 36, 2, 37, 9], ⟨389, true, (25297/200000)⟩⟩, ⟨.polynomial 5, [44, 37, 43, 42, 7], ⟨356, true, (70511/500000)⟩⟩, ⟨.polynomial 6, [55, 30, 52, 32, 6], ⟨247, true, (208277/1000000)⟩⟩, ⟨.polynomial 7, [68, 30, 62, 46, 18], ⟨357, true, (7573/40000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (7573/40000)⟩, ⟨247, true, (208277/1000000)⟩, ⟨356, true, (70511/500000)⟩, ⟨389, true, (25297/200000)⟩, ⟨346, true, (67801/500000)⟩, ⟨13, true, (149477/1000000)⟩, ⟨349, true, (6209/15625)⟩, ⟨39, true, (191831/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [5, 31, 65, 44, 12], ⟨17, true, (106451/1000000)⟩⟩, ⟨.polynomial 9, [52, 0, 39, 68, 51, 64, 13], ⟨47, true, (16547/100000)⟩⟩, ⟨.polynomial 10, [47, 3, 44, 59, 46, 58, 18], ⟨167, true, (82601/500000)⟩⟩, ⟨.polynomial 11, [48, 57, 43, 60, 46, 59, 19], ⟨169, true, (100879/500000)⟩⟩, ⟨.polynomial 12, [79, 6, 60, 73, 76, 55, 19], ⟨46, true, (129139/1000000)⟩⟩, ⟨.polynomial 13, [62, 7, 58, 56, 61, 52, 20], ⟨146, true, (224151/1000000)⟩⟩, ⟨.polynomial 14, [71, 45, 37, 13, 69, 49, 17], ⟨17, true, (118751/1000000)⟩⟩, ⟨.polynomial 15, [63, 10, 59, 13, 62, 47, 21], ⟨468, true, (101247/1000000)⟩⟩]
def state1 : List Endpoint := [⟨468, true, (101247/1000000)⟩, ⟨17, true, (118751/1000000)⟩, ⟨146, true, (224151/1000000)⟩, ⟨46, true, (129139/1000000)⟩, ⟨169, true, (100879/500000)⟩, ⟨167, true, (82601/500000)⟩, ⟨47, true, (16547/100000)⟩, ⟨17, true, (106451/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [83, 39, 65, 71, 81, 45, 29], ⟨257, true, (51563/500000)⟩⟩, ⟨.polynomial 17, [60, 6, 47, 51, 59, 38, 21], ⟨467, true, (4587/40000)⟩⟩, ⟨.polynomial 18, [79, 37, 75, 49, 15, 38, 22], ⟨79, true, (4517/40000)⟩⟩, ⟨.polynomial 19, [6, 73, 3], ⟨48, true, (161693/500000)⟩⟩, ⟨.polynomial 20, [10, 1, 44], ⟨49, true, (74279/200000)⟩⟩, ⟨.polynomial 21, [76, 6, 44], ⟨15, true, (304751/1000000)⟩⟩, ⟨.polynomial 22, [74, 70, 18], ⟨234, true, (160801/500000)⟩⟩, ⟨.polynomial 23, [15, 54, 43], ⟨359, true, (15013/40000)⟩⟩]
def state2 : List Endpoint := [⟨359, true, (15013/40000)⟩, ⟨234, true, (160801/500000)⟩, ⟨15, true, (304751/1000000)⟩, ⟨49, true, (74279/200000)⟩, ⟨48, true, (161693/500000)⟩, ⟨79, true, (4517/40000)⟩, ⟨467, true, (4587/40000)⟩, ⟨257, true, (51563/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [61, 58, 13], ⟨137, true, (175601/500000)⟩⟩, ⟨.polynomial 25, [62, 57, 13], ⟨139, true, (193879/500000)⟩⟩, ⟨.polynomial 26, [8, 50, 44], ⟨469, true, (12027/40000)⟩⟩, ⟨.polynomial 27, [4], ⟨123, true, (160801/500000)⟩⟩, ⟨.polynomial 28, [6], ⟨13, true, (304751/1000000)⟩⟩, ⟨.polynomial 29, [59], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 30, [69], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [46, 25, 87, 91, 11, 71, 59], ⟨468, true, (65349/500000)⟩⟩]
def state3 : List Endpoint := [⟨468, true, (65349/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (304751/1000000)⟩, ⟨123, true, (160801/500000)⟩, ⟨469, true, (12027/40000)⟩, ⟨139, true, (193879/500000)⟩, ⟨137, true, (175601/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,5, false⟩, [46, 64, 85, 92, 90, 75, 59], ⟨456, true, (7637/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [45, 1, 87, 20, 101, 10, 84], ⟨236, true, (31147/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [45, 57, 19, 89, 101, 84, 83], ⟨247, true, (244443/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [46, 58, 20, 90, 97, 78, 77], ⟨347, true, (23257/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [47, 59, 21, 91, 7, 40], ⟨137, false, (113823/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [47, 57, 18, 92, 24, 4, 10], ⟨467, true, (2979/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [46, 34, 86, 4, 104, 99, 96], ⟨56, true, (52931/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [47, 35, 87, 5, 22, 31, 68], ⟨567, true, (11053/100000)⟩⟩]
def state4 : List Endpoint := [⟨567, true, (11053/100000)⟩, ⟨56, true, (52931/200000)⟩, ⟨467, true, (2979/20000)⟩, ⟨137, false, (113823/200000)⟩, ⟨347, true, (23257/100000)⟩, ⟨247, true, (244443/1000000)⟩, ⟨236, true, (31147/250000)⟩, ⟨456, true, (7637/62500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨567, true, (11053/100000)⟩, ⟨56, true, (52931/200000)⟩, ⟨467, true, (2979/20000)⟩, ⟨137, false, (113823/200000)⟩, ⟨347, true, (23257/100000)⟩, ⟨247, true, (244443/1000000)⟩, ⟨236, true, (31147/250000)⟩, ⟨468, true, (65349/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (304751/1000000)⟩, ⟨123, true, (160801/500000)⟩, ⟨139, true, (193879/500000)⟩, ⟨137, true, (175601/500000)⟩, ⟨359, true, (15013/40000)⟩, ⟨15, true, (304751/1000000)⟩, ⟨49, true, (74279/200000)⟩, ⟨257, true, (51563/500000)⟩, ⟨146, true, (224151/1000000)⟩, ⟨169, true, (100879/500000)⟩, ⟨167, true, (82601/500000)⟩, ⟨357, true, (7573/40000)⟩, ⟨346, true, (67801/500000)⟩, ⟨149, false, (44629646201/100000000000)⟩, ⟨145, false, (2308852457/5000000000)⟩, ⟨139, false, (128333143141/200000000000)⟩, ⟨135, false, (43091/50000)⟩, ⟨239, false, (737461/1000000)⟩, ⟨235, false, (737461/1000000)⟩, ⟨234, false, (589322046703/1000000000000)⟩, ⟨89, false, (873910626923/1000000000000)⟩, ⟨59, false, (644475279971/1000000000000)⟩, ⟨15, false, (32223579073/50000000000)⟩, ⟨39, false, (813369419127/1000000000000)⟩, ⟨35, false, (43091/50000)⟩, ⟨34, false, (747713131/1000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2691147543/5000000000)⟩, ⟨345, true, (6909/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2797895259/5000000000)⟩, ⟨245, true, (3058461879/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (617987500739/1000000000000)⟩, ⟨34, true, (191522719/488281250)⟩, ⟨28, true, (52037936417/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11275316009/62500000000)⟩, ⟨24, true, (11040649049/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 23, 26, 28, 29, 32, 36, 40, 41, 42, 44, 46, 47, 48, 49, 50, 51, 54, 55, 56, 58, 59, 60, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 77, 79, 80, 82, 83, 84, 88, 89, 90, 91, 94, 95, 101, 102, 103, 105, 106, 107, 108] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 18, 51, 22, 69, 68, 66], ⟨26, true, (103789/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [27, 41, 14, 22, 11, 16], ⟨17, true, (6283/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [5, 22, 52, 53, 57, 48, 47], ⟨456, true, (136509/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [6, 23, 53, 54, 12, 46], ⟨146, false, (117541/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [29, 23, 52, 55, 56, 18], ⟨356, true, (77491/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [29, 45, 48, 50, 69, 68, 15], ⟨37, true, (24091/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [29, 43, 47, 49, 15, 31], ⟨137, false, (277113/500000)⟩⟩, ⟨.polynomial 31, [69, 5, 47], ⟨15, true, (13723/40000)⟩⟩]
def state5 : List Endpoint := [⟨15, true, (13723/40000)⟩, ⟨137, false, (277113/500000)⟩, ⟨37, true, (24091/62500)⟩, ⟨356, true, (77491/500000)⟩, ⟨146, false, (117541/250000)⟩, ⟨456, true, (136509/1000000)⟩, ⟨17, true, (6283/40000)⟩, ⟨26, true, (103789/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 32, [14, 65, 30], ⟨234, true, (35319/100000)⟩⟩, ⟨.polynomial 33, [66, 65, 16], ⟨248, true, (158349/500000)⟩⟩, ⟨.polynomial 1, [14, 57, 51], ⟨349, true, (41857/100000)⟩⟩, ⟨.polynomial 34, [13, 52, 47], ⟨469, true, (6699/20000)⟩⟩, ⟨.polynomial 35, [75, 63, 22, 7, 38], ⟨36, true, (121491/1000000)⟩⟩, ⟨.polynomial 3, [67, 61, 2, 64, 38], ⟨346, true, (69337/500000)⟩⟩, ⟨.polynomial 36, [5, 56, 72, 3, 23], ⟨249, true, (461529/1000000)⟩⟩, ⟨.polynomial 37, [78, 61, 7, 70, 41], ⟨45, true, (25507/100000)⟩⟩]
def state6 : List Endpoint := [⟨45, true, (25507/100000)⟩, ⟨249, true, (461529/1000000)⟩, ⟨346, true, (69337/500000)⟩, ⟨36, true, (121491/1000000)⟩, ⟨469, true, (6699/20000)⟩, ⟨349, true, (41857/100000)⟩, ⟨248, true, (158349/500000)⟩, ⟨234, true, (35319/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 8, [26, 56, 8, 29, 42], ⟨17, true, (172693/1000000)⟩⟩, ⟨.polynomial 9, [72, 0, 63, 11, 71, 79, 43], ⟨47, true, (105277/500000)⟩⟩, ⟨.polynomial 10, [69, 23, 68, 76, 31, 75, 47], ⟨167, true, (5697/31250)⟩⟩, ⟨.polynomial 11, [70, 4, 67, 77, 31, 76, 48], ⟨169, true, (22233/100000)⟩⟩, ⟨.polynomial 38, [75, 19, 4, 26, 83, 77, 55], ⟨256, true, (69273/500000)⟩⟩, ⟨.polynomial 39, [73, 20, 13, 27, 31, 0, 55], ⟨126, true, (91083/500000)⟩⟩, ⟨.polynomial 12, [90, 17, 79, 85, 21, 77, 50], ⟨46, true, (16813/125000)⟩⟩, ⟨.polynomial 40, [0, 35, 11, 33, 39, 74, 32], ⟨69, true, (130909/500000)⟩⟩]
def state7 : List Endpoint := [⟨69, true, (130909/500000)⟩, ⟨46, true, (16813/125000)⟩, ⟨126, true, (91083/500000)⟩, ⟨256, true, (69273/500000)⟩, ⟨169, true, (22233/100000)⟩, ⟨167, true, (5697/31250)⟩, ⟨47, true, (105277/500000)⟩, ⟨17, true, (172693/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [83, 75, 21, 35, 81, 76, 33], ⟨256, true, (181967/1000000)⟩⟩, ⟨.polynomial 42, [82, 37, 13, 36, 10, 76, 34], ⟨269, true, (258951/1000000)⟩⟩, ⟨.polynomial 43, [79, 0, 16, 74, 86, 14, 55], ⟨689, true, (1437/10000)⟩⟩, ⟨.polynomial 18, [90, 64, 19, 74, 37, 65, 53], ⟨79, true, (27319/200000)⟩⟩, ⟨.polynomial 44, [86, 64, 6, 69, 85, 65, 24], ⟨279, true, (33023/200000)⟩⟩, ⟨.polynomial 45, [16, 6, 15], ⟨34, true, (394669/1000000)⟩⟩, ⟨.polynomial 19, [7, 91, 37], ⟨48, true, (179101/500000)⟩⟩, ⟨.polynomial 20, [13, 3, 72], ⟨49, true, (440149/1000000)⟩⟩]
def state8 : List Endpoint := [⟨49, true, (440149/1000000)⟩, ⟨48, true, (179101/500000)⟩, ⟨34, true, (394669/1000000)⟩, ⟨279, true, (33023/200000)⟩, ⟨79, true, (27319/200000)⟩, ⟨689, true, (1437/10000)⟩, ⟨269, true, (258951/1000000)⟩, ⟨256, true, (181967/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨49, true, (440149/1000000)⟩, ⟨48, true, (179101/500000)⟩, ⟨34, true, (394669/1000000)⟩, ⟨279, true, (33023/200000)⟩, ⟨79, true, (27319/200000)⟩, ⟨689, true, (1437/10000)⟩, ⟨269, true, (258951/1000000)⟩, ⟨256, true, (181967/1000000)⟩, ⟨69, true, (130909/500000)⟩, ⟨46, true, (16813/125000)⟩, ⟨169, true, (22233/100000)⟩, ⟨167, true, (5697/31250)⟩, ⟨17, true, (172693/1000000)⟩, ⟨45, true, (25507/100000)⟩, ⟨346, true, (69337/500000)⟩, ⟨36, true, (121491/1000000)⟩, ⟨469, true, (6699/20000)⟩, ⟨137, false, (277113/500000)⟩, ⟨356, true, (77491/500000)⟩, ⟨456, true, (136509/1000000)⟩, ⟨26, true, (103789/1000000)⟩, ⟨567, true, (11053/100000)⟩, ⟨56, true, (52931/200000)⟩, ⟨236, true, (31147/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨257, true, (51563/500000)⟩, ⟨357, true, (7573/40000)⟩, ⟨145, false, (2308852457/5000000000)⟩, ⟨139, false, (128333143141/200000000000)⟩, ⟨135, false, (43091/50000)⟩, ⟨239, false, (737461/1000000)⟩, ⟨234, false, (589322046703/1000000000000)⟩, ⟨89, false, (873910626923/1000000000000)⟩, ⟨59, false, (644475279971/1000000000000)⟩, ⟨15, false, (32223579073/50000000000)⟩, ⟨39, false, (813369419127/1000000000000)⟩, ⟨35, false, (43091/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2691147543/5000000000)⟩, ⟨345, true, (6909/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2797895259/5000000000)⟩, ⟨245, true, (3058461879/12500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (617987500739/1000000000000)⟩, ⟨28, true, (52037936417/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11275316009/62500000000)⟩, ⟨24, true, (11040649049/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 18, 19, 20, 25, 27, 29, 31, 32, 33, 38, 40, 41, 49, 53, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 21, [63, 12, 42], ⟨15, true, (358693/1000000)⟩⟩, ⟨.polynomial 22, [24, 59, 15], ⟨234, true, (178131/500000)⟩⟩, ⟨.polynomial 46, [25, 8, 51], ⟨239, true, (476539/1000000)⟩⟩, ⟨.polynomial 24, [55, 54, 14], ⟨137, true, (23019/62500)⟩⟩, ⟨.polynomial 25, [56, 53, 14], ⟨139, true, (40833/100000)⟩⟩, ⟨.polynomial 47, [47, 26, 16], ⟨156, true, (192917/500000)⟩⟩, ⟨.polynomial 27, [4], ⟨123, true, (178131/500000)⟩⟩, ⟨.polynomial 28, [6], ⟨13, true, (358693/1000000)⟩⟩]
def state9 : List Endpoint := [⟨13, true, (358693/1000000)⟩, ⟨123, true, (178131/500000)⟩, ⟨156, true, (192917/500000)⟩, ⟨139, true, (40833/100000)⟩, ⟨137, true, (23019/62500)⟩, ⟨239, true, (476539/1000000)⟩, ⟨234, true, (178131/500000)⟩, ⟨15, true, (358693/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [45, 26, 30, 23, 9, 62, 53], ⟨468, true, (140691/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [44, 51, 21, 72, 77, 69, 68], ⟨247, true, (250137/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [45, 52, 22, 73, 12, 66, 65], ⟨347, true, (232921/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [45, 51, 15, 74, 20, 30, 27], ⟨467, true, (81927/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [45, 17, 20, 74, 81, 73, 9], ⟨236, true, (26763/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [45, 27, 71, 0, 80, 77, 26], ⟨56, true, (266413/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [46, 28, 72, 1, 40, 41, 60], ⟨567, true, (110583/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [45, 9, 67, 33, 79, 7], ⟨36, true, (131191/1000000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (131191/1000000)⟩, ⟨567, true, (110583/1000000)⟩, ⟨56, true, (266413/1000000)⟩, ⟨236, true, (26763/200000)⟩, ⟨467, true, (81927/500000)⟩, ⟨347, true, (232921/1000000)⟩, ⟨247, true, (250137/1000000)⟩, ⟨468, true, (140691/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [46, 58, 12, 43, 8, 15], ⟨17, true, (47999/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [34, 28, 68, 69, 73, 64, 63], ⟨456, true, (2173/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [35, 29, 69, 70, 43, 62], ⟨146, false, (18537/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [47, 61, 63, 65, 21, 83, 11], ⟨37, true, (5227/12500)⟩⟩, ⟨.polynomial 0, [4, 28, 69], ⟨39, true, (486009/1000000)⟩⟩, ⟨.polynomial 31, [84, 4, 63], ⟨15, true, (94499/250000)⟩⟩, ⟨.polynomial 32, [9, 80, 36], ⟨234, true, (365489/1000000)⟩⟩, ⟨.polynomial 48, [10, 29, 72], ⟨239, true, (242883/500000)⟩⟩]
def state11 : List Endpoint := [⟨239, true, (242883/500000)⟩, ⟨234, true, (365489/1000000)⟩, ⟨15, true, (94499/250000)⟩, ⟨39, true, (486009/1000000)⟩, ⟨37, true, (5227/12500)⟩, ⟨146, false, (18537/40000)⟩, ⟨456, true, (2173/15625)⟩, ⟨17, true, (47999/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 33, [82, 81, 15], ⟨248, true, (326691/1000000)⟩⟩, ⟨.polynomial 49, [15, 28, 68], ⟨249, true, (127063/250000)⟩⟩, ⟨.polynomial 1, [15, 74, 69], ⟨349, true, (418921/1000000)⟩⟩, ⟨.polynomial 34, [15, 70, 65], ⟨469, true, (174927/500000)⟩⟩, ⟨.polynomial 50, [89, 1, 4, 82, 60], ⟨389, true, (142767/1000000)⟩⟩, ⟨.polynomial 3, [84, 78, 2, 81, 58], ⟨346, true, (34681/250000)⟩⟩, ⟨.polynomial 51, [7, 77, 89, 86, 55], ⟨245, true, (124337/500000)⟩⟩, ⟨.polynomial 37, [95, 78, 9, 87, 61], ⟨45, true, (260669/1000000)⟩⟩]
def state12 : List Endpoint := [⟨45, true, (260669/1000000)⟩, ⟨245, true, (124337/500000)⟩, ⟨346, true, (34681/250000)⟩, ⟨389, true, (142767/1000000)⟩, ⟨469, true, (174927/500000)⟩, ⟨349, true, (418921/1000000)⟩, ⟨249, true, (127063/250000)⟩, ⟨248, true, (326691/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 8, [24, 74, 10, 28, 62], ⟨17, true, (40049/200000)⟩⟩, ⟨.polynomial 9, [89, 0, 80, 13, 88, 96, 63], ⟨47, true, (225559/1000000)⟩⟩, ⟨.polynomial 10, [86, 24, 85, 93, 30, 92, 66], ⟨167, true, (185901/1000000)⟩⟩, ⟨.polynomial 11, [87, 9, 84, 94, 30, 93, 67], ⟨169, true, (4659/20000)⟩⟩, ⟨.polynomial 52, [86, 10, 7, 94, 85, 11, 68], ⟨689, true, (15429/100000)⟩⟩, ⟨.polynomial 39, [90, 57, 15, 24, 29, 44, 74], ⟨126, true, (43601/200000)⟩⟩, ⟨.polynomial 40, [47, 33, 10, 30, 38, 90, 63], ⟨69, true, (153499/500000)⟩⟩, ⟨.polynomial 41, [8, 91, 21, 32, 97, 92, 64], ⟨256, true, (190311/1000000)⟩⟩]
def state13 : List Endpoint := [⟨256, true, (190311/1000000)⟩, ⟨69, true, (153499/500000)⟩, ⟨126, true, (43601/200000)⟩, ⟨689, true, (15429/100000)⟩, ⟨169, true, (4659/20000)⟩, ⟨167, true, (185901/1000000)⟩, ⟨47, true, (225559/1000000)⟩, ⟨17, true, (40049/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨256, true, (190311/1000000)⟩, ⟨69, true, (153499/500000)⟩, ⟨126, true, (43601/200000)⟩, ⟨689, true, (15429/100000)⟩, ⟨169, true, (4659/20000)⟩, ⟨167, true, (185901/1000000)⟩, ⟨47, true, (225559/1000000)⟩, ⟨17, true, (40049/200000)⟩, ⟨45, true, (260669/1000000)⟩, ⟨245, true, (124337/500000)⟩, ⟨346, true, (34681/250000)⟩, ⟨469, true, (174927/500000)⟩, ⟨349, true, (418921/1000000)⟩, ⟨249, true, (127063/250000)⟩, ⟨15, true, (94499/250000)⟩, ⟨39, true, (486009/1000000)⟩, ⟨146, false, (18537/40000)⟩, ⟨456, true, (2173/15625)⟩, ⟨36, true, (131191/1000000)⟩, ⟨567, true, (110583/1000000)⟩, ⟨56, true, (266413/1000000)⟩, ⟨236, true, (26763/200000)⟩, ⟨468, true, (140691/1000000)⟩, ⟨13, true, (358693/1000000)⟩, ⟨123, true, (178131/500000)⟩, ⟨139, true, (40833/100000)⟩, ⟨137, false, (277113/500000)⟩, ⟨356, true, (77491/500000)⟩, ⟨26, true, (103789/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (7573/40000)⟩, ⟨145, false, (2308852457/5000000000)⟩, ⟨139, false, (128333143141/200000000000)⟩, ⟨135, false, (43091/50000)⟩, ⟨239, false, (737461/1000000)⟩, ⟨234, false, (589322046703/1000000000000)⟩, ⟨89, false, (873910626923/1000000000000)⟩, ⟨59, false, (644475279971/1000000000000)⟩, ⟨15, false, (32223579073/50000000000)⟩, ⟨39, false, (813369419127/1000000000000)⟩, ⟨35, false, (43091/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2691147543/5000000000)⟩, ⟨345, true, (6909/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2797895259/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (617987500739/1000000000000)⟩, ⟨28, true, (52037936417/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11275316009/62500000000)⟩, ⟨24, true, (11040649049/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 18, 19, 21, 22, 24, 25, 26, 27, 31, 32, 33, 35, 57, 58, 60, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 42, [62, 25, 11, 24, 13, 56, 30], ⟨269, true, (145549/500000)⟩⟩, ⟨.polynomial 53, [72, 54, 63, 16, 29, 13, 36], ⟨46, true, (5701/40000)⟩⟩, ⟨.polynomial 18, [69, 45, 16, 54, 25, 46, 36], ⟨79, true, (18273/125000)⟩⟩, ⟨.polynomial 44, [66, 45, 5, 50, 65, 46, 19], ⟨279, true, (43677/250000)⟩⟩, ⟨.polynomial 45, [22, 2, 14], ⟨34, true, (10311/25000)⟩⟩, ⟨.polynomial 19, [3, 70, 27], ⟨48, true, (47027/125000)⟩⟩, ⟨.polynomial 20, [12, 3, 53], ⟨49, true, (464743/1000000)⟩⟩, ⟨.polynomial 21, [73, 14, 53], ⟨15, true, (77249/200000)⟩⟩]
def state14 : List Endpoint := [⟨15, true, (77249/200000)⟩, ⟨49, true, (464743/1000000)⟩, ⟨48, true, (47027/125000)⟩, ⟨34, true, (10311/25000)⟩, ⟨279, true, (43677/250000)⟩, ⟨79, true, (18273/125000)⟩, ⟨46, true, (5701/40000)⟩, ⟨269, true, (145549/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 22, [29, 70, 18], ⟨234, true, (365539/1000000)⟩⟩, ⟨.polynomial 46, [30, 8, 62], ⟨239, true, (517913/1000000)⟩⟩, ⟨.polynomial 24, [66, 65, 15], ⟨137, true, (371901/1000000)⟩⟩, ⟨.polynomial 25, [67, 64, 15], ⟨139, true, (8379/20000)⟩⟩, ⟨.polynomial 47, [58, 31, 17], ⟨156, true, (97371/250000)⟩⟩, ⟨.polynomial 27, [4], ⟨123, true, (365539/1000000)⟩⟩, ⟨.polynomial 28, [6], ⟨13, true, (77249/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [56, 42, 35, 33, 9, 73, 64], ⟨468, true, (143931/1000000)⟩⟩]
def state15 : List Endpoint := [⟨468, true, (143931/1000000)⟩, ⟨13, true, (77249/200000)⟩, ⟨123, true, (365539/1000000)⟩, ⟨156, true, (97371/250000)⟩, ⟨139, true, (8379/20000)⟩, ⟨137, true, (371901/1000000)⟩, ⟨239, true, (517913/1000000)⟩, ⟨234, true, (365539/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [55, 62, 23, 82, 87, 25, 79], ⟨247, true, (254287/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [56, 63, 24, 83, 12, 77, 76], ⟨347, true, (47097/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [56, 62, 15, 84, 16, 35, 29], ⟨467, true, (84993/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [56, 22, 20, 84, 91, 83, 9], ⟨236, true, (69109/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [56, 30, 82, 0, 90, 87, 28], ⟨56, true, (67071/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [55, 8, 77, 48, 88, 6], ⟨36, true, (68073/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [56, 68, 11, 53, 7, 14], ⟨17, true, (52089/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [57, 69, 12, 54, 52, 53], ⟨347, false, (29007/62500)⟩⟩]
def state16 : List Endpoint := [⟨347, false, (29007/62500)⟩, ⟨17, true, (52089/250000)⟩, ⟨36, true, (68073/500000)⟩, ⟨56, true, (67071/250000)⟩, ⟨236, true, (69109/500000)⟩, ⟨467, true, (84993/500000)⟩, ⟨347, true, (47097/200000)⟩, ⟨247, true, (254287/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [50, 29, 79, 80, 84, 75, 74], ⟨456, true, (27873/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [57, 71, 73, 75, 20, 92, 10], ⟨37, true, (438193/1000000)⟩⟩, ⟨.polynomial 54, [4, 24, 36], ⟨34, true, (83479/200000)⟩⟩, ⟨.polynomial 0, [5, 28, 80], ⟨39, true, (33509/62500)⟩⟩, ⟨.polynomial 31, [94, 5, 74], ⟨15, true, (98589/250000)⟩⟩, ⟨.polynomial 32, [9, 91, 39], ⟨234, true, (184971/500000)⟩⟩, ⟨.polynomial 48, [10, 29, 83], ⟨239, true, (130579/250000)⟩⟩, ⟨.polynomial 33, [93, 92, 15], ⟨248, true, (329931/1000000)⟩⟩]
def state17 : List Endpoint := [⟨248, true, (329931/1000000)⟩, ⟨239, true, (130579/250000)⟩, ⟨234, true, (184971/500000)⟩, ⟨15, true, (98589/250000)⟩, ⟨39, true, (33509/62500)⟩, ⟨34, true, (83479/200000)⟩, ⟨37, true, (438193/1000000)⟩, ⟨456, true, (27873/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨248, true, (329931/1000000)⟩, ⟨239, true, (130579/250000)⟩, ⟨234, true, (184971/500000)⟩, ⟨15, true, (98589/250000)⟩, ⟨39, true, (33509/62500)⟩, ⟨34, true, (83479/200000)⟩, ⟨37, true, (438193/1000000)⟩, ⟨456, true, (27873/200000)⟩, ⟨347, false, (29007/62500)⟩, ⟨56, true, (67071/250000)⟩, ⟨236, true, (69109/500000)⟩, ⟨467, true, (84993/500000)⟩, ⟨347, true, (47097/200000)⟩, ⟨247, true, (254287/1000000)⟩, ⟨468, true, (143931/1000000)⟩, ⟨13, true, (77249/200000)⟩, ⟨123, true, (365539/1000000)⟩, ⟨139, true, (8379/20000)⟩, ⟨137, true, (371901/1000000)⟩, ⟨49, true, (464743/1000000)⟩, ⟨279, true, (43677/250000)⟩, ⟨46, true, (5701/40000)⟩, ⟨256, true, (190311/1000000)⟩, ⟨146, false, (18537/40000)⟩, ⟨137, false, (277113/500000)⟩, ⟨356, true, (77491/500000)⟩, ⟨26, true, (103789/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (7573/40000)⟩, ⟨145, false, (2308852457/5000000000)⟩, ⟨139, false, (128333143141/200000000000)⟩, ⟨135, false, (43091/50000)⟩, ⟨239, false, (737461/1000000)⟩, ⟨234, false, (589322046703/1000000000000)⟩, ⟨89, false, (873910626923/1000000000000)⟩, ⟨59, false, (644475279971/1000000000000)⟩, ⟨15, false, (32223579073/50000000000)⟩, ⟨39, false, (813369419127/1000000000000)⟩, ⟨35, false, (43091/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2691147543/5000000000)⟩, ⟨345, true, (6909/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2797895259/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (617987500739/1000000000000)⟩, ⟨28, true, (52037936417/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11275316009/62500000000)⟩, ⟨24, true, (11040649049/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 25, 28, 30, 32, 48, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [13, 20, 44], ⟨249, true, (104399/200000)⟩⟩, ⟨.polynomial 1, [13, 50, 45], ⟨349, true, (84297/200000)⟩⟩, ⟨.polynomial 34, [13, 46, 42], ⟨469, true, (177993/500000)⟩⟩, ⟨.polynomial 55, [18, 55, 9, 56, 27], ⟨36, true, (69171/500000)⟩⟩, ⟨.polynomial 50, [65, 2, 5, 59, 38], ⟨389, true, (148939/1000000)⟩⟩, ⟨.polynomial 3, [61, 55, 3, 58, 36], ⟨346, true, (17387/125000)⟩⟩, ⟨.polynomial 51, [8, 54, 66, 63, 34], ⟨245, true, (250397/1000000)⟩⟩, ⟨.polynomial 37, [71, 55, 10, 64, 39], ⟨45, true, (65823/250000)⟩⟩]
def state18 : List Endpoint := [⟨45, true, (65823/250000)⟩, ⟨245, true, (250397/1000000)⟩, ⟨346, true, (17387/125000)⟩, ⟨389, true, (148939/1000000)⟩, ⟨36, true, (69171/500000)⟩, ⟨469, true, (177993/500000)⟩, ⟨349, true, (84297/200000)⟩, ⟨249, true, (104399/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 56, [23, 56, 11, 64, 40], ⟨14, true, (185663/500000)⟩⟩, ⟨.polynomial 8, [24, 52, 12, 27, 41], ⟨17, true, (13241/62500)⟩⟩, ⟨.polynomial 57, [28, 54, 59, 55, 18], ⟨179, true, (46579/500000)⟩⟩, ⟨.polynomial 9, [68, 1, 59, 17, 67, 74, 43], ⟨47, true, (116953/500000)⟩⟩, ⟨.polynomial 10, [65, 25, 64, 72, 30, 71, 46], ⟨167, true, (46781/250000)⟩⟩, ⟨.polynomial 11, [66, 12, 63, 73, 30, 72, 47], ⟨169, true, (47359/200000)⟩⟩, ⟨.polynomial 52, [65, 13, 9, 73, 64, 14, 48], ⟨689, true, (19743/125000)⟩⟩, ⟨.polynomial 39, [69, 41, 18, 25, 30, 37, 54], ⟨126, true, (232117/1000000)⟩⟩]
def state19 : List Endpoint := [⟨126, true, (232117/1000000)⟩, ⟨689, true, (19743/125000)⟩, ⟨169, true, (47359/200000)⟩, ⟨167, true, (46781/250000)⟩, ⟨47, true, (116953/500000)⟩, ⟨179, true, (46579/500000)⟩, ⟨17, true, (13241/62500)⟩, ⟨14, true, (185663/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 40, [37, 33, 13, 31, 35, 69, 44], ⟨69, true, (333467/1000000)⟩⟩, ⟨.polynomial 41, [10, 70, 24, 33, 76, 71, 45], ⟨256, true, (192471/1000000)⟩⟩, ⟨.polynomial 42, [77, 35, 15, 34, 17, 71, 46], ⟨269, true, (301851/1000000)⟩⟩, ⟨.polynomial 53, [87, 69, 78, 23, 45, 17, 52], ⟨46, true, (18651/125000)⟩⟩, ⟨.polynomial 58, [25, 9, 11, 69, 35, 64, 48], ⟨79, true, (151647/1000000)⟩⟩, ⟨.polynomial 44, [81, 61, 5, 65, 80, 10, 44], ⟨279, true, (44393/250000)⟩⟩, ⟨.polynomial 45, [18, 2, 16], ⟨34, true, (213323/500000)⟩⟩, ⟨.polynomial 19, [3, 85, 37], ⟨48, true, (386139/1000000)⟩⟩]
def state20 : List Endpoint := [⟨48, true, (386139/1000000)⟩, ⟨34, true, (213323/500000)⟩, ⟨279, true, (44393/250000)⟩, ⟨79, true, (151647/1000000)⟩, ⟨46, true, (18651/125000)⟩, ⟨269, true, (301851/1000000)⟩, ⟨256, true, (192471/1000000)⟩, ⟨69, true, (333467/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 20, [12, 3, 68], ⟨49, true, (478553/1000000)⟩⟩, ⟨.polynomial 21, [88, 15, 68], ⟨15, true, (12433/31250)⟩⟩, ⟨.polynomial 22, [36, 85, 20], ⟨234, true, (185157/500000)⟩⟩, ⟨.polynomial 46, [37, 8, 77], ⟨239, true, (533069/1000000)⟩⟩, ⟨.polynomial 24, [81, 80, 15], ⟨137, true, (93281/250000)⟩⟩, ⟨.polynomial 25, [82, 79, 15], ⟨139, true, (84559/200000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (185157/500000)⟩⟩, ⟨.polynomial 28, [5], ⟨13, true, (12433/31250)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (12433/31250)⟩, ⟨123, true, (185157/500000)⟩, ⟨139, true, (84559/200000)⟩, ⟨137, true, (93281/250000)⟩, ⟨239, true, (533069/1000000)⟩, ⟨234, true, (185157/500000)⟩, ⟨15, true, (12433/31250)⟩, ⟨49, true, (478553/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [71, 57, 41, 28, 8, 87, 78], ⟨468, true, (29143/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [70, 76, 23, 96, 101, 26, 93], ⟨247, true, (256151/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [71, 77, 24, 97, 11, 91, 90], ⟨347, true, (47507/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [71, 76, 14, 98, 15, 42, 32], ⟨467, true, (43011/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [71, 21, 19, 98, 105, 97, 8], ⟨236, true, (139831/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [71, 31, 96, 0, 104, 101, 29], ⟨56, true, (134563/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [70, 81, 9, 67, 6, 12], ⟨17, true, (13449/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [71, 82, 10, 68, 66, 67], ⟨347, false, (463523/1000000)⟩⟩]
def state22 : List Endpoint := [⟨347, false, (463523/1000000)⟩, ⟨17, true, (13449/62500)⟩, ⟨56, true, (134563/500000)⟩, ⟨236, true, (139831/1000000)⟩, ⟨467, true, (43011/250000)⟩, ⟨347, true, (47507/200000)⟩, ⟨247, true, (256151/1000000)⟩, ⟨468, true, (29143/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨347, false, (463523/1000000)⟩, ⟨17, true, (13449/62500)⟩, ⟨56, true, (134563/500000)⟩, ⟨236, true, (139831/1000000)⟩, ⟨467, true, (43011/250000)⟩, ⟨347, true, (47507/200000)⟩, ⟨247, true, (256151/1000000)⟩, ⟨468, true, (29143/200000)⟩, ⟨13, true, (12433/31250)⟩, ⟨123, true, (185157/500000)⟩, ⟨139, true, (84559/200000)⟩, ⟨137, true, (93281/250000)⟩, ⟨49, true, (478553/1000000)⟩, ⟨34, true, (213323/500000)⟩, ⟨279, true, (44393/250000)⟩, ⟨46, true, (18651/125000)⟩, ⟨269, true, (301851/1000000)⟩, ⟨256, true, (192471/1000000)⟩, ⟨69, true, (333467/1000000)⟩, ⟨167, true, (46781/250000)⟩, ⟨346, true, (17387/125000)⟩, ⟨37, true, (438193/1000000)⟩, ⟨146, false, (18537/40000)⟩, ⟨137, false, (277113/500000)⟩, ⟨356, true, (77491/500000)⟩, ⟨26, true, (103789/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (7573/40000)⟩, ⟨145, false, (2308852457/5000000000)⟩, ⟨139, false, (128333143141/200000000000)⟩, ⟨135, false, (43091/50000)⟩, ⟨239, false, (737461/1000000)⟩, ⟨234, false, (589322046703/1000000000000)⟩, ⟨89, false, (873910626923/1000000000000)⟩, ⟨59, false, (644475279971/1000000000000)⟩, ⟨15, false, (32223579073/50000000000)⟩, ⟨39, false, (813369419127/1000000000000)⟩, ⟨35, false, (43091/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2691147543/5000000000)⟩, ⟨345, true, (6909/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2797895259/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (617987500739/1000000000000)⟩, ⟨28, true, (52037936417/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11275316009/62500000000)⟩, ⟨24, true, (11040649049/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 17, 18, 20, 21, 22, 23, 27, 34, 46, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [23, 19, 51, 52, 8, 21], ⟨36, true, (14029/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [24, 20, 52, 53, 57, 48, 47], ⟨456, true, (27893/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [31, 44, 46, 48, 15, 65, 10], ⟨37, true, (111997/250000)⟩⟩, ⟨.polynomial 54, [2, 18, 23], ⟨34, true, (214297/500000)⟩⟩, ⟨.polynomial 0, [3, 22, 53], ⟨39, true, (566757/1000000)⟩⟩, ⟨.polynomial 31, [67, 6, 47], ⟨15, true, (12537/31250)⟩⟩, ⟨.polynomial 32, [9, 64, 26], ⟨234, true, (371927/1000000)⟩⟩, ⟨.polynomial 48, [10, 23, 56], ⟨239, true, (267341/500000)⟩⟩]
def state23 : List Endpoint := [⟨239, true, (267341/500000)⟩, ⟨234, true, (371927/1000000)⟩, ⟨15, true, (12537/31250)⟩, ⟨39, true, (566757/1000000)⟩, ⟨34, true, (214297/500000)⟩, ⟨37, true, (111997/250000)⟩, ⟨456, true, (27893/200000)⟩, ⟨36, true, (14029/100000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 33, [66, 65, 15], ⟨248, true, (66343/200000)⟩⟩, ⟨.polynomial 49, [15, 23, 52], ⟨249, true, (526723/1000000)⟩⟩, ⟨.polynomial 1, [15, 58, 53], ⟨349, true, (84707/200000)⟩⟩, ⟨.polynomial 34, [15, 54, 50], ⟨469, true, (89511/250000)⟩⟩, ⟨.polynomial 55, [20, 63, 9, 64, 35], ⟨36, true, (141933/1000000)⟩⟩, ⟨.polynomial 50, [73, 2, 5, 67, 46], ⟨389, true, (75607/500000)⟩⟩, ⟨.polynomial 3, [69, 63, 3, 66, 44], ⟨346, true, (139393/1000000)⟩⟩, ⟨.polynomial 51, [8, 62, 74, 71, 42], ⟨245, true, (50233/200000)⟩⟩]
def state24 : List Endpoint := [⟨245, true, (50233/200000)⟩, ⟨346, true, (139393/1000000)⟩, ⟨389, true, (75607/500000)⟩, ⟨36, true, (141933/1000000)⟩, ⟨469, true, (89511/250000)⟩, ⟨349, true, (84707/200000)⟩, ⟨249, true, (526723/1000000)⟩, ⟨248, true, (66343/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 37, [79, 63, 10, 72, 47], ⟨45, true, (264387/1000000)⟩⟩, ⟨.polynomial 56, [25, 64, 11, 72, 48], ⟨14, true, (379349/1000000)⟩⟩, ⟨.polynomial 8, [26, 60, 12, 29, 49], ⟨17, true, (1733/8000)⟩⟩, ⟨.polynomial 57, [30, 62, 67, 63, 19], ⟨179, true, (93521/1000000)⟩⟩, ⟨.polynomial 9, [76, 1, 67, 17, 75, 82, 51], ⟨47, true, (118921/500000)⟩⟩, ⟨.polynomial 10, [73, 27, 72, 80, 32, 79, 54], ⟨167, true, (187611/1000000)⟩⟩, ⟨.polynomial 11, [74, 12, 71, 81, 32, 80, 55], ⟨169, true, (59537/250000)⟩⟩, ⟨.polynomial 52, [73, 13, 9, 81, 72, 14, 56], ⟨689, true, (159331/1000000)⟩⟩]
def state25 : List Endpoint := [⟨689, true, (159331/1000000)⟩, ⟨169, true, (59537/250000)⟩, ⟨167, true, (187611/1000000)⟩, ⟨47, true, (118921/500000)⟩, ⟨179, true, (93521/1000000)⟩, ⟨17, true, (1733/8000)⟩, ⟨14, true, (379349/1000000)⟩, ⟨45, true, (264387/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 39, [77, 49, 18, 27, 32, 41, 62], ⟨126, true, (59381/250000)⟩⟩, ⟨.polynomial 40, [40, 35, 13, 33, 37, 77, 52], ⟨69, true, (69359/200000)⟩⟩, ⟨.polynomial 41, [10, 78, 24, 35, 84, 79, 53], ⟨256, true, (38709/200000)⟩⟩, ⟨.polynomial 42, [85, 37, 15, 36, 17, 79, 54], ⟨269, true, (306371/1000000)⟩⟩, ⟨.polynomial 53, [95, 77, 86, 23, 53, 17, 60], ⟨46, true, (153357/1000000)⟩⟩, ⟨.polynomial 58, [25, 9, 11, 77, 37, 72, 56], ⟨79, true, (77921/500000)⟩⟩, ⟨.polynomial 44, [89, 69, 5, 73, 88, 10, 52], ⟨279, true, (17873/100000)⟩⟩, ⟨.polynomial 45, [18, 2, 16], ⟨34, true, (434683/1000000)⟩⟩]
def state26 : List Endpoint := [⟨34, true, (434683/1000000)⟩, ⟨279, true, (17873/100000)⟩, ⟨79, true, (77921/500000)⟩, ⟨46, true, (153357/1000000)⟩, ⟨269, true, (306371/1000000)⟩, ⟨256, true, (38709/200000)⟩, ⟨69, true, (69359/200000)⟩, ⟨126, true, (59381/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨34, true, (434683/1000000)⟩, ⟨279, true, (17873/100000)⟩, ⟨79, true, (77921/500000)⟩, ⟨46, true, (153357/1000000)⟩, ⟨269, true, (306371/1000000)⟩, ⟨256, true, (38709/200000)⟩, ⟨69, true, (69359/200000)⟩, ⟨689, true, (159331/1000000)⟩, ⟨169, true, (59537/250000)⟩, ⟨167, true, (187611/1000000)⟩, ⟨47, true, (118921/500000)⟩, ⟨17, true, (1733/8000)⟩, ⟨45, true, (264387/1000000)⟩, ⟨245, true, (50233/200000)⟩, ⟨346, true, (139393/1000000)⟩, ⟨36, true, (141933/1000000)⟩, ⟨469, true, (89511/250000)⟩, ⟨37, true, (111997/250000)⟩, ⟨456, true, (27893/200000)⟩, ⟨56, true, (134563/500000)⟩, ⟨236, true, (139831/1000000)⟩, ⟨468, true, (29143/200000)⟩, ⟨146, false, (18537/40000)⟩, ⟨137, false, (277113/500000)⟩, ⟨356, true, (77491/500000)⟩, ⟨26, true, (103789/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (7573/40000)⟩, ⟨145, false, (2308852457/5000000000)⟩, ⟨139, false, (128333143141/200000000000)⟩, ⟨135, false, (43091/50000)⟩, ⟨239, false, (737461/1000000)⟩, ⟨234, false, (589322046703/1000000000000)⟩, ⟨89, false, (873910626923/1000000000000)⟩, ⟨59, false, (644475279971/1000000000000)⟩, ⟨15, false, (32223579073/50000000000)⟩, ⟨39, false, (813369419127/1000000000000)⟩, ⟨35, false, (43091/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2691147543/5000000000)⟩, ⟨345, true, (6909/50000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2797895259/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (617987500739/1000000000000)⟩, ⟨28, true, (52037936417/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11275316009/62500000000)⟩, ⟨24, true, (11040649049/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 15, 16, 17, 19, 20, 29, 30, 34, 35, 39, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 19, [3, 61, 21], ⟨48, true, (49009/125000)⟩⟩, ⟨.polynomial 20, [11, 3, 44], ⟨49, true, (121671/250000)⟩⟩, ⟨.polynomial 21, [64, 13, 44], ⟨15, true, (3221/8000)⟩⟩, ⟨.polynomial 22, [23, 61, 17], ⟨234, true, (5816/15625)⟩⟩, ⟨.polynomial 46, [24, 8, 53], ⟨239, true, (269601/500000)⟩⟩, ⟨.polynomial 24, [57, 56, 14], ⟨137, true, (373611/1000000)⟩⟩, ⟨.polynomial 25, [58, 55, 14], ⟨139, true, (106037/250000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (5816/15625)⟩⟩]
def state27 : List Endpoint := [⟨123, true, (5816/15625)⟩, ⟨139, true, (106037/250000)⟩, ⟨137, true, (373611/1000000)⟩, ⟨239, true, (269601/500000)⟩, ⟨234, true, (5816/15625)⟩, ⟨15, true, (3221/8000)⟩, ⟨49, true, (121671/250000)⟩, ⟨48, true, (49009/125000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 28, [5], ⟨13, true, (3221/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [47, 33, 28, 24, 8, 63, 54], ⟨468, true, (73391/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [46, 52, 21, 72, 77, 23, 69], ⟨247, true, (51391/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [47, 53, 22, 73, 11, 67, 66], ⟨347, true, (47739/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [47, 52, 14, 74, 15, 30, 28], ⟨467, true, (173011/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [47, 20, 19, 74, 81, 73, 8], ⟨236, true, (35121/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [47, 28, 72, 0, 80, 77, 26], ⟨56, true, (269479/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [46, 57, 9, 43, 6, 12], ⟨17, true, (217991/1000000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (217991/1000000)⟩, ⟨56, true, (269479/1000000)⟩, ⟨236, true, (35121/250000)⟩, ⟨467, true, (173011/1000000)⟩, ⟨347, true, (47739/200000)⟩, ⟨247, true, (51391/200000)⟩, ⟨468, true, (73391/500000)⟩, ⟨13, true, (3221/8000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [47, 58, 10, 44, 42, 43], ⟨347, false, (57911/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [40, 26, 68, 69, 8, 34], ⟨36, true, (71367/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [41, 27, 69, 70, 74, 65, 64], ⟨456, true, (8719/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [48, 61, 63, 65, 19, 82, 10], ⟨37, true, (90491/200000)⟩⟩, ⟨.polynomial 54, [2, 23, 34], ⟨34, true, (108871/250000)⟩⟩, ⟨.polynomial 0, [3, 27, 70], ⟨39, true, (582529/1000000)⟩⟩, ⟨.polynomial 31, [84, 6, 64], ⟨15, true, (403991/1000000)⟩⟩, ⟨.polynomial 32, [9, 81, 37], ⟨234, true, (372877/1000000)⟩⟩]
def state29 : List Endpoint := [⟨234, true, (372877/1000000)⟩, ⟨15, true, (403991/1000000)⟩, ⟨39, true, (582529/1000000)⟩, ⟨34, true, (108871/250000)⟩, ⟨37, true, (90491/200000)⟩, ⟨456, true, (8719/62500)⟩, ⟨36, true, (71367/500000)⟩, ⟨347, false, (57911/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 48, [10, 28, 73], ⟨239, true, (107971/200000)⟩⟩, ⟨.polynomial 33, [83, 82, 15], ⟨248, true, (166391/500000)⟩⟩, ⟨.polynomial 49, [15, 27, 69], ⟨249, true, (105737/200000)⟩⟩, ⟨.polynomial 1, [15, 75, 70], ⟨349, true, (84939/200000)⟩⟩, ⟨.polynomial 34, [15, 71, 67], ⟨469, true, (359011/1000000)⟩⟩, ⟨.polynomial 55, [20, 80, 9, 81, 52], ⟨36, true, (143483/1000000)⟩⟩, ⟨.polynomial 50, [90, 2, 5, 84, 63], ⟨389, true, (76107/500000)⟩⟩, ⟨.polynomial 3, [86, 80, 3, 83, 61], ⟨346, true, (139561/1000000)⟩⟩]
def state30 : List Endpoint := [⟨346, true, (139561/1000000)⟩, ⟨389, true, (76107/500000)⟩, ⟨36, true, (143483/1000000)⟩, ⟨469, true, (359011/1000000)⟩, ⟨349, true, (84939/200000)⟩, ⟨249, true, (105737/200000)⟩, ⟨248, true, (166391/500000)⟩, ⟨239, true, (107971/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 51, [8, 79, 91, 88, 59], ⟨245, true, (251533/1000000)⟩⟩, ⟨.polynomial 37, [96, 80, 10, 89, 64], ⟨45, true, (264837/1000000)⟩⟩, ⟨.polynomial 56, [25, 81, 11, 89, 65], ⟨14, true, (191323/500000)⟩⟩, ⟨.polynomial 8, [26, 77, 12, 29, 66], ⟨17, true, (218583/1000000)⟩⟩, ⟨.polynomial 57, [30, 79, 84, 80, 19], ⟨179, true, (93667/1000000)⟩⟩, ⟨.polynomial 9, [93, 1, 84, 17, 92, 99, 68], ⟨47, true, (119801/500000)⟩⟩, ⟨.polynomial 10, [90, 27, 89, 97, 32, 96, 71], ⟨167, true, (93907/500000)⟩⟩, ⟨.polynomial 11, [91, 12, 88, 98, 32, 97, 72], ⟨169, true, (238671/1000000)⟩⟩]
def state31 : List Endpoint := [⟨169, true, (238671/1000000)⟩, ⟨167, true, (93907/500000)⟩, ⟨47, true, (119801/500000)⟩, ⟨179, true, (93667/1000000)⟩, ⟨17, true, (218583/1000000)⟩, ⟨14, true, (191323/500000)⟩, ⟨45, true, (264837/1000000)⟩, ⟨245, true, (251533/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨169, true, (238671/1000000)⟩, ⟨167, true, (93907/500000)⟩, ⟨47, true, (119801/500000)⟩, ⟨179, true, (93667/1000000)⟩, ⟨17, true, (218583/1000000)⟩, ⟨14, true, (191323/500000)⟩, ⟨45, true, (264837/1000000)⟩, ⟨245, true, (251533/1000000)⟩, ⟨346, true, (139561/1000000)⟩, ⟨389, true, (76107/500000)⟩, ⟨36, true, (143483/1000000)⟩, ⟨469, true, (359011/1000000)⟩, ⟨349, true, (84939/200000)⟩, ⟨249, true, (105737/200000)⟩, ⟨248, true, (166391/500000)⟩, ⟨239, true, (107971/200000)⟩, ⟨15, true, (403991/1000000)⟩, ⟨39, true, (582529/1000000)⟩, ⟨34, true, (108871/250000)⟩, ⟨456, true, (8719/62500)⟩, ⟨56, true, (269479/1000000)⟩, ⟨236, true, (35121/250000)⟩, ⟨468, true, (73391/500000)⟩, ⟨13, true, (3221/8000)⟩, ⟨123, true, (5816/15625)⟩, ⟨139, true, (106037/250000)⟩, ⟨49, true, (121671/250000)⟩, ⟨46, true, (153357/1000000)⟩, ⟨256, true, (38709/200000)⟩, ⟨146, false, (18537/40000)⟩, ⟨137, false, (277113/500000)⟩, ⟨356, true, (77491/500000)⟩, ⟨26, true, (103789/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (7573/40000)⟩, ⟨145, false, (2308852457/5000000000)⟩, ⟨139, false, (128333143141/200000000000)⟩, ⟨135, false, (43091/50000)⟩, ⟨239, false, (737461/1000000)⟩, ⟨234, false, (589322046703/1000000000000)⟩, ⟨89, false, (873910626923/1000000000000)⟩, ⟨59, false, (644475279971/1000000000000)⟩, ⟨15, false, (32223579073/50000000000)⟩, ⟨39, false, (813369419127/1000000000000)⟩, ⟨35, false, (43091/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2691147543/5000000000)⟩, ⟨345, true, (6909/50000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2797895259/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (617987500739/1000000000000)⟩, ⟨28, true, (52037936417/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11275316009/62500000000)⟩, ⟨24, true, (11040649049/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 25, 26, 30, 31, 32, 33, 38, 43, 45, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 52, [57, 13, 9, 64, 56, 14, 40], ⟨689, true, (159967/1000000)⟩⟩, ⟨.polynomial 39, [61, 33, 17, 22, 24, 29, 46], ⟨126, true, (59963/250000)⟩⟩, ⟨.polynomial 40, [29, 27, 13, 25, 28, 61, 36], ⟨69, true, (353473/1000000)⟩⟩, ⟨.polynomial 41, [10, 62, 22, 27, 67, 63, 37], ⟨256, true, (96991/500000)⟩⟩, ⟨.polynomial 42, [68, 29, 15, 28, 17, 63, 38], ⟨269, true, (154123/500000)⟩⟩, ⟨.polynomial 53, [78, 61, 69, 22, 37, 17, 44], ⟨46, true, (155509/1000000)⟩⟩, ⟨.polynomial 59, [38, 15, 73, 21, 76, 62, 50], ⟨268, true, (93049/1000000)⟩⟩, ⟨.polynomial 58, [25, 10, 12, 62, 30, 57, 41], ⟨79, true, (31573/200000)⟩⟩]
def state32 : List Endpoint := [⟨79, true, (31573/200000)⟩, ⟨268, true, (93049/1000000)⟩, ⟨46, true, (155509/1000000)⟩, ⟨269, true, (154123/500000)⟩, ⟨256, true, (96991/500000)⟩, ⟨69, true, (353473/1000000)⟩, ⟨126, true, (59963/250000)⟩, ⟨689, true, (159967/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 44, [73, 54, 6, 58, 72, 11, 37], ⟨279, true, (89613/500000)⟩⟩, ⟨.polynomial 45, [19, 3, 17], ⟨34, true, (438553/1000000)⟩⟩, ⟨.polynomial 60, [20, 7, 66], ⟨39, true, (147489/250000)⟩⟩, ⟨.polynomial 19, [5, 78, 33], ⟨48, true, (395291/1000000)⟩⟩, ⟨.polynomial 20, [14, 4, 62], ⟨49, true, (490467/1000000)⟩⟩, ⟨.polynomial 21, [81, 17, 62], ⟨15, true, (404583/1000000)⟩⟩, ⟨.polynomial 22, [35, 78, 22], ⟨234, true, (74609/200000)⟩⟩, ⟨.polynomial 46, [36, 10, 71], ⟨239, true, (54173/100000)⟩⟩]
def state33 : List Endpoint := [⟨239, true, (54173/100000)⟩, ⟨234, true, (74609/200000)⟩, ⟨15, true, (404583/1000000)⟩, ⟨49, true, (490467/1000000)⟩, ⟨48, true, (395291/1000000)⟩, ⟨39, true, (147489/250000)⟩, ⟨34, true, (438553/1000000)⟩, ⟨279, true, (89613/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 24, [75, 74, 17], ⟨137, true, (186907/500000)⟩⟩, ⟨.polynomial 25, [76, 73, 17], ⟨139, true, (424671/1000000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (74609/200000)⟩⟩, ⟨.polynomial 28, [5], ⟨13, true, (404583/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [65, 51, 40, 30, 8, 81, 72], ⟨468, true, (147361/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [64, 70, 25, 89, 94, 28, 86], ⟨247, true, (128653/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [65, 71, 26, 90, 12, 85, 84], ⟨347, true, (239253/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [65, 70, 15, 91, 17, 42, 34], ⟨467, true, (173489/1000000)⟩⟩]
def state34 : List Endpoint := [⟨467, true, (173489/1000000)⟩, ⟨347, true, (239253/1000000)⟩, ⟨247, true, (128653/500000)⟩, ⟨468, true, (147361/1000000)⟩, ⟨13, true, (404583/1000000)⟩, ⟨123, true, (74609/200000)⟩, ⟨139, true, (424671/1000000)⟩, ⟨137, true, (186907/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [65, 23, 21, 91, 98, 90, 8], ⟨236, true, (140753/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [65, 33, 89, 0, 97, 94, 31], ⟨56, true, (33703/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [64, 75, 9, 61, 6, 12], ⟨17, true, (109573/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [65, 76, 10, 62, 60, 61], ⟨347, false, (463191/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [58, 29, 86, 87, 91, 82, 81], ⟨456, true, (139521/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 0,3, false⟩, [66, 29, 85, 88, 9, 18], ⟨36, true, (144143/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [66, 79, 81, 83, 20, 99, 10], ⟨37, true, (454403/1000000)⟩⟩, ⟨.polynomial 54, [1, 25, 39], ⟨34, true, (439213/1000000)⟩⟩]
def state35 : List Endpoint := [⟨34, true, (439213/1000000)⟩, ⟨37, true, (454403/1000000)⟩, ⟨36, true, (144143/1000000)⟩, ⟨456, true, (139521/1000000)⟩, ⟨347, false, (463191/1000000)⟩, ⟨17, true, (109573/500000)⟩, ⟨56, true, (33703/125000)⟩, ⟨236, true, (140753/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨34, true, (439213/1000000)⟩, ⟨37, true, (454403/1000000)⟩, ⟨36, true, (144143/1000000)⟩, ⟨456, true, (139521/1000000)⟩, ⟨347, false, (463191/1000000)⟩, ⟨17, true, (109573/500000)⟩, ⟨56, true, (33703/125000)⟩, ⟨236, true, (140753/1000000)⟩, ⟨467, true, (173489/1000000)⟩, ⟨347, true, (239253/1000000)⟩, ⟨247, true, (128653/500000)⟩, ⟨468, true, (147361/1000000)⟩, ⟨13, true, (404583/1000000)⟩, ⟨123, true, (74609/200000)⟩, ⟨139, true, (424671/1000000)⟩, ⟨137, true, (186907/500000)⟩, ⟨49, true, (490467/1000000)⟩, ⟨279, true, (89613/500000)⟩, ⟨268, true, (93049/1000000)⟩, ⟨46, true, (155509/1000000)⟩, ⟨269, true, (154123/500000)⟩, ⟨256, true, (96991/500000)⟩, ⟨69, true, (353473/1000000)⟩, ⟨346, true, (139561/1000000)⟩, ⟨146, false, (18537/40000)⟩, ⟨137, false, (277113/500000)⟩, ⟨356, true, (77491/500000)⟩, ⟨26, true, (103789/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (7573/40000)⟩, ⟨145, false, (2308852457/5000000000)⟩, ⟨139, false, (128333143141/200000000000)⟩, ⟨135, false, (43091/50000)⟩, ⟨239, false, (737461/1000000)⟩, ⟨234, false, (589322046703/1000000000000)⟩, ⟨89, false, (873910626923/1000000000000)⟩, ⟨59, false, (644475279971/1000000000000)⟩, ⟨15, false, (32223579073/50000000000)⟩, ⟨39, false, (813369419127/1000000000000)⟩, ⟨35, false, (43091/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2691147543/5000000000)⟩, ⟨345, true, (6909/50000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2797895259/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (617987500739/1000000000000)⟩, ⟨28, true, (52037936417/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11275316009/62500000000)⟩, ⟨24, true, (11040649049/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 23, 25, 26, 27, 28, 29, 40, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 0, [2, 22, 51], ⟨39, true, (73827/125000)⟩⟩, ⟨.polynomial 31, [64, 6, 45], ⟨15, true, (202573/500000)⟩⟩, ⟨.polynomial 32, [9, 61, 25], ⟨234, true, (186657/500000)⟩⟩, ⟨.polynomial 48, [10, 23, 54], ⟨239, true, (541999/1000000)⟩⟩, ⟨.polynomial 33, [63, 22, 15], ⟨248, true, (33341/100000)⟩⟩, ⟨.polynomial 49, [15, 22, 50], ⟨249, true, (132383/250000)⟩⟩, ⟨.polynomial 1, [15, 56, 51], ⟨349, true, (425253/1000000)⟩⟩, ⟨.polynomial 34, [15, 52, 48], ⟨469, true, (359489/1000000)⟩⟩]
def state36 : List Endpoint := [⟨469, true, (359489/1000000)⟩, ⟨349, true, (425253/1000000)⟩, ⟨249, true, (132383/250000)⟩, ⟨248, true, (33341/100000)⟩, ⟨239, true, (541999/1000000)⟩, ⟨234, true, (186657/500000)⟩, ⟨15, true, (202573/500000)⟩, ⟨39, true, (73827/125000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 61, [20, 59, 7, 62, 40], ⟨36, true, (144239/1000000)⟩⟩, ⟨.polynomial 50, [70, 2, 5, 65, 44], ⟨389, true, (477/3125)⟩⟩, ⟨.polynomial 3, [67, 61, 3, 64, 42], ⟨346, true, (69821/500000)⟩⟩, ⟨.polynomial 51, [8, 60, 71, 69, 40], ⟨245, true, (125851/500000)⟩⟩, ⟨.polynomial 37, [76, 61, 10, 70, 45], ⟨45, true, (132511/500000)⟩⟩, ⟨.polynomial 56, [25, 62, 11, 70, 46], ⟨14, true, (384001/1000000)⟩⟩, ⟨.polynomial 8, [26, 58, 12, 29, 47], ⟨17, true, (21939/100000)⟩⟩, ⟨.polynomial 57, [30, 60, 65, 61, 19], ⟨179, true, (93727/1000000)⟩⟩]
def state37 : List Endpoint := [⟨179, true, (93727/1000000)⟩, ⟨17, true, (21939/100000)⟩, ⟨14, true, (384001/1000000)⟩, ⟨45, true, (132511/500000)⟩, ⟨245, true, (125851/500000)⟩, ⟨346, true, (69821/500000)⟩, ⟨389, true, (477/3125)⟩, ⟨36, true, (144239/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 9, [74, 1, 65, 17, 73, 79, 49], ⟨47, true, (120181/500000)⟩⟩, ⟨.polynomial 10, [71, 27, 70, 77, 32, 76, 52], ⟨167, true, (93951/500000)⟩⟩, ⟨.polynomial 11, [72, 12, 69, 78, 32, 77, 53], ⟨169, true, (238887/1000000)⟩⟩, ⟨.polynomial 52, [71, 13, 9, 78, 70, 14, 54], ⟨689, true, (160267/1000000)⟩⟩, ⟨.polynomial 39, [75, 47, 18, 27, 32, 41, 60], ⟨126, true, (60203/250000)⟩⟩, ⟨.polynomial 40, [40, 35, 13, 33, 37, 75, 50], ⟨69, true, (356583/1000000)⟩⟩, ⟨.polynomial 41, [10, 76, 25, 35, 81, 77, 51], ⟨256, true, (194171/1000000)⟩⟩, ⟨.polynomial 42, [82, 37, 15, 36, 17, 77, 52], ⟨269, true, (309079/1000000)⟩⟩]
def state38 : List Endpoint := [⟨269, true, (309079/1000000)⟩, ⟨256, true, (194171/1000000)⟩, ⟨69, true, (356583/1000000)⟩, ⟨126, true, (60203/250000)⟩, ⟨689, true, (160267/1000000)⟩, ⟨169, true, (238887/1000000)⟩, ⟨167, true, (93951/500000)⟩, ⟨47, true, (120181/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 53, [92, 75, 83, 23, 51, 17, 58], ⟨46, true, (2447/15625)⟩⟩, ⟨.polynomial 59, [52, 15, 87, 21, 90, 76, 64], ⟨268, true, (93349/1000000)⟩⟩, ⟨.polynomial 58, [26, 10, 12, 76, 38, 71, 55], ⟨79, true, (158813/1000000)⟩⟩, ⟨.polynomial 44, [87, 68, 6, 72, 86, 11, 51], ⟨279, true, (179431/1000000)⟩⟩, ⟨.polynomial 45, [19, 3, 17], ⟨34, true, (440489/1000000)⟩⟩, ⟨.polynomial 60, [20, 7, 80], ⟨39, true, (296911/500000)⟩⟩, ⟨.polynomial 19, [5, 92, 41], ⟨48, true, (396969/1000000)⟩⟩, ⟨.polynomial 20, [14, 4, 76], ⟨49, true, (19687/40000)⟩⟩]
def state39 : List Endpoint := [⟨49, true, (19687/40000)⟩, ⟨48, true, (396969/1000000)⟩, ⟨39, true, (296911/500000)⟩, ⟨34, true, (440489/1000000)⟩, ⟨279, true, (179431/1000000)⟩, ⟨79, true, (158813/1000000)⟩, ⟨268, true, (93349/1000000)⟩, ⟨46, true, (2447/15625)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨49, true, (19687/40000)⟩, ⟨48, true, (396969/1000000)⟩, ⟨39, true, (296911/500000)⟩, ⟨34, true, (440489/1000000)⟩, ⟨279, true, (179431/1000000)⟩, ⟨79, true, (158813/1000000)⟩, ⟨268, true, (93349/1000000)⟩, ⟨46, true, (2447/15625)⟩, ⟨269, true, (309079/1000000)⟩, ⟨256, true, (194171/1000000)⟩, ⟨69, true, (356583/1000000)⟩, ⟨689, true, (160267/1000000)⟩, ⟨169, true, (238887/1000000)⟩, ⟨167, true, (93951/500000)⟩, ⟨17, true, (21939/100000)⟩, ⟨45, true, (132511/500000)⟩, ⟨245, true, (125851/500000)⟩, ⟨346, true, (69821/500000)⟩, ⟨36, true, (144239/1000000)⟩, ⟨469, true, (359489/1000000)⟩, ⟨456, true, (139521/1000000)⟩, ⟨56, true, (33703/125000)⟩, ⟨236, true, (140753/1000000)⟩, ⟨146, false, (18537/40000)⟩, ⟨137, false, (277113/500000)⟩, ⟨356, true, (77491/500000)⟩, ⟨26, true, (103789/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (7573/40000)⟩, ⟨145, false, (2308852457/5000000000)⟩, ⟨139, false, (128333143141/200000000000)⟩, ⟨135, false, (43091/50000)⟩, ⟨239, false, (737461/1000000)⟩, ⟨234, false, (589322046703/1000000000000)⟩, ⟨89, false, (873910626923/1000000000000)⟩, ⟨59, false, (644475279971/1000000000000)⟩, ⟨15, false, (32223579073/50000000000)⟩, ⟨39, false, (813369419127/1000000000000)⟩, ⟨35, false, (43091/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2691147543/5000000000)⟩, ⟨345, true, (6909/50000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2797895259/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (617987500739/1000000000000)⟩, ⟨28, true, (52037936417/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11275316009/62500000000)⟩, ⟨24, true, (11040649049/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 19, 20, 21, 23, 24, 35, 38, 39, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 21, [62, 14, 43], ⟨15, true, (40539/100000)⟩⟩, ⟨.polynomial 22, [23, 59, 18], ⟨234, true, (74679/200000)⟩⟩, ⟨.polynomial 46, [24, 10, 52], ⟨239, true, (33927/62500)⟩⟩, ⟨.polynomial 24, [56, 55, 16], ⟨137, true, (186951/500000)⟩⟩, ⟨.polynomial 25, [57, 54, 16], ⟨139, true, (424887/1000000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (74679/200000)⟩⟩, ⟨.polynomial 28, [5], ⟨13, true, (40539/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [46, 32, 28, 25, 8, 62, 53], ⟨468, true, (147663/1000000)⟩⟩]
def state40 : List Endpoint := [⟨468, true, (147663/1000000)⟩, ⟨13, true, (40539/100000)⟩, ⟨123, true, (74679/200000)⟩, ⟨139, true, (424887/1000000)⟩, ⟨137, true, (186951/500000)⟩, ⟨239, true, (33927/62500)⟩, ⟨234, true, (74679/200000)⟩, ⟨15, true, (40539/100000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [45, 51, 22, 70, 75, 24, 67], ⟨247, true, (257457/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [46, 52, 23, 71, 12, 66, 65], ⟨347, true, (239533/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [46, 51, 15, 72, 17, 30, 29], ⟨467, true, (5429/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [46, 22, 21, 72, 79, 71, 8], ⟨236, true, (14087/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [46, 29, 70, 0, 78, 75, 27], ⟨56, true, (53937/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [45, 56, 9, 42, 6, 12], ⟨17, true, (1757/8000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [46, 57, 10, 43, 41, 42], ⟨347, false, (115787/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [39, 28, 67, 68, 72, 63, 62], ⟨456, true, (17441/125000)⟩⟩]
def state41 : List Endpoint := [⟨456, true, (17441/125000)⟩, ⟨347, false, (115787/250000)⟩, ⟨17, true, (1757/8000)⟩, ⟨56, true, (53937/200000)⟩, ⟨236, true, (14087/100000)⟩, ⟨467, true, (5429/31250)⟩, ⟨347, true, (239533/1000000)⟩, ⟨247, true, (257457/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 0,3, false⟩, [47, 28, 66, 69, 9, 18], ⟨36, true, (144821/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [47, 60, 62, 64, 20, 80, 10], ⟨37, true, (18211/40000)⟩⟩, ⟨.polynomial 54, [1, 25, 35], ⟨34, true, (441071/1000000)⟩⟩, ⟨.polynomial 0, [2, 29, 69], ⟨39, true, (148601/250000)⟩⟩, ⟨.polynomial 31, [82, 6, 63], ⟨15, true, (649/1600)⟩⟩, ⟨.polynomial 32, [9, 79, 38], ⟨234, true, (46689/125000)⟩⟩, ⟨.polynomial 48, [10, 30, 72], ⟨239, true, (542949/1000000)⟩⟩, ⟨.polynomial 33, [81, 29, 15], ⟨248, true, (83503/250000)⟩⟩]
def state42 : List Endpoint := [⟨248, true, (83503/250000)⟩, ⟨239, true, (542949/1000000)⟩, ⟨234, true, (46689/125000)⟩, ⟨15, true, (649/1600)⟩, ⟨39, true, (148601/250000)⟩, ⟨34, true, (441071/1000000)⟩, ⟨37, true, (18211/40000)⟩, ⟨36, true, (144821/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 49, [15, 28, 68], ⟨249, true, (16559/31250)⟩⟩, ⟨.polynomial 1, [15, 74, 69], ⟨349, true, (425533/1000000)⟩⟩, ⟨.polynomial 34, [15, 70, 66], ⟨469, true, (22483/62500)⟩⟩, ⟨.polynomial 61, [20, 77, 7, 80, 58], ⟨36, true, (28981/200000)⟩⟩, ⟨.polynomial 50, [88, 2, 5, 83, 62], ⟨389, true, (76417/500000)⟩⟩, ⟨.polynomial 3, [85, 79, 3, 82, 60], ⟨346, true, (139683/1000000)⟩⟩, ⟨.polynomial 51, [8, 78, 89, 87, 58], ⟨245, true, (125889/500000)⟩⟩, ⟨.polynomial 37, [94, 79, 10, 88, 63], ⟨45, true, (265099/1000000)⟩⟩]
def state43 : List Endpoint := [⟨45, true, (265099/1000000)⟩, ⟨245, true, (125889/500000)⟩, ⟨346, true, (139683/1000000)⟩, ⟨389, true, (76417/500000)⟩, ⟨36, true, (28981/200000)⟩, ⟨469, true, (22483/62500)⟩, ⟨349, true, (425533/1000000)⟩, ⟨249, true, (16559/31250)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 56, [25, 80, 11, 88, 64], ⟨14, true, (384561/1000000)⟩⟩, ⟨.polynomial 8, [26, 76, 12, 29, 65], ⟨17, true, (219727/1000000)⟩⟩, ⟨.polynomial 57, [30, 78, 83, 79, 19], ⟨179, true, (93753/1000000)⟩⟩, ⟨.polynomial 9, [92, 1, 83, 17, 91, 97, 67], ⟨47, true, (120349/500000)⟩⟩, ⟨.polynomial 10, [89, 27, 88, 95, 32, 94, 70], ⟨167, true, (9397/50000)⟩⟩, ⟨.polynomial 11, [90, 12, 87, 96, 32, 95, 71], ⟨169, true, (238977/1000000)⟩⟩, ⟨.polynomial 52, [89, 13, 9, 96, 88, 14, 72], ⟨689, true, (160449/1000000)⟩⟩, ⟨.polynomial 39, [93, 65, 18, 27, 32, 48, 78], ⟨126, true, (3769/15625)⟩⟩]
def state44 : List Endpoint := [⟨126, true, (3769/15625)⟩, ⟨689, true, (160449/1000000)⟩, ⟨169, true, (238977/1000000)⟩, ⟨167, true, (9397/50000)⟩, ⟨47, true, (120349/500000)⟩, ⟨179, true, (93753/1000000)⟩, ⟨17, true, (219727/1000000)⟩, ⟨14, true, (384561/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨126, true, (3769/15625)⟩, ⟨689, true, (160449/1000000)⟩, ⟨169, true, (238977/1000000)⟩, ⟨167, true, (9397/50000)⟩, ⟨47, true, (120349/500000)⟩, ⟨179, true, (93753/1000000)⟩, ⟨17, true, (219727/1000000)⟩, ⟨14, true, (384561/1000000)⟩, ⟨45, true, (265099/1000000)⟩, ⟨245, true, (125889/500000)⟩, ⟨346, true, (139683/1000000)⟩, ⟨389, true, (76417/500000)⟩, ⟨36, true, (28981/200000)⟩, ⟨469, true, (22483/62500)⟩, ⟨349, true, (425533/1000000)⟩, ⟨249, true, (16559/31250)⟩, ⟨239, true, (542949/1000000)⟩, ⟨39, true, (148601/250000)⟩, ⟨34, true, (441071/1000000)⟩, ⟨456, true, (17441/125000)⟩, ⟨56, true, (53937/200000)⟩, ⟨236, true, (14087/100000)⟩, ⟨468, true, (147663/1000000)⟩, ⟨13, true, (40539/100000)⟩, ⟨123, true, (74679/200000)⟩, ⟨139, true, (424887/1000000)⟩, ⟨49, true, (19687/40000)⟩, ⟨46, true, (2447/15625)⟩, ⟨146, false, (18537/40000)⟩, ⟨137, false, (277113/500000)⟩, ⟨356, true, (77491/500000)⟩, ⟨26, true, (103789/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (7573/40000)⟩, ⟨139, false, (128333143141/200000000000)⟩, ⟨135, false, (43091/50000)⟩, ⟨239, false, (737461/1000000)⟩, ⟨234, false, (589322046703/1000000000000)⟩, ⟨89, false, (873910626923/1000000000000)⟩, ⟨59, false, (644475279971/1000000000000)⟩, ⟨15, false, (32223579073/50000000000)⟩, ⟨39, false, (813369419127/1000000000000)⟩, ⟨35, false, (43091/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2691147543/5000000000)⟩, ⟨345, true, (6909/50000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2797895259/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (617987500739/1000000000000)⟩, ⟨28, true, (52037936417/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (11275316009/62500000000)⟩, ⟨24, true, (11040649049/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 24, 27, 28, 32, 33, 34, 35, 40, 47, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 40, [27, 25, 13, 23, 26, 57, 33], ⟨69, true, (179017/500000)⟩⟩, ⟨.polynomial 41, [10, 58, 20, 25, 63, 59, 34], ⟨256, true, (48563/250000)⟩⟩, ⟨.polynomial 42, [64, 27, 15, 26, 17, 59, 35], ⟨269, true, (309451/1000000)⟩⟩, ⟨.polynomial 53, [74, 57, 65, 20, 34, 17, 40], ⟨46, true, (1257/8000)⟩⟩, ⟨.polynomial 59, [35, 15, 69, 20, 72, 58, 46], ⟨268, true, (46741/500000)⟩⟩, ⟨.polynomial 58, [23, 10, 12, 58, 28, 53, 38], ⟨79, true, (159247/1000000)⟩⟩, ⟨.polynomial 44, [69, 50, 6, 54, 68, 11, 34], ⟨279, true, (179517/1000000)⟩⟩, ⟨.polynomial 45, [19, 3, 17], ⟨34, true, (441713/1000000)⟩⟩]
def state45 : List Endpoint := [⟨34, true, (441713/1000000)⟩, ⟨279, true, (179517/1000000)⟩, ⟨79, true, (159247/1000000)⟩, ⟨268, true, (46741/500000)⟩, ⟨46, true, (1257/8000)⟩, ⟨269, true, (309451/1000000)⟩, ⟨256, true, (48563/250000)⟩, ⟨69, true, (179017/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 60, [20, 7, 62], ⟨39, true, (595939/1000000)⟩⟩, ⟨.polynomial 19, [5, 74, 31], ⟨48, true, (99447/250000)⟩⟩, ⟨.polynomial 20, [14, 4, 58], ⟨49, true, (98589/200000)⟩⟩, ⟨.polynomial 21, [77, 17, 58], ⟨15, true, (405727/1000000)⟩⟩, ⟨.polynomial 22, [33, 74, 22], ⟨234, true, (373553/1000000)⟩⟩, ⟨.polynomial 46, [34, 10, 67], ⟨239, true, (543321/1000000)⟩⟩, ⟨.polynomial 24, [71, 70, 17], ⟨137, true, (18697/50000)⟩⟩, ⟨.polynomial 25, [72, 69, 17], ⟨139, true, (424977/1000000)⟩⟩]
def state46 : List Endpoint := [⟨139, true, (424977/1000000)⟩, ⟨137, true, (18697/50000)⟩, ⟨239, true, (543321/1000000)⟩, ⟨234, true, (373553/1000000)⟩, ⟨15, true, (405727/1000000)⟩, ⟨49, true, (98589/200000)⟩, ⟨48, true, (99447/250000)⟩, ⟨39, true, (595939/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 27, [3], ⟨123, true, (373553/1000000)⟩⟩, ⟨.polynomial 28, [5], ⟨13, true, (405727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [61, 48, 38, 30, 8, 77, 68], ⟨468, true, (14781/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [60, 66, 25, 85, 90, 28, 82], ⟨247, true, (128761/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [61, 67, 26, 86, 12, 81, 80], ⟨347, true, (239709/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [61, 66, 15, 87, 17, 40, 34], ⟨467, true, (86921/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [61, 23, 21, 87, 94, 86, 8], ⟨236, true, (70461/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [61, 33, 85, 0, 93, 90, 31], ⟨56, true, (269711/1000000)⟩⟩]
def state47 : List Endpoint := [⟨56, true, (269711/1000000)⟩, ⟨236, true, (70461/500000)⟩, ⟨467, true, (86921/500000)⟩, ⟨347, true, (239709/1000000)⟩, ⟨247, true, (128761/500000)⟩, ⟨468, true, (14781/100000)⟩, ⟨13, true, (405727/1000000)⟩, ⟨123, true, (373553/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨56, true, (269711/1000000)⟩, ⟨236, true, (70461/500000)⟩, ⟨467, true, (86921/500000)⟩, ⟨347, true, (239709/1000000)⟩, ⟨247, true, (128761/500000)⟩, ⟨468, true, (14781/100000)⟩, ⟨13, true, (405727/1000000)⟩, ⟨123, true, (373553/1000000)⟩, ⟨139, true, (424977/1000000)⟩, ⟨137, true, (18697/50000)⟩, ⟨15, true, (405727/1000000)⟩, ⟨49, true, (98589/200000)⟩, ⟨39, true, (595939/1000000)⟩, ⟨279, true, (179517/1000000)⟩, ⟨268, true, (46741/500000)⟩, ⟨46, true, (1257/8000)⟩, ⟨269, true, (309451/1000000)⟩, ⟨256, true, (48563/250000)⟩, ⟨69, true, (179017/500000)⟩, ⟨169, true, (238977/1000000)⟩, ⟨167, true, (9397/50000)⟩, ⟨346, true, (139683/1000000)⟩, ⟨146, false, (18537/40000)⟩, ⟨137, false, (277113/500000)⟩, ⟨356, true, (77491/500000)⟩, ⟨26, true, (103789/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (7573/40000)⟩, ⟨139, false, (128333143141/200000000000)⟩, ⟨135, false, (43091/50000)⟩, ⟨239, false, (737461/1000000)⟩, ⟨234, false, (589322046703/1000000000000)⟩, ⟨89, false, (873910626923/1000000000000)⟩, ⟨59, false, (644475279971/1000000000000)⟩, ⟨15, false, (32223579073/50000000000)⟩, ⟨35, false, (43091/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2691147543/5000000000)⟩, ⟨345, true, (6909/50000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2797895259/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (11040649049/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 17, 19, 20, 21, 22, 23, 26, 27, 34, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 93, 95, 96] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [30, 40, 9, 28, 6, 10], ⟨17, true, (8793/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [31, 41, 10, 29, 27, 28], ⟨347, false, (46313/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [25, 22, 51, 52, 56, 47, 46], ⟨456, true, (139531/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 0,3, false⟩, [32, 22, 50, 53, 9, 15], ⟨36, true, (18147/125000)⟩⟩, ⟨.polynomial 54, [0, 19, 25], ⟨34, true, (6906/15625)⟩⟩, ⟨.polynomial 0, [1, 23, 52], ⟨39, true, (59621/100000)⟩⟩, ⟨.polynomial 31, [65, 5, 46], ⟨15, true, (16233/40000)⟩⟩, ⟨.polynomial 32, [8, 62, 28], ⟨234, true, (74721/200000)⟩⟩]
def state48 : List Endpoint := [⟨234, true, (74721/200000)⟩, ⟨15, true, (16233/40000)⟩, ⟨39, true, (59621/100000)⟩, ⟨34, true, (6906/15625)⟩, ⟨36, true, (18147/125000)⟩, ⟨456, true, (139531/1000000)⟩, ⟨347, false, (46313/100000)⟩, ⟨17, true, (8793/40000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 48, [9, 24, 55], ⟨239, true, (543373/1000000)⟩⟩, ⟨.polynomial 33, [64, 23, 14], ⟨248, true, (83573/250000)⟩⟩, ⟨.polynomial 49, [14, 23, 51], ⟨249, true, (530039/1000000)⟩⟩, ⟨.polynomial 1, [14, 57, 52], ⟨349, true, (425709/1000000)⟩⟩, ⟨.polynomial 34, [14, 53, 49], ⟨469, true, (179921/500000)⟩⟩, ⟨.polynomial 61, [19, 60, 7, 63, 42], ⟨36, true, (2269/15625)⟩⟩, ⟨.polynomial 50, [71, 2, 5, 66, 46], ⟨389, true, (152929/1000000)⟩⟩, ⟨.polynomial 3, [68, 62, 3, 65, 44], ⟨346, true, (34927/250000)⟩⟩]
def state49 : List Endpoint := [⟨346, true, (34927/250000)⟩, ⟨389, true, (152929/1000000)⟩, ⟨36, true, (2269/15625)⟩, ⟨469, true, (179921/500000)⟩, ⟨349, true, (425709/1000000)⟩, ⟨249, true, (530039/1000000)⟩, ⟨248, true, (83573/250000)⟩, ⟨239, true, (543373/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 51, [8, 61, 72, 70, 43], ⟨245, true, (125907/500000)⟩⟩, ⟨.polynomial 56, [23, 62, 10, 70, 47], ⟨14, true, (76959/200000)⟩⟩, ⟨.polynomial 8, [24, 58, 11, 27, 48], ⟨17, true, (54967/250000)⟩⟩, ⟨.polynomial 57, [28, 60, 65, 61, 17], ⟨179, true, (18753/200000)⟩⟩, ⟨.polynomial 10, [70, 24, 69, 76, 29, 75, 52], ⟨167, true, (46989/250000)⟩⟩, ⟨.polynomial 11, [71, 10, 68, 77, 29, 76, 53], ⟨169, true, (47803/200000)⟩⟩, ⟨.polynomial 52, [70, 11, 7, 77, 69, 12, 54], ⟨689, true, (40133/250000)⟩⟩, ⟨.polynomial 39, [74, 48, 16, 24, 29, 40, 59], ⟨126, true, (241387/1000000)⟩⟩]
def state50 : List Endpoint := [⟨126, true, (241387/1000000)⟩, ⟨689, true, (40133/250000)⟩, ⟨169, true, (47803/200000)⟩, ⟨167, true, (46989/250000)⟩, ⟨179, true, (18753/200000)⟩, ⟨17, true, (54967/250000)⟩, ⟨14, true, (76959/200000)⟩, ⟨245, true, (125907/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 40, [39, 32, 11, 30, 35, 74, 51], ⟨69, true, (35869/100000)⟩⟩, ⟨.polynomial 41, [8, 75, 22, 32, 80, 76, 52], ⟨256, true, (194289/1000000)⟩⟩, ⟨.polynomial 42, [81, 34, 13, 33, 15, 76, 53], ⟨269, true, (15481/50000)⟩⟩, ⟨.polynomial 53, [88, 74, 82, 21, 52, 15, 58], ⟨46, true, (157377/1000000)⟩⟩, ⟨.polynomial 58, [23, 8, 10, 74, 34, 69, 55], ⟨79, true, (79723/500000)⟩⟩, ⟨.polynomial 44, [85, 66, 5, 70, 84, 9, 51], ⟨279, true, (89777/500000)⟩⟩, ⟨.polynomial 45, [16, 2, 14], ⟨34, true, (442301/1000000)⟩⟩, ⟨.polynomial 60, [17, 6, 78], ⟨39, true, (298453/500000)⟩⟩]
def state51 : List Endpoint := [⟨39, true, (298453/500000)⟩, ⟨34, true, (442301/1000000)⟩, ⟨279, true, (89777/500000)⟩, ⟨79, true, (79723/500000)⟩, ⟨46, true, (157377/1000000)⟩, ⟨269, true, (15481/50000)⟩, ⟨256, true, (194289/1000000)⟩, ⟨69, true, (35869/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨39, true, (298453/500000)⟩, ⟨34, true, (442301/1000000)⟩, ⟨279, true, (89777/500000)⟩, ⟨79, true, (79723/500000)⟩, ⟨46, true, (157377/1000000)⟩, ⟨269, true, (15481/50000)⟩, ⟨256, true, (194289/1000000)⟩, ⟨69, true, (35869/100000)⟩, ⟨689, true, (40133/250000)⟩, ⟨169, true, (47803/200000)⟩, ⟨167, true, (46989/250000)⟩, ⟨17, true, (54967/250000)⟩, ⟨245, true, (125907/500000)⟩, ⟨346, true, (34927/250000)⟩, ⟨36, true, (2269/15625)⟩, ⟨469, true, (179921/500000)⟩, ⟨456, true, (139531/1000000)⟩, ⟨56, true, (269711/1000000)⟩, ⟨236, true, (70461/500000)⟩, ⟨468, true, (14781/100000)⟩, ⟨146, false, (18537/40000)⟩, ⟨356, true, (77491/500000)⟩, ⟨26, true, (103789/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (7573/40000)⟩, ⟨139, false, (128333143141/200000000000)⟩, ⟨135, false, (43091/50000)⟩, ⟨239, false, (737461/1000000)⟩, ⟨234, false, (589322046703/1000000000000)⟩, ⟨89, false, (873910626923/1000000000000)⟩, ⟨59, false, (644475279971/1000000000000)⟩, ⟨15, false, (32223579073/50000000000)⟩, ⟨35, false, (43091/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2691147543/5000000000)⟩, ⟨345, true, (6909/50000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2797895259/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (11040649049/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 15, 16, 18, 19, 29, 32, 33, 37, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 19, [4, 53, 19], ⟨48, true, (398187/1000000)⟩⟩, ⟨.polynomial 21, [55, 12, 38], ⟨15, true, (101467/250000)⟩⟩, ⟨.polynomial 22, [20, 52, 15], ⟨234, true, (37363/100000)⟩⟩, ⟨.polynomial 46, [21, 8, 46], ⟨239, true, (271771/500000)⟩⟩, ⟨.polynomial 24, [49, 48, 14], ⟨137, true, (93489/250000)⟩⟩, ⟨.polynomial 25, [50, 48, 14], ⟨139, true, (85003/200000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (37363/100000)⟩⟩, ⟨.polynomial 28, [5], ⟨13, true, (101467/250000)⟩⟩]
def state52 : List Endpoint := [⟨13, true, (101467/250000)⟩, ⟨123, true, (37363/100000)⟩, ⟨139, true, (85003/200000)⟩, ⟨137, true, (93489/250000)⟩, ⟨239, true, (271771/500000)⟩, ⟨234, true, (37363/100000)⟩, ⟨15, true, (101467/250000)⟩, ⟨48, true, (398187/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [41, 29, 25, 22, 7, 55, 48], ⟨468, true, (73941/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [41, 46, 20, 63, 65, 21, 60], ⟨247, true, (257551/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [42, 47, 21, 64, 11, 59, 58], ⟨347, true, (119897/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [42, 46, 14, 65, 15, 27, 26], ⟨467, true, (173897/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [42, 20, 19, 65, 69, 64, 8], ⟨236, true, (28189/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [40, 50, 8, 38, 5, 11], ⟨17, true, (219909/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [41, 51, 9, 39, 37, 38], ⟨347, false, (231561/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 0,3, false⟩, [41, 24, 58, 60, 7, 15], ⟨36, true, (145337/1000000)⟩⟩]
def state53 : List Endpoint := [⟨36, true, (145337/1000000)⟩, ⟨347, false, (231561/500000)⟩, ⟨17, true, (219909/1000000)⟩, ⟨236, true, (28189/200000)⟩, ⟨467, true, (173897/1000000)⟩, ⟨347, true, (119897/500000)⟩, ⟨247, true, (257551/1000000)⟩, ⟨468, true, (73941/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 54, [0, 20, 29], ⟨34, true, (221211/500000)⟩⟩, ⟨.polynomial 0, [1, 24, 60], ⟨39, true, (597027/1000000)⟩⟩, ⟨.polynomial 31, [72, 4, 55], ⟨15, true, (405909/1000000)⟩⟩, ⟨.polynomial 49, [9, 21, 57], ⟨249, true, (106021/200000)⟩⟩, ⟨.polynomial 1, [9, 62, 58], ⟨349, true, (212897/500000)⟩⟩, ⟨.polynomial 34, [9, 59, 55], ⟨469, true, (359897/1000000)⟩⟩, ⟨.polynomial 56, [14, 63, 3, 70, 49], ⟨14, true, (192447/500000)⟩⟩, ⟨.polynomial 8, [15, 60, 4, 18, 50], ⟨17, true, (219927/1000000)⟩⟩]
def state54 : List Endpoint := [⟨17, true, (219927/1000000)⟩, ⟨14, true, (192447/500000)⟩, ⟨469, true, (359897/1000000)⟩, ⟨349, true, (212897/500000)⟩, ⟨249, true, (106021/200000)⟩, ⟨15, true, (405909/1000000)⟩, ⟨39, true, (597027/1000000)⟩, ⟨34, true, (221211/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨17, true, (219927/1000000)⟩, ⟨14, true, (192447/500000)⟩, ⟨469, true, (359897/1000000)⟩, ⟨349, true, (212897/500000)⟩, ⟨249, true, (106021/200000)⟩, ⟨15, true, (405909/1000000)⟩, ⟨39, true, (597027/1000000)⟩, ⟨34, true, (221211/500000)⟩, ⟨347, false, (231561/500000)⟩, ⟨236, true, (28189/200000)⟩, ⟨468, true, (73941/500000)⟩, ⟨13, true, (101467/250000)⟩, ⟨123, true, (37363/100000)⟩, ⟨139, true, (85003/200000)⟩, ⟨137, true, (93489/250000)⟩, ⟨256, true, (194289/1000000)⟩, ⟨146, false, (18537/40000)⟩, ⟨26, true, (103789/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨239, false, (737461/1000000)⟩, ⟨234, false, (589322046703/1000000000000)⟩, ⟨35, false, (43091/50000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (2797895259/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (11040649049/62500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 15, 16, 17, 18, 19, 30, 44, 46, 48, 52, 53, 57, 58, 59, 60, 61, 62, 63, 66, 67, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 57, [14, 26, 28, 27, 8], ⟨179, true, (93769/1000000)⟩⟩, ⟨.polynomial 11, [31, 5, 30, 35, 14, 34, 21], ⟨169, true, (29879/125000)⟩⟩, ⟨.polynomial 39, [33, 19, 7, 11, 13, 17, 23], ⟨126, true, (241461/1000000)⟩⟩, ⟨.polynomial 42, [36, 16, 5, 15, 7, 33, 21], ⟨269, true, (309701/1000000)⟩⟩, ⟨.polynomial 53, [43, 33, 37, 10, 21, 7, 23], ⟨46, true, (39373/250000)⟩⟩, ⟨.polynomial 58, [12, 4, 6, 33, 16, 31, 23], ⟨79, true, (159537/1000000)⟩⟩, ⟨.polynomial 44, [40, 28, 3, 32, 39, 5, 22], ⟨279, true, (17957/100000)⟩⟩, ⟨.polynomial 19, [2, 43, 17], ⟨48, true, (199187/500000)⟩⟩]
def state55 : List Endpoint := [⟨48, true, (199187/500000)⟩, ⟨279, true, (17957/100000)⟩, ⟨79, true, (159537/1000000)⟩, ⟨46, true, (39373/250000)⟩, ⟨269, true, (309701/1000000)⟩, ⟨126, true, (241461/1000000)⟩, ⟨169, true, (29879/125000)⟩, ⟨179, true, (93769/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 21, [45, 8, 33], ⟨15, true, (405927/1000000)⟩⟩, ⟨.polynomial 62, [46, 3, 32], ⟨59, true, (345537/1000000)⟩⟩, ⟨.polynomial 46, [19, 6, 39], ⟨239, true, (271823/500000)⟩⟩, ⟨.polynomial 25, [41, 40, 9], ⟨139, true, (53129/125000)⟩⟩, ⟨.polynomial 63, [39, 38, 11], ⟨149, true, (279769/1000000)⟩⟩, ⟨.polynomial 28, [4], ⟨13, true, (405927/1000000)⟩⟩]
def state56 : List Endpoint := [⟨13, true, (405927/1000000)⟩, ⟨149, true, (279769/1000000)⟩, ⟨139, true, (53129/125000)⟩, ⟨239, true, (271823/500000)⟩, ⟨59, true, (345537/1000000)⟩, ⟨15, true, (405927/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-405927/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-199187/500000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-345537/1000000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-271823/500000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor8 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-53129/125000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-279769/1000000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-17957/100000),[])]
def factor14 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]
def factor26 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (405927/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((405927/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (199187/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((199187/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (345537/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((345537/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨239, true, (271823/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((271823/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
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
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (53129/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((53129/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (279769/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((279769/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (17957/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((17957/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31721/250000),(398021/1000000)), ((12497/100000),(157119/500000)), ((334297/500000),(857813/1000000)), ((533743/1000000),(15619/20000)), ((292391/500000),(857813/1000000)), ((75007/125000),(871061/1000000)), ((490413/1000000),(13557/20000)), ((54971/250000),(96883/250000)), ((62413/200000),(622341/1000000)), ((16289/25000),(868681/1000000)), ((13148/15625),1), ((63443/500000),(11963/31250)), ((136543/1000000),(462133/1000000)), ((849157/1000000),1)]

def box0 : Box := [((31527/250000),(402881/1000000)), ((124359/1000000),(159087/500000)), ((133601/200000),(43091/50000)), ((106533/200000),(799123/1000000)), ((113771/200000),(43091/50000)), ((597119/1000000),(218473/250000)), ((120201/250000),(42793/62500)), ((21909/100000),(405817/1000000)), ((296847/1000000),(315567/500000)), ((80057/125000),(218477/250000)), ((825413/1000000),1), ((31527/250000),(400749/1000000)), ((124359/1000000),(23321/50000)), ((832683/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(31527/250000)⟩, ⟨1,0,false,(402881/1000000)⟩, ⟨1,5,true,(597119/1000000)⟩, ⟨2,11,false,(400749/1000000)⟩, ⟨3,12,false,(23321/50000)⟩, ⟨4,11,true,(31527/250000)⟩, ⟨5,1,false,(159087/500000)⟩, ⟨5,2,true,(133601/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31527/250000),(402881/1000000)), ((124359/1000000),(159087/500000)), ((133601/200000),(43091/50000)), ((106533/200000),(782569/1000000)), ((58077/100000),(43091/50000)), ((597119/1000000),(872863/1000000)), ((120201/250000),(42793/62500)), ((21909/100000),(405817/1000000)), ((307751/1000000),(315567/500000)), ((80057/125000),(872863/1000000)), ((418387/500000),1), ((31527/250000),(400749/1000000)), ((130327/1000000),(23321/50000)), ((33873/40000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(418387/500000)⟩, ⟨7,3,false,(782569/1000000)⟩, ⟨8,4,true,(58077/100000)⟩, ⟨9,12,true,(130327/1000000)⟩, ⟨10,13,true,(33873/40000)⟩, ⟨11,5,false,(872863/1000000)⟩, ⟨12,9,false,(872863/1000000)⟩, ⟨13,8,true,(307751/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31527/250000),(402881/1000000)), ((124359/1000000),(159087/500000)), ((133601/200000),(214583/250000)), ((106533/200000),(782569/1000000)), ((58077/100000),(214583/250000)), ((597119/1000000),(872863/1000000)), ((97673/200000),(136437/200000)), ((54777/250000),(98641/250000)), ((307751/1000000),(630019/1000000)), ((649439/1000000),(872863/1000000)), ((418387/500000),1), ((31527/250000),(400749/1000000)), ((130327/1000000),(23321/50000)), ((33873/40000),1)]
def cutGroup2 : List Cut := [⟨14,9,true,(649439/1000000)⟩, ⟨15,8,false,(630019/1000000)⟩, ⟨16,7,true,(54777/250000)⟩, ⟨17,6,true,(97673/200000)⟩, ⟨17,7,false,(98641/250000)⟩, ⟨18,6,false,(136437/200000)⟩, ⟨19,2,false,(214583/250000)⟩, ⟨20,4,false,(214583/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31689/250000),(399329/1000000)), ((31187/250000),(159087/500000)), ((133601/200000),(214583/250000)), ((533341/1000000),(782569/1000000)), ((58077/100000),(214583/250000)), ((599681/1000000),(436127/500000)), ((97673/200000),(136437/200000)), ((54777/250000),(98641/250000)), ((307751/1000000),(630019/1000000)), ((649439/1000000),(872863/1000000)), ((418387/500000),1), ((31527/250000),(76839/200000)), ((130327/1000000),(23321/50000)), ((33873/40000),1)]
def cutGroup3 : List Cut := [⟨21,5,false,(436127/500000)⟩, ⟨22,1,true,(779/6250)⟩, ⟨23,3,true,(533341/1000000)⟩, ⟨0,0,true,(31689/250000)⟩, ⟨24,1,true,(31187/250000)⟩, ⟨1,0,false,(399329/1000000)⟩, ⟨1,5,true,(599681/1000000)⟩, ⟨2,11,false,(76839/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31689/250000),(399329/1000000)), ((31187/250000),(157343/500000)), ((334197/500000),(214547/250000)), ((533341/1000000),(78119/100000)), ((116879/200000),(214583/250000)), ((599681/1000000),(436127/500000)), ((97673/200000),(136437/200000)), ((54777/250000),(98641/250000)), ((307751/1000000),(630019/1000000)), ((649439/1000000),(872863/1000000)), ((105119/125000),1), ((63387/500000),(76839/200000)), ((130327/1000000),(462639/1000000)), ((33873/40000),1)]
def cutGroup4 : List Cut := [⟨3,12,false,(462639/1000000)⟩, ⟨4,11,true,(63387/500000)⟩, ⟨5,1,false,(157343/500000)⟩, ⟨5,2,true,(334197/500000)⟩, ⟨6,2,false,(214547/250000)⟩, ⟨6,10,true,(105119/125000)⟩, ⟨7,3,false,(78119/100000)⟩, ⟨8,4,true,(116879/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31689/250000),(399329/1000000)), ((31187/250000),(157343/500000)), ((334197/500000),(214547/250000)), ((533341/1000000),(78119/100000)), ((116879/200000),(214583/250000)), ((599681/1000000),(871273/1000000)), ((97673/200000),(136437/200000)), ((54941/250000),(98641/250000)), ((62309/200000),(78163/125000)), ((130177/200000),(871273/1000000)), ((105119/125000),1), ((63387/500000),(76839/200000)), ((135877/1000000),(462639/1000000)), ((424379/500000),1)]
def cutGroup5 : List Cut := [⟨9,12,true,(135877/1000000)⟩, ⟨10,13,true,(424379/500000)⟩, ⟨11,5,false,(871273/1000000)⟩, ⟨12,9,false,(871273/1000000)⟩, ⟨13,8,true,(62309/200000)⟩, ⟨14,9,true,(130177/200000)⟩, ⟨15,8,false,(78163/125000)⟩, ⟨16,7,true,(54941/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((126799/1000000),(399329/1000000)), ((31187/250000),(157343/500000)), ((334197/500000),(214471/250000)), ((533341/1000000),(78119/100000)), ((116879/200000),(214471/250000)), ((599681/1000000),(871273/1000000)), ((245011/500000),(678261/1000000)), ((54941/250000),(15651/40000)), ((62309/200000),(78163/125000)), ((130177/200000),(871273/1000000)), ((105119/125000),1), ((126799/1000000),(76839/200000)), ((135877/1000000),(462639/1000000)), ((424379/500000),1)]
def cutGroup6 : List Cut := [⟨17,6,true,(245011/500000)⟩, ⟨17,7,false,(15651/40000)⟩, ⟨18,6,false,(678261/1000000)⟩, ⟨25,4,false,(214547/250000)⟩, ⟨26,0,true,(126799/1000000)⟩, ⟨27,11,true,(126799/1000000)⟩, ⟨19,2,false,(214471/250000)⟩, ⟨20,4,false,(214471/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31721/250000),(398021/1000000)), ((31237/250000),(157343/500000)), ((334197/500000),(214471/250000)), ((8339/15625),(78119/100000)), ((116879/200000),(214471/250000)), ((75007/125000),(871193/1000000)), ((245011/500000),(678261/1000000)), ((54941/250000),(15651/40000)), ((62309/200000),(78163/125000)), ((130177/200000),(871273/1000000)), ((105119/125000),1), ((126799/1000000),(11963/31250)), ((135877/1000000),(462639/1000000)), ((424379/500000),1)]
def cutGroup7 : List Cut := [⟨21,5,false,(871193/1000000)⟩, ⟨22,1,true,(124933/1000000)⟩, ⟨23,3,true,(8339/15625)⟩, ⟨0,0,true,(31721/250000)⟩, ⟨24,1,true,(31237/250000)⟩, ⟨1,0,false,(398021/1000000)⟩, ⟨1,5,true,(75007/125000)⟩, ⟨2,11,false,(11963/31250)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((31721/250000),(398021/1000000)), ((31237/250000),(157119/500000)), ((334297/500000),(171573/200000)), ((8339/15625),(15619/20000)), ((292391/500000),(214471/250000)), ((75007/125000),(871193/1000000)), ((245011/500000),(678261/1000000)), ((54941/250000),(15651/40000)), ((62309/200000),(78163/125000)), ((130177/200000),(871273/1000000)), ((13148/15625),1), ((63443/500000),(11963/31250)), ((135877/1000000),(462133/1000000)), ((424379/500000),1)]
def cutGroup8 : List Cut := [⟨3,12,false,(462133/1000000)⟩, ⟨4,11,true,(63443/500000)⟩, ⟨5,1,false,(157119/500000)⟩, ⟨5,2,true,(334297/500000)⟩, ⟨6,2,false,(171573/200000)⟩, ⟨6,10,true,(13148/15625)⟩, ⟨7,3,false,(15619/20000)⟩, ⟨8,4,true,(292391/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((31721/250000),(398021/1000000)), ((31237/250000),(157119/500000)), ((334297/500000),(171573/200000)), ((8339/15625),(15619/20000)), ((292391/500000),(214471/250000)), ((75007/125000),(435537/500000)), ((245011/500000),(678261/1000000)), ((54941/250000),(15651/40000)), ((62413/200000),(622341/1000000)), ((16289/25000),(868681/1000000)), ((13148/15625),1), ((63443/500000),(11963/31250)), ((136543/1000000),(462133/1000000)), ((849157/1000000),1)]
def cutGroup9 : List Cut := [⟨9,12,true,(136543/1000000)⟩, ⟨10,13,true,(849157/1000000)⟩, ⟨11,5,false,(435537/500000)⟩, ⟨12,9,false,(435537/500000)⟩, ⟨28,9,false,(868681/1000000)⟩, ⟨13,8,true,(62413/200000)⟩, ⟨14,9,true,(16289/25000)⟩, ⟨15,8,false,(622341/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((31721/250000),(398021/1000000)), ((31237/250000),(157119/500000)), ((334297/500000),(857813/1000000)), ((8339/15625),(15619/20000)), ((292391/500000),(857813/1000000)), ((75007/125000),(871061/1000000)), ((490413/1000000),(13557/20000)), ((54971/250000),(96883/250000)), ((62413/200000),(622341/1000000)), ((16289/25000),(868681/1000000)), ((13148/15625),1), ((63443/500000),(11963/31250)), ((136543/1000000),(462133/1000000)), ((849157/1000000),1)]
def cutGroup10 : List Cut := [⟨16,7,true,(54971/250000)⟩, ⟨17,6,true,(490413/1000000)⟩, ⟨17,7,false,(96883/250000)⟩, ⟨18,6,false,(13557/20000)⟩, ⟨25,4,false,(171573/200000)⟩, ⟨19,2,false,(857813/1000000)⟩, ⟨20,4,false,(857813/1000000)⟩, ⟨21,5,false,(871061/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨22,1,true,(12497/100000)⟩, ⟨23,3,true,(533743/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCPS hEQS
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
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  exact coordinate_bounds p hbox hs hstate56


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-10596609573/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-293723077531/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-15226583211/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-44535031739/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-218090917733/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-3634253287/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((344777069/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-10925673387/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-4842323263/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((6762998039/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-14098614187/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-180252692037/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-4747214823/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-114373173/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((2685472963/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,7,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((16389374643/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((1938696381/3125000000))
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

def seeds : List Endpoint := [⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (_hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

def clauses : List Clause := []
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (_hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  exact List.forall_mem_nil _

namespace CoordinateRelation0
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation0
def factor0 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
namespace CoordinateRelation1
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation1
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor2 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[0]), ((-31721/250000),[])]
def factor15 : Polynomial := [(1,[1]), ((-12497/100000),[])]
def factor16 : Polynomial := [(1,[2]), ((-334297/500000),[])]
def factor17 : Polynomial := [(1,[3]), ((-533743/1000000),[])]
def factor18 : Polynomial := [(1,[4]), ((-292391/500000),[])]
def factor19 : Polynomial := [(-1,[5]), ((871061/1000000),[])]
def factor20 : Polynomial := [(-1,[7]), ((96883/250000),[])]
def factor21 : Polynomial := [(-1,[8]), ((622341/1000000),[])]
def factor22 : Polynomial := [(-1,[2]), ((857813/1000000),[])]
def factor23 : Polynomial := [(-1,[3]), ((15619/20000),[])]
def factor24 : Polynomial := [(1,[9]), ((-16289/25000),[])]
def factor25 : Polynomial := [(1,[11]), ((-63443/500000),[])]
def factor26 : Polynomial := [(-1,[13]), (1,[])]
def factor27 : Polynomial := [(-1,[6]), ((13557/20000),[])]
def factor28 : Polynomial := [(1,[6]), ((-490413/1000000),[])]
def factor29 : Polynomial := [(-1,[10]), (1,[])]
def factor30 : Polynomial := [(-1,[12]), ((462133/1000000),[])]
def factor31 : Polynomial := [(-1,[4]), ((857813/1000000),[])]
def factor32 : Polynomial := [(1,[5]), ((-75007/125000),[])]
def factor33 : Polynomial := [(-1,[9]), ((868681/1000000),[])]
def factor34 : Polynomial := [(1,[7]), ((-54971/250000),[])]
def factor35 : Polynomial := [(1,[12]), ((-136543/1000000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35], [(267,[14, 15]), (131,[14, 16]), (373,[15, 17]), (165,[14, 18]), (12,[15, 19]), (575,[15, 20]), (350,[14, 21]), (400,[22, 23]), (613,[22, 19]), (273,[22, 24]), (275,[22, 25]), (651,[16, 26]), (470,[17, 27]), (105,[23, 28]), (198,[17, 29]), (386,[23, 30]), (456,[31, 32]), (291,[31, 33]), (1000,[32, 27]), (255,[19, 21]), (77,[28, 25]), (77,[34, 29]), (923,[27, 26]), (923,[34, 30]), (113,[21, 26]), (113,[33, 35]), (202,[0]), (185,[1]), (53,[2]), (214,[3]), (350,[4]), (575,[5]), (198,[6]), (1000,[7]), (77,[8]), (923,[9]), (273,[10]), (386,[11]), (386,[12]), (641,[13])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have hr := signed_clause hs CoordinateRelation0.terms (by simpa [CoordinateRelation0.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation0.terms) hs (by decide +kernel) hr
    unfold factor0
    norm_num [CoordinateRelation0.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation1.terms (by simpa [CoordinateRelation1.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation1.terms) hs (by decide +kernel) hr
    unfold factor1
    norm_num [CoordinateRelation1.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (31721/250000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (12497/100000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (334297/500000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (533743/1000000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (292391/500000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (871061/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (96883/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (622341/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (857813/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (15619/20000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (16289/25000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (63443/500000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (13557/20000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (490413/1000000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (462133/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (857813/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (75007/125000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (868681/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (54971/250000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (136543/1000000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCPS hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  exact weighted_false p hbox hs hb


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmpmmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCPS hEQS
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCPS hEQS
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmmmm
