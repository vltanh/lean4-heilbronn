module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmpmpmpm

/-! The scalar contradiction of the BC/FS route Rpmmpmpmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpmpmpmp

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

open MixedSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (4,7,9) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmpmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-31927587724081/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-4543022741101/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-2843994779/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((56342363/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-604922216781/7843750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((267198600647/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-4695406819/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-685570067/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-26953803567/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1930446548977/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((3217920878039/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((926308280210857/12600200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb16 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,9) false) :: tb12
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((42832182143233/62750000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨158, false, (6435307339/7875125000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨469, false, (20929688119/31500500000)⟩, ⟨389, false, (1945288195421/3137500000000)⟩, ⟨138, false, (1928060332921/3137500000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (12171602849/31500500000)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52071846119/63001000000)⟩, ⟨125, false, (6480203709/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (42832182143233/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨49, false, (13112953923/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (118317231/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (6663033887/63001000000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (11540348486831/31375000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (6435307339/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((6435307339/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (20929688119/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((20929688119/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (1945288195421/3137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((1945288195421/3137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (1928060332921/3137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((1928060332921/3137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (648488009/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((648488009/787512500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,8) false (12171602849/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 6 8 false
              [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((12171602849/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (51533105241/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((51533105241/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52071846119/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52071846119/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (6480203709/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((6480203709/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (42832182143233/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((42832182143233/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((5972380859/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (26069674076191/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((26069674076191/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (13112953923/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((13112953923/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (13002961707/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((13002961707/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (118317231/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((118317231/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6663033887/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6663033887/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (266643/502000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-266643/502000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (15519781/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-15519781/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (11540348486831/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-11540348486831/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (-1,[78, 379]), (1,[79, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,1,6,8⟩
def clause : Clause := [[(-1,[19, 689]), (-1,[69, 189]), (1,[89, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,2,3,1,8⟩
def clause : Clause := [[(-1,[239, 189]), (-1,[129, 389]), (1,[289, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 3 2 1 8 9
def clause : Clause := [[(1,[128, 39]), (-1,[189, 23]), (-1,[289, 13]), (-1,[129, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 1 3 7 8 9
def clause : Clause := [[(-1,[378, 19]), (-1,[789, 13]), (1,[389, 17]), (-1,[379, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (-1,[569, 28]), (1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 5 0 6 8 9
def clause : Clause := [[(-1,[68, 259]), (-1,[689, 25]), (-1,[89, 256]), (1,[69, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (-1,[178, 245]), (1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 8 2 4 7 9
def clause : Clause := [[(-1,[247, 389]), (-1,[479, 238]), (-1,[279, 348]), (1,[249, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 9 0 5 6 8
def clause : Clause := [[(-1,[56, 389]), (1,[568, 39]), (-1,[68, 359]), (-1,[58, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 9 2 6 7 8
def clause : Clause := [[(-1,[267, 389]), (1,[678, 239]), (-1,[278, 369]), (-1,[268, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 5 7 0 6 8 9
def clause : Clause := [[(-1,[68, 579]), (-1,[689, 57]), (-1,[89, 567]), (1,[69, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 1 9 0 5 6 8
def clause : Clause := [[(-1,[56, 189]), (-1,[568, 19]), (-1,[68, 159]), (1,[58, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (1,[289, 67]), (-1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 7 8 3 1 6 9
def clause : Clause := [[(-1,[136, 789]), (-1,[169, 378]), (-1,[369, 178]), (1,[139, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 7 9 0 5 6 8
def clause : Clause := [[(-1,[56, 789]), (1,[568, 79]), (-1,[68, 579]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C76

namespace C77
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,2,7,8,9⟩
def clause : Clause := [[(-1,[267, 689]), (-1,[268, 679]), (1,[269, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [[(-1,[57, 167]), (-1,[17, 567]), (1,[67, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨8,0,5,6,9⟩
def clause : Clause := [[(-1,[58, 689]), (-1,[68, 589]), (1,[89, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨9,0,3,1,8⟩
def clause : Clause := [[(-1,[39, 189]), (-1,[19, 389]), (1,[89, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(-1,[269, 789]), (1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (-1,[679, 28]), (-1,[279, 68]), (1,[269, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [[(1,[16, 258]), (-1,[168, 25]), (-1,[68, 125]), (-1,[18, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (1,[67, 359]), (-1,[57, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.supportPent (9,5,4,8,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C114

namespace C115
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (-1,[368, 169]), (1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (1,[67, 579]), (-1,[79, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,4,6,8,9⟩
def clause : Clause := [[(-1,[467, 789]), (-1,[478, 679]), (1,[479, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨9,3,1,6,8⟩
def clause : Clause := [[(1,[139, 689]), (-1,[369, 189]), (-1,[389, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(-1,[568]), (1,[589]), (-1,[569]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.supportQuad (0,5,6,2) [7] false 0
def clause : Clause := [(rel.index facts true).getD []]
end C130

namespace C131
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨6,0,2,7,9⟩
def clause : Clause := [[(-1,[26, 679]), (1,[67, 269]), (-1,[69, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (-1,[68, 269]), (1,[69, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(-1,[46, 689]), (-1,[68, 469]), (1,[69, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨7,0,2,6,9⟩
def clause : Clause := [[(-1,[27, 679]), (1,[67, 279]), (-1,[79, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(-1,[69, 789]), (1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 2 5 0 6 7 9
def clause : Clause := [[(1,[67, 259]), (-1,[679, 25]), (-1,[79, 256]), (-1,[69, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 2 5 6 7 8 9
def clause : Clause := [[(1,[678, 259]), (-1,[789, 256]), (-1,[689, 257]), (-1,[679, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 2 7 0 6 8 9
def clause : Clause := [[(-1,[68, 279]), (-1,[689, 27]), (-1,[89, 267]), (1,[69, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 5 7 3 6 8 9
def clause : Clause := [[(-1,[368, 579]), (1,[689, 357]), (-1,[389, 567]), (-1,[369, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C151

namespace C152
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C152

namespace C153
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨6,0,5,7,9⟩
def clause : Clause := [[(-1,[56, 679]), (1,[67, 569]), (-1,[69, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨6,2,3,7,8⟩
def clause : Clause := [[(1,[236, 678]), (-1,[267, 368]), (-1,[268, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (1,[126, 467]), (-1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨7,0,2,5,6⟩
def clause : Clause := [[(1,[27, 567]), (-1,[57, 267]), (-1,[67, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨7,2,5,1,6⟩
def clause : Clause := [[(-1,[257, 167]), (1,[127, 567]), (-1,[267, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨7,2,5,6,8⟩
def clause : Clause := [[(-1,[257, 678]), (-1,[267, 578]), (1,[278, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨9,2,3,6,8⟩
def clause : Clause := [[(1,[239, 689]), (-1,[269, 389]), (-1,[289, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 2 5 3 6 8 9
def clause : Clause := [[(-1,[368, 259]), (1,[689, 235]), (-1,[389, 256]), (-1,[369, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(1,[378, 259]), (-1,[789, 235]), (-1,[389, 257]), (-1,[379, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 2 7 0 1 6 8
def clause : Clause := [[(1,[16, 278]), (-1,[168, 27]), (-1,[68, 127]), (-1,[18, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 2 8 3 6 7 9
def clause : Clause := [[(1,[367, 289]), (-1,[679, 238]), (-1,[379, 268]), (-1,[369, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 3 6 0 2 5 7
def clause : Clause := [[(-1,[25, 367]), (-1,[257, 36]), (-1,[57, 236]), (1,[27, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 1 6 0 2 5 7
def clause : Clause := [[(-1,[25, 167]), (-1,[257, 16]), (-1,[57, 126]), (1,[27, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 6 8 0 2 5 7
def clause : Clause := [[(-1,[25, 678]), (-1,[257, 68]), (-1,[57, 268]), (1,[27, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.six 7 8 3 5 1 6
def clause : Clause := [[(1,[135, 678]), (-1,[156, 378]), (-1,[136, 578]), (-1,[356, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(1,[25, 789]), (-1,[257, 89]), (-1,[57, 289]), (1,[27, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 8 9 0 2 6 7
def clause : Clause := [[(1,[26, 789]), (-1,[267, 89]), (1,[67, 289]), (-1,[27, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 8 9 2 5 6 7
def clause : Clause := [[(-1,[256, 789]), (1,[567, 289]), (-1,[267, 589]), (-1,[257, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C73.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C74.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C75.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C75.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C76.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C76.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C77.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C77.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (0,5,6,2) [7] false 0 (by decide +kernel) (by decide +kernel),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C152.terms (by
      have h := p.upper_area.2
      norm_num [C152.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel false (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel true (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 39], ⟨678, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [24, 85, 79], ⟨568, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [22, 79, 33], ⟨79, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [72, 68, 51], ⟨245, true, (3647/12500)⟩⟩, ⟨.polynomial 4, [100, 86, 98, 92, 33], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [96, 83, 93, 89, 28], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [90, 82, 87, 84, 29], ⟨69, true, (230777/1000000)⟩⟩, ⟨.polynomial 7, [102, 69, 100, 74, 22], ⟨29, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨29, true, (103239/1000000)⟩, ⟨69, true, (230777/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨245, true, (3647/12500)⟩, ⟨79, false, (100899/200000)⟩, ⟨568, false, (100899/200000)⟩, ⟨678, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [78, 73, 77, 74, 24], ⟨126, true, (144669/1000000)⟩⟩, ⟨.polynomial 9, [100, 63, 3, 65, 37], ⟨356, true, (180879/1000000)⟩⟩, ⟨.polynomial 10, [85, 67, 82, 68, 14], ⟨234, true, (58541/500000)⟩⟩, ⟨.polynomial 11, [0, 55, 81, 68, 18], ⟨248, true, (22181/200000)⟩⟩, ⟨.polynomial 12, [0, 58, 79, 59, 28], ⟨489, true, (21933/200000)⟩⟩, ⟨.polynomial 13, [81, 56, 80, 58, 28], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 14, [105, 53, 97, 4, 38], ⟨357, true, (78337/500000)⟩⟩, ⟨.polynomial 15, [104, 46, 92, 66, 12], ⟨378, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨378, true, (102863/1000000)⟩, ⟨357, true, (78337/500000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨489, true, (21933/200000)⟩, ⟨248, true, (22181/200000)⟩, ⟨234, true, (58541/500000)⟩, ⟨356, true, (180879/1000000)⟩, ⟨126, true, (144669/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [11, 66, 92, 88, 24], ⟨38, true, (53249/500000)⟩⟩, ⟨.polynomial 17, [12, 49, 95, 76, 37], ⟨268, true, (53249/500000)⟩⟩, ⟨.polynomial 18, [1, 52, 98, 68, 38], ⟨138, true, (122709/1000000)⟩⟩, ⟨.polynomial 19, [91, 6, 78, 76, 22], ⟨248, true, (120547/1000000)⟩⟩, ⟨.polynomial 20, [12, 54, 99, 79, 40], ⟨129, true, (53249/500000)⟩⟩, ⟨.polynomial 21, [100, 53, 14, 55, 41], ⟨169, true, (51531/500000)⟩⟩, ⟨.polynomial 22, [93, 56, 1, 72, 30], ⟨139, true, (122709/1000000)⟩⟩, ⟨.polynomial 23, [94, 54, 82, 74, 26], ⟨279, true, (145947/1000000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (145947/1000000)⟩, ⟨139, true, (122709/1000000)⟩, ⟨169, true, (51531/500000)⟩, ⟨129, true, (53249/500000)⟩, ⟨248, true, (120547/1000000)⟩, ⟨138, true, (122709/1000000)⟩, ⟨268, true, (53249/500000)⟩, ⟨38, true, (53249/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [91, 64, 3, 70, 35], ⟨149, true, (98867/1000000)⟩⟩, ⟨.polynomial 25, [59, 121, 84, 115, 4, 8, 35], ⟨39, true, (282301/1000000)⟩⟩, ⟨.polynomial 26, [10, 105, 57, 116, 77, 106, 29], ⟨17, true, (99127/1000000)⟩⟩, ⟨.polynomial 27, [92, 103, 65, 22, 90, 105, 50], ⟨269, true, (68051/500000)⟩⟩, ⟨.polynomial 28, [84, 106, 70, 11, 82, 110, 50], ⟨356, true, (190777/1000000)⟩⟩, ⟨.polynomial 29, [64, 18, 80, 99, 6, 97, 43], ⟨137, true, (125119/1000000)⟩⟩, ⟨.polynomial 30, [120, 95, 84, 124, 24, 96, 49], ⟨16, true, (119347/1000000)⟩⟩, ⟨.polynomial 31, [109, 94, 63, 125, 107, 96, 52], ⟨258, true, (355133/1000000)⟩⟩]
def state3 : List Endpoint := [⟨258, true, (355133/1000000)⟩, ⟨16, true, (119347/1000000)⟩, ⟨137, true, (125119/1000000)⟩, ⟨356, true, (190777/1000000)⟩, ⟨269, true, (68051/500000)⟩, ⟨17, true, (99127/1000000)⟩, ⟨39, true, (282301/1000000)⟩, ⟨149, true, (98867/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [77, 0, 68, 28, 76, 96, 45], ⟨478, true, (104643/1000000)⟩⟩, ⟨.polynomial 33, [120, 14, 111, 91, 118, 87, 61], ⟨468, true, (126307/1000000)⟩⟩, ⟨.polynomial 34, [30, 88, 99, 92, 103, 90, 52], ⟨456, true, (185661/1000000)⟩⟩, ⟨.polynomial 35, [104, 5, 96, 93, 103, 89, 53], ⟨467, true, (126647/1000000)⟩⟩, ⟨.polynomial 36, [70, 30, 112, 90, 115, 88, 58], ⟨369, true, (135453/1000000)⟩⟩, ⟨.polynomial 37, [105, 87, 23, 109, 13, 94, 51], ⟨378, true, (115249/1000000)⟩⟩, ⟨.polynomial 38, [132, 89, 102, 12, 121, 109, 43], ⟨27, true, (103783/1000000)⟩⟩, ⟨.polynomial 39, [123, 89, 117, 94, 121, 2, 66], ⟨568, true, (119791/500000)⟩⟩]
def state4 : List Endpoint := [⟨568, true, (119791/500000)⟩, ⟨27, true, (103783/1000000)⟩, ⟨378, true, (115249/1000000)⟩, ⟨369, true, (135453/1000000)⟩, ⟨467, true, (126647/1000000)⟩, ⟨456, true, (185661/1000000)⟩, ⟨468, true, (126307/1000000)⟩, ⟨478, true, (104643/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨568, true, (119791/500000)⟩, ⟨27, true, (103783/1000000)⟩, ⟨378, true, (115249/1000000)⟩, ⟨369, true, (135453/1000000)⟩, ⟨467, true, (126647/1000000)⟩, ⟨456, true, (185661/1000000)⟩, ⟨468, true, (126307/1000000)⟩, ⟨478, true, (104643/1000000)⟩, ⟨16, true, (119347/1000000)⟩, ⟨356, true, (190777/1000000)⟩, ⟨269, true, (68051/500000)⟩, ⟨17, true, (99127/1000000)⟩, ⟨149, true, (98867/1000000)⟩, ⟨279, true, (145947/1000000)⟩, ⟨169, true, (51531/500000)⟩, ⟨129, true, (53249/500000)⟩, ⟨248, true, (120547/1000000)⟩, ⟨268, true, (53249/500000)⟩, ⟨38, true, (53249/500000)⟩, ⟨357, true, (78337/500000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨126, true, (144669/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨568, false, (100899/200000)⟩, ⟨678, false, (55329/200000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨469, false, (20929688119/31500500000)⟩, ⟨389, false, (1945288195421/3137500000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (12171602849/31500500000)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52071846119/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (42832182143233/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (5972380859/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨49, false, (13112953923/15750250000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (118317231/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 16, 18, 19, 20, 22, 23, 25, 26, 31, 32, 34, 35, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 85, 86, 87, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100, 101, 104, 105, 107, 108, 109, 110, 112, 113, 114, 116, 118, 119, 122, 123, 124, 126, 127, 131, 132, 133, 135, 136] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [78, 69, 77, 3, 17, 70, 42], ⟨678, true, (489/5000)⟩⟩, ⟨.polynomial 41, [90, 61, 57, 93, 89, 63, 46], ⟨578, true, (41831/200000)⟩⟩, ⟨.polynomial 42, [87, 16, 71, 23, 78, 74, 44], ⟨168, true, (76023/500000)⟩⟩, ⟨.polynomial 43, [96, 61, 3, 93, 92, 66, 50], ⟨169, true, (124097/1000000)⟩⟩, ⟨.polynomial 44, [28, 61, 92, 82, 26, 3, 38], ⟨67, true, (9611/100000)⟩⟩, ⟨.polynomial 45, [89, 62, 17, 83, 20, 9, 44], ⟨167, true, (49757/500000)⟩⟩, ⟨.polynomial 46, [90, 63, 71, 16, 88, 2, 35], ⟨127, true, (168299/1000000)⟩⟩, ⟨.polynomial 47, [79, 62, 3, 9, 10, 66, 33], ⟨139, true, (128497/1000000)⟩⟩]
def state5 : List Endpoint := [⟨139, true, (128497/1000000)⟩, ⟨127, true, (168299/1000000)⟩, ⟨167, true, (49757/500000)⟩, ⟨67, true, (9611/100000)⟩, ⟨169, true, (124097/1000000)⟩, ⟨168, true, (76023/500000)⟩, ⟨578, true, (41831/200000)⟩, ⟨678, true, (489/5000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [101, 63, 97, 68, 99, 65, 33], ⟨79, true, (196509/1000000)⟩⟩, ⟨.polynomial 49, [10, 101, 88], ⟨25, true, (289783/1000000)⟩⟩, ⟨.polynomial 50, [33, 18, 82], ⟨13, true, (157793/500000)⟩⟩, ⟨.polynomial 51, [34, 6, 82], ⟨37, true, (292349/1000000)⟩⟩, ⟨.polynomial 52, [106, 23, 77], ⟨14, true, (285127/1000000)⟩⟩, ⟨.polynomial 53, [108, 102, 19], ⟨48, true, (312307/1000000)⟩⟩, ⟨.polynomial 54, [106, 9, 76], ⟨56, true, (28211/100000)⟩⟩, ⟨.polynomial 55, [0, 62, 104], ⟨568, false, (100277/200000)⟩⟩]
def state6 : List Endpoint := [⟨568, false, (100277/200000)⟩, ⟨56, true, (28211/100000)⟩, ⟨48, true, (312307/1000000)⟩, ⟨14, true, (285127/1000000)⟩, ⟨37, true, (292349/1000000)⟩, ⟨13, true, (157793/500000)⟩, ⟨25, true, (289783/1000000)⟩, ⟨79, true, (196509/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [108, 63, 14], ⟨78, false, (28717/50000)⟩⟩, ⟨.polynomial 57, [25, 106, 14], ⟨18, true, (364393/1000000)⟩⟩, ⟨.polynomial 58, [13, 107, 17], ⟨78, true, (28691/100000)⟩⟩, ⟨.polynomial 59, [106, 99, 28], ⟨235, true, (376777/1000000)⟩⟩, ⟨.polynomial 60, [103, 100, 25], ⟨245, true, (371661/1000000)⟩⟩, ⟨.polynomial 61, [104, 99, 25], ⟨247, true, (312647/1000000)⟩⟩, ⟨.polynomial 62, [101, 35, 82], ⟨259, true, (331947/1000000)⟩⟩, ⟨.polynomial 63, [101, 40, 22], ⟨278, true, (148649/500000)⟩⟩]
def state7 : List Endpoint := [⟨278, true, (148649/500000)⟩, ⟨259, true, (331947/1000000)⟩, ⟨247, true, (312647/1000000)⟩, ⟨245, true, (371661/1000000)⟩, ⟨235, true, (376777/1000000)⟩, ⟨78, true, (28691/100000)⟩, ⟨18, true, (364393/1000000)⟩, ⟨78, false, (28717/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [43, 94, 84], ⟨359, true, (171337/500000)⟩⟩, ⟨.polynomial 65, [27, 95, 80], ⟨389, true, (301249/1000000)⟩⟩, ⟨.polynomial 66, [91, 30, 20], ⟨146, true, (319161/1000000)⟩⟩, ⟨.polynomial 67, [92, 34, 86], ⟨148, true, (290643/1000000)⟩⟩, ⟨.polynomial 68, [32, 48, 85], ⟨469, true, (161443/500000)⟩⟩, ⟨.polynomial 69, [93, 27, 88], ⟨158, true, (79031/200000)⟩⟩, ⟨.polynomial 70, [91, 78], ⟨59, true, (17171/125000)⟩⟩, ⟨.polynomial 71, [11, 72], ⟨234, true, (125377/1000000)⟩⟩]
def state8 : List Endpoint := [⟨234, true, (125377/1000000)⟩, ⟨59, true, (17171/125000)⟩, ⟨158, true, (79031/200000)⟩, ⟨469, true, (161443/500000)⟩, ⟨148, true, (290643/1000000)⟩, ⟨146, true, (319161/1000000)⟩, ⟨389, true, (301249/1000000)⟩, ⟨359, true, (171337/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 72, [7, 62], ⟨589, true, (33747/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [86, 52, 125, 21, 123, 25, 96], ⟨179, true, (48383/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [86, 106, 42, 57, 20, 108, 6], ⟨468, true, (154819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [87, 107, 43, 58, 16, 37, 94], ⟨678, true, (124347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [88, 108, 44, 59, 27, 106, 2], ⟨679, true, (54087/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [89, 109, 45, 60, 125, 11, 95], ⟨689, true, (341501/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 3,8, false⟩, [87, 58, 29, 132, 56, 112, 12], ⟨378, true, (7371/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [87, 101, 34, 131, 25, 106, 4], ⟨478, true, (8959/62500)⟩⟩]
def state9 : List Endpoint := [⟨478, true, (8959/62500)⟩, ⟨378, true, (7371/62500)⟩, ⟨689, true, (341501/1000000)⟩, ⟨679, true, (54087/500000)⟩, ⟨678, true, (124347/1000000)⟩, ⟨468, true, (154819/1000000)⟩, ⟨179, true, (48383/500000)⟩, ⟨589, true, (33747/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨478, true, (8959/62500)⟩, ⟨378, true, (7371/62500)⟩, ⟨689, true, (341501/1000000)⟩, ⟨679, true, (54087/500000)⟩, ⟨678, true, (124347/1000000)⟩, ⟨468, true, (154819/1000000)⟩, ⟨589, true, (33747/250000)⟩, ⟨234, true, (125377/1000000)⟩, ⟨59, true, (17171/125000)⟩, ⟨158, true, (79031/200000)⟩, ⟨469, true, (161443/500000)⟩, ⟨146, true, (319161/1000000)⟩, ⟨389, true, (301249/1000000)⟩, ⟨278, true, (148649/500000)⟩, ⟨259, true, (331947/1000000)⟩, ⟨247, true, (312647/1000000)⟩, ⟨245, true, (371661/1000000)⟩, ⟨78, true, (28691/100000)⟩, ⟨18, true, (364393/1000000)⟩, ⟨78, false, (28717/50000)⟩, ⟨568, false, (100277/200000)⟩, ⟨56, true, (28211/100000)⟩, ⟨14, true, (285127/1000000)⟩, ⟨13, true, (157793/500000)⟩, ⟨25, true, (289783/1000000)⟩, ⟨79, true, (196509/1000000)⟩, ⟨127, true, (168299/1000000)⟩, ⟨67, true, (9611/100000)⟩, ⟨168, true, (76023/500000)⟩, ⟨578, true, (41831/200000)⟩, ⟨568, true, (119791/500000)⟩, ⟨369, true, (135453/1000000)⟩, ⟨467, true, (126647/1000000)⟩, ⟨456, true, (185661/1000000)⟩, ⟨356, true, (190777/1000000)⟩, ⟨149, true, (98867/1000000)⟩, ⟨279, true, (145947/1000000)⟩, ⟨129, true, (53249/500000)⟩, ⟨248, true, (120547/1000000)⟩, ⟨38, true, (53249/500000)⟩, ⟨126, true, (144669/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨678, false, (55329/200000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨389, false, (1945288195421/3137500000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (12171602849/31500500000)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52071846119/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (42832182143233/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (118317231/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 29, 30, 31, 33, 35, 37, 38, 40, 43, 44, 45, 49, 52, 53, 55, 56, 58, 61, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 90, 91, 92, 93, 94, 95, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 110, 112, 113, 114, 115, 116, 118, 119, 120, 121, 123, 124, 125, 126, 128, 129, 130, 131, 132, 135, 136, 137, 138, 139, 140] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [61, 30, 93, 21, 98, 39], ⟨36, true, (53957/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [62, 31, 94, 22, 9, 93], ⟨69, true, (237947/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [63, 32, 95, 23, 62, 11], ⟨168, false, (388807/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [64, 33, 96, 24, 97, 75, 71], ⟨169, true, (76433/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [65, 34, 97, 25, 63, 10], ⟨689, false, (243531/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [66, 34, 22, 101, 99, 77, 73], ⟨179, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [25, 10, 99, 33, 108, 97, 96], ⟨236, true, (61559/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [66, 9, 5, 100, 68, 15], ⟨56, false, (213709/500000)⟩⟩]
def state10 : List Endpoint := [⟨56, false, (213709/500000)⟩, ⟨236, true, (61559/500000)⟩, ⟨179, true, (22547/200000)⟩, ⟨689, false, (243531/500000)⟩, ⟨169, true, (76433/500000)⟩, ⟨168, false, (388807/1000000)⟩, ⟨69, true, (237947/1000000)⟩, ⟨36, true, (53957/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [67, 10, 6, 101, 67], ⟨68, false, (297047/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [68, 11, 7, 102, 68], ⟨69, false, (220997/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [69, 12, 8, 103, 51, 93], ⟨268, true, (5693/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [70, 13, 9, 104, 106, 17], ⟨568, true, (3559/12500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,8, true⟩, [71, 79, 37, 29, 78, 61], ⟨278, false, (637001/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [71, 92, 53, 6, 26, 14, 82], ⟨678, true, (127253/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [72, 93, 54, 7, 97, 26, 82], ⟨689, true, (68471/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [71, 48, 101, 103, 102, 29], ⟨269, true, (69891/500000)⟩⟩]
def state11 : List Endpoint := [⟨269, true, (69891/500000)⟩, ⟨689, true, (68471/200000)⟩, ⟨678, true, (127253/1000000)⟩, ⟨278, false, (637001/1000000)⟩, ⟨568, true, (3559/12500)⟩, ⟨268, true, (5693/50000)⟩, ⟨69, false, (220997/500000)⟩, ⟨68, false, (297047/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [72, 49, 102, 104, 71, 93], ⟨146, false, (155207/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [73, 50, 103, 105, 71, 92], ⟨469, false, (78123/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [73, 92, 44, 33, 73], ⟨127, false, (7357/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [74, 93, 45, 34, 26, 101], ⟨347, true, (189747/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [75, 94, 46, 35, 107, 55], ⟨479, true, (54451/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [75, 31, 5, 109, 111, 102, 33], ⟨368, true, (14387/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [76, 1, 58, 37, 122, 44, 116], ⟨17, true, (124991/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [77, 2, 59, 38, 113, 104, 35], ⟨378, true, (83641/500000)⟩⟩]
def state12 : List Endpoint := [⟨378, true, (83641/500000)⟩, ⟨17, true, (124991/1000000)⟩, ⟨368, true, (14387/125000)⟩, ⟨479, true, (54451/500000)⟩, ⟨347, true, (189747/1000000)⟩, ⟨127, false, (7357/15625)⟩, ⟨469, false, (78123/125000)⟩, ⟨146, false, (155207/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 2,4, true⟩, [77, 12, 13, 110, 80, 62], ⟨246, false, (357081/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [12, 11, 14, 109, 125, 2, 43], ⟨16, true, (6917/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [75, 11, 10, 15, 42, 102, 101], ⟨456, true, (201843/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [74, 6, 105, 7, 106, 38, 23], ⟨167, true, (8271/62500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [73, 95, 106, 4, 51, 46, 122], ⟨17, true, (33419/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [12, 1, 61, 103, 104, 101, 99], ⟨579, true, (60431/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [12, 33, 9, 62, 119, 70, 67], ⟨127, true, (42967/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [75, 3, 102, 104, 55, 131, 130], ⟨27, true, (16657/125000)⟩⟩]
def state13 : List Endpoint := [⟨27, true, (16657/125000)⟩, ⟨127, true, (42967/200000)⟩, ⟨579, true, (60431/500000)⟩, ⟨17, true, (33419/200000)⟩, ⟨167, true, (8271/62500)⟩, ⟨456, true, (201843/1000000)⟩, ⟨16, true, (6917/50000)⟩, ⟨246, false, (357081/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨27, true, (16657/125000)⟩, ⟨127, true, (42967/200000)⟩, ⟨579, true, (60431/500000)⟩, ⟨17, true, (33419/200000)⟩, ⟨167, true, (8271/62500)⟩, ⟨456, true, (201843/1000000)⟩, ⟨16, true, (6917/50000)⟩, ⟨246, false, (357081/1000000)⟩, ⟨378, true, (83641/500000)⟩, ⟨368, true, (14387/125000)⟩, ⟨127, false, (7357/15625)⟩, ⟨469, false, (78123/125000)⟩, ⟨269, true, (69891/500000)⟩, ⟨689, true, (68471/200000)⟩, ⟨678, true, (127253/1000000)⟩, ⟨268, true, (5693/50000)⟩, ⟨69, false, (220997/500000)⟩, ⟨68, false, (297047/1000000)⟩, ⟨56, false, (213709/500000)⟩, ⟨236, true, (61559/500000)⟩, ⟨179, true, (22547/200000)⟩, ⟨689, false, (243531/500000)⟩, ⟨169, true, (76433/500000)⟩, ⟨168, false, (388807/1000000)⟩, ⟨69, true, (237947/1000000)⟩, ⟨36, true, (53957/500000)⟩, ⟨478, true, (8959/62500)⟩, ⟨679, true, (54087/500000)⟩, ⟨468, true, (154819/1000000)⟩, ⟨589, true, (33747/250000)⟩, ⟨59, true, (17171/125000)⟩, ⟨247, true, (312647/1000000)⟩, ⟨568, false, (100277/200000)⟩, ⟨56, true, (28211/100000)⟩, ⟨67, true, (9611/100000)⟩, ⟨168, true, (76023/500000)⟩, ⟨578, true, (41831/200000)⟩, ⟨369, true, (135453/1000000)⟩, ⟨467, true, (126647/1000000)⟩, ⟨356, true, (190777/1000000)⟩, ⟨129, true, (53249/500000)⟩, ⟨248, true, (120547/1000000)⟩, ⟨38, true, (53249/500000)⟩, ⟨126, true, (144669/1000000)⟩, ⟨678, false, (55329/200000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (12171602849/31500500000)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52071846119/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 37, 38, 40, 47, 52, 53, 59, 60, 61, 63, 64, 66, 69, 70, 71, 72, 74, 75, 78, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 122, 125, 126, 128, 129, 131, 132, 133, 134] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [45, 65, 36, 68, 39, 73, 9], ⟨367, true, (53321/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [22, 65, 28, 15, 84, 17], ⟨67, false, (11939/50000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, true⟩, [23, 66, 29, 16, 19, 59], ⟨78, false, (57119/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,4, true⟩, [24, 67, 30, 17, 10, 44, 56], ⟨247, false, (13897/25000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [25, 68, 31, 18, 53, 52], ⟨278, false, (2353/4000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [26, 69, 32, 19, 17, 82], ⟨279, true, (180823/1000000)⟩⟩, ⟨.polynomial 73, [5, 72], ⟨35, true, (176623/250000)⟩⟩, ⟨.polynomial 0, [73, 21], ⟨58, true, (727103/1000000)⟩⟩]
def state14 : List Endpoint := [⟨58, true, (727103/1000000)⟩, ⟨35, true, (176623/250000)⟩, ⟨279, true, (180823/1000000)⟩, ⟨278, false, (2353/4000)⟩, ⟨247, false, (13897/25000)⟩, ⟨78, false, (57119/100000)⟩, ⟨67, false, (11939/50000)⟩, ⟨367, true, (53321/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 74, [42, 35], ⟨89, true, (355567/500000)⟩⟩, ⟨.polynomial 75, [87, 13], ⟨124, true, (366093/500000)⟩⟩, ⟨.polynomial 76, [88, 37], ⟨249, true, (88503/125000)⟩⟩, ⟨.polynomial 77, [89, 38], ⟨289, true, (88503/125000)⟩⟩, ⟨.polynomial 78, [12, 97, 91], ⟨25, true, (39907/125000)⟩⟩, ⟨.polynomial 79, [38, 37, 50], ⟨39, true, (240657/500000)⟩⟩, ⟨.polynomial 80, [100, 97, 42], ⟨48, true, (340819/1000000)⟩⟩, ⟨.polynomial 81, [21, 98, 50], ⟨18, true, (191693/500000)⟩⟩]
def state15 : List Endpoint := [⟨18, true, (191693/500000)⟩, ⟨48, true, (340819/1000000)⟩, ⟨39, true, (240657/500000)⟩, ⟨25, true, (39907/125000)⟩, ⟨289, true, (88503/125000)⟩, ⟨249, true, (88503/125000)⟩, ⟨124, true, (366093/500000)⟩, ⟨89, true, (355567/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 82, [73, 99, 29], ⟨69, false, (22057/50000)⟩⟩, ⟨.polynomial 83, [36, 60, 90], ⟨123, true, (360787/1000000)⟩⟩, ⟨.polynomial 84, [37, 96, 17], ⟨237, true, (8069/25000)⟩⟩, ⟨.polynomial 85, [38, 31, 56], ⟨239, true, (398353/1000000)⟩⟩, ⟨.polynomial 3, [101, 100, 25], ⟨245, true, (387843/1000000)⟩⟩, ⟨.polynomial 86, [100, 22, 89], ⟨125, true, (80167/200000)⟩⟩, ⟨.polynomial 87, [65, 37, 57], ⟨128, true, (16423/40000)⟩⟩, ⟨.polynomial 88, [31, 95, 87], ⟨389, true, (176641/500000)⟩⟩]
def state16 : List Endpoint := [⟨389, true, (176641/500000)⟩, ⟨128, true, (16423/40000)⟩, ⟨125, true, (80167/200000)⟩, ⟨245, true, (387843/1000000)⟩, ⟨239, true, (398353/1000000)⟩, ⟨237, true, (8069/25000)⟩, ⟨123, true, (360787/1000000)⟩, ⟨69, false, (22057/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [93, 62, 28], ⟨146, true, (351983/1000000)⟩⟩, ⟨.polynomial 90, [94, 51, 90], ⟨148, true, (5146/15625)⟩⟩, ⟨.polynomial 91, [94, 92, 30], ⟨156, true, (4974/15625)⟩⟩, ⟨.polynomial 92, [93, 29, 54], ⟨569, true, (80509/250000)⟩⟩, ⟨.polynomial 93, [93, 48, 92], ⟨189, true, (59747/200000)⟩⟩, ⟨.polynomial 4, [119, 21, 16, 71, 92], ⟨28, true, (115939/1000000)⟩⟩, ⟨.polynomial 5, [23, 113, 72, 63, 89], ⟨36, true, (109239/1000000)⟩⟩, ⟨.polynomial 94, [23, 115, 61, 15, 88], ⟨15, true, (68617/500000)⟩⟩]
def state17 : List Endpoint := [⟨15, true, (68617/500000)⟩, ⟨36, true, (109239/1000000)⟩, ⟨28, true, (115939/1000000)⟩, ⟨189, true, (59747/200000)⟩, ⟨569, true, (80509/250000)⟩, ⟨156, true, (4974/15625)⟩, ⟨148, true, (5146/15625)⟩, ⟨146, true, (351983/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 7, [121, 72, 120, 21, 86], ⟨29, true, (3407/31250)⟩⟩, ⟨.polynomial 95, [15, 74, 115, 23, 83], ⟨234, true, (4263/31250)⟩⟩, ⟨.polynomial 96, [24, 112, 115, 35, 30], ⟨126, true, (79219/500000)⟩⟩, ⟨.polynomial 11, [1, 9, 25, 110, 82], ⟨248, true, (64473/500000)⟩⟩, ⟨.polynomial 14, [29, 102, 121, 75, 54], ⟨357, true, (6101/31250)⟩⟩, ⟨.polynomial 97, [115, 50, 52, 64, 81], ⟨269, true, (159611/1000000)⟩⟩, ⟨.polynomial 98, [123, 42, 41, 104, 36], ⟨157, true, (58311/500000)⟩⟩, ⟨.polynomial 99, [70, 59, 33, 108, 49], ⟨479, true, (27643/250000)⟩⟩]
def state18 : List Endpoint := [⟨479, true, (27643/250000)⟩, ⟨157, true, (58311/500000)⟩, ⟨269, true, (159611/1000000)⟩, ⟨357, true, (6101/31250)⟩, ⟨248, true, (64473/500000)⟩, ⟨126, true, (79219/500000)⟩, ⟨234, true, (4263/31250)⟩, ⟨29, true, (3407/31250)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨479, true, (27643/250000)⟩, ⟨157, true, (58311/500000)⟩, ⟨269, true, (159611/1000000)⟩, ⟨357, true, (6101/31250)⟩, ⟨248, true, (64473/500000)⟩, ⟨126, true, (79219/500000)⟩, ⟨234, true, (4263/31250)⟩, ⟨29, true, (3407/31250)⟩, ⟨15, true, (68617/500000)⟩, ⟨36, true, (109239/1000000)⟩, ⟨28, true, (115939/1000000)⟩, ⟨189, true, (59747/200000)⟩, ⟨569, true, (80509/250000)⟩, ⟨156, true, (4974/15625)⟩, ⟨148, true, (5146/15625)⟩, ⟨146, true, (351983/1000000)⟩, ⟨389, true, (176641/500000)⟩, ⟨128, true, (16423/40000)⟩, ⟨125, true, (80167/200000)⟩, ⟨245, true, (387843/1000000)⟩, ⟨239, true, (398353/1000000)⟩, ⟨237, true, (8069/25000)⟩, ⟨69, false, (22057/50000)⟩, ⟨18, true, (191693/500000)⟩, ⟨48, true, (340819/1000000)⟩, ⟨39, true, (240657/500000)⟩, ⟨25, true, (39907/125000)⟩, ⟨289, true, (88503/125000)⟩, ⟨249, true, (88503/125000)⟩, ⟨124, true, (366093/500000)⟩, ⟨89, true, (355567/500000)⟩, ⟨58, true, (727103/1000000)⟩, ⟨35, true, (176623/250000)⟩, ⟨278, false, (2353/4000)⟩, ⟨78, false, (57119/100000)⟩, ⟨579, true, (60431/500000)⟩, ⟨17, true, (33419/200000)⟩, ⟨167, true, (8271/62500)⟩, ⟨378, true, (83641/500000)⟩, ⟨368, true, (14387/125000)⟩, ⟨469, false, (78123/125000)⟩, ⟨689, true, (68471/200000)⟩, ⟨678, true, (127253/1000000)⟩, ⟨56, false, (213709/500000)⟩, ⟨179, true, (22547/200000)⟩, ⟨689, false, (243531/500000)⟩, ⟨169, true, (76433/500000)⟩, ⟨168, false, (388807/1000000)⟩, ⟨478, true, (8959/62500)⟩, ⟨679, true, (54087/500000)⟩, ⟨589, true, (33747/250000)⟩, ⟨247, true, (312647/1000000)⟩, ⟨568, false, (100277/200000)⟩, ⟨56, true, (28211/100000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52071846119/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 42, 43, 44, 48, 49, 51, 53, 54, 58, 60, 61, 62, 63, 66, 67, 69, 71, 72, 73, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 16, [10, 16, 30, 87, 57], ⟨38, true, (24437/200000)⟩⟩, ⟨.polynomial 17, [11, 42, 89, 28, 65], ⟨268, true, (120409/1000000)⟩⟩, ⟨.polynomial 100, [33, 43, 90, 52, 66], ⟨568, true, (149163/500000)⟩⟩, ⟨.polynomial 101, [90, 14, 20, 19, 60], ⟨138, true, (3081/15625)⟩⟩, ⟨.polynomial 20, [11, 15, 93, 31, 68], ⟨129, true, (112283/1000000)⟩⟩, ⟨.polynomial 102, [30, 16, 94, 21, 69], ⟨139, true, (20153/100000)⟩⟩, ⟨.polynomial 24, [34, 80, 1, 82, 64], ⟨149, true, (50657/500000)⟩⟩, ⟨.polynomial 103, [9, 78, 34, 56, 52], ⟨279, true, (46931/250000)⟩⟩]
def state19 : List Endpoint := [⟨279, true, (46931/250000)⟩, ⟨149, true, (50657/500000)⟩, ⟨139, true, (20153/100000)⟩, ⟨129, true, (112283/1000000)⟩, ⟨138, true, (3081/15625)⟩, ⟨568, true, (149163/500000)⟩, ⟨268, true, (120409/1000000)⟩, ⟨38, true, (24437/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 104, [87, 39, 47, 16, 4, 61, 78], ⟨168, true, (31727/200000)⟩⟩, ⟨.polynomial 105, [92, 39, 58, 19, 1, 97, 43], ⟨269, true, (168307/1000000)⟩⟩, ⟨.polynomial 28, [90, 98, 23, 9, 89, 41, 75], ⟨356, true, (207061/1000000)⟩⟩, ⟨.polynomial 29, [55, 17, 89, 40, 5, 62, 71], ⟨137, true, (2089/12500)⟩⟩, ⟨.polynomial 106, [3, 38, 100, 30, 35, 97, 71], ⟨16, true, (74757/500000)⟩⟩, ⟨.polynomial 35, [99, 1, 96, 95, 64, 92, 76], ⟨467, true, (137307/1000000)⟩⟩, ⟨.polynomial 36, [25, 23, 44, 93, 103, 53, 79], ⟨369, true, (18173/125000)⟩⟩, ⟨.polynomial 107, [32, 93, 26, 36, 10, 53, 72], ⟨137, true, (174999/1000000)⟩⟩]
def state20 : List Endpoint := [⟨137, true, (174999/1000000)⟩, ⟨369, true, (18173/125000)⟩, ⟨467, true, (137307/1000000)⟩, ⟨16, true, (74757/500000)⟩, ⟨137, true, (2089/12500)⟩, ⟨356, true, (207061/1000000)⟩, ⟨269, true, (168307/1000000)⟩, ⟨168, true, (31727/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 38, [42, 94, 100, 41, 106, 36, 71], ⟨27, true, (37019/250000)⟩⟩, ⟨.polynomial 108, [70, 95, 90, 42, 107, 2, 72], ⟨67, true, (22449/200000)⟩⟩, ⟨.polynomial 109, [105, 18, 34, 69, 38, 66, 75], ⟨347, true, (12681/62500)⟩⟩, ⟨.polynomial 41, [107, 54, 60, 109, 49, 92, 41], ⟨578, true, (247573/1000000)⟩⟩, ⟨.polynomial 110, [101, 25, 24, 99, 107, 35, 67], ⟨234, true, (38233/250000)⟩⟩, ⟨.polynomial 42, [108, 67, 37, 26, 48, 100, 83], ⟨168, true, (180661/1000000)⟩⟩, ⟨.polynomial 46, [51, 71, 97, 12, 73, 68, 62], ⟨127, true, (57061/250000)⟩⟩, ⟨.polynomial 48, [76, 94, 111, 58, 54, 72, 75], ⟨79, true, (115809/500000)⟩⟩]
def state21 : List Endpoint := [⟨79, true, (115809/500000)⟩, ⟨127, true, (57061/250000)⟩, ⟨168, true, (180661/1000000)⟩, ⟨234, true, (38233/250000)⟩, ⟨578, true, (247573/1000000)⟩, ⟨347, true, (12681/62500)⟩, ⟨67, true, (22449/200000)⟩, ⟨27, true, (37019/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 49, [7, 114, 108], ⟨25, true, (83519/250000)⟩⟩, ⟨.polynomial 54, [115, 7, 98], ⟨56, true, (59649/200000)⟩⟩, ⟨.polynomial 55, [0, 92, 114], ⟨568, false, (1941/4000)⟩⟩, ⟨.polynomial 56, [117, 93, 7], ⟨78, false, (267961/500000)⟩⟩, ⟨.polynomial 57, [15, 116, 6], ⟨18, true, (16927/40000)⟩⟩, ⟨.polynomial 58, [11, 117, 71], ⟨78, true, (166249/500000)⟩⟩, ⟨.polynomial 111, [91, 7, 105], ⟨247, false, (555251/1000000)⟩⟩, ⟨.polynomial 61, [117, 114, 17], ⟨247, true, (323307/1000000)⟩⟩]
def state22 : List Endpoint := [⟨247, true, (323307/1000000)⟩, ⟨247, false, (555251/1000000)⟩, ⟨78, true, (166249/500000)⟩, ⟨18, true, (16927/40000)⟩, ⟨78, false, (267961/500000)⟩, ⟨568, false, (1941/4000)⟩, ⟨56, true, (59649/200000)⟩, ⟨25, true, (83519/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨247, true, (323307/1000000)⟩, ⟨247, false, (555251/1000000)⟩, ⟨78, true, (166249/500000)⟩, ⟨18, true, (16927/40000)⟩, ⟨78, false, (267961/500000)⟩, ⟨568, false, (1941/4000)⟩, ⟨56, true, (59649/200000)⟩, ⟨25, true, (83519/250000)⟩, ⟨79, true, (115809/500000)⟩, ⟨127, true, (57061/250000)⟩, ⟨168, true, (180661/1000000)⟩, ⟨234, true, (38233/250000)⟩, ⟨578, true, (247573/1000000)⟩, ⟨347, true, (12681/62500)⟩, ⟨67, true, (22449/200000)⟩, ⟨137, true, (174999/1000000)⟩, ⟨369, true, (18173/125000)⟩, ⟨467, true, (137307/1000000)⟩, ⟨16, true, (74757/500000)⟩, ⟨356, true, (207061/1000000)⟩, ⟨269, true, (168307/1000000)⟩, ⟨279, true, (46931/250000)⟩, ⟨149, true, (50657/500000)⟩, ⟨129, true, (112283/1000000)⟩, ⟨568, true, (149163/500000)⟩, ⟨268, true, (120409/1000000)⟩, ⟨38, true, (24437/200000)⟩, ⟨479, true, (27643/250000)⟩, ⟨157, true, (58311/500000)⟩, ⟨357, true, (6101/31250)⟩, ⟨248, true, (64473/500000)⟩, ⟨126, true, (79219/500000)⟩, ⟨36, true, (109239/1000000)⟩, ⟨28, true, (115939/1000000)⟩, ⟨189, true, (59747/200000)⟩, ⟨569, true, (80509/250000)⟩, ⟨148, true, (5146/15625)⟩, ⟨389, true, (176641/500000)⟩, ⟨245, true, (387843/1000000)⟩, ⟨237, true, (8069/25000)⟩, ⟨48, true, (340819/1000000)⟩, ⟨289, true, (88503/125000)⟩, ⟨249, true, (88503/125000)⟩, ⟨124, true, (366093/500000)⟩, ⟨89, true, (355567/500000)⟩, ⟨35, true, (176623/250000)⟩, ⟨278, false, (2353/4000)⟩, ⟨579, true, (60431/500000)⟩, ⟨17, true, (33419/200000)⟩, ⟨167, true, (8271/62500)⟩, ⟨378, true, (83641/500000)⟩, ⟨678, true, (127253/1000000)⟩, ⟨56, false, (213709/500000)⟩, ⟨179, true, (22547/200000)⟩, ⟨689, false, (243531/500000)⟩, ⟨679, true, (54087/500000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 24, 25, 27, 29, 30, 31, 32, 33, 35, 36, 37, 41, 42, 43, 44, 46, 48, 51, 53, 56, 59, 60, 61, 62, 64, 65, 67, 68, 69, 70, 74, 75, 76, 77, 81, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 112, [86, 61, 20], ⟨469, false, (153797/250000)⟩⟩, ⟨.polynomial 63, [84, 26, 52], ⟨278, true, (170331/500000)⟩⟩, ⟨.polynomial 64, [31, 81, 49], ⟨359, true, (204547/500000)⟩⟩, ⟨.polynomial 68, [20, 30, 58], ⟨469, true, (356053/1000000)⟩⟩, ⟨.polynomial 113, [32, 78, 53], ⟨156, true, (170979/500000)⟩⟩, ⟨.polynomial 69, [33, 17, 78], ⟨158, true, (91439/200000)⟩⟩, ⟨.polynomial 70, [41, 58], ⟨59, true, (93743/500000)⟩⟩, ⟨.polynomial 114, [42, 61], ⟨589, true, (16871/100000)⟩⟩]
def state23 : List Endpoint := [⟨589, true, (16871/100000)⟩, ⟨59, true, (93743/500000)⟩, ⟨158, true, (91439/200000)⟩, ⟨156, true, (170979/500000)⟩, ⟨469, true, (356053/1000000)⟩, ⟨359, true, (204547/500000)⟩, ⟨278, true, (170331/500000)⟩, ⟨469, false, (153797/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [78, 88, 26, 40, 48, 89, 44], ⟨468, true, (167039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [79, 89, 27, 41, 11, 59, 82], ⟨678, true, (5743/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [80, 90, 28, 42, 18, 89, 63], ⟨679, true, (115799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [81, 91, 29, 43, 55, 48, 45], ⟨689, true, (369203/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [64, 86, 26, 102, 57, 31], ⟨357, true, (7951/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [65, 87, 27, 103, 53, 91, 4], ⟨478, true, (163031/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [66, 88, 28, 104, 102, 19], ⟨678, false, (31731/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [82, 39, 103, 21, 60, 41], ⟨36, true, (116537/1000000)⟩⟩]
def state24 : List Endpoint := [⟨36, true, (116537/1000000)⟩, ⟨678, false, (31731/125000)⟩, ⟨478, true, (163031/1000000)⟩, ⟨357, true, (7951/40000)⟩, ⟨689, true, (369203/1000000)⟩, ⟨679, true, (115799/1000000)⟩, ⟨678, true, (5743/40000)⟩, ⟨468, true, (167039/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [83, 40, 104, 22, 9, 60], ⟨69, true, (26187/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [84, 41, 105, 23, 83, 11], ⟨168, false, (368363/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [85, 42, 106, 24, 107, 93, 52], ⟨169, true, (32601/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [86, 43, 107, 25, 84, 11], ⟨689, false, (467349/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [87, 32, 22, 110, 109, 95, 54], ⟨179, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [25, 11, 109, 35, 116, 60, 108], ⟨236, true, (13287/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [87, 10, 5, 110, 89, 15], ⟨56, false, (197199/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,8, true⟩, [88, 11, 6, 111, 88], ⟨68, false, (122711/500000)⟩⟩]
def state25 : List Endpoint := [⟨68, false, (122711/500000)⟩, ⟨56, false, (197199/500000)⟩, ⟨236, true, (13287/100000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨689, false, (467349/1000000)⟩, ⟨169, true, (32601/200000)⟩, ⟨168, false, (368363/1000000)⟩, ⟨69, true, (26187/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [89, 12, 7, 112, 89], ⟨69, false, (103573/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [90, 13, 8, 113, 58, 66], ⟨268, true, (123961/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [90, 106, 57, 4, 24, 76, 99], ⟨678, true, (14573/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [91, 107, 58, 5, 68, 64, 61], ⟨689, true, (369503/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [90, 104, 37, 28, 70, 50], ⟨479, true, (22499/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [30, 46, 112, 115, 72, 38], ⟨126, true, (5027/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [91, 26, 50, 116, 117, 111, 67], ⟨368, true, (120617/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [92, 27, 51, 117, 93, 53], ⟨146, false, (302219/500000)⟩⟩]
def state26 : List Endpoint := [⟨146, false, (302219/500000)⟩, ⟨368, true, (120617/1000000)⟩, ⟨126, true, (5027/31250)⟩, ⟨479, true, (22499/200000)⟩, ⟨689, true, (369503/1000000)⟩, ⟨678, true, (14573/100000)⟩, ⟨268, true, (123961/1000000)⟩, ⟨69, false, (103573/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨146, false, (302219/500000)⟩, ⟨368, true, (120617/1000000)⟩, ⟨126, true, (5027/31250)⟩, ⟨479, true, (22499/200000)⟩, ⟨689, true, (369503/1000000)⟩, ⟨678, true, (14573/100000)⟩, ⟨268, true, (123961/1000000)⟩, ⟨69, false, (103573/250000)⟩, ⟨68, false, (122711/500000)⟩, ⟨56, false, (197199/500000)⟩, ⟨236, true, (13287/100000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨689, false, (467349/1000000)⟩, ⟨169, true, (32601/200000)⟩, ⟨168, false, (368363/1000000)⟩, ⟨69, true, (26187/100000)⟩, ⟨36, true, (116537/1000000)⟩, ⟨678, false, (31731/125000)⟩, ⟨478, true, (163031/1000000)⟩, ⟨357, true, (7951/40000)⟩, ⟨679, true, (115799/1000000)⟩, ⟨468, true, (167039/1000000)⟩, ⟨59, true, (93743/500000)⟩, ⟨156, true, (170979/500000)⟩, ⟨359, true, (204547/500000)⟩, ⟨469, false, (153797/250000)⟩, ⟨247, true, (323307/1000000)⟩, ⟨247, false, (555251/1000000)⟩, ⟨18, true, (16927/40000)⟩, ⟨568, false, (1941/4000)⟩, ⟨56, true, (59649/200000)⟩, ⟨25, true, (83519/250000)⟩, ⟨79, true, (115809/500000)⟩, ⟨168, true, (180661/1000000)⟩, ⟨234, true, (38233/250000)⟩, ⟨578, true, (247573/1000000)⟩, ⟨347, true, (12681/62500)⟩, ⟨67, true, (22449/200000)⟩, ⟨137, true, (174999/1000000)⟩, ⟨369, true, (18173/125000)⟩, ⟨467, true, (137307/1000000)⟩, ⟨356, true, (207061/1000000)⟩, ⟨269, true, (168307/1000000)⟩, ⟨279, true, (46931/250000)⟩, ⟨129, true, (112283/1000000)⟩, ⟨38, true, (24437/200000)⟩, ⟨157, true, (58311/500000)⟩, ⟨248, true, (64473/500000)⟩, ⟨569, true, (80509/250000)⟩, ⟨389, true, (176641/500000)⟩, ⟨245, true, (387843/1000000)⟩, ⟨124, true, (366093/500000)⟩, ⟨278, false, (2353/4000)⟩, ⟨17, true, (33419/200000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 27, 29, 31, 32, 33, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 55, 58, 60, 62, 67, 69, 70, 75, 78, 80, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [59, 3, 43, 26, 85, 79, 49], ⟨378, true, (11813/62500)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [53, 6, 7, 82, 92, 54, 29], ⟨16, true, (160813/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,4, true⟩, [54, 7, 8, 83, 29, 49], ⟨246, false, (38691/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [60, 7, 45, 9, 60], ⟨268, false, (67737/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [61, 8, 46, 10, 54, 80, 79], ⟨456, true, (13581/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [61, 79, 43, 41, 29, 80, 78], ⟨579, true, (126539/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [61, 0, 83, 25, 84, 29, 19], ⟨167, true, (35557/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 0, 47, 81, 82, 80, 55], ⟨579, true, (128239/1000000)⟩⟩]
def state27 : List Endpoint := [⟨579, true, (128239/1000000)⟩, ⟨167, true, (35557/250000)⟩, ⟨579, true, (126539/1000000)⟩, ⟨456, true, (13581/62500)⟩, ⟨268, false, (67737/200000)⟩, ⟨246, false, (38691/125000)⟩, ⟨16, true, (160813/1000000)⟩, ⟨378, true, (11813/62500)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [33, 28, 11, 48, 59, 10, 52], ⟨127, true, (237853/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [63, 80, 44, 55, 50, 87, 10], ⟨367, true, (54961/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [22, 80, 30, 15, 8, 38, 97], ⟨17, true, (11769/62500)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [23, 81, 31, 16, 97, 18], ⟨67, false, (41231/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, true⟩, [24, 82, 32, 17, 20, 75], ⟨78, false, (266869/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,4, true⟩, [25, 83, 33, 18, 10, 60, 72], ⟨247, false, (102909/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [26, 84, 34, 19, 10, 71], ⟨278, false, (552297/1000000)⟩⟩, ⟨.polynomial 73, [5, 87], ⟨35, true, (177443/250000)⟩⟩]
def state28 : List Endpoint := [⟨35, true, (177443/250000)⟩, ⟨278, false, (552297/1000000)⟩, ⟨247, false, (102909/200000)⟩, ⟨78, false, (266869/500000)⟩, ⟨67, false, (41231/200000)⟩, ⟨17, true, (11769/62500)⟩, ⟨367, true, (54961/500000)⟩, ⟨127, true, (237853/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 0, [88, 21], ⟨58, true, (37279/50000)⟩⟩, ⟨.polynomial 74, [54, 37], ⟨89, true, (367447/500000)⟩⟩, ⟨.polynomial 75, [99, 11], ⟨124, true, (371039/500000)⟩⟩, ⟨.polynomial 76, [100, 39], ⟨249, true, (715649/1000000)⟩⟩, ⟨.polynomial 77, [101, 40], ⟨289, true, (715649/1000000)⟩⟩, ⟨.polynomial 79, [37, 36, 60], ⟨39, true, (523791/1000000)⟩⟩, ⟨.polynomial 80, [111, 108, 43], ⟨48, true, (353039/1000000)⟩⟩, ⟨.polynomial 81, [21, 109, 56], ⟨18, true, (217237/500000)⟩⟩]
def state29 : List Endpoint := [⟨18, true, (217237/500000)⟩, ⟨48, true, (353039/1000000)⟩, ⟨39, true, (523791/1000000)⟩, ⟨289, true, (715649/1000000)⟩, ⟨249, true, (715649/1000000)⟩, ⟨124, true, (371039/500000)⟩, ⟨89, true, (367447/500000)⟩, ⟨58, true, (37279/50000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 82, [87, 110, 28], ⟨69, false, (51749/125000)⟩⟩, ⟨.polynomial 84, [35, 106, 15], ⟨237, true, (20987/62500)⟩⟩, ⟨.polynomial 85, [36, 68, 65], ⟨239, true, (446561/1000000)⟩⟩, ⟨.polynomial 3, [111, 110, 22], ⟨245, true, (12603/31250)⟩⟩, ⟨.polynomial 87, [30, 34, 61], ⟨128, true, (232743/500000)⟩⟩, ⟨.polynomial 115, [48, 106, 21], ⟨359, true, (210007/500000)⟩⟩, ⟨.polynomial 88, [29, 107, 100], ⟨389, true, (11719/31250)⟩⟩, ⟨.polynomial 89, [105, 71, 24], ⟨146, true, (74507/200000)⟩⟩]
def state30 : List Endpoint := [⟨146, true, (74507/200000)⟩, ⟨389, true, (11719/31250)⟩, ⟨359, true, (210007/500000)⟩, ⟨128, true, (232743/500000)⟩, ⟨245, true, (12603/31250)⟩, ⟨239, true, (446561/1000000)⟩, ⟨237, true, (20987/62500)⟩, ⟨69, false, (51749/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨146, true, (74507/200000)⟩, ⟨389, true, (11719/31250)⟩, ⟨359, true, (210007/500000)⟩, ⟨128, true, (232743/500000)⟩, ⟨245, true, (12603/31250)⟩, ⟨239, true, (446561/1000000)⟩, ⟨237, true, (20987/62500)⟩, ⟨69, false, (51749/125000)⟩, ⟨18, true, (217237/500000)⟩, ⟨48, true, (353039/1000000)⟩, ⟨39, true, (523791/1000000)⟩, ⟨289, true, (715649/1000000)⟩, ⟨249, true, (715649/1000000)⟩, ⟨124, true, (371039/500000)⟩, ⟨89, true, (367447/500000)⟩, ⟨58, true, (37279/50000)⟩, ⟨35, true, (177443/250000)⟩, ⟨278, false, (552297/1000000)⟩, ⟨247, false, (102909/200000)⟩, ⟨78, false, (266869/500000)⟩, ⟨67, false, (41231/200000)⟩, ⟨17, true, (11769/62500)⟩, ⟨127, true, (237853/1000000)⟩, ⟨579, true, (128239/1000000)⟩, ⟨167, true, (35557/250000)⟩, ⟨378, true, (11813/62500)⟩, ⟨368, true, (120617/1000000)⟩, ⟨689, true, (369503/1000000)⟩, ⟨678, true, (14573/100000)⟩, ⟨268, true, (123961/1000000)⟩, ⟨56, false, (197199/500000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨689, false, (467349/1000000)⟩, ⟨169, true, (32601/200000)⟩, ⟨168, false, (368363/1000000)⟩, ⟨678, false, (31731/125000)⟩, ⟨478, true, (163031/1000000)⟩, ⟨679, true, (115799/1000000)⟩, ⟨59, true, (93743/500000)⟩, ⟨469, false, (153797/250000)⟩, ⟨247, true, (323307/1000000)⟩, ⟨568, false, (1941/4000)⟩, ⟨56, true, (59649/200000)⟩, ⟨25, true, (83519/250000)⟩, ⟨79, true, (115809/500000)⟩, ⟨168, true, (180661/1000000)⟩, ⟨234, true, (38233/250000)⟩, ⟨467, true, (137307/1000000)⟩, ⟨129, true, (112283/1000000)⟩, ⟨38, true, (24437/200000)⟩, ⟨157, true, (58311/500000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 31, 33, 36, 37, 38, 41, 43, 44, 45, 46, 49, 50, 52, 54, 57, 58, 61, 62, 63, 64, 65, 66, 72, 76, 77, 78, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 90, [71, 36, 68], ⟨148, true, (349031/1000000)⟩⟩, ⟨.polynomial 91, [51, 70, 25], ⟨156, true, (7037/20000)⟩⟩, ⟨.polynomial 92, [71, 25, 39], ⟨569, true, (168519/500000)⟩⟩, ⟨.polynomial 93, [71, 34, 70], ⟨189, true, (300829/1000000)⟩⟩, ⟨.polynomial 4, [94, 19, 47, 53, 70], ⟨28, true, (1571/12500)⟩⟩, ⟨.polynomial 94, [20, 89, 43, 13, 65], ⟨15, true, (34409/200000)⟩⟩, ⟨.polynomial 7, [95, 54, 94, 18, 63], ⟨29, true, (55837/500000)⟩⟩, ⟨.polynomial 96, [20, 85, 88, 29, 25], ⟨126, true, (88557/500000)⟩⟩]
def state31 : List Endpoint := [⟨126, true, (88557/500000)⟩, ⟨29, true, (55837/500000)⟩, ⟨15, true, (34409/200000)⟩, ⟨28, true, (1571/12500)⟩, ⟨189, true, (300829/1000000)⟩, ⟨569, true, (168519/500000)⟩, ⟨156, true, (7037/20000)⟩, ⟨148, true, (349031/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 11, [54, 7, 21, 84, 61], ⟨248, true, (139637/1000000)⟩⟩, ⟨.polynomial 116, [51, 54, 92, 7, 50], ⟨16, true, (178471/1000000)⟩⟩, ⟨.polynomial 117, [52, 37, 93, 7, 51], ⟨69, true, (291699/1000000)⟩⟩, ⟨.polynomial 117, [53, 38, 94, 8, 18], ⟨568, true, (341907/1000000)⟩⟩, ⟨.polynomial 97, [90, 39, 41, 49, 47], ⟨269, true, (191919/1000000)⟩⟩, ⟨.polynomial 118, [88, 40, 39, 46, 47], ⟨369, true, (73331/500000)⟩⟩, ⟨.polynomial 98, [99, 38, 35, 83, 34], ⟨157, true, (37277/250000)⟩⟩, ⟨.polynomial 119, [100, 52, 59, 84, 35], ⟨579, true, (6269/40000)⟩⟩]
def state32 : List Endpoint := [⟨579, true, (6269/40000)⟩, ⟨157, true, (37277/250000)⟩, ⟨369, true, (73331/500000)⟩, ⟨269, true, (191919/1000000)⟩, ⟨568, true, (341907/1000000)⟩, ⟨69, true, (291699/1000000)⟩, ⟨16, true, (178471/1000000)⟩, ⟨248, true, (139637/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 120, [63, 83, 52, 53, 51], ⟨479, true, (62337/500000)⟩⟩, ⟨.polynomial 16, [12, 18, 31, 99, 71], ⟨38, true, (131747/1000000)⟩⟩, ⟨.polynomial 17, [13, 45, 101, 29, 78], ⟨268, true, (32229/250000)⟩⟩, ⟨.polynomial 121, [1, 92, 34, 95, 82], ⟨358, true, (27089/250000)⟩⟩, ⟨.polynomial 20, [13, 16, 104, 31, 80], ⟨129, true, (57131/500000)⟩⟩, ⟨.polynomial 103, [8, 88, 32, 58, 53], ⟨279, true, (215513/1000000)⟩⟩, ⟨.polynomial 122, [8, 18, 23, 55, 54], ⟨139, true, (112601/500000)⟩⟩, ⟨.polynomial 123, [105, 12, 24, 110, 28, 106, 77], ⟨36, true, (59061/500000)⟩⟩]
def state33 : List Endpoint := [⟨36, true, (59061/500000)⟩, ⟨139, true, (112601/500000)⟩, ⟨279, true, (215513/1000000)⟩, ⟨129, true, (57131/500000)⟩, ⟨358, true, (27089/250000)⟩, ⟨268, true, (32229/250000)⟩, ⟨38, true, (131747/1000000)⟩, ⟨479, true, (62337/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 105, [102, 38, 61, 19, 2, 107, 43], ⟨269, true, (48217/250000)⟩⟩, ⟨.polynomial 124, [22, 7, 11, 40, 27, 108, 85], ⟨356, true, (109991/500000)⟩⟩, ⟨.polynomial 29, [57, 72, 100, 39, 3, 66, 82], ⟨137, true, (90921/500000)⟩⟩, ⟨.polynomial 35, [108, 0, 105, 104, 67, 102, 86], ⟨467, true, (140883/1000000)⟩⟩, ⟨.polynomial 36, [24, 4, 42, 103, 112, 54, 89], ⟨369, true, (152853/1000000)⟩⟩, ⟨.polynomial 107, [32, 103, 25, 35, 8, 54, 83], ⟨137, true, (189279/1000000)⟩⟩, ⟨.polynomial 38, [73, 104, 109, 40, 115, 35, 82], ⟨27, true, (161107/1000000)⟩⟩, ⟨.polynomial 108, [73, 105, 100, 41, 116, 2, 83], ⟨67, true, (60203/500000)⟩⟩]
def state34 : List Endpoint := [⟨67, true, (60203/500000)⟩, ⟨27, true, (161107/1000000)⟩, ⟨137, true, (189279/1000000)⟩, ⟨369, true, (152853/1000000)⟩, ⟨467, true, (140883/1000000)⟩, ⟨137, true, (90921/500000)⟩, ⟨356, true, (109991/500000)⟩, ⟨269, true, (48217/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨67, true, (60203/500000)⟩, ⟨27, true, (161107/1000000)⟩, ⟨137, true, (189279/1000000)⟩, ⟨369, true, (152853/1000000)⟩, ⟨467, true, (140883/1000000)⟩, ⟨356, true, (109991/500000)⟩, ⟨269, true, (48217/250000)⟩, ⟨36, true, (59061/500000)⟩, ⟨279, true, (215513/1000000)⟩, ⟨129, true, (57131/500000)⟩, ⟨358, true, (27089/250000)⟩, ⟨268, true, (32229/250000)⟩, ⟨38, true, (131747/1000000)⟩, ⟨479, true, (62337/500000)⟩, ⟨579, true, (6269/40000)⟩, ⟨157, true, (37277/250000)⟩, ⟨568, true, (341907/1000000)⟩, ⟨69, true, (291699/1000000)⟩, ⟨16, true, (178471/1000000)⟩, ⟨248, true, (139637/1000000)⟩, ⟨126, true, (88557/500000)⟩, ⟨15, true, (34409/200000)⟩, ⟨28, true, (1571/12500)⟩, ⟨189, true, (300829/1000000)⟩, ⟨148, true, (349031/1000000)⟩, ⟨146, true, (74507/200000)⟩, ⟨389, true, (11719/31250)⟩, ⟨245, true, (12603/31250)⟩, ⟨239, true, (446561/1000000)⟩, ⟨237, true, (20987/62500)⟩, ⟨69, false, (51749/125000)⟩, ⟨48, true, (353039/1000000)⟩, ⟨289, true, (715649/1000000)⟩, ⟨124, true, (371039/500000)⟩, ⟨89, true, (367447/500000)⟩, ⟨58, true, (37279/50000)⟩, ⟨35, true, (177443/250000)⟩, ⟨278, false, (552297/1000000)⟩, ⟨247, false, (102909/200000)⟩, ⟨167, true, (35557/250000)⟩, ⟨378, true, (11813/62500)⟩, ⟨689, true, (369503/1000000)⟩, ⟨678, true, (14573/100000)⟩, ⟨56, false, (197199/500000)⟩, ⟨179, true, (114829/1000000)⟩, ⟨689, false, (467349/1000000)⟩, ⟨169, true, (32601/200000)⟩, ⟨168, false, (368363/1000000)⟩, ⟨478, true, (163031/1000000)⟩, ⟨679, true, (115799/1000000)⟩, ⟨469, false, (153797/250000)⟩, ⟨247, true, (323307/1000000)⟩, ⟨568, false, (1941/4000)⟩, ⟨56, true, (59649/200000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 26, 27, 28, 31, 32, 33, 36, 37, 38, 39, 41, 43, 45, 46, 47, 48, 49, 50, 56, 57, 59, 60, 62, 63, 64, 65, 66, 68, 69, 71, 72, 73, 74, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 122] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 109, [82, 13, 26, 51, 28, 48, 56], ⟨347, true, (234617/1000000)⟩⟩, ⟨.polynomial 41, [84, 15, 42, 86, 35, 71, 31], ⟨578, true, (2833/10000)⟩⟩, ⟨.polynomial 110, [79, 22, 21, 78, 84, 27, 49], ⟨234, true, (87011/500000)⟩⟩, ⟨.polynomial 42, [85, 49, 29, 23, 35, 79, 63], ⟨168, true, (24591/125000)⟩⟩, ⟨.polynomial 46, [37, 53, 76, 10, 55, 50, 54], ⟨127, true, (127253/500000)⟩⟩, ⟨.polynomial 48, [58, 73, 88, 19, 40, 54, 57], ⟨79, true, (1657/6250)⟩⟩, ⟨.polynomial 49, [7, 91, 85], ⟨25, true, (347107/1000000)⟩⟩, ⟨.polynomial 54, [92, 7, 77], ⟨56, true, (153203/500000)⟩⟩]
def state35 : List Endpoint := [⟨56, true, (153203/500000)⟩, ⟨25, true, (347107/1000000)⟩, ⟨79, true, (1657/6250)⟩, ⟨127, true, (127253/500000)⟩, ⟨168, true, (24591/125000)⟩, ⟨234, true, (87011/500000)⟩, ⟨578, true, (2833/10000)⟩, ⟨347, true, (234617/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 54, [51, 8, 78], ⟨57, false, (2828/15625)⟩⟩, ⟨.polynomial 55, [1, 73, 92], ⟨568, false, (477089/1000000)⟩⟩, ⟨.polynomial 56, [95, 74, 8], ⟨78, false, (100039/200000)⟩⟩, ⟨.polynomial 125, [2, 5, 25], ⟨59, true, (240853/1000000)⟩⟩, ⟨.polynomial 57, [30, 95, 8], ⟨18, true, (468199/1000000)⟩⟩, ⟨.polynomial 58, [13, 96, 55], ⟨78, true, (11223/31250)⟩⟩, ⟨.polynomial 126, [97, 31, 55], ⟨89, true, (377101/500000)⟩⟩, ⟨.polynomial 61, [96, 93, 19], ⟨247, true, (326883/1000000)⟩⟩]
def state36 : List Endpoint := [⟨247, true, (326883/1000000)⟩, ⟨89, true, (377101/500000)⟩, ⟨78, true, (11223/31250)⟩, ⟨18, true, (468199/1000000)⟩, ⟨59, true, (240853/1000000)⟩, ⟨78, false, (100039/200000)⟩, ⟨568, false, (477089/1000000)⟩, ⟨57, false, (2828/15625)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 112, [97, 74, 22], ⟨469, false, (590627/1000000)⟩⟩, ⟨.polynomial 63, [95, 28, 59], ⟨278, true, (183823/500000)⟩⟩, ⟨.polynomial 127, [17, 20, 90], ⟨134, true, (16153/31250)⟩⟩, ⟨.polynomial 68, [23, 32, 68], ⟨469, true, (95339/250000)⟩⟩, ⟨.polynomial 113, [35, 90, 59], ⟨156, true, (24021/62500)⟩⟩, ⟨.polynomial 69, [36, 19, 90], ⟨158, true, (16419/31250)⟩⟩, ⟨.polynomial 128, [92, 36, 71], ⟨569, true, (91381/250000)⟩⟩, ⟨.polynomial 129, [39, 0, 68], ⟨589, true, (120041/500000)⟩⟩]
def state37 : List Endpoint := [⟨589, true, (120041/500000)⟩, ⟨569, true, (91381/250000)⟩, ⟨158, true, (16419/31250)⟩, ⟨156, true, (24021/62500)⟩, ⟨469, true, (95339/250000)⟩, ⟨134, true, (16153/31250)⟩, ⟨278, true, (183823/500000)⟩, ⟨469, false, (590627/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 130, [17, 67], ⟨26, true, (93309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [91, 101, 43, 32, 56, 102, 49], ⟨468, true, (35093/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [92, 102, 44, 33, 12, 66, 95], ⟨678, true, (156463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [93, 103, 45, 34, 21, 102, 71], ⟨679, true, (3029/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [94, 104, 46, 35, 13, 54, 51], ⟨689, true, (384773/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [72, 99, 29, 114, 65, 34], ⟨357, true, (109619/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [73, 100, 30, 115, 61, 104, 4], ⟨478, true, (173763/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [74, 101, 31, 116, 114, 21], ⟨678, false, (115081/500000)⟩⟩]
def state38 : List Endpoint := [⟨678, false, (115081/500000)⟩, ⟨478, true, (173763/1000000)⟩, ⟨357, true, (109619/500000)⟩, ⟨689, true, (384773/1000000)⟩, ⟨679, true, (3029/25000)⟩, ⟨678, true, (156463/1000000)⟩, ⟨468, true, (35093/200000)⟩, ⟨26, true, (93309/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [96, 48, 115, 24, 68, 44], ⟨36, true, (60683/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [97, 49, 116, 25, 54, 20], ⟨16, true, (22741/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [98, 50, 117, 26, 101, 44], ⟨356, false, (439209/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [99, 51, 118, 27, 98, 13], ⟨168, false, (177057/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [100, 52, 119, 28, 120, 107, 59], ⟨169, true, (165653/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [101, 53, 120, 29, 99, 13], ⟨689, false, (90323/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [102, 36, 24, 123, 102], ⟨578, false, (424359/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [103, 37, 25, 124, 123, 110, 62], ⟨179, true, (115051/1000000)⟩⟩]
def state39 : List Endpoint := [⟨179, true, (115051/1000000)⟩, ⟨578, false, (424359/1000000)⟩, ⟨689, false, (90323/200000)⟩, ⟨169, true, (165653/1000000)⟩, ⟨168, false, (177057/500000)⟩, ⟨356, false, (439209/1000000)⟩, ⟨16, true, (22741/125000)⟩, ⟨36, true, (60683/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨179, true, (115051/1000000)⟩, ⟨578, false, (424359/1000000)⟩, ⟨689, false, (90323/200000)⟩, ⟨169, true, (165653/1000000)⟩, ⟨168, false, (177057/500000)⟩, ⟨356, false, (439209/1000000)⟩, ⟨16, true, (22741/125000)⟩, ⟨36, true, (60683/500000)⟩, ⟨678, false, (115081/500000)⟩, ⟨478, true, (173763/1000000)⟩, ⟨357, true, (109619/500000)⟩, ⟨689, true, (384773/1000000)⟩, ⟨679, true, (3029/25000)⟩, ⟨678, true, (156463/1000000)⟩, ⟨468, true, (35093/200000)⟩, ⟨26, true, (93309/1000000)⟩, ⟨589, true, (120041/500000)⟩, ⟨156, true, (24021/62500)⟩, ⟨469, true, (95339/250000)⟩, ⟨134, true, (16153/31250)⟩, ⟨278, true, (183823/500000)⟩, ⟨469, false, (590627/1000000)⟩, ⟨247, true, (326883/1000000)⟩, ⟨18, true, (468199/1000000)⟩, ⟨59, true, (240853/1000000)⟩, ⟨78, false, (100039/200000)⟩, ⟨568, false, (477089/1000000)⟩, ⟨56, true, (153203/500000)⟩, ⟨25, true, (347107/1000000)⟩, ⟨79, true, (1657/6250)⟩, ⟨127, true, (127253/500000)⟩, ⟨168, true, (24591/125000)⟩, ⟨234, true, (87011/500000)⟩, ⟨578, true, (2833/10000)⟩, ⟨67, true, (60203/500000)⟩, ⟨369, true, (152853/1000000)⟩, ⟨467, true, (140883/1000000)⟩, ⟨356, true, (109991/500000)⟩, ⟨269, true, (48217/250000)⟩, ⟨279, true, (215513/1000000)⟩, ⟨129, true, (57131/500000)⟩, ⟨38, true, (131747/1000000)⟩, ⟨479, true, (62337/500000)⟩, ⟨579, true, (6269/40000)⟩, ⟨157, true, (37277/250000)⟩, ⟨69, true, (291699/1000000)⟩, ⟨248, true, (139637/1000000)⟩, ⟨126, true, (88557/500000)⟩, ⟨28, true, (1571/12500)⟩, ⟨389, true, (11719/31250)⟩, ⟨245, true, (12603/31250)⟩, ⟨237, true, (20987/62500)⟩, ⟨289, true, (715649/1000000)⟩, ⟨124, true, (371039/500000)⟩, ⟨278, false, (552297/1000000)⟩, ⟨247, false, (102909/200000)⟩, ⟨378, true, (11813/62500)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 43, 44, 45, 46, 48, 49, 52, 53, 54, 55, 57, 59, 60, 62, 66, 67, 69, 72, 73, 77, 78, 80, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [25, 13, 86, 34, 91, 51, 85], ⟨236, true, (138141/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [66, 12, 46, 87, 68, 25], ⟨56, false, (186583/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [67, 13, 47, 88, 67], ⟨69, false, (199361/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [68, 14, 48, 89, 51, 55], ⟨268, true, (65553/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [68, 83, 51, 3, 24, 60, 76], ⟨678, true, (31493/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [60, 41, 86, 89, 58, 35], ⟨126, true, (45031/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [67, 24, 44, 90, 91, 86, 55], ⟨368, true, (61461/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 49, 46, 29, 92, 87, 56], ⟨378, true, (198173/1000000)⟩⟩]
def state40 : List Endpoint := [⟨378, true, (198173/1000000)⟩, ⟨368, true, (61461/500000)⟩, ⟨126, true, (45031/250000)⟩, ⟨678, true, (31493/200000)⟩, ⟨268, true, (65553/500000)⟩, ⟨69, false, (199361/500000)⟩, ⟨56, false, (186583/500000)⟩, ⟨236, true, (138141/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 2,4, true⟩, [62, 3, 4, 89, 63, 54], ⟨246, false, (32211/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [68, 20, 47, 5, 59, 86, 85], ⟨456, true, (229217/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [68, 53, 88, 20, 89, 27, 13], ⟨167, true, (30027/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [32, 23, 53, 47, 64, 5, 51], ⟨127, true, (256953/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [69, 84, 45, 56, 49, 91, 5], ⟨367, true, (112911/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [15, 84, 25, 8, 19, 36, 100], ⟨17, true, (211971/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [16, 85, 26, 9, 100, 11], ⟨67, false, (36939/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,4, true⟩, [17, 86, 27, 10, 6, 61, 76], ⟨247, false, (59557/125000)⟩⟩]
def state41 : List Endpoint := [⟨247, false, (59557/125000)⟩, ⟨67, false, (36939/200000)⟩, ⟨17, true, (211971/1000000)⟩, ⟨367, true, (112911/1000000)⟩, ⟨127, true, (256953/1000000)⟩, ⟨167, true, (30027/200000)⟩, ⟨456, true, (229217/1000000)⟩, ⟨246, false, (32211/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 73, [3, 89], ⟨35, true, (712761/1000000)⟩⟩, ⟨.polynomial 0, [90, 12], ⟨58, true, (151463/200000)⟩⟩, ⟨.polynomial 75, [99, 7], ⟨124, true, (149997/200000)⟩⟩, ⟨.polynomial 76, [100, 31], ⟨249, true, (72101/100000)⟩⟩, ⟨.polynomial 77, [101, 32], ⟨289, true, (72101/100000)⟩⟩, ⟨.polynomial 131, [36, 110, 105], ⟨24, true, (279309/1000000)⟩⟩, ⟨.polynomial 79, [29, 67, 57], ⟨39, true, (282959/500000)⟩⟩, ⟨.polynomial 80, [112, 109, 37], ⟨48, true, (72293/200000)⟩⟩]
def state42 : List Endpoint := [⟨48, true, (72293/200000)⟩, ⟨39, true, (282959/500000)⟩, ⟨24, true, (279309/1000000)⟩, ⟨289, true, (72101/100000)⟩, ⟨249, true, (72101/100000)⟩, ⟨124, true, (149997/200000)⟩, ⟨58, true, (151463/200000)⟩, ⟨35, true, (712761/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 132, [22, 58, 97], ⟨57, false, (1997/12500)⟩⟩, ⟨.polynomial 133, [59, 111, 20], ⟨78, true, (370871/1000000)⟩⟩, ⟨.polynomial 82, [112, 71, 37], ⟨89, true, (12023/15625)⟩⟩, ⟨.polynomial 84, [26, 108, 14], ⟨237, true, (86013/250000)⟩⟩, ⟨.polynomial 85, [27, 66, 63], ⟨239, true, (241931/500000)⟩⟩, ⟨.polynomial 134, [110, 25, 24], ⟨278, true, (381571/1000000)⟩⟩, ⟨.polynomial 88, [22, 108, 101], ⟨389, true, (384173/1000000)⟩⟩, ⟨.polynomial 135, [67, 73, 43], ⟨469, true, (386717/1000000)⟩⟩]
def state43 : List Endpoint := [⟨469, true, (386717/1000000)⟩, ⟨389, true, (384173/1000000)⟩, ⟨278, true, (381571/1000000)⟩, ⟨239, true, (241931/500000)⟩, ⟨237, true, (86013/250000)⟩, ⟨89, true, (12023/15625)⟩, ⟨78, true, (370871/1000000)⟩, ⟨57, false, (1997/12500)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨469, true, (386717/1000000)⟩, ⟨389, true, (384173/1000000)⟩, ⟨278, true, (381571/1000000)⟩, ⟨239, true, (241931/500000)⟩, ⟨237, true, (86013/250000)⟩, ⟨89, true, (12023/15625)⟩, ⟨78, true, (370871/1000000)⟩, ⟨57, false, (1997/12500)⟩, ⟨48, true, (72293/200000)⟩, ⟨39, true, (282959/500000)⟩, ⟨24, true, (279309/1000000)⟩, ⟨289, true, (72101/100000)⟩, ⟨249, true, (72101/100000)⟩, ⟨124, true, (149997/200000)⟩, ⟨58, true, (151463/200000)⟩, ⟨35, true, (712761/1000000)⟩, ⟨247, false, (59557/125000)⟩, ⟨67, false, (36939/200000)⟩, ⟨17, true, (211971/1000000)⟩, ⟨367, true, (112911/1000000)⟩, ⟨127, true, (256953/1000000)⟩, ⟨167, true, (30027/200000)⟩, ⟨456, true, (229217/1000000)⟩, ⟨378, true, (198173/1000000)⟩, ⟨368, true, (61461/500000)⟩, ⟨69, false, (199361/500000)⟩, ⟨56, false, (186583/500000)⟩, ⟨179, true, (115051/1000000)⟩, ⟨578, false, (424359/1000000)⟩, ⟨689, false, (90323/200000)⟩, ⟨169, true, (165653/1000000)⟩, ⟨168, false, (177057/500000)⟩, ⟨356, false, (439209/1000000)⟩, ⟨678, false, (115081/500000)⟩, ⟨478, true, (173763/1000000)⟩, ⟨689, true, (384773/1000000)⟩, ⟨679, true, (3029/25000)⟩, ⟨26, true, (93309/1000000)⟩, ⟨589, true, (120041/500000)⟩, ⟨134, true, (16153/31250)⟩, ⟨247, true, (326883/1000000)⟩, ⟨59, true, (240853/1000000)⟩, ⟨568, false, (477089/1000000)⟩, ⟨56, true, (153203/500000)⟩, ⟨25, true, (347107/1000000)⟩, ⟨79, true, (1657/6250)⟩, ⟨168, true, (24591/125000)⟩, ⟨234, true, (87011/500000)⟩, ⟨467, true, (140883/1000000)⟩, ⟨129, true, (57131/500000)⟩, ⟨38, true, (131747/1000000)⟩, ⟨579, true, (6269/40000)⟩, ⟨157, true, (37277/250000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 29, 30, 32, 33, 34, 35, 36, 37, 40, 41, 43, 44, 47, 48, 51, 54, 56, 58, 59, 60, 61, 63, 64, 68, 72, 73, 75, 76, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 91, [52, 69, 21], ⟨156, true, (392243/1000000)⟩⟩, ⟨.polynomial 92, [70, 52, 37], ⟨569, true, (74177/200000)⟩⟩, ⟨.polynomial 93, [70, 29, 69], ⟨189, true, (301051/1000000)⟩⟩, ⟨.polynomial 4, [89, 17, 47, 53, 69], ⟨28, true, (8283/62500)⟩⟩, ⟨.polynomial 5, [19, 85, 54, 47, 67], ⟨36, true, (121683/1000000)⟩⟩, ⟨.polynomial 6, [48, 10, 46, 86, 68], ⟨69, true, (73637/250000)⟩⟩, ⟨.polynomial 7, [16, 55, 91, 18, 64], ⟨29, true, (112913/1000000)⟩⟩, ⟨.polynomial 96, [20, 83, 86, 27, 23], ⟨126, true, (39309/200000)⟩⟩]
def state44 : List Endpoint := [⟨126, true, (39309/200000)⟩, ⟨29, true, (112913/1000000)⟩, ⟨69, true, (73637/250000)⟩, ⟨36, true, (121683/1000000)⟩, ⟨28, true, (8283/62500)⟩, ⟨189, true, (301051/1000000)⟩, ⟨569, true, (74177/200000)⟩, ⟨156, true, (392243/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 136, [45, 44, 2, 84, 25], ⟨269, true, (8381/40000)⟩⟩, ⟨.polynomial 137, [46, 44, 90, 0, 34], ⟨268, true, (27783/200000)⟩⟩, ⟨.polynomial 138, [5, 79, 53, 29, 27], ⟨356, true, (62147/250000)⟩⟩, ⟨.polynomial 139, [54, 35, 92, 0, 53], ⟨36, true, (127403/1000000)⟩⟩, ⟨.polynomial 140, [96, 47, 93, 12, 37], ⟨468, true, (89973/500000)⟩⟩, ⟨.polynomial 116, [56, 59, 94, 12, 55], ⟨16, true, (202807/1000000)⟩⟩, ⟨.polynomial 117, [57, 49, 95, 12, 56], ⟨69, true, (159707/500000)⟩⟩, ⟨.polynomial 117, [58, 50, 96, 13, 40], ⟨568, true, (382193/1000000)⟩⟩]
def state45 : List Endpoint := [⟨568, true, (382193/1000000)⟩, ⟨69, true, (159707/500000)⟩, ⟨16, true, (202807/1000000)⟩, ⟨468, true, (89973/500000)⟩, ⟨36, true, (127403/1000000)⟩, ⟨356, true, (62147/250000)⟩, ⟨268, true, (27783/200000)⟩, ⟨269, true, (8381/40000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 97, [92, 51, 6, 52, 49], ⟨269, true, (228599/1000000)⟩⟩, ⟨.polynomial 118, [91, 52, 41, 47, 48], ⟨369, true, (79277/500000)⟩⟩, ⟨.polynomial 141, [101, 20, 24, 95, 46], ⟨27, true, (1649/10000)⟩⟩, ⟨.polynomial 142, [0, 55, 64, 95, 36], ⟨279, true, (241671/1000000)⟩⟩, ⟨.polynomial 98, [103, 41, 38, 89, 37], ⟨157, true, (45583/250000)⟩⟩, ⟨.polynomial 119, [104, 57, 66, 90, 38], ⟨579, true, (24313/125000)⟩⟩, ⟨.polynomial 120, [70, 89, 56, 58, 55], ⟨479, true, (37099/250000)⟩⟩, ⟨.polynomial 143, [31, 61, 28, 95, 86], ⟨489, true, (180653/1000000)⟩⟩]
def state46 : List Endpoint := [⟨489, true, (180653/1000000)⟩, ⟨479, true, (37099/250000)⟩, ⟨579, true, (24313/125000)⟩, ⟨157, true, (45583/250000)⟩, ⟨279, true, (241671/1000000)⟩, ⟨27, true, (1649/10000)⟩, ⟨369, true, (79277/500000)⟩, ⟨269, true, (228599/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨489, true, (180653/1000000)⟩, ⟨479, true, (37099/250000)⟩, ⟨579, true, (24313/125000)⟩, ⟨157, true, (45583/250000)⟩, ⟨279, true, (241671/1000000)⟩, ⟨27, true, (1649/10000)⟩, ⟨369, true, (79277/500000)⟩, ⟨269, true, (228599/1000000)⟩, ⟨568, true, (382193/1000000)⟩, ⟨69, true, (159707/500000)⟩, ⟨16, true, (202807/1000000)⟩, ⟨468, true, (89973/500000)⟩, ⟨36, true, (127403/1000000)⟩, ⟨356, true, (62147/250000)⟩, ⟨268, true, (27783/200000)⟩, ⟨126, true, (39309/200000)⟩, ⟨29, true, (112913/1000000)⟩, ⟨28, true, (8283/62500)⟩, ⟨189, true, (301051/1000000)⟩, ⟨389, true, (384173/1000000)⟩, ⟨239, true, (241931/500000)⟩, ⟨237, true, (86013/250000)⟩, ⟨89, true, (12023/15625)⟩, ⟨57, false, (1997/12500)⟩, ⟨39, true, (282959/500000)⟩, ⟨289, true, (72101/100000)⟩, ⟨124, true, (149997/200000)⟩, ⟨58, true, (151463/200000)⟩, ⟨67, false, (36939/200000)⟩, ⟨17, true, (211971/1000000)⟩, ⟨167, true, (30027/200000)⟩, ⟨456, true, (229217/1000000)⟩, ⟨378, true, (198173/1000000)⟩, ⟨368, true, (61461/500000)⟩, ⟨69, false, (199361/500000)⟩, ⟨56, false, (186583/500000)⟩, ⟨179, true, (115051/1000000)⟩, ⟨689, false, (90323/200000)⟩, ⟨169, true, (165653/1000000)⟩, ⟨356, false, (439209/1000000)⟩, ⟨689, true, (384773/1000000)⟩, ⟨679, true, (3029/25000)⟩, ⟨134, true, (16153/31250)⟩, ⟨247, true, (326883/1000000)⟩, ⟨568, false, (477089/1000000)⟩, ⟨56, true, (153203/500000)⟩, ⟨25, true, (347107/1000000)⟩, ⟨234, true, (87011/500000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 25, 27, 28, 29, 31, 33, 35, 37, 38, 41, 42, 45, 46, 47, 48, 49, 50, 51, 53, 54, 56, 59, 60, 63, 64, 66, 67, 68, 71, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 144, [9, 60, 22, 41, 37], ⟨79, true, (272211/1000000)⟩⟩, ⟨.polynomial 122, [7, 19, 20, 39, 38], ⟨139, true, (15413/62500)⟩⟩, ⟨.polynomial 29, [38, 49, 67, 28, 0, 45, 54], ⟨137, true, (19439/100000)⟩⟩, ⟨.polynomial 145, [44, 49, 2, 73, 12, 72, 54], ⟨67, true, (128921/1000000)⟩⟩, ⟨.polynomial 145, [45, 50, 3, 74, 13, 73, 32], ⟨259, true, (131401/250000)⟩⟩, ⟨.polynomial 31, [78, 0, 45, 51, 27, 75, 39], ⟨258, true, (637033/1000000)⟩⟩, ⟨.polynomial 146, [66, 76, 46, 75, 47, 0, 57], ⟨678, true, (16151/100000)⟩⟩, ⟨.polynomial 147, [80, 11, 47, 12, 29, 75, 41], ⟨278, true, (15799/40000)⟩⟩]
def state47 : List Endpoint := [⟨278, true, (15799/40000)⟩, ⟨678, true, (16151/100000)⟩, ⟨258, true, (637033/1000000)⟩, ⟨259, true, (131401/250000)⟩, ⟨67, true, (128921/1000000)⟩, ⟨137, true, (19439/100000)⟩, ⟨139, true, (15413/62500)⟩, ⟨79, true, (272211/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 35, [79, 5, 76, 50, 51, 74, 62], ⟨467, true, (146289/1000000)⟩⟩, ⟨.polynomial 36, [27, 21, 31, 75, 83, 42, 65], ⟨369, true, (80577/500000)⟩⟩, ⟨.polynomial 38, [56, 75, 79, 34, 85, 30, 59], ⟨27, true, (86263/500000)⟩⟩, ⟨.polynomial 41, [84, 13, 51, 86, 33, 73, 45], ⟨578, true, (314589/1000000)⟩⟩, ⟨.polynomial 148, [45, 14, 31, 74, 2, 0, 49], ⟨357, true, (24431/100000)⟩⟩, ⟨.polynomial 42, [85, 51, 32, 28, 38, 79, 66], ⟨168, true, (104893/500000)⟩⟩, ⟨.polynomial 48, [59, 74, 87, 16, 41, 55, 58], ⟨79, true, (18123/62500)⟩⟩, ⟨.polynomial 49, [4, 90, 84], ⟨25, true, (179263/500000)⟩⟩]
def state48 : List Endpoint := [⟨25, true, (179263/500000)⟩, ⟨79, true, (18123/62500)⟩, ⟨168, true, (104893/500000)⟩, ⟨357, true, (24431/100000)⟩, ⟨578, true, (314589/1000000)⟩, ⟨27, true, (86263/500000)⟩, ⟨369, true, (80577/500000)⟩, ⟨467, true, (146289/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 53, [92, 89, 27], ⟨48, true, (182973/500000)⟩⟩, ⟨.polynomial 149, [40, 46, 20], ⟨15, true, (234543/1000000)⟩⟩, ⟨.polynomial 54, [93, 14, 80], ⟨56, true, (314921/1000000)⟩⟩, ⟨.polynomial 54, [54, 15, 81], ⟨57, false, (30249/200000)⟩⟩, ⟨.polynomial 55, [1, 93, 28], ⟨58, true, (395057/500000)⟩⟩, ⟨.polynomial 55, [2, 78, 94], ⟨568, false, (234287/500000)⟩⟩, ⟨.polynomial 56, [97, 79, 10], ⟨78, false, (234453/500000)⟩⟩, ⟨.polynomial 125, [3, 8, 25], ⟨59, true, (333227/1000000)⟩⟩]
def state49 : List Endpoint := [⟨59, true, (333227/1000000)⟩, ⟨78, false, (234453/500000)⟩, ⟨568, false, (234287/500000)⟩, ⟨58, true, (395057/500000)⟩, ⟨57, false, (30249/200000)⟩, ⟨56, true, (314921/1000000)⟩, ⟨15, true, (234543/1000000)⟩, ⟨48, true, (182973/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 57, [34, 97, 10], ⟨18, true, (505593/1000000)⟩⟩, ⟨.polynomial 58, [21, 98, 18], ⟨78, true, (383431/1000000)⟩⟩, ⟨.polynomial 126, [99, 35, 66], ⟨89, true, (797187/1000000)⟩⟩, ⟨.polynomial 61, [98, 95, 18], ⟨247, true, (332289/1000000)⟩⟩, ⟨.polynomial 112, [99, 80, 35], ⟨469, false, (34681/62500)⟩⟩, ⟨.polynomial 150, [43, 36, 69], ⟨289, true, (752287/1000000)⟩⟩, ⟨.polynomial 64, [17, 95, 32], ⟨359, true, (265907/500000)⟩⟩, ⟨.polynomial 68, [22, 32, 72], ⟨469, true, (83169/200000)⟩⟩]
def state50 : List Endpoint := [⟨469, true, (83169/200000)⟩, ⟨359, true, (265907/500000)⟩, ⟨289, true, (752287/1000000)⟩, ⟨469, false, (34681/62500)⟩, ⟨247, true, (332289/1000000)⟩, ⟨89, true, (797187/1000000)⟩, ⟨78, true, (383431/1000000)⟩, ⟨18, true, (505593/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨469, true, (83169/200000)⟩, ⟨359, true, (265907/500000)⟩, ⟨289, true, (752287/1000000)⟩, ⟨469, false, (34681/62500)⟩, ⟨247, true, (332289/1000000)⟩, ⟨89, true, (797187/1000000)⟩, ⟨78, true, (383431/1000000)⟩, ⟨18, true, (505593/1000000)⟩, ⟨59, true, (333227/1000000)⟩, ⟨78, false, (234453/500000)⟩, ⟨568, false, (234287/500000)⟩, ⟨58, true, (395057/500000)⟩, ⟨56, true, (314921/1000000)⟩, ⟨15, true, (234543/1000000)⟩, ⟨48, true, (182973/500000)⟩, ⟨25, true, (179263/500000)⟩, ⟨79, true, (18123/62500)⟩, ⟨357, true, (24431/100000)⟩, ⟨578, true, (314589/1000000)⟩, ⟨467, true, (146289/1000000)⟩, ⟨278, true, (15799/40000)⟩, ⟨67, true, (128921/1000000)⟩, ⟨489, true, (180653/1000000)⟩, ⟨479, true, (37099/250000)⟩, ⟨579, true, (24313/125000)⟩, ⟨157, true, (45583/250000)⟩, ⟨279, true, (241671/1000000)⟩, ⟨269, true, (228599/1000000)⟩, ⟨568, true, (382193/1000000)⟩, ⟨16, true, (202807/1000000)⟩, ⟨36, true, (127403/1000000)⟩, ⟨356, true, (62147/250000)⟩, ⟨126, true, (39309/200000)⟩, ⟨29, true, (112913/1000000)⟩, ⟨28, true, (8283/62500)⟩, ⟨189, true, (301051/1000000)⟩, ⟨389, true, (384173/1000000)⟩, ⟨237, true, (86013/250000)⟩, ⟨167, true, (30027/200000)⟩, ⟨456, true, (229217/1000000)⟩, ⟨378, true, (198173/1000000)⟩, ⟨56, false, (186583/500000)⟩, ⟨179, true, (115051/1000000)⟩, ⟨689, false, (90323/200000)⟩, ⟨356, false, (439209/1000000)⟩, ⟨679, true, (3029/25000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 23, 24, 28, 32, 33, 34, 35, 36, 39, 40, 42, 44, 45, 47, 48, 49, 50, 51, 53, 62, 63, 64, 67, 68, 69, 71, 73, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 113, [25, 59, 38], ⟨156, true, (425467/1000000)⟩⟩, ⟨.polynomial 69, [26, 19, 59], ⟨158, true, (589921/1000000)⟩⟩, ⟨.polynomial 128, [61, 26, 47], ⟨569, true, (51083/125000)⟩⟩, ⟨.polynomial 129, [31, 0, 46], ⟨589, true, (169621/500000)⟩⟩, ⟨.polynomial 130, [19, 45], ⟨26, true, (110491/1000000)⟩⟩, ⟨.polynomial 151, [44, 49], ⟨345, true, (65403/500000)⟩⟩, ⟨.polynomial 152, [0], ⟨135, false, (434597/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [63, 70, 36, 37, 13, 47, 65], ⟨678, true, (166243/1000000)⟩⟩]
def state51 : List Endpoint := [⟨678, true, (166243/1000000)⟩, ⟨135, false, (434597/500000)⟩, ⟨345, true, (65403/500000)⟩, ⟨26, true, (110491/1000000)⟩, ⟨589, true, (169621/500000)⟩, ⟨569, true, (51083/125000)⟩, ⟨158, true, (589921/1000000)⟩, ⟨156, true, (425467/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [64, 71, 37, 38, 24, 70, 50], ⟨679, true, (125011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [65, 72, 38, 39, 14, 45, 44], ⟨689, true, (49563/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [51, 69, 31, 82, 80, 20], ⟨678, false, (105921/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [65, 39, 81, 23, 24, 18], ⟨16, true, (206543/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [66, 40, 82, 24, 20, 17], ⟨69, true, (321783/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [67, 41, 83, 25, 68, 14, 49], ⟨369, false, (246891/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [68, 42, 84, 26, 67, 12], ⟨168, false, (169977/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [69, 43, 85, 27, 86, 75, 50], ⟨169, true, (167751/1000000)⟩⟩]
def state52 : List Endpoint := [⟨169, true, (167751/1000000)⟩, ⟨168, false, (169977/500000)⟩, ⟨369, false, (246891/1000000)⟩, ⟨69, true, (321783/1000000)⟩, ⟨16, true, (206543/1000000)⟩, ⟨678, false, (105921/500000)⟩, ⟨689, true, (49563/125000)⟩, ⟨679, true, (125011/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [70, 44, 86, 28, 68, 12], ⟨689, false, (216289/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [71, 35, 23, 89, 71], ⟨578, false, (6251/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [27, 10, 88, 39, 91, 55, 87], ⟨236, true, (17849/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [71, 9, 6, 89, 73, 27], ⟨56, false, (175817/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [72, 10, 7, 90, 72], ⟨69, false, (386991/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [73, 11, 8, 91, 55, 23], ⟨268, true, (139773/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,9, false⟩, [74, 12, 9, 92, 55, 70], ⟨269, false, (41989/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,8, true⟩, [75, 13, 10, 93, 37, 45], ⟨468, true, (23089/125000)⟩⟩]
def state53 : List Endpoint := [⟨468, true, (23089/125000)⟩, ⟨269, false, (41989/125000)⟩, ⟨268, true, (139773/1000000)⟩, ⟨69, false, (386991/1000000)⟩, ⟨56, false, (175817/500000)⟩, ⟨236, true, (17849/125000)⟩, ⟨578, false, (6251/15625)⟩, ⟨689, false, (216289/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 5,7, true⟩, [76, 14, 11, 94, 96, 6, 48], ⟨567, false, (14241/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [77, 15, 12, 95, 36, 21], ⟨568, true, (196711/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [77, 89, 58, 7, 46, 66, 84], ⟨678, true, (20859/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [77, 27, 54, 95, 96, 91, 63], ⟨368, true, (61947/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [78, 51, 54, 32, 97, 92, 64], ⟨378, true, (203387/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [77, 19, 56, 7, 77], ⟨268, false, (3928/15625)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [77, 54, 92, 47, 93, 29, 14], ⟨167, true, (31663/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [77, 89, 49, 56, 62, 94, 3], ⟨367, true, (147/1250)⟩⟩]
def state54 : List Endpoint := [⟨367, true, (147/1250)⟩, ⟨167, true, (31663/200000)⟩, ⟨268, false, (3928/15625)⟩, ⟨378, true, (203387/1000000)⟩, ⟨368, true, (61947/500000)⟩, ⟨678, true, (20859/125000)⟩, ⟨568, true, (196711/500000)⟩, ⟨567, false, (14241/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨367, true, (147/1250)⟩, ⟨167, true, (31663/200000)⟩, ⟨268, false, (3928/15625)⟩, ⟨378, true, (203387/1000000)⟩, ⟨368, true, (61947/500000)⟩, ⟨678, true, (20859/125000)⟩, ⟨568, true, (196711/500000)⟩, ⟨567, false, (14241/125000)⟩, ⟨468, true, (23089/125000)⟩, ⟨269, false, (41989/125000)⟩, ⟨268, true, (139773/1000000)⟩, ⟨69, false, (386991/1000000)⟩, ⟨56, false, (175817/500000)⟩, ⟨689, false, (216289/500000)⟩, ⟨169, true, (167751/1000000)⟩, ⟨168, false, (169977/500000)⟩, ⟨369, false, (246891/1000000)⟩, ⟨69, true, (321783/1000000)⟩, ⟨16, true, (206543/1000000)⟩, ⟨678, false, (105921/500000)⟩, ⟨689, true, (49563/125000)⟩, ⟨679, true, (125011/1000000)⟩, ⟨135, false, (434597/500000)⟩, ⟨26, true, (110491/1000000)⟩, ⟨158, true, (589921/1000000)⟩, ⟨469, false, (34681/62500)⟩, ⟨89, true, (797187/1000000)⟩, ⟨18, true, (505593/1000000)⟩, ⟨59, true, (333227/1000000)⟩, ⟨568, false, (234287/500000)⟩, ⟨56, true, (314921/1000000)⟩, ⟨25, true, (179263/500000)⟩, ⟨467, true, (146289/1000000)⟩, ⟨67, true, (128921/1000000)⟩, ⟨269, true, (228599/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 30, 35, 37, 39, 40, 42, 44, 47, 51, 53, 59, 80, 81, 86, 89, 90, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [13, 38, 21, 5, 18, 27, 50], ⟨17, true, (118323/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [14, 39, 22, 6, 50, 12], ⟨67, false, (165079/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, true⟩, [15, 40, 23, 7, 19, 28], ⟨79, true, (299559/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [16, 41, 24, 8, 5, 38], ⟨278, false, (97761/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 4,6, false⟩, [17, 42, 25, 9, 12, 29], ⟨467, false, (11093/50000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 8,9, true⟩, [18, 43, 26, 10, 18], ⟨789, false, (28139/200000)⟩⟩, ⟨.polynomial 1, [36, 55, 12], ⟨58, true, (801343/1000000)⟩⟩, ⟨.polynomial 133, [40, 56, 12], ⟨78, true, (388793/1000000)⟩⟩]
def state55 : List Endpoint := [⟨78, true, (388793/1000000)⟩, ⟨58, true, (801343/1000000)⟩, ⟨789, false, (28139/200000)⟩, ⟨467, false, (11093/50000)⟩, ⟨278, false, (97761/200000)⟩, ⟨79, true, (299559/1000000)⟩, ⟨67, false, (165079/1000000)⟩, ⟨17, true, (118323/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 82, [57, 25, 28], ⟨89, true, (811287/1000000)⟩⟩, ⟨.polynomial 134, [5, 53, 14], ⟨268, false, (228933/1000000)⟩⟩, ⟨.polynomial 153, [20, 44, 30], ⟨289, true, (191219/250000)⟩⟩, ⟨.polynomial 88, [14, 53, 49], ⟨389, true, (389387/1000000)⟩⟩, ⟨.polynomial 89, [53, 44, 13], ⟨146, true, (99401/250000)⟩⟩, ⟨.polynomial 6, [43, 4, 41, 62, 50], ⟨69, true, (326849/1000000)⟩⟩, ⟨.polynomial 136, [37, 35, 0, 58, 23], ⟨67, true, (13161/100000)⟩⟩, ⟨.polynomial 136, [38, 36, 1, 59, 13], ⟨269, true, (8369/31250)⟩⟩]
def state56 : List Endpoint := [⟨269, true, (8369/31250)⟩, ⟨67, true, (13161/100000)⟩, ⟨69, true, (326849/1000000)⟩, ⟨146, true, (99401/250000)⟩, ⟨389, true, (389387/1000000)⟩, ⟨289, true, (191219/250000)⟩, ⟨268, false, (228933/1000000)⟩, ⟨89, true, (811287/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 137, [39, 36, 65, 0, 27], ⟨268, true, (35513/200000)⟩⟩, ⟨.polynomial 137, [28, 7, 66, 1, 37], ⟨26, false, (160627/1000000)⟩⟩, ⟨.polynomial 154, [48, 39, 4, 58, 16], ⟨569, true, (422619/1000000)⟩⟩, ⟨.polynomial 117, [49, 39, 68, 0, 48], ⟨69, true, (350363/1000000)⟩⟩, ⟨.polynomial 155, [64, 24, 3, 20, 39], ⟨236, true, (76481/500000)⟩⟩, ⟨.polynomial 156, [68, 22, 65, 8, 16], ⟨126, true, (233031/1000000)⟩⟩, ⟨.polynomial 97, [66, 42, 5, 43, 41], ⟨269, true, (278851/1000000)⟩⟩, ⟨.polynomial 97, [67, 43, 6, 44, 32], ⟨678, true, (10991/62500)⟩⟩]
def state57 : List Endpoint := [⟨678, true, (10991/62500)⟩, ⟨269, true, (278851/1000000)⟩, ⟨126, true, (233031/1000000)⟩, ⟨236, true, (76481/500000)⟩, ⟨69, true, (350363/1000000)⟩, ⟨569, true, (422619/1000000)⟩, ⟨26, false, (160627/1000000)⟩, ⟨268, true, (35513/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 118, [67, 44, 28, 38, 39], ⟨369, true, (33921/200000)⟩⟩, ⟨.polynomial 118, [68, 45, 29, 39, 41], ⟨168, true, (233537/1000000)⟩⟩, ⟨.polynomial 157, [77, 70, 11, 71, 33], ⟨27, true, (3667/20000)⟩⟩, ⟨.polynomial 142, [0, 48, 24, 71, 25], ⟨279, true, (38451/125000)⟩⟩, ⟨.polynomial 98, [79, 29, 27, 68, 26], ⟨157, true, (222507/1000000)⟩⟩, ⟨.polynomial 158, [80, 5, 21, 69, 27], ⟨578, true, (39763/125000)⟩⟩, ⟨.polynomial 119, [81, 51, 27, 70, 28], ⟨579, true, (59797/250000)⟩⟩, ⟨.polynomial 159, [76, 32, 75, 2, 38], ⟨127, true, (155433/500000)⟩⟩]
def state58 : List Endpoint := [⟨127, true, (155433/500000)⟩, ⟨579, true, (59797/250000)⟩, ⟨578, true, (39763/125000)⟩, ⟨157, true, (222507/1000000)⟩, ⟨279, true, (38451/125000)⟩, ⟨27, true, (3667/20000)⟩, ⟨168, true, (233537/1000000)⟩, ⟨369, true, (33921/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨127, true, (155433/500000)⟩, ⟨579, true, (59797/250000)⟩, ⟨578, true, (39763/125000)⟩, ⟨279, true, (38451/125000)⟩, ⟨27, true, (3667/20000)⟩, ⟨168, true, (233537/1000000)⟩, ⟨369, true, (33921/200000)⟩, ⟨678, true, (10991/62500)⟩, ⟨269, true, (278851/1000000)⟩, ⟨126, true, (233031/1000000)⟩, ⟨236, true, (76481/500000)⟩, ⟨69, true, (350363/1000000)⟩, ⟨26, false, (160627/1000000)⟩, ⟨268, true, (35513/200000)⟩, ⟨389, true, (389387/1000000)⟩, ⟨289, true, (191219/250000)⟩, ⟨89, true, (811287/1000000)⟩, ⟨58, true, (801343/1000000)⟩, ⟨789, false, (28139/200000)⟩, ⟨278, false, (97761/200000)⟩, ⟨67, false, (165079/1000000)⟩, ⟨167, true, (31663/200000)⟩, ⟨368, true, (61947/500000)⟩, ⟨69, false, (386991/1000000)⟩, ⟨56, false, (175817/500000)⟩, ⟨689, false, (216289/500000)⟩, ⟨689, true, (49563/125000)⟩, ⟨679, true, (125011/1000000)⟩, ⟨135, false, (434597/500000)⟩, ⟨26, true, (110491/1000000)⟩, ⟨158, true, (589921/1000000)⟩, ⟨568, false, (234287/500000)⟩, ⟨25, true, (179263/500000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 20, 21, 23, 25, 26, 28, 30, 33, 36, 43, 44, 45, 52, 53, 54, 55, 56, 61, 63, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 80, 81, 83] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 160, [41, 7, 40, 2, 19], ⟨567, true, (4699/50000)⟩⟩, ⟨.polynomial 161, [18, 6, 45, 31, 32], ⟨18, true, (516473/1000000)⟩⟩, ⟨.polynomial 144, [13, 38, 18, 29, 27], ⟨79, true, (154889/500000)⟩⟩, ⟨.polynomial 162, [11, 17, 18, 9, 28], ⟨239, true, (550901/1000000)⟩⟩, ⟨.polynomial 123, [47, 15, 18, 33, 0, 48, 37], ⟨36, true, (72357/500000)⟩⟩, ⟨.polynomial 145, [32, 37, 2, 47, 16, 46, 25], ⟨259, true, (128681/200000)⟩⟩, ⟨.polynomial 31, [50, 0, 32, 38, 22, 48, 29], ⟨258, true, (179231/250000)⟩⟩, ⟨.polynomial 163, [29, 1, 21, 49, 13, 0, 32], ⟨235, true, (274541/500000)⟩⟩]
def state59 : List Endpoint := [⟨235, true, (274541/500000)⟩, ⟨258, true, (179231/250000)⟩, ⟨259, true, (128681/200000)⟩, ⟨36, true, (72357/500000)⟩, ⟨239, true, (550901/1000000)⟩, ⟨79, true, (154889/500000)⟩, ⟨18, true, (516473/1000000)⟩, ⟨567, true, (4699/50000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 164, [44, 0, 22, 49, 46, 1, 42], ⟨378, true, (102227/500000)⟩⟩, ⟨.polynomial 146, [45, 51, 35, 50, 36, 2, 43], ⟨678, true, (179481/1000000)⟩⟩, ⟨.polynomial 165, [15, 14, 54, 10, 8, 50, 29], ⟨16, true, (15313/62500)⟩⟩, ⟨.polynomial 147, [34, 30, 55, 14, 27, 51, 37], ⟨27, false, (214641/1000000)⟩⟩, ⟨.polynomial 147, [56, 15, 38, 16, 28, 52, 35], ⟨278, true, (91349/200000)⟩⟩, ⟨.polynomial 166, [40, 56, 51, 26, 19, 0, 46], ⟨367, true, (60243/500000)⟩⟩, ⟨.polynomial 167, [46, 0, 55, 9, 59, 24, 2], ⟨356, true, (330231/1000000)⟩⟩, ⟨.polynomial 41, [59, 16, 41, 60, 31, 14, 38], ⟨578, true, (174893/500000)⟩⟩]
def state60 : List Endpoint := [⟨578, true, (174893/500000)⟩, ⟨356, true, (330231/1000000)⟩, ⟨367, true, (60243/500000)⟩, ⟨278, true, (91349/200000)⟩, ⟨27, false, (214641/1000000)⟩, ⟨16, true, (15313/62500)⟩, ⟨678, true, (179481/1000000)⟩, ⟨378, true, (102227/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨578, true, (174893/500000)⟩, ⟨356, true, (330231/1000000)⟩, ⟨27, false, (214641/1000000)⟩, ⟨16, true, (15313/62500)⟩, ⟨678, true, (179481/1000000)⟩, ⟨378, true, (102227/500000)⟩, ⟨126, true, (233031/1000000)⟩, ⟨26, false, (160627/1000000)⟩, ⟨268, true, (35513/200000)⟩, ⟨289, true, (191219/250000)⟩, ⟨89, true, (811287/1000000)⟩, ⟨789, false, (28139/200000)⟩, ⟨167, true, (31663/200000)⟩, ⟨56, false, (175817/500000)⟩, ⟨689, true, (49563/125000)⟩, ⟨135, false, (434597/500000)⟩, ⟨568, false, (234287/500000)⟩, ⟨25, true, (179263/500000)⟩, ⟨289, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 4, 5, 6, 7, 25, 28, 29, 31, 32, 34, 37, 40, 42, 44, 47, 48, 49, 51, 52, 53, 55, 56, 57, 58, 60, 61] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 168, [17, 12, 24, 3, 27, 6, 2], ⟨156, true, (471567/1000000)⟩⟩, ⟨.polynomial 169, [3, 17, 25, 27, 28, 9, 5], ⟨25, false, (420171/1000000)⟩⟩, ⟨.polynomial 169, [19, 6, 26, 28, 29, 10, 18], ⟨27, true, (47757/250000)⟩⟩, ⟨.polynomial 170, [2, 8, 25, 3, 4, 24, 18], ⟨678, true, (91841/500000)⟩⟩, ⟨.polynomial 171, [28, 14, 31, 13, 2, 15, 6], ⟨589, true, (25469/62500)⟩⟩, ⟨.polynomial 172, [28, 15, 2, 19, 12, 16, 23], ⟨67, true, (146713/1000000)⟩⟩, ⟨.polynomial 173, [31, 26, 29, 1, 30, 20, 24], ⟨567, true, (11897/125000)⟩⟩, ⟨.polynomial 54, [34, 1, 0], ⟨56, true, (334889/1000000)⟩⟩]
def state61 : List Endpoint := [⟨56, true, (334889/1000000)⟩, ⟨567, true, (11897/125000)⟩, ⟨67, true, (146713/1000000)⟩, ⟨589, true, (25469/62500)⟩, ⟨678, true, (91841/500000)⟩, ⟨27, true, (47757/250000)⟩, ⟨25, false, (420171/1000000)⟩, ⟨156, true, (471567/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 55, [0, 27, 34], ⟨568, false, (224303/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [22, 2, 3, 36, 35, 0], ⟨678, false, (45841/250000)⟩⟩]
def state62 : List Endpoint := [⟨678, false, (45841/250000)⟩, ⟨568, false, (224303/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmpmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS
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
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  exact false_of_endpoints (index := areaIndex (6,7,8))
    (l := 6) (u := 0) (low := (91841/500000)) (high := (45841/250000))
    hstate62 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmmpmpmpmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpmpmpmp
