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

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmpmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpmpmpmm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,9) false) :: tb12
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht12 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (43402520287/63001000000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (4922140245357/7843750000000)⟩, ⟨138, false, (1928060332921/3137500000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (42832182143233/62750000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20430855445887/31375000000000)⟩, ⟨24, false, (20581031070887/31375000000000)⟩, ⟨23, false, (90921663/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨568, true, (1930446548977/15687500000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (6663033887/63001000000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (11540348486831/31375000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (43402520287/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43402520287/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (6435307339/7875125000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (4,8,9) false (10782081407/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((10782081407/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (4922140245357/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((4922140245357/7843750000000))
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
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
    cap_seed hs (0,2,5) true (20430855445887/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((20430855445887/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (20581031070887/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((20581031070887/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (90921663/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((90921663/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (1930446548977/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1930446548977/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6663033887/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpmpmpm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6663033887/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 1 4 7 8 9
def clause : Clause := [[(-1,[478, 19]), (-1,[789, 14]), (1,[489, 17]), (-1,[479, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (-1,[257, 89]), (-1,[57, 289]), (1,[27, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 8 9 2 4 1 7
def clause : Clause := [[(-1,[124, 789]), (-1,[147, 289]), (1,[127, 489]), (-1,[247, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (0,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (6,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨9,2,1,7,8⟩
def clause : Clause := [[(-1,[129, 789]), (1,[279, 189]), (-1,[289, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 7 8 0 5 1 9
def clause : Clause := [[(-1,[15, 789]), (-1,[159, 78]), (-1,[19, 578]), (1,[59, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [[(1,[127, 189]), (-1,[128, 179]), (-1,[129, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨8,3,5,6,9⟩
def clause : Clause := [[(-1,[358, 689]), (-1,[368, 589]), (1,[389, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause]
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
    signed_clause hs C1.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C1.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,1,9,7,8) false (by decide +kernel) (by decide +kernel),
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
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    signed_clause hs C124.terms (by
      have h := p.upper_area.1
      norm_num [C124.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 39], ⟨678, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [13, 64], ⟨167, false, (55329/200000)⟩⟩, ⟨.polynomial 2, [29, 92, 86], ⟨356, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [23, 87, 80], ⟨568, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [75, 71, 54], ⟨245, true, (3647/12500)⟩⟩, ⟨.polynomial 5, [16, 75, 49], ⟨279, false, (100899/200000)⟩⟩, ⟨.polynomial 6, [73, 68, 44], ⟨258, true, (4829/15625)⟩⟩, ⟨.polynomial 7, [99, 86, 98, 88, 32], ⟨15, true, (109607/1000000)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (109607/1000000)⟩, ⟨258, true, (4829/15625)⟩, ⟨279, false, (100899/200000)⟩, ⟨245, true, (3647/12500)⟩, ⟨568, false, (100899/200000)⟩, ⟨356, false, (100899/200000)⟩, ⟨167, false, (55329/200000)⟩, ⟨678, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [100, 85, 97, 92, 28], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [105, 73, 103, 78, 21], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 10, [82, 77, 81, 78, 23], ⟨126, true, (144669/1000000)⟩⟩, ⟨.polynomial 11, [82, 76, 80, 78, 24], ⟨269, true, (16571/125000)⟩⟩, ⟨.polynomial 12, [109, 68, 104, 85, 27], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 13, [105, 68, 4, 70, 39], ⟨356, true, (180879/1000000)⟩⟩, ⟨.polynomial 14, [89, 72, 87, 73, 20], ⟨234, true, (58541/500000)⟩⟩, ⟨.polynomial 15, [72, 68, 71, 70, 12], ⟨138, true, (115059/1000000)⟩⟩]
def state1 : List Endpoint := [⟨138, true, (115059/1000000)⟩, ⟨234, true, (58541/500000)⟩, ⟨356, true, (180879/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (16571/125000)⟩, ⟨126, true, (144669/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [1, 59, 85, 74, 24], ⟨248, true, (118047/1000000)⟩⟩, ⟨.polynomial 17, [87, 62, 86, 63, 29], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 18, [110, 57, 101, 4, 39], ⟨357, true, (78337/500000)⟩⟩, ⟨.polynomial 19, [103, 75, 101, 5, 46], ⟨568, true, (172821/1000000)⟩⟩, ⟨.polynomial 20, [12, 55, 102, 60, 21], ⟨59, true, (29101/250000)⟩⟩, ⟨.polynomial 21, [104, 1, 103, 60, 42], ⟨578, true, (155231/1000000)⟩⟩, ⟨.polynomial 22, [116, 67, 101, 94, 46], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 23, [114, 63, 102, 80, 28], ⟨15, true, (120067/1000000)⟩⟩]
def state2 : List Endpoint := [⟨15, true, (120067/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨578, true, (155231/1000000)⟩, ⟨59, true, (29101/250000)⟩, ⟨568, true, (172821/1000000)⟩, ⟨357, true, (78337/500000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨248, true, (118047/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [115, 64, 103, 81, 46], ⟨139, true, (1427/12500)⟩⟩, ⟨.polynomial 24, [95, 56, 86, 7, 19], ⟨478, true, (4341/40000)⟩⟩, ⟨.polynomial 25, [13, 75, 108, 84, 49], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 26, [96, 67, 4, 75, 37], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 27, [83, 110, 81, 4, 12, 112, 55], ⟨168, true, (123001/1000000)⟩⟩, ⟨.polynomial 28, [81, 8, 60, 121, 80, 112, 49], ⟨379, true, (19171/200000)⟩⟩, ⟨.polynomial 29, [4, 109, 61, 118, 12, 110, 33], ⟨17, true, (47361/500000)⟩⟩, ⟨.polynomial 30, [90, 108, 78, 18, 86, 116, 49], ⟨346, true, (131567/1000000)⟩⟩]
def state3 : List Endpoint := [⟨346, true, (131567/1000000)⟩, ⟨17, true, (47361/500000)⟩, ⟨379, true, (19171/200000)⟩, ⟨168, true, (123001/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨478, true, (4341/40000)⟩, ⟨139, true, (1427/12500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [89, 109, 74, 19, 87, 114, 50], ⟨356, true, (46833/250000)⟩⟩, ⟨.polynomial 31, [90, 110, 75, 20, 88, 115, 30], ⟨18, true, (279603/1000000)⟩⟩, ⟨.polynomial 32, [68, 19, 4, 106, 9, 104, 45], ⟨137, true, (62329/500000)⟩⟩, ⟨.polynomial 33, [126, 102, 90, 130, 26, 103, 50], ⟨16, true, (119347/1000000)⟩⟩, ⟨.polynomial 34, [67, 31, 79, 102, 18, 29, 46], ⟨478, true, (56433/500000)⟩⟩, ⟨.polynomial 35, [124, 21, 114, 96, 122, 92, 63], ⟨468, true, (125229/1000000)⟩⟩, ⟨.polynomial 36, [122, 22, 115, 95, 120, 93, 34], ⟨13, true, (7237/25000)⟩⟩, ⟨.polynomial 37, [34, 94, 106, 98, 110, 96, 53], ⟨456, true, (185661/1000000)⟩⟩]
def state4 : List Endpoint := [⟨456, true, (185661/1000000)⟩, ⟨13, true, (7237/25000)⟩, ⟨468, true, (125229/1000000)⟩, ⟨478, true, (56433/500000)⟩, ⟨16, true, (119347/1000000)⟩, ⟨137, true, (62329/500000)⟩, ⟨18, true, (279603/1000000)⟩, ⟨356, true, (46833/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨456, true, (185661/1000000)⟩, ⟨13, true, (7237/25000)⟩, ⟨468, true, (125229/1000000)⟩, ⟨478, true, (56433/500000)⟩, ⟨16, true, (119347/1000000)⟩, ⟨137, true, (62329/500000)⟩, ⟨18, true, (279603/1000000)⟩, ⟨356, true, (46833/250000)⟩, ⟨346, true, (131567/1000000)⟩, ⟨17, true, (47361/500000)⟩, ⟨379, true, (19171/200000)⟩, ⟨168, true, (123001/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨139, true, (1427/12500)⟩, ⟨15, true, (120067/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨578, true, (155231/1000000)⟩, ⟨357, true, (78337/500000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨248, true, (118047/1000000)⟩, ⟨138, true, (115059/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (16571/125000)⟩, ⟨126, true, (144669/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨167, false, (55329/200000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (42832182143233/62750000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20430855445887/31375000000000)⟩, ⟨24, false, (20581031070887/31375000000000)⟩, ⟨23, false, (90921663/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 21, 22, 23, 24, 27, 28, 29, 30, 31, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 79, 80, 81, 86, 88, 89, 91, 94, 95, 97, 98, 99, 100, 101, 102, 103, 106, 107, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 122, 123, 124, 126, 127, 132, 133, 134, 135, 136, 137] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [84, 5, 79, 75, 83, 72, 41], ⟨467, true, (63291/500000)⟩⟩, ⟨.polynomial 39, [13, 88, 17, 9, 83, 73, 40], ⟨369, true, (19719/200000)⟩⟩, ⟨.polynomial 40, [79, 14, 60, 87, 78, 69, 35], ⟨279, true, (7819/50000)⟩⟩, ⟨.polynomial 41, [16, 93, 95, 74, 25, 67, 57], ⟨678, true, (47159/500000)⟩⟩, ⟨.polynomial 42, [89, 63, 16, 83, 20, 3, 42], ⟨167, true, (49021/500000)⟩⟩, ⟨.polynomial 43, [17, 83, 21, 7, 87, 16, 44], ⟨689, true, (60823/500000)⟩⟩, ⟨.polynomial 44, [91, 64, 18, 83, 22, 9, 44], ⟨178, true, (58629/500000)⟩⟩, ⟨.polynomial 45, [104, 68, 22, 17, 8, 69, 41], ⟨79, true, (58741/500000)⟩⟩]
def state5 : List Endpoint := [⟨79, true, (58741/500000)⟩, ⟨178, true, (58629/500000)⟩, ⟨689, true, (60823/500000)⟩, ⟨167, true, (49021/500000)⟩, ⟨678, true, (47159/500000)⟩, ⟨279, true, (7819/50000)⟩, ⟨369, true, (19719/200000)⟩, ⟨467, true, (63291/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [105, 66, 21, 0, 30, 70, 55], ⟨379, true, (97047/1000000)⟩⟩, ⟨.polynomial 47, [24, 67, 15, 71, 101, 70, 39], ⟨79, true, (124467/1000000)⟩⟩, ⟨.polynomial 48, [110, 68, 90, 98, 103, 86, 39], ⟨27, true, (11299/100000)⟩⟩, ⟨.polynomial 49, [96, 69, 78, 87, 94, 71, 43], ⟨127, true, (170087/1000000)⟩⟩, ⟨.polynomial 50, [1, 105, 92], ⟨25, true, (29899/100000)⟩⟩, ⟨.polynomial 51, [39, 17, 85], ⟨13, true, (157793/500000)⟩⟩, ⟨.polynomial 52, [40, 104, 85], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 53, [110, 24, 82], ⟨14, true, (140361/500000)⟩⟩]
def state6 : List Endpoint := [⟨14, true, (140361/500000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨13, true, (157793/500000)⟩, ⟨25, true, (29899/100000)⟩, ⟨127, true, (170087/1000000)⟩, ⟨27, true, (11299/100000)⟩, ⟨79, true, (124467/1000000)⟩, ⟨379, true, (97047/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [112, 105, 18], ⟨48, true, (311229/1000000)⟩⟩, ⟨.polynomial 55, [112, 7, 36], ⟨49, true, (160353/500000)⟩⟩, ⟨.polynomial 56, [111, 65, 35], ⟨78, false, (78533/125000)⟩⟩, ⟨.polynomial 57, [23, 108, 30], ⟨18, true, (83837/250000)⟩⟩, ⟨.polynomial 58, [107, 101, 27], ⟨235, true, (93333/250000)⟩⟩, ⟨.polynomial 59, [105, 102, 21], ⟨245, true, (371661/1000000)⟩⟩, ⟨.polynomial 60, [106, 101, 21], ⟨247, true, (156291/500000)⟩⟩, ⟨.polynomial 61, [103, 20, 85], ⟨259, true, (17119/50000)⟩⟩]
def state7 : List Endpoint := [⟨259, true, (17119/50000)⟩, ⟨247, true, (156291/500000)⟩, ⟨245, true, (371661/1000000)⟩, ⟨235, true, (93333/250000)⟩, ⟨18, true, (83837/250000)⟩, ⟨78, false, (78533/125000)⟩, ⟨49, true, (160353/500000)⟩, ⟨48, true, (311229/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 62, [48, 102, 35], ⟨128, true, (36067/100000)⟩⟩, ⟨.polynomial 63, [104, 103, 21], ⟨278, true, (140159/500000)⟩⟩, ⟨.polynomial 64, [104, 49, 20], ⟨289, true, (173607/500000)⟩⟩, ⟨.polynomial 65, [94, 26, 22], ⟨146, true, (39703/125000)⟩⟩, ⟨.polynomial 66, [95, 31, 21], ⟨148, true, (80781/250000)⟩⟩, ⟨.polynomial 67, [95, 46, 22], ⟨158, true, (365489/1000000)⟩⟩, ⟨.polynomial 68, [47, 92, 88], ⟨589, true, (341231/1000000)⟩⟩, ⟨.polynomial 69, [94, 79], ⟨59, true, (17171/125000)⟩⟩]
def state8 : List Endpoint := [⟨59, true, (17171/125000)⟩, ⟨589, true, (341231/1000000)⟩, ⟨158, true, (365489/1000000)⟩, ⟨148, true, (80781/250000)⟩, ⟨146, true, (39703/125000)⟩, ⟨289, true, (173607/500000)⟩, ⟨278, true, (140159/500000)⟩, ⟨128, true, (36067/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 70, [12, 13], ⟨17, true, (129397/1000000)⟩⟩, ⟨.polynomial 71, [12, 73], ⟨234, true, (12423/100000)⟩⟩, ⟨.polynomial 72, [61, 62], ⟨168, false, (379187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [90, 115, 128, 24, 92, 77], ⟨237, false, (589643/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [91, 116, 129, 25, 92, 76], ⟨247, false, (581299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [91, 44, 131, 63, 128, 51, 102], ⟨169, true, (19947/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [92, 56, 131, 23, 129, 52, 103], ⟨179, true, (19049/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [92, 111, 43, 65, 22, 113, 10], ⟨468, true, (39937/250000)⟩⟩]
def state9 : List Endpoint := [⟨468, true, (39937/250000)⟩, ⟨179, true, (19049/200000)⟩, ⟨169, true, (19947/200000)⟩, ⟨247, false, (581299/1000000)⟩, ⟨237, false, (589643/1000000)⟩, ⟨168, false, (379187/1000000)⟩, ⟨234, true, (12423/100000)⟩, ⟨17, true, (129397/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨468, true, (39937/250000)⟩, ⟨179, true, (19049/200000)⟩, ⟨169, true, (19947/200000)⟩, ⟨247, false, (581299/1000000)⟩, ⟨237, false, (589643/1000000)⟩, ⟨168, false, (379187/1000000)⟩, ⟨234, true, (12423/100000)⟩, ⟨17, true, (129397/1000000)⟩, ⟨59, true, (17171/125000)⟩, ⟨589, true, (341231/1000000)⟩, ⟨158, true, (365489/1000000)⟩, ⟨146, true, (39703/125000)⟩, ⟨289, true, (173607/500000)⟩, ⟨278, true, (140159/500000)⟩, ⟨128, true, (36067/100000)⟩, ⟨259, true, (17119/50000)⟩, ⟨247, true, (156291/500000)⟩, ⟨245, true, (371661/1000000)⟩, ⟨235, true, (93333/250000)⟩, ⟨18, true, (83837/250000)⟩, ⟨49, true, (160353/500000)⟩, ⟨48, true, (311229/1000000)⟩, ⟨14, true, (140361/500000)⟩, ⟨13, true, (157793/500000)⟩, ⟨25, true, (29899/100000)⟩, ⟨127, true, (170087/1000000)⟩, ⟨79, true, (124467/1000000)⟩, ⟨379, true, (97047/1000000)⟩, ⟨178, true, (58629/500000)⟩, ⟨279, true, (7819/50000)⟩, ⟨369, true, (19719/200000)⟩, ⟨467, true, (63291/500000)⟩, ⟨456, true, (185661/1000000)⟩, ⟨16, true, (119347/1000000)⟩, ⟨356, true, (46833/250000)⟩, ⟨168, true, (123001/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨139, true, (1427/12500)⟩, ⟨129, true, (243/2500)⟩, ⟨248, true, (118047/1000000)⟩, ⟨138, true, (115059/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (144669/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (42832182143233/62750000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20430855445887/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 28, 30, 31, 33, 37, 38, 39, 40, 44, 47, 51, 52, 53, 54, 56, 60, 61, 62, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 100, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 118, 119, 120, 121, 122, 124, 125, 126, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 142] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 83, 33, 45, 98, 37, 10], ⟨568, true, (223627/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [69, 79, 8, 102, 43, 86, 42], ⟨378, true, (96243/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [67, 77, 98, 101, 23, 82, 2], ⟨478, true, (72017/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [68, 78, 99, 102, 101, 2], ⟨578, true, (16433/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [68, 3, 99, 104, 107, 46], ⟨36, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [69, 4, 100, 105, 112, 23, 99], ⟨236, true, (15343/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [70, 5, 101, 106, 77, 43], ⟨356, false, (473389/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [65, 90, 50, 1, 20, 5, 35], ⟨678, true, (126089/1000000)⟩⟩]
def state10 : List Endpoint := [⟨678, true, (126089/1000000)⟩, ⟨356, false, (473389/1000000)⟩, ⟨236, true, (15343/125000)⟩, ⟨36, true, (1634/15625)⟩, ⟨578, true, (16433/100000)⟩, ⟨478, true, (72017/500000)⟩, ⟨378, true, (96243/1000000)⟩, ⟨568, true, (223627/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [66, 91, 51, 2, 37, 35, 9], ⟨679, true, (52127/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [67, 92, 52, 3, 21, 90, 83], ⟨689, true, (128821/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [14, 92, 98, 4, 115, 33, 17], ⟨16, true, (135683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [68, 43, 101, 103, 102, 26], ⟨269, true, (141203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 23, 55, 104, 106, 97, 53], ⟨368, true, (4767/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [69, 91, 38, 29, 19, 99], ⟨347, true, (47397/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [70, 92, 39, 30, 108, 99, 55], ⟨378, true, (50433/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [71, 93, 40, 31, 106, 51], ⟨479, true, (21697/200000)⟩⟩]
def state11 : List Endpoint := [⟨479, true, (21697/200000)⟩, ⟨378, true, (50433/500000)⟩, ⟨347, true, (47397/250000)⟩, ⟨368, true, (4767/50000)⟩, ⟨269, true, (141203/1000000)⟩, ⟨16, true, (135683/1000000)⟩, ⟨689, true, (128821/1000000)⟩, ⟨679, true, (52127/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [19, 47, 104, 108, 60, 36, 42], ⟨69, true, (70713/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [67, 45, 14, 95, 96, 93, 26], ⟨579, true, (61829/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [67, 91, 2, 15, 40, 37, 115], ⟨17, true, (39227/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [68, 92, 3, 16, 112, 33, 58], ⟨127, true, (220029/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [69, 93, 4, 17, 31, 55, 22], ⟨167, true, (66511/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [69, 0, 96, 98, 45, 126, 125], ⟨27, true, (67679/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [68, 95, 4, 18, 106, 63, 60], ⟨137, true, (85307/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [69, 96, 5, 19, 57, 10, 53], ⟨367, true, (54267/500000)⟩⟩]
def state12 : List Endpoint := [⟨367, true, (54267/500000)⟩, ⟨137, true, (85307/500000)⟩, ⟨27, true, (67679/500000)⟩, ⟨167, true, (66511/500000)⟩, ⟨127, true, (220029/1000000)⟩, ⟨17, true, (39227/250000)⟩, ⟨579, true, (61829/500000)⟩, ⟨69, true, (70713/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨367, true, (54267/500000)⟩, ⟨137, true, (85307/500000)⟩, ⟨27, true, (67679/500000)⟩, ⟨167, true, (66511/500000)⟩, ⟨127, true, (220029/1000000)⟩, ⟨17, true, (39227/250000)⟩, ⟨579, true, (61829/500000)⟩, ⟨69, true, (70713/500000)⟩, ⟨479, true, (21697/200000)⟩, ⟨378, true, (50433/500000)⟩, ⟨347, true, (47397/250000)⟩, ⟨368, true, (4767/50000)⟩, ⟨269, true, (141203/1000000)⟩, ⟨16, true, (135683/1000000)⟩, ⟨689, true, (128821/1000000)⟩, ⟨679, true, (52127/500000)⟩, ⟨678, true, (126089/1000000)⟩, ⟨356, false, (473389/1000000)⟩, ⟨236, true, (15343/125000)⟩, ⟨36, true, (1634/15625)⟩, ⟨578, true, (16433/100000)⟩, ⟨478, true, (72017/500000)⟩, ⟨568, true, (223627/1000000)⟩, ⟨468, true, (39937/250000)⟩, ⟨179, true, (19049/200000)⟩, ⟨237, false, (589643/1000000)⟩, ⟨168, false, (379187/1000000)⟩, ⟨59, true, (17171/125000)⟩, ⟨247, true, (156291/500000)⟩, ⟨245, true, (371661/1000000)⟩, ⟨379, true, (97047/1000000)⟩, ⟨178, true, (58629/500000)⟩, ⟨279, true, (7819/50000)⟩, ⟨369, true, (19719/200000)⟩, ⟨467, true, (63291/500000)⟩, ⟨356, true, (46833/250000)⟩, ⟨168, true, (123001/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨248, true, (118047/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (144669/1000000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (42832182143233/62750000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20430855445887/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 28, 29, 32, 40, 41, 51, 52, 53, 54, 55, 58, 59, 60, 61, 63, 64, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 107, 108, 109, 110, 111, 112, 113, 114, 116, 118, 119, 121, 123, 124, 125, 126, 128, 129, 130, 131] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 73, [0, 71], ⟨35, true, (22137/31250)⟩⟩, ⟨.polynomial 0, [72, 17], ⟨58, true, (725939/1000000)⟩⟩, ⟨.polynomial 1, [84, 5], ⟨124, true, (91609/125000)⟩⟩, ⟨.polynomial 74, [85, 18], ⟨249, true, (88013/125000)⟩⟩, ⟨.polynomial 75, [6, 93, 87], ⟨25, true, (160679/500000)⟩⟩, ⟨.polynomial 76, [24, 18, 82], ⟨13, true, (333259/1000000)⟩⟩, ⟨.polynomial 77, [97, 11, 80], ⟨14, true, (85727/250000)⟩⟩, ⟨.polynomial 78, [99, 94, 30], ⟨48, true, (86437/250000)⟩⟩]
def state13 : List Endpoint := [⟨48, true, (86437/250000)⟩, ⟨14, true, (85727/250000)⟩, ⟨13, true, (333259/1000000)⟩, ⟨25, true, (160679/500000)⟩, ⟨249, true, (88013/125000)⟩, ⟨124, true, (91609/125000)⟩, ⟨58, true, (725939/1000000)⟩, ⟨35, true, (22137/31250)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 79, [21, 95, 44], ⟨18, true, (87921/250000)⟩⟩, ⟨.polynomial 80, [96, 16, 23], ⟨89, true, (363247/1000000)⟩⟩, ⟨.polynomial 81, [28, 94, 45], ⟨235, true, (100769/250000)⟩⟩, ⟨.polynomial 82, [29, 53, 88], ⟨123, true, (360413/1000000)⟩⟩, ⟨.polynomial 83, [30, 94, 12], ⟨237, true, (162139/500000)⟩⟩, ⟨.polynomial 84, [31, 25, 46], ⟨239, true, (181271/500000)⟩⟩, ⟨.polynomial 85, [67, 18, 88], ⟨247, false, (281733/500000)⟩⟩, ⟨.polynomial 86, [98, 19, 88], ⟨125, true, (406029/1000000)⟩⟩]
def state14 : List Endpoint := [⟨125, true, (406029/1000000)⟩, ⟨247, false, (281733/500000)⟩, ⟨239, true, (181271/500000)⟩, ⟨237, true, (162139/500000)⟩, ⟨123, true, (360413/1000000)⟩, ⟨235, true, (100769/250000)⟩, ⟨89, true, (363247/1000000)⟩, ⟨18, true, (87921/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 6, [100, 97, 38], ⟨258, true, (409627/1000000)⟩⟩, ⟨.polynomial 87, [100, 49, 23], ⟨259, true, (186519/500000)⟩⟩, ⟨.polynomial 88, [100, 99, 34], ⟨278, true, (312089/1000000)⟩⟩, ⟨.polynomial 89, [100, 31, 33], ⟨289, true, (22689/62500)⟩⟩, ⟨.polynomial 90, [30, 50, 28], ⟨349, true, (4939/12500)⟩⟩, ⟨.polynomial 91, [95, 55, 24], ⟨146, true, (88151/250000)⟩⟩, ⟨.polynomial 92, [96, 43, 53], ⟨148, true, (88573/250000)⟩⟩, ⟨.polynomial 93, [44, 31, 93], ⟨489, true, (345519/1000000)⟩⟩]
def state15 : List Endpoint := [⟨489, true, (345519/1000000)⟩, ⟨148, true, (88573/250000)⟩, ⟨146, true, (88151/250000)⟩, ⟨349, true, (4939/12500)⟩, ⟨289, true, (22689/62500)⟩, ⟨278, true, (312089/1000000)⟩, ⟨259, true, (186519/500000)⟩, ⟨258, true, (409627/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 94, [97, 95, 27], ⟨156, true, (159511/500000)⟩⟩, ⟨.polynomial 95, [96, 31, 40], ⟨569, true, (20057/62500)⟩⟩, ⟨.polynomial 96, [46, 32, 96], ⟨589, true, (95247/250000)⟩⟩, ⟨.polynomial 97, [123, 25, 22, 68, 95], ⟨28, true, (56331/500000)⟩⟩, ⟨.polynomial 7, [27, 116, 22, 55, 94], ⟨15, true, (541/4000)⟩⟩, ⟨.polynomial 8, [28, 116, 70, 119, 90], ⟨36, true, (53051/500000)⟩⟩, ⟨.polynomial 9, [125, 69, 124, 26, 83], ⟨29, true, (6603/62500)⟩⟩, ⟨.polynomial 98, [19, 71, 117, 28, 81], ⟨234, true, (135337/1000000)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (135337/1000000)⟩, ⟨29, true, (6603/62500)⟩, ⟨36, true, (53051/500000)⟩, ⟨15, true, (541/4000)⟩, ⟨28, true, (56331/500000)⟩, ⟨589, true, (95247/250000)⟩, ⟨569, true, (20057/62500)⟩, ⟨156, true, (159511/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 11, [117, 14, 28, 116, 86], ⟨269, true, (146757/1000000)⟩⟩, ⟨.polynomial 99, [30, 115, 118, 37, 18], ⟨126, true, (39319/250000)⟩⟩, ⟨.polynomial 12, [130, 72, 33, 120, 90], ⟨38, true, (2489/25000)⟩⟩, ⟨.polynomial 100, [121, 14, 21, 114, 92], ⟨389, true, (106763/1000000)⟩⟩, ⟨.polynomial 15, [114, 47, 74, 113, 53], ⟨138, true, (31543/250000)⟩⟩, ⟨.polynomial 16, [5, 13, 33, 116, 86], ⟨248, true, (68153/500000)⟩⟩, ⟨.polynomial 17, [66, 75, 34, 112, 91], ⟨479, true, (109557/1000000)⟩⟩, ⟨.polynomial 18, [38, 110, 128, 74, 101], ⟨357, true, (80203/500000)⟩⟩]
def state17 : List Endpoint := [⟨357, true, (80203/500000)⟩, ⟨479, true, (109557/1000000)⟩, ⟨248, true, (68153/500000)⟩, ⟨138, true, (31543/250000)⟩, ⟨389, true, (106763/1000000)⟩, ⟨38, true, (2489/25000)⟩, ⟨126, true, (39319/250000)⟩, ⟨269, true, (146757/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨357, true, (80203/500000)⟩, ⟨479, true, (109557/1000000)⟩, ⟨248, true, (68153/500000)⟩, ⟨138, true, (31543/250000)⟩, ⟨389, true, (106763/1000000)⟩, ⟨38, true, (2489/25000)⟩, ⟨126, true, (39319/250000)⟩, ⟨269, true, (146757/1000000)⟩, ⟨29, true, (6603/62500)⟩, ⟨36, true, (53051/500000)⟩, ⟨15, true, (541/4000)⟩, ⟨28, true, (56331/500000)⟩, ⟨589, true, (95247/250000)⟩, ⟨569, true, (20057/62500)⟩, ⟨156, true, (159511/500000)⟩, ⟨489, true, (345519/1000000)⟩, ⟨148, true, (88573/250000)⟩, ⟨146, true, (88151/250000)⟩, ⟨289, true, (22689/62500)⟩, ⟨278, true, (312089/1000000)⟩, ⟨259, true, (186519/500000)⟩, ⟨258, true, (409627/1000000)⟩, ⟨125, true, (406029/1000000)⟩, ⟨237, true, (162139/500000)⟩, ⟨235, true, (100769/250000)⟩, ⟨89, true, (363247/1000000)⟩, ⟨18, true, (87921/250000)⟩, ⟨48, true, (86437/250000)⟩, ⟨14, true, (85727/250000)⟩, ⟨13, true, (333259/1000000)⟩, ⟨25, true, (160679/500000)⟩, ⟨249, true, (88013/125000)⟩, ⟨124, true, (91609/125000)⟩, ⟨58, true, (725939/1000000)⟩, ⟨35, true, (22137/31250)⟩, ⟨367, true, (54267/500000)⟩, ⟨137, true, (85307/500000)⟩, ⟨167, true, (66511/500000)⟩, ⟨127, true, (220029/1000000)⟩, ⟨17, true, (39227/250000)⟩, ⟨579, true, (61829/500000)⟩, ⟨69, true, (70713/500000)⟩, ⟨378, true, (50433/500000)⟩, ⟨368, true, (4767/50000)⟩, ⟨678, true, (126089/1000000)⟩, ⟨236, true, (15343/125000)⟩, ⟨568, true, (223627/1000000)⟩, ⟨179, true, (19049/200000)⟩, ⟨237, false, (589643/1000000)⟩, ⟨168, false, (379187/1000000)⟩, ⟨247, true, (156291/500000)⟩, ⟨245, true, (371661/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (42832182143233/62750000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20430855445887/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 49, 51, 56, 58, 62, 64, 65, 66, 68, 69, 77, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 20, [10, 12, 33, 82, 54], ⟨59, true, (72837/500000)⟩⟩, ⟨.polynomial 21, [98, 47, 34, 82, 73], ⟨578, true, (170049/1000000)⟩⟩, ⟨.polynomial 22, [104, 54, 98, 34, 77], ⟨129, true, (12823/125000)⟩⟩, ⟨.polynomial 23, [32, 85, 99, 90, 76], ⟨139, true, (60903/500000)⟩⟩, ⟨.polynomial 25, [9, 89, 37, 92, 78], ⟨358, true, (20391/200000)⟩⟩, ⟨.polynomial 101, [101, 17, 30, 87, 75], ⟨189, true, (104871/1000000)⟩⟩, ⟨.polynomial 26, [37, 88, 3, 90, 67], ⟨149, true, (6227/62500)⟩⟩, ⟨.polynomial 27, [93, 40, 50, 17, 10, 105, 85], ⟨168, true, (131899/1000000)⟩⟩]
def state18 : List Endpoint := [⟨168, true, (131899/1000000)⟩, ⟨149, true, (6227/62500)⟩, ⟨189, true, (104871/1000000)⟩, ⟨358, true, (20391/200000)⟩, ⟨139, true, (60903/500000)⟩, ⟨129, true, (12823/125000)⟩, ⟨578, true, (170049/1000000)⟩, ⟨59, true, (72837/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 28, [50, 7, 88, 42, 12, 105, 79], ⟨379, true, (51627/500000)⟩⟩, ⟨.polynomial 31, [96, 104, 23, 14, 95, 42, 78], ⟨356, true, (98721/500000)⟩⟩, ⟨.polynomial 33, [39, 102, 96, 40, 19, 32, 76], ⟨16, true, (138063/1000000)⟩⟩, ⟨.polynomial 34, [91, 62, 26, 102, 12, 32, 72], ⟨478, true, (9261/62500)⟩⟩, ⟨.polynomial 36, [110, 15, 107, 99, 45, 98, 89], ⟨568, true, (57619/250000)⟩⟩, ⟨.polynomial 37, [64, 99, 105, 102, 106, 100, 78], ⟨456, true, (4923/25000)⟩⟩, ⟨.polynomial 38, [107, 50, 104, 103, 64, 100, 79], ⟨467, true, (13779/100000)⟩⟩, ⟨.polynomial 102, [47, 58, 31, 60, 17, 101, 75], ⟨346, true, (77041/500000)⟩⟩]
def state19 : List Endpoint := [⟨346, true, (77041/500000)⟩, ⟨467, true, (13779/100000)⟩, ⟨456, true, (4923/25000)⟩, ⟨568, true, (57619/250000)⟩, ⟨478, true, (9261/62500)⟩, ⟨16, true, (138063/1000000)⟩, ⟨356, true, (98721/500000)⟩, ⟨379, true, (51627/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 39, [9, 61, 13, 0, 47, 102, 79], ⟨369, true, (53347/500000)⟩⟩, ⟨.polynomial 40, [36, 10, 97, 49, 35, 100, 74], ⟨279, true, (88323/500000)⟩⟩, ⟨.polynomial 103, [106, 24, 20, 104, 112, 35, 67], ⟨234, true, (39621/250000)⟩⟩, ⟨.polynomial 104, [70, 66, 103, 57, 39, 102, 81], ⟨157, true, (103313/1000000)⟩⟩, ⟨.polynomial 105, [124, 7, 44, 115, 50, 63, 98], ⟨268, true, (51089/500000)⟩⟩, ⟨.polynomial 106, [16, 62, 54, 4, 26, 34, 99], ⟨689, true, (14127/100000)⟩⟩, ⟨.polynomial 44, [54, 102, 15, 41, 19, 10, 84], ⟨178, true, (65289/500000)⟩⟩, ⟨.polynomial 45, [57, 70, 33, 14, 52, 63, 81], ⟨79, true, (139927/1000000)⟩⟩]
def state20 : List Endpoint := [⟨79, true, (139927/1000000)⟩, ⟨178, true, (65289/500000)⟩, ⟨689, true, (14127/100000)⟩, ⟨268, true, (51089/500000)⟩, ⟨157, true, (103313/1000000)⟩, ⟨234, true, (39621/250000)⟩, ⟨279, true, (88323/500000)⟩, ⟨369, true, (53347/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 46, [58, 104, 19, 0, 29, 64, 95], ⟨379, true, (21097/200000)⟩⟩, ⟨.polynomial 47, [35, 105, 51, 65, 58, 72, 79], ⟨79, true, (76611/500000)⟩⟩, ⟨.polynomial 48, [56, 106, 117, 51, 123, 44, 79], ⟨27, true, (141423/1000000)⟩⟩, ⟨.polynomial 107, [125, 107, 108, 52, 124, 5, 80], ⟨67, true, (10577/100000)⟩⟩, ⟨.polynomial 50, [1, 125, 119], ⟨25, true, (327423/1000000)⟩⟩, ⟨.polynomial 51, [38, 18, 115], ⟨13, true, (67433/200000)⟩⟩, ⟨.polynomial 52, [39, 2, 65], ⟨37, true, (160203/500000)⟩⟩, ⟨.polynomial 108, [40, 72, 14], ⟨39, true, (177111/500000)⟩⟩]
def state21 : List Endpoint := [⟨39, true, (177111/500000)⟩, ⟨37, true, (160203/500000)⟩, ⟨13, true, (67433/200000)⟩, ⟨25, true, (327423/1000000)⟩, ⟨67, true, (10577/100000)⟩, ⟨27, true, (141423/1000000)⟩, ⟨79, true, (76611/500000)⟩, ⟨379, true, (21097/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨39, true, (177111/500000)⟩, ⟨37, true, (160203/500000)⟩, ⟨13, true, (67433/200000)⟩, ⟨25, true, (327423/1000000)⟩, ⟨67, true, (10577/100000)⟩, ⟨27, true, (141423/1000000)⟩, ⟨79, true, (76611/500000)⟩, ⟨379, true, (21097/200000)⟩, ⟨178, true, (65289/500000)⟩, ⟨689, true, (14127/100000)⟩, ⟨268, true, (51089/500000)⟩, ⟨157, true, (103313/1000000)⟩, ⟨234, true, (39621/250000)⟩, ⟨279, true, (88323/500000)⟩, ⟨369, true, (53347/500000)⟩, ⟨467, true, (13779/100000)⟩, ⟨456, true, (4923/25000)⟩, ⟨478, true, (9261/62500)⟩, ⟨16, true, (138063/1000000)⟩, ⟨356, true, (98721/500000)⟩, ⟨168, true, (131899/1000000)⟩, ⟨149, true, (6227/62500)⟩, ⟨189, true, (104871/1000000)⟩, ⟨358, true, (20391/200000)⟩, ⟨139, true, (60903/500000)⟩, ⟨129, true, (12823/125000)⟩, ⟨578, true, (170049/1000000)⟩, ⟨357, true, (80203/500000)⟩, ⟨138, true, (31543/250000)⟩, ⟨389, true, (106763/1000000)⟩, ⟨38, true, (2489/25000)⟩, ⟨126, true, (39319/250000)⟩, ⟨269, true, (146757/1000000)⟩, ⟨29, true, (6603/62500)⟩, ⟨36, true, (53051/500000)⟩, ⟨28, true, (56331/500000)⟩, ⟨569, true, (20057/62500)⟩, ⟨237, true, (162139/500000)⟩, ⟨48, true, (86437/250000)⟩, ⟨14, true, (85727/250000)⟩, ⟨249, true, (88013/125000)⟩, ⟨124, true, (91609/125000)⟩, ⟨58, true, (725939/1000000)⟩, ⟨35, true, (22137/31250)⟩, ⟨367, true, (54267/500000)⟩, ⟨167, true, (66511/500000)⟩, ⟨127, true, (220029/1000000)⟩, ⟨17, true, (39227/250000)⟩, ⟨579, true, (61829/500000)⟩, ⟨378, true, (50433/500000)⟩, ⟨678, true, (126089/1000000)⟩, ⟨237, false, (589643/1000000)⟩, ⟨168, false, (379187/1000000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (42832182143233/62750000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (20430855445887/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 35, 36, 37, 38, 39, 40, 41, 43, 45, 55, 59, 60, 63, 64, 65, 66, 67, 69, 70, 71, 72, 74, 76, 80, 81, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133, 134, 135, 136] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 109, [95, 4, 79], ⟨56, true, (29177/100000)⟩⟩, ⟨.polynomial 57, [19, 94, 21], ⟨18, true, (181481/500000)⟩⟩, ⟨.polynomial 110, [6, 95, 52], ⟨78, true, (324859/1000000)⟩⟩, ⟨.polynomial 59, [94, 93, 19], ⟨245, true, (9573/25000)⟩⟩, ⟨.polynomial 60, [95, 92, 19], ⟨247, true, (32379/100000)⟩⟩, ⟨.polynomial 61, [94, 18, 53], ⟨259, true, (49163/125000)⟩⟩, ⟨.polynomial 62, [37, 16, 26], ⟨128, true, (391353/1000000)⟩⟩, ⟨.polynomial 63, [95, 17, 57], ⟨278, true, (321267/1000000)⟩⟩]
def state22 : List Endpoint := [⟨278, true, (321267/1000000)⟩, ⟨128, true, (391353/1000000)⟩, ⟨259, true, (49163/125000)⟩, ⟨247, true, (32379/100000)⟩, ⟨245, true, (9573/25000)⟩, ⟨78, true, (324859/1000000)⟩, ⟨18, true, (181481/500000)⟩, ⟨56, true, (29177/100000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 64, [18, 40, 17], ⟨289, true, (78041/200000)⟩⟩, ⟨.polynomial 65, [90, 24, 54], ⟨146, true, (90953/250000)⟩⟩, ⟨.polynomial 66, [91, 27, 18], ⟨148, true, (185877/500000)⟩⟩, ⟨.polynomial 67, [22, 37, 19], ⟨158, true, (20197/50000)⟩⟩, ⟨.polynomial 68, [38, 60, 90], ⟨589, true, (386707/1000000)⟩⟩, ⟨.polynomial 69, [49, 83], ⟨59, true, (39501/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [91, 103, 109, 19, 49, 83], ⟨78, false, (9532/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [91, 34, 14, 49, 109, 39, 95], ⟨169, true, (102589/1000000)⟩⟩]
def state23 : List Endpoint := [⟨169, true, (102589/1000000)⟩, ⟨78, false, (9532/15625)⟩, ⟨59, true, (39501/250000)⟩, ⟨589, true, (386707/1000000)⟩, ⟨158, true, (20197/50000)⟩, ⟨148, true, (185877/500000)⟩, ⟨146, true, (90953/250000)⟩, ⟨289, true, (78041/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [92, 43, 111, 17, 110, 40, 96], ⟨179, true, (12007/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [92, 101, 35, 51, 55, 103, 6], ⟨468, true, (43357/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [93, 102, 36, 52, 60, 41, 6], ⟨568, true, (238429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [94, 103, 37, 53, 16, 68, 27], ⟨678, true, (27441/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [90, 99, 24, 115, 58, 103, 2], ⟨478, true, (30533/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [91, 100, 25, 116, 63, 2], ⟨578, true, (1727/10000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [91, 3, 115, 21, 65, 52], ⟨36, true, (6769/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [92, 4, 116, 22, 99, 46], ⟨356, false, (91557/200000)⟩⟩]
def state24 : List Endpoint := [⟨356, false, (91557/200000)⟩, ⟨36, true, (6769/62500)⟩, ⟨578, true, (1727/10000)⟩, ⟨478, true, (30533/200000)⟩, ⟨678, true, (27441/200000)⟩, ⟨568, true, (238429/1000000)⟩, ⟨468, true, (43357/250000)⟩, ⟨179, true, (12007/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 4, 117, 28, 125, 61, 116], ⟨236, true, (128257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [89, 109, 56, 0, 17, 74, 33], ⟨678, true, (4303/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [90, 110, 57, 1, 39, 33, 9], ⟨679, true, (54829/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [91, 111, 58, 2, 18, 56, 49], ⟨689, true, (18191/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [79, 72, 116, 3, 127, 30, 75], ⟨16, true, (145411/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,9, true⟩, [80, 73, 117, 4, 62, 29, 35], ⟨69, true, (155201/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [93, 46, 120, 121, 70, 24], ⟨269, true, (74759/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [93, 21, 62, 122, 123, 117, 59], ⟨368, true, (96519/1000000)⟩⟩]
def state25 : List Endpoint := [⟨368, true, (96519/1000000)⟩, ⟨269, true, (74759/500000)⟩, ⟨69, true, (155201/1000000)⟩, ⟨16, true, (145411/1000000)⟩, ⟨689, true, (18191/125000)⟩, ⟨679, true, (54829/500000)⟩, ⟨678, true, (4303/31250)⟩, ⟨236, true, (128257/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨368, true, (96519/1000000)⟩, ⟨269, true, (74759/500000)⟩, ⟨69, true, (155201/1000000)⟩, ⟨16, true, (145411/1000000)⟩, ⟨689, true, (18191/125000)⟩, ⟨679, true, (54829/500000)⟩, ⟨678, true, (4303/31250)⟩, ⟨236, true, (128257/1000000)⟩, ⟨356, false, (91557/200000)⟩, ⟨36, true, (6769/62500)⟩, ⟨578, true, (1727/10000)⟩, ⟨478, true, (30533/200000)⟩, ⟨568, true, (238429/1000000)⟩, ⟨468, true, (43357/250000)⟩, ⟨179, true, (12007/125000)⟩, ⟨169, true, (102589/1000000)⟩, ⟨59, true, (39501/250000)⟩, ⟨589, true, (386707/1000000)⟩, ⟨146, true, (90953/250000)⟩, ⟨128, true, (391353/1000000)⟩, ⟨247, true, (32379/100000)⟩, ⟨245, true, (9573/25000)⟩, ⟨18, true, (181481/500000)⟩, ⟨56, true, (29177/100000)⟩, ⟨25, true, (327423/1000000)⟩, ⟨67, true, (10577/100000)⟩, ⟨79, true, (76611/500000)⟩, ⟨379, true, (21097/200000)⟩, ⟨178, true, (65289/500000)⟩, ⟨268, true, (51089/500000)⟩, ⟨157, true, (103313/1000000)⟩, ⟨234, true, (39621/250000)⟩, ⟨279, true, (88323/500000)⟩, ⟨369, true, (53347/500000)⟩, ⟨467, true, (13779/100000)⟩, ⟨356, true, (98721/500000)⟩, ⟨168, true, (131899/1000000)⟩, ⟨149, true, (6227/62500)⟩, ⟨358, true, (20391/200000)⟩, ⟨139, true, (60903/500000)⟩, ⟨129, true, (12823/125000)⟩, ⟨138, true, (31543/250000)⟩, ⟨38, true, (2489/25000)⟩, ⟨14, true, (85727/250000)⟩, ⟨249, true, (88013/125000)⟩, ⟨124, true, (91609/125000)⟩, ⟨127, true, (220029/1000000)⟩, ⟨237, false, (589643/1000000)⟩, ⟨168, false, (379187/1000000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (42832182143233/62750000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 22, 25, 27, 28, 30, 31, 35, 36, 38, 39, 40, 42, 43, 44, 45, 46, 47, 51, 52, 53, 55, 56, 57, 60, 62, 71, 72, 73, 78, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [58, 76, 46, 20, 57, 40], ⟨279, false, (26363/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [59, 77, 47, 21, 32, 83], ⟨347, true, (49887/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [60, 78, 48, 22, 89, 83, 43], ⟨378, true, (52627/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [61, 79, 49, 23, 47, 40], ⟨479, true, (55757/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [62, 80, 50, 24, 23, 57], ⟨178, false, (88351/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [58, 33, 16, 81, 82, 80, 22], ⟨579, true, (5171/40000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [58, 79, 2, 17, 49, 28, 95], ⟨17, true, (85463/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [59, 80, 3, 18, 52, 26, 47], ⟨127, true, (235249/1000000)⟩⟩]
def state26 : List Endpoint := [⟨127, true, (235249/1000000)⟩, ⟨17, true, (85463/500000)⟩, ⟨579, true, (5171/40000)⟩, ⟨178, false, (88351/250000)⟩, ⟨479, true, (55757/500000)⟩, ⟨378, true, (52627/500000)⟩, ⟨347, true, (49887/250000)⟩, ⟨279, false, (26363/62500)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [60, 81, 4, 19, 26, 44, 23], ⟨167, true, (142851/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [60, 0, 83, 39, 33, 103, 102], ⟨27, true, (144767/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [59, 83, 4, 20, 90, 51, 49], ⟨137, true, (35577/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [60, 84, 5, 21, 46, 11, 44], ⟨367, true, (112693/1000000)⟩⟩, ⟨.polynomial 73, [0, 86], ⟨35, true, (712543/1000000)⟩⟩, ⟨.polynomial 0, [87, 19], ⟨58, true, (368773/500000)⟩⟩, ⟨.polynomial 1, [97, 5], ⟨124, true, (742701/1000000)⟩⟩, ⟨.polynomial 74, [98, 20], ⟨249, true, (177377/250000)⟩⟩]
def state27 : List Endpoint := [⟨249, true, (177377/250000)⟩, ⟨124, true, (742701/1000000)⟩, ⟨58, true, (368773/500000)⟩, ⟨35, true, (712543/1000000)⟩, ⟨367, true, (112693/1000000)⟩, ⟨137, true, (35577/200000)⟩, ⟨27, true, (144767/1000000)⟩, ⟨167, true, (142851/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 75, [6, 106, 100], ⟨25, true, (330767/1000000)⟩⟩, ⟨.polynomial 76, [26, 20, 96], ⟨13, true, (69343/200000)⟩⟩, ⟨.polynomial 77, [109, 11, 94], ⟨14, true, (178463/500000)⟩⟩, ⟨.polynomial 78, [111, 107, 32], ⟨48, true, (89857/250000)⟩⟩, ⟨.polynomial 79, [23, 108, 56], ⟨18, true, (37031/100000)⟩⟩, ⟨.polynomial 111, [46, 109, 27], ⟨78, true, (168233/500000)⟩⟩, ⟨.polynomial 80, [110, 24, 26], ⟨89, true, (393729/1000000)⟩⟩, ⟨.polynomial 81, [30, 108, 58], ⟨235, true, (418699/1000000)⟩⟩]
def state28 : List Endpoint := [⟨235, true, (418699/1000000)⟩, ⟨89, true, (393729/1000000)⟩, ⟨78, true, (168233/500000)⟩, ⟨18, true, (37031/100000)⟩, ⟨48, true, (89857/250000)⟩, ⟨14, true, (178463/500000)⟩, ⟨13, true, (69343/200000)⟩, ⟨25, true, (330767/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 83, [31, 107, 12], ⟨237, true, (6679/20000)⟩⟩, ⟨.polynomial 84, [32, 26, 58], ⟨239, true, (384469/1000000)⟩⟩, ⟨.polynomial 85, [84, 18, 102], ⟨247, false, (274123/500000)⟩⟩, ⟨.polynomial 86, [111, 19, 57], ⟨125, true, (215781/500000)⟩⟩, ⟨.polynomial 87, [112, 60, 22], ⟨259, true, (398921/1000000)⟩⟩, ⟨.polynomial 88, [112, 58, 35], ⟨278, true, (166437/500000)⟩⟩, ⟨.polynomial 89, [59, 31, 34], ⟨289, true, (49653/125000)⟩⟩, ⟨.polynomial 90, [29, 58, 27], ⟨349, true, (416547/1000000)⟩⟩]
def state29 : List Endpoint := [⟨349, true, (416547/1000000)⟩, ⟨289, true, (49653/125000)⟩, ⟨278, true, (166437/500000)⟩, ⟨259, true, (398921/1000000)⟩, ⟨125, true, (215781/500000)⟩, ⟨247, false, (274123/500000)⟩, ⟨239, true, (384469/1000000)⟩, ⟨237, true, (6679/20000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 91, [108, 66, 23], ⟨146, true, (373641/1000000)⟩⟩, ⟨.polynomial 92, [109, 44, 61], ⟨148, true, (376243/1000000)⟩⟩, ⟨.polynomial 93, [45, 30, 107], ⟨489, true, (357179/1000000)⟩⟩, ⟨.polynomial 94, [65, 109, 26], ⟨156, true, (84791/250000)⟩⟩, ⟨.polynomial 95, [110, 30, 41], ⟨569, true, (331933/1000000)⟩⟩, ⟨.polynomial 7, [24, 126, 19, 53, 107], ⟨15, true, (2291/15625)⟩⟩, ⟨.polynomial 8, [25, 126, 80, 61, 103], ⟨36, true, (21749/200000)⟩⟩, ⟨.polynomial 9, [134, 79, 133, 23, 97], ⟨29, true, (21587/200000)⟩⟩]
def state30 : List Endpoint := [⟨29, true, (21587/200000)⟩, ⟨36, true, (21749/200000)⟩, ⟨15, true, (2291/15625)⟩, ⟨569, true, (331933/1000000)⟩, ⟨156, true, (84791/250000)⟩, ⟨489, true, (357179/1000000)⟩, ⟨148, true, (376243/1000000)⟩, ⟨146, true, (373641/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨29, true, (21587/200000)⟩, ⟨36, true, (21749/200000)⟩, ⟨15, true, (2291/15625)⟩, ⟨569, true, (331933/1000000)⟩, ⟨156, true, (84791/250000)⟩, ⟨489, true, (357179/1000000)⟩, ⟨148, true, (376243/1000000)⟩, ⟨146, true, (373641/1000000)⟩, ⟨349, true, (416547/1000000)⟩, ⟨289, true, (49653/125000)⟩, ⟨278, true, (166437/500000)⟩, ⟨259, true, (398921/1000000)⟩, ⟨125, true, (215781/500000)⟩, ⟨247, false, (274123/500000)⟩, ⟨239, true, (384469/1000000)⟩, ⟨237, true, (6679/20000)⟩, ⟨235, true, (418699/1000000)⟩, ⟨89, true, (393729/1000000)⟩, ⟨78, true, (168233/500000)⟩, ⟨18, true, (37031/100000)⟩, ⟨48, true, (89857/250000)⟩, ⟨14, true, (178463/500000)⟩, ⟨13, true, (69343/200000)⟩, ⟨25, true, (330767/1000000)⟩, ⟨249, true, (177377/250000)⟩, ⟨124, true, (742701/1000000)⟩, ⟨58, true, (368773/500000)⟩, ⟨35, true, (712543/1000000)⟩, ⟨367, true, (112693/1000000)⟩, ⟨137, true, (35577/200000)⟩, ⟨167, true, (142851/1000000)⟩, ⟨127, true, (235249/1000000)⟩, ⟨17, true, (85463/500000)⟩, ⟨579, true, (5171/40000)⟩, ⟨178, false, (88351/250000)⟩, ⟨378, true, (52627/500000)⟩, ⟨279, false, (26363/62500)⟩, ⟨368, true, (96519/1000000)⟩, ⟨69, true, (155201/1000000)⟩, ⟨678, true, (4303/31250)⟩, ⟨236, true, (128257/1000000)⟩, ⟨356, false, (91557/200000)⟩, ⟨568, true, (238429/1000000)⟩, ⟨179, true, (12007/125000)⟩, ⟨247, true, (32379/100000)⟩, ⟨245, true, (9573/25000)⟩, ⟨56, true, (29177/100000)⟩, ⟨79, true, (76611/500000)⟩, ⟨234, true, (39621/250000)⟩, ⟨356, true, (98721/500000)⟩, ⟨149, true, (6227/62500)⟩, ⟨358, true, (20391/200000)⟩, ⟨237, false, (589643/1000000)⟩, ⟨168, false, (379187/1000000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (42832182143233/62750000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 39, 40, 42, 46, 47, 48, 52, 54, 60, 61, 63, 66, 71, 75, 77, 78, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 11, [90, 11, 24, 89, 63], ⟨269, true, (151019/1000000)⟩⟩, ⟨.polynomial 99, [26, 88, 91, 32, 14], ⟨126, true, (165891/1000000)⟩⟩, ⟨.polynomial 12, [101, 53, 29, 93, 67], ⟨38, true, (25149/250000)⟩⟩, ⟨.polynomial 100, [94, 11, 17, 88, 69], ⟨389, true, (14109/125000)⟩⟩, ⟨.polynomial 15, [88, 41, 55, 87, 45], ⟨138, true, (132701/1000000)⟩⟩, ⟨.polynomial 16, [53, 10, 29, 90, 63], ⟨248, true, (18609/125000)⟩⟩, ⟨.polynomial 17, [50, 56, 30, 86, 68], ⟨479, true, (112087/1000000)⟩⟩, ⟨.polynomial 18, [34, 85, 101, 56, 77], ⟨357, true, (162961/1000000)⟩⟩]
def state31 : List Endpoint := [⟨357, true, (162961/1000000)⟩, ⟨479, true, (112087/1000000)⟩, ⟨248, true, (18609/125000)⟩, ⟨138, true, (132701/1000000)⟩, ⟨389, true, (14109/125000)⟩, ⟨38, true, (25149/250000)⟩, ⟨126, true, (165891/1000000)⟩, ⟨269, true, (151019/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 21, [102, 50, 34, 86, 78], ⟨578, true, (174779/1000000)⟩⟩, ⟨.polynomial 22, [106, 59, 102, 34, 82], ⟨129, true, (52017/500000)⟩⟩, ⟨.polynomial 23, [32, 89, 103, 94, 81], ⟨139, true, (61851/500000)⟩⟩, ⟨.polynomial 24, [55, 88, 21, 4, 47], ⟨478, true, (159843/1000000)⟩⟩, ⟨.polynomial 25, [9, 94, 38, 97, 84], ⟨358, true, (103517/1000000)⟩⟩, ⟨.polynomial 26, [37, 92, 3, 94, 73], ⟨149, true, (50239/500000)⟩⟩, ⟨.polynomial 112, [4, 91, 23, 57, 50], ⟨189, true, (56697/500000)⟩⟩, ⟨.polynomial 27, [98, 41, 52, 17, 10, 61, 91], ⟨168, true, (138577/1000000)⟩⟩]
def state32 : List Endpoint := [⟨168, true, (138577/1000000)⟩, ⟨189, true, (56697/500000)⟩, ⟨149, true, (50239/500000)⟩, ⟨358, true, (103517/1000000)⟩, ⟨478, true, (159843/1000000)⟩, ⟨139, true, (61851/500000)⟩, ⟨129, true, (52017/500000)⟩, ⟨578, true, (174779/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 31, [100, 108, 20, 13, 99, 42, 84], ⟨356, true, (101003/500000)⟩⟩, ⟨.polynomial 113, [94, 42, 2, 61, 60, 11, 78], ⟨178, true, (8563/62500)⟩⟩, ⟨.polynomial 33, [40, 107, 101, 41, 19, 30, 83], ⟨16, true, (145999/1000000)⟩⟩, ⟨.polynomial 37, [64, 102, 108, 105, 109, 103, 83], ⟨456, true, (99253/500000)⟩⟩, ⟨.polynomial 38, [110, 49, 107, 106, 64, 103, 84], ⟨467, true, (70197/500000)⟩⟩, ⟨.polynomial 102, [46, 58, 27, 61, 15, 104, 80], ⟨346, true, (163557/1000000)⟩⟩, ⟨.polynomial 39, [8, 62, 12, 0, 46, 105, 84], ⟨369, true, (54699/500000)⟩⟩, ⟨.polynomial 40, [33, 9, 100, 48, 32, 103, 80], ⟨279, true, (23151/125000)⟩⟩]
def state33 : List Endpoint := [⟨279, true, (23151/125000)⟩, ⟨369, true, (54699/500000)⟩, ⟨346, true, (163557/1000000)⟩, ⟨467, true, (70197/500000)⟩, ⟨456, true, (99253/500000)⟩, ⟨16, true, (145999/1000000)⟩, ⟨178, true, (8563/62500)⟩, ⟨356, true, (101003/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 103, [109, 22, 18, 107, 115, 31, 77], ⟨234, true, (168839/1000000)⟩⟩, ⟨.polynomial 104, [70, 68, 106, 56, 36, 105, 86], ⟨157, true, (27313/250000)⟩⟩, ⟨.polynomial 105, [125, 68, 42, 118, 49, 63, 102], ⟨268, true, (26537/250000)⟩⟩, ⟨.polynomial 106, [14, 65, 53, 4, 24, 30, 103], ⟨689, true, (148481/1000000)⟩⟩, ⟨.polynomial 114, [30, 105, 107, 46, 121, 19, 62], ⟨59, true, (173121/1000000)⟩⟩, ⟨.polynomial 46, [56, 106, 16, 76, 26, 62, 98], ⟨379, true, (108537/1000000)⟩⟩, ⟨.polynomial 47, [32, 107, 49, 63, 56, 73, 85], ⟨79, true, (32393/200000)⟩⟩, ⟨.polynomial 48, [54, 108, 119, 48, 125, 40, 85], ⟨27, true, (6057/40000)⟩⟩]
def state34 : List Endpoint := [⟨27, true, (6057/40000)⟩, ⟨79, true, (32393/200000)⟩, ⟨379, true, (108537/1000000)⟩, ⟨59, true, (173121/1000000)⟩, ⟨689, true, (148481/1000000)⟩, ⟨268, true, (26537/250000)⟩, ⟨157, true, (27313/250000)⟩, ⟨234, true, (168839/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨27, true, (6057/40000)⟩, ⟨79, true, (32393/200000)⟩, ⟨379, true, (108537/1000000)⟩, ⟨59, true, (173121/1000000)⟩, ⟨689, true, (148481/1000000)⟩, ⟨268, true, (26537/250000)⟩, ⟨157, true, (27313/250000)⟩, ⟨234, true, (168839/1000000)⟩, ⟨279, true, (23151/125000)⟩, ⟨369, true, (54699/500000)⟩, ⟨467, true, (70197/500000)⟩, ⟨456, true, (99253/500000)⟩, ⟨16, true, (145999/1000000)⟩, ⟨178, true, (8563/62500)⟩, ⟨356, true, (101003/500000)⟩, ⟨168, true, (138577/1000000)⟩, ⟨189, true, (56697/500000)⟩, ⟨149, true, (50239/500000)⟩, ⟨358, true, (103517/1000000)⟩, ⟨478, true, (159843/1000000)⟩, ⟨139, true, (61851/500000)⟩, ⟨129, true, (52017/500000)⟩, ⟨578, true, (174779/1000000)⟩, ⟨357, true, (162961/1000000)⟩, ⟨248, true, (18609/125000)⟩, ⟨138, true, (132701/1000000)⟩, ⟨389, true, (14109/125000)⟩, ⟨38, true, (25149/250000)⟩, ⟨126, true, (165891/1000000)⟩, ⟨269, true, (151019/1000000)⟩, ⟨29, true, (21587/200000)⟩, ⟨36, true, (21749/200000)⟩, ⟨247, false, (274123/500000)⟩, ⟨237, true, (6679/20000)⟩, ⟨89, true, (393729/1000000)⟩, ⟨48, true, (89857/250000)⟩, ⟨14, true, (178463/500000)⟩, ⟨249, true, (177377/250000)⟩, ⟨124, true, (742701/1000000)⟩, ⟨58, true, (368773/500000)⟩, ⟨35, true, (712543/1000000)⟩, ⟨367, true, (112693/1000000)⟩, ⟨167, true, (142851/1000000)⟩, ⟨127, true, (235249/1000000)⟩, ⟨17, true, (85463/500000)⟩, ⟨579, true, (5171/40000)⟩, ⟨378, true, (52627/500000)⟩, ⟨69, true, (155201/1000000)⟩, ⟨678, true, (4303/31250)⟩, ⟨56, true, (29177/100000)⟩, ⟨237, false, (589643/1000000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (42832182143233/62750000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 45, 47, 49, 52, 53, 56, 57, 58, 59, 60, 62, 63, 64, 65, 67, 70, 71, 78, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 107, [49, 74, 75, 34, 91, 4, 51], ⟨67, true, (56291/500000)⟩⟩, ⟨.polynomial 50, [1, 92, 86], ⟨25, true, (13497/40000)⟩⟩, ⟨.polynomial 52, [33, 1, 43], ⟨37, true, (16701/50000)⟩⟩, ⟨.polynomial 108, [34, 50, 12], ⟨39, true, (11667/31250)⟩⟩, ⟨.polynomial 109, [95, 3, 79], ⟨56, true, (149291/500000)⟩⟩, ⟨.polynomial 115, [0, 71, 94], ⟨568, false, (484913/1000000)⟩⟩, ⟨.polynomial 57, [18, 95, 21], ⟨18, true, (47197/125000)⟩⟩, ⟨.polynomial 110, [6, 96, 55], ⟨78, true, (171639/500000)⟩⟩]
def state35 : List Endpoint := [⟨78, true, (171639/500000)⟩, ⟨18, true, (47197/125000)⟩, ⟨568, false, (484913/1000000)⟩, ⟨56, true, (149291/500000)⟩, ⟨39, true, (11667/31250)⟩, ⟨37, true, (16701/50000)⟩, ⟨25, true, (13497/40000)⟩, ⟨67, true, (56291/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 59, [95, 94, 19], ⟨245, true, (192253/500000)⟩⟩, ⟨.polynomial 60, [96, 93, 19], ⟨247, true, (163197/500000)⟩⟩, ⟨.polynomial 61, [95, 18, 55], ⟨259, true, (407483/1000000)⟩⟩, ⟨.polynomial 62, [39, 16, 26], ⟨128, true, (51327/125000)⟩⟩, ⟨.polynomial 63, [96, 17, 60], ⟨278, true, (84211/250000)⟩⟩, ⟨.polynomial 64, [18, 42, 17], ⟨289, true, (25353/62500)⟩⟩, ⟨.polynomial 65, [91, 24, 56], ⟨146, true, (75249/200000)⟩⟩, ⟨.polynomial 66, [92, 34, 28], ⟨148, true, (389851/1000000)⟩⟩]
def state36 : List Endpoint := [⟨148, true, (389851/1000000)⟩, ⟨146, true, (75249/200000)⟩, ⟨289, true, (25353/62500)⟩, ⟨278, true, (84211/250000)⟩, ⟨128, true, (51327/125000)⟩, ⟨259, true, (407483/1000000)⟩, ⟨247, true, (163197/500000)⟩, ⟨245, true, (192253/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 67, [22, 38, 29], ⟨158, true, (421039/1000000)⟩⟩, ⟨.polynomial 68, [39, 62, 91], ⟨589, true, (198527/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [91, 32, 13, 49, 108, 38, 94], ⟨169, true, (51729/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [92, 42, 110, 16, 109, 39, 95], ⟨179, true, (96257/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [92, 100, 32, 51, 55, 102, 4], ⟨468, true, (89727/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [93, 101, 33, 52, 60, 39, 4], ⟨568, true, (30647/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [94, 102, 34, 53, 14, 68, 35], ⟨678, true, (72013/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [90, 98, 22, 114, 62, 1], ⟨578, true, (175987/1000000)⟩⟩]
def state37 : List Endpoint := [⟨578, true, (175987/1000000)⟩, ⟨678, true, (72013/500000)⟩, ⟨568, true, (30647/125000)⟩, ⟨468, true, (89727/500000)⟩, ⟨179, true, (96257/1000000)⟩, ⟨169, true, (51729/500000)⟩, ⟨589, true, (198527/500000)⟩, ⟨158, true, (421039/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [90, 2, 113, 19, 64, 51], ⟨36, true, (6867/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [91, 3, 114, 20, 98, 43], ⟨356, false, (449649/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [92, 4, 115, 21, 91, 9], ⟨168, false, (37191/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [93, 3, 19, 118, 93], ⟨78, false, (151877/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 117, 27, 124, 61, 116], ⟨236, true, (25977/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [90, 109, 57, 0, 16, 75, 42], ⟨678, true, (18017/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [91, 110, 58, 1, 38, 32, 10], ⟨679, true, (111877/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [92, 111, 59, 2, 17, 57, 47], ⟨689, true, (15423/100000)⟩⟩]
def state38 : List Endpoint := [⟨689, true, (15423/100000)⟩, ⟨679, true, (111877/1000000)⟩, ⟨678, true, (18017/125000)⟩, ⟨236, true, (25977/200000)⟩, ⟨78, false, (151877/250000)⟩, ⟨168, false, (37191/100000)⟩, ⟨356, false, (449649/1000000)⟩, ⟨36, true, (6867/62500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,9, true⟩, [82, 73, 116, 3, 62, 28, 33], ⟨69, true, (161697/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [93, 44, 119, 120, 70, 22], ⟨269, true, (76093/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [93, 19, 62, 121, 122, 116, 59], ⟨368, true, (24303/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [94, 112, 78, 25, 94], ⟨127, false, (457101/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [95, 113, 79, 26, 94, 57], ⟨279, false, (10459/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [96, 114, 80, 27, 44, 120], ⟨347, true, (50529/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [97, 115, 81, 28, 126, 120, 63], ⟨378, true, (13473/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [98, 116, 82, 29, 63, 23], ⟨478, true, (160971/1000000)⟩⟩]
def state39 : List Endpoint := [⟨478, true, (160971/1000000)⟩, ⟨378, true, (13473/125000)⟩, ⟨347, true, (50529/250000)⟩, ⟨279, false, (10459/25000)⟩, ⟨127, false, (457101/1000000)⟩, ⟨368, true, (24303/250000)⟩, ⟨269, true, (76093/500000)⟩, ⟨69, true, (161697/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨478, true, (160971/1000000)⟩, ⟨378, true, (13473/125000)⟩, ⟨347, true, (50529/250000)⟩, ⟨279, false, (10459/25000)⟩, ⟨127, false, (457101/1000000)⟩, ⟨368, true, (24303/250000)⟩, ⟨269, true, (76093/500000)⟩, ⟨69, true, (161697/1000000)⟩, ⟨689, true, (15423/100000)⟩, ⟨679, true, (111877/1000000)⟩, ⟨678, true, (18017/125000)⟩, ⟨236, true, (25977/200000)⟩, ⟨168, false, (37191/100000)⟩, ⟨356, false, (449649/1000000)⟩, ⟨36, true, (6867/62500)⟩, ⟨578, true, (175987/1000000)⟩, ⟨568, true, (30647/125000)⟩, ⟨468, true, (89727/500000)⟩, ⟨179, true, (96257/1000000)⟩, ⟨169, true, (51729/500000)⟩, ⟨589, true, (198527/500000)⟩, ⟨146, true, (75249/200000)⟩, ⟨128, true, (51327/125000)⟩, ⟨247, true, (163197/500000)⟩, ⟨245, true, (192253/500000)⟩, ⟨18, true, (47197/125000)⟩, ⟨568, false, (484913/1000000)⟩, ⟨56, true, (149291/500000)⟩, ⟨25, true, (13497/40000)⟩, ⟨67, true, (56291/500000)⟩, ⟨79, true, (32393/200000)⟩, ⟨379, true, (108537/1000000)⟩, ⟨59, true, (173121/1000000)⟩, ⟨268, true, (26537/250000)⟩, ⟨157, true, (27313/250000)⟩, ⟨234, true, (168839/1000000)⟩, ⟨279, true, (23151/125000)⟩, ⟨369, true, (54699/500000)⟩, ⟨467, true, (70197/500000)⟩, ⟨178, true, (8563/62500)⟩, ⟨356, true, (101003/500000)⟩, ⟨168, true, (138577/1000000)⟩, ⟨149, true, (50239/500000)⟩, ⟨358, true, (103517/1000000)⟩, ⟨139, true, (61851/500000)⟩, ⟨129, true, (52017/500000)⟩, ⟨138, true, (132701/1000000)⟩, ⟨38, true, (25149/250000)⟩, ⟨247, false, (274123/500000)⟩, ⟨14, true, (178463/500000)⟩, ⟨249, true, (177377/250000)⟩, ⟨124, true, (742701/1000000)⟩, ⟨127, true, (235249/1000000)⟩, ⟨17, true, (85463/500000)⟩, ⟨237, false, (589643/1000000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (13002961707/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 25, 28, 30, 31, 33, 34, 35, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 53, 54, 55, 57, 58, 60, 61, 65, 67, 72, 76, 77, 78, 83, 84, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [63, 80, 52, 23, 50, 42], ⟨479, true, (56349/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [64, 81, 53, 24, 23, 59], ⟨178, false, (349123/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [50, 40, 89, 92, 99, 51, 55], ⟨16, true, (37747/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [61, 42, 3, 83, 84, 82, 23], ⟨579, true, (130553/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [61, 81, 3, 4, 53, 29, 97], ⟨17, true, (175703/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [62, 82, 4, 5, 56, 27, 50], ⟨127, true, (24127/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [63, 83, 5, 6, 27, 47, 25], ⟨167, true, (73149/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [62, 84, 3, 22, 91, 53, 51], ⟨137, true, (45103/250000)⟩⟩]
def state40 : List Endpoint := [⟨137, true, (45103/250000)⟩, ⟨167, true, (73149/500000)⟩, ⟨127, true, (24127/100000)⟩, ⟨17, true, (175703/1000000)⟩, ⟨579, true, (130553/1000000)⟩, ⟨16, true, (37747/250000)⟩, ⟨178, false, (349123/1000000)⟩, ⟨479, true, (56349/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [63, 85, 4, 23, 48, 13, 45], ⟨367, true, (114471/1000000)⟩⟩, ⟨.polynomial 73, [0, 87], ⟨35, true, (714321/1000000)⟩⟩, ⟨.polynomial 0, [88, 20], ⟨58, true, (371993/500000)⟩⟩, ⟨.polynomial 1, [98, 4], ⟨124, true, (186537/250000)⟩⟩, ⟨.polynomial 74, [99, 21], ⟨249, true, (711727/1000000)⟩⟩, ⟨.polynomial 76, [27, 10, 96], ⟨13, true, (17693/50000)⟩⟩, ⟨.polynomial 77, [109, 9, 94], ⟨14, true, (361703/1000000)⟩⟩, ⟨.polynomial 78, [111, 107, 32], ⟨48, true, (182727/500000)⟩⟩]
def state41 : List Endpoint := [⟨48, true, (182727/500000)⟩, ⟨14, true, (361703/1000000)⟩, ⟨13, true, (17693/50000)⟩, ⟨249, true, (711727/1000000)⟩, ⟨124, true, (186537/250000)⟩, ⟨58, true, (371993/500000)⟩, ⟨35, true, (714321/1000000)⟩, ⟨367, true, (114471/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 79, [13, 108, 57], ⟨18, true, (76513/200000)⟩⟩, ⟨.polynomial 111, [46, 109, 27], ⟨78, true, (174859/500000)⟩⟩, ⟨.polynomial 80, [110, 25, 26], ⟨89, true, (408927/1000000)⟩⟩, ⟨.polynomial 81, [30, 108, 59], ⟨235, true, (424891/1000000)⟩⟩, ⟨.polynomial 83, [31, 107, 11], ⟨237, true, (84339/250000)⟩⟩, ⟨.polynomial 84, [32, 27, 58], ⟨239, true, (391469/1000000)⟩⟩, ⟨.polynomial 85, [85, 16, 102], ⟨247, false, (21689/40000)⟩⟩, ⟨.polynomial 87, [111, 59, 19], ⟨259, true, (408761/1000000)⟩⟩]
def state42 : List Endpoint := [⟨259, true, (408761/1000000)⟩, ⟨247, false, (21689/40000)⟩, ⟨239, true, (391469/1000000)⟩, ⟨237, true, (84339/250000)⟩, ⟨235, true, (424891/1000000)⟩, ⟨89, true, (408927/1000000)⟩, ⟨78, true, (174859/500000)⟩, ⟨18, true, (76513/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 88, [111, 57, 34], ⟨278, true, (85821/250000)⟩⟩, ⟨.polynomial 89, [58, 31, 33], ⟨289, true, (103141/250000)⟩⟩, ⟨.polynomial 90, [28, 57, 25], ⟨349, true, (423351/1000000)⟩⟩, ⟨.polynomial 91, [107, 65, 20], ⟨146, true, (94923/250000)⟩⟩, ⟨.polynomial 92, [108, 28, 67], ⟨148, true, (390979/1000000)⟩⟩, ⟨.polynomial 93, [29, 28, 106], ⟨489, true, (366669/1000000)⟩⟩, ⟨.polynomial 94, [64, 108, 23], ⟨156, true, (6971/20000)⟩⟩, ⟨.polynomial 7, [21, 124, 17, 63, 105], ⟨15, true, (154671/1000000)⟩⟩]
def state43 : List Endpoint := [⟨15, true, (154671/1000000)⟩, ⟨156, true, (6971/20000)⟩, ⟨489, true, (366669/1000000)⟩, ⟨148, true, (390979/1000000)⟩, ⟨146, true, (94923/250000)⟩, ⟨349, true, (423351/1000000)⟩, ⟨289, true, (103141/250000)⟩, ⟨278, true, (85821/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 8, [22, 124, 79, 59, 101], ⟨36, true, (110061/1000000)⟩⟩, ⟨.polynomial 9, [131, 78, 130, 20, 96], ⟨29, true, (13579/125000)⟩⟩, ⟨.polynomial 99, [22, 121, 124, 28, 11], ⟨126, true, (169357/1000000)⟩⟩, ⟨.polynomial 116, [125, 71, 22, 122, 12], ⟨269, true, (76919/500000)⟩⟩, ⟨.polynomial 12, [135, 79, 26, 127, 101], ⟨38, true, (101009/1000000)⟩⟩, ⟨.polynomial 100, [128, 10, 15, 122, 103], ⟨389, true, (114817/1000000)⟩⟩, ⟨.polynomial 15, [122, 43, 81, 121, 51], ⟨138, true, (34061/250000)⟩⟩, ⟨.polynomial 16, [74, 9, 26, 124, 98], ⟨248, true, (3889/25000)⟩⟩]
def state44 : List Endpoint := [⟨248, true, (3889/25000)⟩, ⟨138, true, (34061/250000)⟩, ⟨389, true, (114817/1000000)⟩, ⟨38, true, (101009/1000000)⟩, ⟨269, true, (76919/500000)⟩, ⟨126, true, (169357/1000000)⟩, ⟨29, true, (13579/125000)⟩, ⟨36, true, (110061/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨248, true, (3889/25000)⟩, ⟨138, true, (34061/250000)⟩, ⟨389, true, (114817/1000000)⟩, ⟨38, true, (101009/1000000)⟩, ⟨269, true, (76919/500000)⟩, ⟨126, true, (169357/1000000)⟩, ⟨29, true, (13579/125000)⟩, ⟨36, true, (110061/1000000)⟩, ⟨15, true, (154671/1000000)⟩, ⟨156, true, (6971/20000)⟩, ⟨148, true, (390979/1000000)⟩, ⟨146, true, (94923/250000)⟩, ⟨289, true, (103141/250000)⟩, ⟨278, true, (85821/250000)⟩, ⟨259, true, (408761/1000000)⟩, ⟨247, false, (21689/40000)⟩, ⟨237, true, (84339/250000)⟩, ⟨235, true, (424891/1000000)⟩, ⟨89, true, (408927/1000000)⟩, ⟨78, true, (174859/500000)⟩, ⟨18, true, (76513/200000)⟩, ⟨48, true, (182727/500000)⟩, ⟨14, true, (361703/1000000)⟩, ⟨13, true, (17693/50000)⟩, ⟨249, true, (711727/1000000)⟩, ⟨124, true, (186537/250000)⟩, ⟨58, true, (371993/500000)⟩, ⟨35, true, (714321/1000000)⟩, ⟨367, true, (114471/1000000)⟩, ⟨137, true, (45103/250000)⟩, ⟨167, true, (73149/500000)⟩, ⟨127, true, (24127/100000)⟩, ⟨17, true, (175703/1000000)⟩, ⟨579, true, (130553/1000000)⟩, ⟨178, false, (349123/1000000)⟩, ⟨378, true, (13473/125000)⟩, ⟨279, false, (10459/25000)⟩, ⟨127, false, (457101/1000000)⟩, ⟨368, true, (24303/250000)⟩, ⟨69, true, (161697/1000000)⟩, ⟨689, true, (15423/100000)⟩, ⟨678, true, (18017/125000)⟩, ⟨236, true, (25977/200000)⟩, ⟨168, false, (37191/100000)⟩, ⟨568, true, (30647/125000)⟩, ⟨179, true, (96257/1000000)⟩, ⟨247, true, (163197/500000)⟩, ⟨245, true, (192253/500000)⟩, ⟨568, false, (484913/1000000)⟩, ⟨56, true, (149291/500000)⟩, ⟨25, true, (13497/40000)⟩, ⟨79, true, (32393/200000)⟩, ⟨178, true, (8563/62500)⟩, ⟨356, true, (101003/500000)⟩, ⟨168, true, (138577/1000000)⟩, ⟨149, true, (50239/500000)⟩, ⟨237, false, (589643/1000000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 41, 43, 44, 45, 47, 48, 50, 51, 52, 56, 58, 63, 64, 66, 67, 68, 70, 79, 80, 81, 82, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138, 139] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 18, [27, 78, 94, 53, 71], ⟨357, true, (164097/1000000)⟩⟩, ⟨.polynomial 21, [95, 45, 27, 79, 72], ⟨578, true, (8857/50000)⟩⟩, ⟨.polynomial 22, [98, 57, 95, 27, 76], ⟨129, true, (20913/200000)⟩⟩, ⟨.polynomial 23, [26, 82, 96, 87, 75], ⟨139, true, (124709/1000000)⟩⟩, ⟨.polynomial 117, [53, 58, 96, 13, 52], ⟨16, true, (6087/40000)⟩⟩, ⟨.polynomial 118, [51, 57, 18, 85, 42], ⟨478, true, (83837/500000)⟩⟩, ⟨.polynomial 25, [9, 88, 32, 91, 79], ⟨358, true, (104363/1000000)⟩⟩, ⟨.polynomial 26, [31, 86, 4, 88, 70], ⟨149, true, (50409/500000)⟩⟩]
def state45 : List Endpoint := [⟨149, true, (50409/500000)⟩, ⟨358, true, (104363/1000000)⟩, ⟨478, true, (83837/500000)⟩, ⟨16, true, (6087/40000)⟩, ⟨139, true, (124709/1000000)⟩, ⟨129, true, (20913/200000)⟩, ⟨578, true, (8857/50000)⟩, ⟨357, true, (164097/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 112, [5, 85, 20, 53, 44], ⟨189, true, (118167/1000000)⟩⟩, ⟨.polynomial 27, [92, 35, 47, 17, 10, 58, 85], ⟨168, true, (142507/1000000)⟩⟩, ⟨.polynomial 31, [94, 102, 19, 13, 93, 36, 79], ⟨356, true, (102123/500000)⟩⟩, ⟨.polynomial 113, [88, 36, 2, 57, 56, 11, 75], ⟨178, true, (140257/1000000)⟩⟩, ⟨.polynomial 37, [59, 95, 101, 98, 102, 96, 78], ⟨456, true, (19873/100000)⟩⟩, ⟨.polynomial 38, [103, 42, 100, 99, 59, 96, 79], ⟨467, true, (141117/1000000)⟩⟩, ⟨.polynomial 102, [39, 52, 24, 56, 14, 97, 76], ⟨346, true, (33689/200000)⟩⟩, ⟨.polynomial 39, [7, 57, 12, 0, 39, 98, 80], ⟨369, true, (13819/125000)⟩⟩]
def state46 : List Endpoint := [⟨369, true, (13819/125000)⟩, ⟨346, true, (33689/200000)⟩, ⟨467, true, (141117/1000000)⟩, ⟨456, true, (19873/100000)⟩, ⟨178, true, (140257/1000000)⟩, ⟨356, true, (102123/500000)⟩, ⟨168, true, (142507/1000000)⟩, ⟨189, true, (118167/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 40, [29, 8, 93, 41, 28, 96, 76], ⟨279, true, (11817/62500)⟩⟩, ⟨.polynomial 103, [102, 22, 17, 100, 108, 28, 60], ⟨234, true, (88097/500000)⟩⟩, ⟨.polynomial 104, [65, 63, 99, 49, 32, 98, 82], ⟨157, true, (111197/1000000)⟩⟩, ⟨.polynomial 105, [117, 63, 36, 111, 69, 57, 95], ⟨268, true, (2713/25000)⟩⟩, ⟨.polynomial 114, [28, 97, 99, 39, 113, 18, 54], ⟨59, true, (90773/500000)⟩⟩, ⟨.polynomial 46, [48, 98, 14, 72, 24, 54, 91], ⟨379, true, (55061/500000)⟩⟩, ⟨.polynomial 47, [30, 99, 42, 55, 48, 67, 80], ⟨79, true, (83179/500000)⟩⟩, ⟨.polynomial 48, [73, 100, 111, 41, 117, 35, 80], ⟨27, true, (156447/1000000)⟩⟩]
def state47 : List Endpoint := [⟨27, true, (156447/1000000)⟩, ⟨79, true, (83179/500000)⟩, ⟨379, true, (55061/500000)⟩, ⟨59, true, (90773/500000)⟩, ⟨268, true, (2713/25000)⟩, ⟨157, true, (111197/1000000)⟩, ⟨234, true, (88097/500000)⟩, ⟨279, true, (11817/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 107, [73, 101, 102, 42, 118, 64, 81], ⟨67, true, (116329/1000000)⟩⟩, ⟨.polynomial 50, [1, 119, 113], ⟨25, true, (342447/1000000)⟩⟩, ⟨.polynomial 52, [33, 1, 54], ⟨37, true, (340861/1000000)⟩⟩, ⟨.polynomial 108, [34, 66, 11], ⟨39, true, (38231/100000)⟩⟩, ⟨.polynomial 109, [122, 3, 106], ⟨56, true, (302329/1000000)⟩⟩, ⟨.polynomial 115, [0, 99, 121], ⟨568, false, (240583/500000)⟩⟩, ⟨.polynomial 110, [5, 122, 71], ⟨78, true, (70693/200000)⟩⟩, ⟨.polynomial 59, [121, 120, 18], ⟨245, true, (38473/100000)⟩⟩]
def state48 : List Endpoint := [⟨245, true, (38473/100000)⟩, ⟨78, true, (70693/200000)⟩, ⟨568, false, (240583/500000)⟩, ⟨56, true, (302329/1000000)⟩, ⟨39, true, (38231/100000)⟩, ⟨37, true, (340861/1000000)⟩, ⟨25, true, (342447/1000000)⟩, ⟨67, true, (116329/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨245, true, (38473/100000)⟩, ⟨78, true, (70693/200000)⟩, ⟨568, false, (240583/500000)⟩, ⟨56, true, (302329/1000000)⟩, ⟨39, true, (38231/100000)⟩, ⟨37, true, (340861/1000000)⟩, ⟨25, true, (342447/1000000)⟩, ⟨67, true, (116329/1000000)⟩, ⟨79, true, (83179/500000)⟩, ⟨379, true, (55061/500000)⟩, ⟨59, true, (90773/500000)⟩, ⟨268, true, (2713/25000)⟩, ⟨157, true, (111197/1000000)⟩, ⟨234, true, (88097/500000)⟩, ⟨279, true, (11817/62500)⟩, ⟨369, true, (13819/125000)⟩, ⟨467, true, (141117/1000000)⟩, ⟨178, true, (140257/1000000)⟩, ⟨356, true, (102123/500000)⟩, ⟨168, true, (142507/1000000)⟩, ⟨189, true, (118167/1000000)⟩, ⟨149, true, (50409/500000)⟩, ⟨358, true, (104363/1000000)⟩, ⟨478, true, (83837/500000)⟩, ⟨16, true, (6087/40000)⟩, ⟨139, true, (124709/1000000)⟩, ⟨129, true, (20913/200000)⟩, ⟨578, true, (8857/50000)⟩, ⟨357, true, (164097/1000000)⟩, ⟨138, true, (34061/250000)⟩, ⟨389, true, (114817/1000000)⟩, ⟨38, true, (101009/1000000)⟩, ⟨269, true, (76919/500000)⟩, ⟨126, true, (169357/1000000)⟩, ⟨29, true, (13579/125000)⟩, ⟨36, true, (110061/1000000)⟩, ⟨247, false, (21689/40000)⟩, ⟨237, true, (84339/250000)⟩, ⟨48, true, (182727/500000)⟩, ⟨14, true, (361703/1000000)⟩, ⟨249, true, (711727/1000000)⟩, ⟨124, true, (186537/250000)⟩, ⟨58, true, (371993/500000)⟩, ⟨35, true, (714321/1000000)⟩, ⟨367, true, (114471/1000000)⟩, ⟨167, true, (73149/500000)⟩, ⟨127, true, (24127/100000)⟩, ⟨17, true, (175703/1000000)⟩, ⟨579, true, (130553/1000000)⟩, ⟨378, true, (13473/125000)⟩, ⟨689, true, (15423/100000)⟩, ⟨237, false, (589643/1000000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 47, 48, 53, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 67, 72, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 60, [85, 82, 16], ⟨247, true, (327117/1000000)⟩⟩, ⟨.polynomial 62, [34, 12, 20], ⟨128, true, (13137/31250)⟩⟩, ⟨.polynomial 64, [13, 34, 52], ⟨289, true, (104147/250000)⟩⟩, ⟨.polynomial 65, [78, 19, 48], ⟨146, true, (76083/200000)⟩⟩, ⟨.polynomial 66, [79, 27, 21], ⟨148, true, (400931/1000000)⟩⟩, ⟨.polynomial 67, [17, 32, 22], ⟨158, true, (214297/500000)⟩⟩, ⟨.polynomial 68, [33, 54, 78], ⟨589, true, (400693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 25, 10, 42, 95, 32, 81], ⟨169, true, (103937/1000000)⟩⟩]
def state49 : List Endpoint := [⟨169, true, (103937/1000000)⟩, ⟨589, true, (400693/1000000)⟩, ⟨158, true, (214297/500000)⟩, ⟨148, true, (400931/1000000)⟩, ⟨146, true, (76083/200000)⟩, ⟨289, true, (104147/250000)⟩, ⟨128, true, (13137/31250)⟩, ⟨247, true, (327117/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [79, 36, 97, 13, 96, 33, 82], ⟨179, true, (24091/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [79, 87, 33, 44, 47, 89, 4], ⟨468, true, (91371/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [80, 88, 34, 45, 52, 32, 4], ⟨568, true, (124281/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [81, 89, 35, 46, 12, 60, 28], ⟨678, true, (73909/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [78, 85, 19, 101, 54, 1], ⟨578, true, (177747/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [78, 2, 100, 16, 56, 44], ⟨36, true, (110633/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [79, 3, 101, 17, 85, 36], ⟨356, false, (27823/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [80, 4, 102, 18, 79, 9], ⟨168, false, (367889/1000000)⟩⟩]
def state50 : List Endpoint := [⟨168, false, (367889/1000000)⟩, ⟨356, false, (27823/62500)⟩, ⟨36, true, (110633/1000000)⟩, ⟨578, true, (177747/1000000)⟩, ⟨678, true, (73909/500000)⟩, ⟨568, true, (124281/500000)⟩, ⟨468, true, (91371/500000)⟩, ⟨179, true, (24091/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [81, 3, 17, 105, 81], ⟨78, false, (151437/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 104, 24, 110, 54, 103], ⟨236, true, (26103/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 96, 51, 0, 32, 27, 9], ⟨679, true, (112957/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [80, 97, 52, 1, 16, 49, 39], ⟨689, true, (79001/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,9, true⟩, [71, 64, 102, 2, 54, 24, 28], ⟨69, true, (82287/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [81, 17, 54, 106, 107, 101, 50], ⟨368, true, (24397/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [82, 97, 68, 21, 82], ⟨127, false, (228189/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [83, 98, 69, 22, 109, 103, 52], ⟨378, true, (109139/1000000)⟩⟩]
def state51 : List Endpoint := [⟨378, true, (109139/1000000)⟩, ⟨127, false, (228189/500000)⟩, ⟨368, true, (24397/250000)⟩, ⟨69, true, (82287/500000)⟩, ⟨689, true, (79001/500000)⟩, ⟨679, true, (112957/1000000)⟩, ⟨236, true, (26103/200000)⟩, ⟨78, false, (151437/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [84, 99, 70, 23, 64, 45], ⟨479, true, (113143/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [85, 100, 71, 24, 23, 80], ⟨178, false, (69493/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [62, 42, 108, 111, 117, 65, 73], ⟨16, true, (153271/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [63, 43, 109, 112, 67, 41], ⟨269, true, (154501/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [83, 45, 51, 103, 104, 102, 21], ⟨579, true, (65501/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [83, 101, 4, 52, 70, 27, 55], ⟨127, true, (243923/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [84, 102, 5, 53, 26, 49, 22], ⟨167, true, (147871/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [83, 103, 2, 18, 110, 60, 56], ⟨137, true, (181771/1000000)⟩⟩]
def state52 : List Endpoint := [⟨137, true, (181771/1000000)⟩, ⟨167, true, (147871/1000000)⟩, ⟨127, true, (243923/1000000)⟩, ⟨579, true, (65501/500000)⟩, ⟨269, true, (154501/1000000)⟩, ⟨16, true, (153271/1000000)⟩, ⟨178, false, (69493/200000)⟩, ⟨479, true, (113143/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨137, true, (181771/1000000)⟩, ⟨167, true, (147871/1000000)⟩, ⟨127, true, (243923/1000000)⟩, ⟨579, true, (65501/500000)⟩, ⟨269, true, (154501/1000000)⟩, ⟨16, true, (153271/1000000)⟩, ⟨178, false, (69493/200000)⟩, ⟨479, true, (113143/1000000)⟩, ⟨378, true, (109139/1000000)⟩, ⟨127, false, (228189/500000)⟩, ⟨368, true, (24397/250000)⟩, ⟨69, true, (82287/500000)⟩, ⟨689, true, (79001/500000)⟩, ⟨679, true, (112957/1000000)⟩, ⟨236, true, (26103/200000)⟩, ⟨168, false, (367889/1000000)⟩, ⟨356, false, (27823/62500)⟩, ⟨36, true, (110633/1000000)⟩, ⟨578, true, (177747/1000000)⟩, ⟨678, true, (73909/500000)⟩, ⟨568, true, (124281/500000)⟩, ⟨468, true, (91371/500000)⟩, ⟨179, true, (24091/250000)⟩, ⟨148, true, (400931/1000000)⟩, ⟨128, true, (13137/31250)⟩, ⟨247, true, (327117/1000000)⟩, ⟨245, true, (38473/100000)⟩, ⟨568, false, (240583/500000)⟩, ⟨56, true, (302329/1000000)⟩, ⟨25, true, (342447/1000000)⟩, ⟨67, true, (116329/1000000)⟩, ⟨79, true, (83179/500000)⟩, ⟨59, true, (90773/500000)⟩, ⟨268, true, (2713/25000)⟩, ⟨157, true, (111197/1000000)⟩, ⟨234, true, (88097/500000)⟩, ⟨279, true, (11817/62500)⟩, ⟨369, true, (13819/125000)⟩, ⟨467, true, (141117/1000000)⟩, ⟨178, true, (140257/1000000)⟩, ⟨356, true, (102123/500000)⟩, ⟨168, true, (142507/1000000)⟩, ⟨149, true, (50409/500000)⟩, ⟨358, true, (104363/1000000)⟩, ⟨478, true, (83837/500000)⟩, ⟨129, true, (20913/200000)⟩, ⟨38, true, (101009/1000000)⟩, ⟨237, false, (589643/1000000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 27, 30, 31, 32, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 58, 63, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [48, 68, 3, 18, 40, 10, 37], ⟨367, true, (115331/1000000)⟩⟩, ⟨.polynomial 73, [0, 70], ⟨35, true, (715181/1000000)⟩⟩, ⟨.polynomial 0, [71, 21], ⟨58, true, (186917/250000)⟩⟩, ⟨.polynomial 1, [81, 4], ⟨124, true, (747721/1000000)⟩⟩, ⟨.polynomial 74, [82, 17], ⟨249, true, (712807/1000000)⟩⟩, ⟨.polynomial 76, [22, 10, 79], ⟨13, true, (44613/125000)⟩⟩, ⟨.polynomial 78, [92, 89, 27], ⟨48, true, (184371/500000)⟩⟩, ⟨.polynomial 79, [12, 90, 48], ⟨18, true, (194389/500000)⟩⟩]
def state53 : List Endpoint := [⟨18, true, (194389/500000)⟩, ⟨48, true, (184371/500000)⟩, ⟨13, true, (44613/125000)⟩, ⟨249, true, (712807/1000000)⟩, ⟨124, true, (747721/1000000)⟩, ⟨58, true, (186917/250000)⟩, ⟨35, true, (715181/1000000)⟩, ⟨367, true, (115331/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 111, [38, 91, 27], ⟨78, true, (357147/1000000)⟩⟩, ⟨.polynomial 80, [92, 20, 21], ⟨89, true, (51947/125000)⟩⟩, ⟨.polynomial 81, [24, 90, 50], ⟨235, true, (427761/1000000)⟩⟩, ⟨.polynomial 83, [25, 89, 10], ⟨237, true, (169423/500000)⟩⟩, ⟨.polynomial 85, [68, 14, 83], ⟨247, false, (134893/250000)⟩⟩, ⟨.polynomial 87, [92, 49, 16], ⟨259, true, (206537/500000)⟩⟩, ⟨.polynomial 88, [92, 47, 33], ⟨278, true, (174669/500000)⟩⟩, ⟨.polynomial 89, [48, 19, 27], ⟨289, true, (421023/1000000)⟩⟩]
def state54 : List Endpoint := [⟨289, true, (421023/1000000)⟩, ⟨278, true, (174669/500000)⟩, ⟨259, true, (206537/500000)⟩, ⟨247, false, (134893/250000)⟩, ⟨237, true, (169423/500000)⟩, ⟨235, true, (427761/1000000)⟩, ⟨89, true, (51947/125000)⟩, ⟨78, true, (357147/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 91, [87, 54, 17], ⟨146, true, (95497/250000)⟩⟩, ⟨.polynomial 93, [61, 24, 85], ⟨489, true, (373817/1000000)⟩⟩, ⟨.polynomial 94, [52, 87, 19], ⟨156, true, (88017/250000)⟩⟩, ⟨.polynomial 96, [37, 22, 87], ⟨589, true, (401749/1000000)⟩⟩, ⟨.polynomial 8, [18, 103, 66, 48, 81], ⟨36, true, (27681/250000)⟩⟩, ⟨.polynomial 119, [18, 105, 53, 13, 80], ⟨15, true, (159857/1000000)⟩⟩, ⟨.polynomial 9, [110, 67, 109, 17, 78], ⟨29, true, (27229/250000)⟩⟩, ⟨.polynomial 99, [19, 101, 104, 25, 10], ⟨126, true, (85459/500000)⟩⟩]
def state55 : List Endpoint := [⟨126, true, (85459/500000)⟩, ⟨29, true, (27229/250000)⟩, ⟨15, true, (159857/1000000)⟩, ⟨36, true, (27681/250000)⟩, ⟨589, true, (401749/1000000)⟩, ⟨156, true, (88017/250000)⟩, ⟨489, true, (373817/1000000)⟩, ⟨146, true, (95497/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 116, [105, 60, 19, 102, 11], ⟨269, true, (77723/500000)⟩⟩, ⟨.polynomial 12, [114, 68, 23, 107, 83], ⟨38, true, (5061/50000)⟩⟩, ⟨.polynomial 15, [101, 36, 69, 100, 42], ⟨138, true, (138241/1000000)⟩⟩, ⟨.polynomial 16, [62, 9, 22, 103, 79], ⟨248, true, (160487/1000000)⟩⟩, ⟨.polynomial 18, [26, 97, 113, 68, 90], ⟨357, true, (41163/250000)⟩⟩, ⟨.polynomial 21, [114, 49, 26, 98, 91], ⟨578, true, (89203/500000)⟩⟩, ⟨.polynomial 22, [117, 72, 114, 26, 95], ⟨129, true, (104801/1000000)⟩⟩, ⟨.polynomial 23, [25, 101, 115, 106, 94], ⟨139, true, (62569/500000)⟩⟩]
def state56 : List Endpoint := [⟨139, true, (62569/500000)⟩, ⟨129, true, (104801/1000000)⟩, ⟨578, true, (89203/500000)⟩, ⟨357, true, (41163/250000)⟩, ⟨248, true, (160487/1000000)⟩, ⟨138, true, (138241/1000000)⟩, ⟨38, true, (5061/50000)⟩, ⟨269, true, (77723/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 120, [56, 54, 1, 71, 41], ⟨189, true, (120971/1000000)⟩⟩, ⟨.polynomial 117, [61, 74, 116, 14, 60], ⟨16, true, (39397/250000)⟩⟩, ⟨.polynomial 118, [59, 73, 19, 105, 43], ⟨478, true, (171719/1000000)⟩⟩, ⟨.polynomial 25, [9, 108, 32, 111, 99], ⟨358, true, (26211/250000)⟩⟩, ⟨.polynomial 121, [0, 48, 46, 16, 63], ⟨389, true, (28977/250000)⟩⟩, ⟨.polynomial 26, [32, 107, 6, 109, 91], ⟨149, true, (100981/1000000)⟩⟩, ⟨.polynomial 27, [112, 35, 48, 16, 11, 66, 105], ⟨168, true, (36203/250000)⟩⟩, ⟨.polynomial 31, [114, 122, 20, 13, 113, 36, 99], ⟨356, true, (25659/125000)⟩⟩]
def state57 : List Endpoint := [⟨356, true, (25659/125000)⟩, ⟨168, true, (36203/250000)⟩, ⟨149, true, (100981/1000000)⟩, ⟨389, true, (28977/250000)⟩, ⟨358, true, (26211/250000)⟩, ⟨478, true, (171719/1000000)⟩, ⟨16, true, (39397/250000)⟩, ⟨189, true, (120971/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨356, true, (25659/125000)⟩, ⟨168, true, (36203/250000)⟩, ⟨149, true, (100981/1000000)⟩, ⟨389, true, (28977/250000)⟩, ⟨358, true, (26211/250000)⟩, ⟨478, true, (171719/1000000)⟩, ⟨16, true, (39397/250000)⟩, ⟨189, true, (120971/1000000)⟩, ⟨139, true, (62569/500000)⟩, ⟨129, true, (104801/1000000)⟩, ⟨578, true, (89203/500000)⟩, ⟨357, true, (41163/250000)⟩, ⟨248, true, (160487/1000000)⟩, ⟨138, true, (138241/1000000)⟩, ⟨38, true, (5061/50000)⟩, ⟨269, true, (77723/500000)⟩, ⟨126, true, (85459/500000)⟩, ⟨29, true, (27229/250000)⟩, ⟨15, true, (159857/1000000)⟩, ⟨36, true, (27681/250000)⟩, ⟨146, true, (95497/250000)⟩, ⟨289, true, (421023/1000000)⟩, ⟨278, true, (174669/500000)⟩, ⟨259, true, (206537/500000)⟩, ⟨247, false, (134893/250000)⟩, ⟨237, true, (169423/500000)⟩, ⟨235, true, (427761/1000000)⟩, ⟨89, true, (51947/125000)⟩, ⟨78, true, (357147/1000000)⟩, ⟨18, true, (194389/500000)⟩, ⟨48, true, (184371/500000)⟩, ⟨249, true, (712807/1000000)⟩, ⟨124, true, (747721/1000000)⟩, ⟨58, true, (186917/250000)⟩, ⟨35, true, (715181/1000000)⟩, ⟨367, true, (115331/1000000)⟩, ⟨137, true, (181771/1000000)⟩, ⟨167, true, (147871/1000000)⟩, ⟨127, true, (243923/1000000)⟩, ⟨579, true, (65501/500000)⟩, ⟨178, false, (69493/200000)⟩, ⟨378, true, (109139/1000000)⟩, ⟨368, true, (24397/250000)⟩, ⟨69, true, (82287/500000)⟩, ⟨689, true, (79001/500000)⟩, ⟨236, true, (26103/200000)⟩, ⟨168, false, (367889/1000000)⟩, ⟨678, true, (73909/500000)⟩, ⟨568, true, (124281/500000)⟩, ⟨179, true, (24091/250000)⟩, ⟨148, true, (400931/1000000)⟩, ⟨247, true, (327117/1000000)⟩, ⟨245, true, (38473/100000)⟩, ⟨56, true, (302329/1000000)⟩, ⟨25, true, (342447/1000000)⟩, ⟨79, true, (83179/500000)⟩, ⟨237, false, (589643/1000000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨158, false, (6435307339/7875125000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 48, 50, 51, 52, 54, 55, 59, 60, 62, 63, 65, 66, 68, 69, 71, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 113, [77, 32, 7, 51, 49, 12, 64], ⟨178, true, (8883/62500)⟩⟩, ⟨.polynomial 37, [53, 84, 90, 87, 91, 85, 67], ⟨456, true, (198761/1000000)⟩⟩, ⟨.polynomial 38, [92, 38, 89, 88, 53, 85, 68], ⟨467, true, (14141/100000)⟩⟩, ⟨.polynomial 102, [35, 45, 53, 48, 15, 86, 65], ⟨346, true, (6857/40000)⟩⟩, ⟨.polynomial 39, [6, 49, 13, 0, 35, 87, 69], ⟨369, true, (22233/200000)⟩⟩, ⟨.polynomial 40, [27, 7, 82, 37, 26, 85, 65], ⟨279, true, (191197/1000000)⟩⟩, ⟨.polynomial 103, [91, 22, 18, 89, 97, 26, 52], ⟨234, true, (180341/1000000)⟩⟩, ⟨.polynomial 104, [59, 56, 88, 45, 30, 87, 71], ⟨157, true, (14001/125000)⟩⟩]
def state58 : List Endpoint := [⟨157, true, (14001/125000)⟩, ⟨234, true, (180341/1000000)⟩, ⟨279, true, (191197/1000000)⟩, ⟨369, true, (22233/200000)⟩, ⟨346, true, (6857/40000)⟩, ⟨467, true, (14141/100000)⟩, ⟨456, true, (198761/1000000)⟩, ⟨178, true, (8883/62500)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 105, [105, 56, 34, 100, 62, 50, 84], ⟨268, true, (1717/15625)⟩⟩, ⟨.polynomial 114, [27, 86, 88, 37, 102, 19, 49], ⟨59, true, (11633/62500)⟩⟩, ⟨.polynomial 46, [44, 87, 14, 65, 24, 49, 80], ⟨379, true, (110911/1000000)⟩⟩, ⟨.polynomial 47, [29, 88, 40, 50, 44, 60, 69], ⟨79, true, (84343/500000)⟩⟩, ⟨.polynomial 48, [66, 89, 100, 39, 106, 33, 69], ⟨27, true, (39791/250000)⟩⟩, ⟨.polynomial 107, [66, 90, 91, 40, 107, 57, 70], ⟨67, true, (59121/500000)⟩⟩, ⟨.polynomial 50, [1, 108, 102], ⟨25, true, (86291/250000)⟩⟩, ⟨.polynomial 52, [34, 1, 50], ⟨37, true, (344297/1000000)⟩⟩]
def state59 : List Endpoint := [⟨37, true, (344297/1000000)⟩, ⟨25, true, (86291/250000)⟩, ⟨67, true, (59121/500000)⟩, ⟨27, true, (39791/250000)⟩, ⟨79, true, (84343/500000)⟩, ⟨379, true, (110911/1000000)⟩, ⟨59, true, (11633/62500)⟩, ⟨268, true, (1717/15625)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 108, [35, 59, 11], ⟨39, true, (386463/1000000)⟩⟩, ⟨.polynomial 109, [111, 3, 95], ⟨56, true, (152121/500000)⟩⟩, ⟨.polynomial 115, [0, 88, 110], ⟨568, false, (479253/1000000)⟩⟩, ⟨.polynomial 57, [25, 111, 20], ⟨18, true, (1977/5000)⟩⟩, ⟨.polynomial 110, [6, 112, 67], ⟨78, true, (17953/50000)⟩⟩, ⟨.polynomial 59, [111, 110, 19], ⟨245, true, (384761/1000000)⟩⟩, ⟨.polynomial 60, [112, 109, 19], ⟨247, true, (32741/100000)⟩⟩, ⟨.polynomial 62, [39, 14, 24], ⟨128, true, (212809/500000)⟩⟩]
def state60 : List Endpoint := [⟨128, true, (212809/500000)⟩, ⟨247, true, (32741/100000)⟩, ⟨245, true, (384761/1000000)⟩, ⟨78, true, (17953/50000)⟩, ⟨18, true, (1977/5000)⟩, ⟨568, false, (479253/1000000)⟩, ⟨56, true, (152121/500000)⟩, ⟨39, true, (386463/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 64, [15, 39, 68], ⟨289, true, (52917/125000)⟩⟩, ⟨.polynomial 65, [105, 22, 62], ⟨146, true, (382281/1000000)⟩⟩, ⟨.polynomial 66, [106, 31, 25], ⟨148, true, (406847/1000000)⟩⟩, ⟨.polynomial 67, [19, 37, 26], ⟨158, true, (216271/500000)⟩⟩, ⟨.polynomial 68, [38, 67, 105], ⟨589, true, (50301/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [105, 29, 11, 48, 122, 37, 108], ⟨169, true, (20831/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [106, 41, 124, 14, 123, 38, 109], ⟨179, true, (96409/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [106, 114, 37, 50, 61, 116, 4], ⟨468, true, (46127/250000)⟩⟩]
def state61 : List Endpoint := [⟨468, true, (46127/250000)⟩, ⟨179, true, (96409/1000000)⟩, ⟨169, true, (20831/200000)⟩, ⟨589, true, (50301/125000)⟩, ⟨158, true, (216271/500000)⟩, ⟨148, true, (406847/1000000)⟩, ⟨146, true, (382281/1000000)⟩, ⟨289, true, (52917/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨468, true, (46127/250000)⟩, ⟨179, true, (96409/1000000)⟩, ⟨169, true, (20831/200000)⟩, ⟨589, true, (50301/125000)⟩, ⟨158, true, (216271/500000)⟩, ⟨148, true, (406847/1000000)⟩, ⟨146, true, (382281/1000000)⟩, ⟨289, true, (52917/125000)⟩, ⟨128, true, (212809/500000)⟩, ⟨247, true, (32741/100000)⟩, ⟨245, true, (384761/1000000)⟩, ⟨78, true, (17953/50000)⟩, ⟨18, true, (1977/5000)⟩, ⟨568, false, (479253/1000000)⟩, ⟨56, true, (152121/500000)⟩, ⟨39, true, (386463/1000000)⟩, ⟨25, true, (86291/250000)⟩, ⟨67, true, (59121/500000)⟩, ⟨79, true, (84343/500000)⟩, ⟨379, true, (110911/1000000)⟩, ⟨59, true, (11633/62500)⟩, ⟨268, true, (1717/15625)⟩, ⟨157, true, (14001/125000)⟩, ⟨234, true, (180341/1000000)⟩, ⟨279, true, (191197/1000000)⟩, ⟨369, true, (22233/200000)⟩, ⟨467, true, (14141/100000)⟩, ⟨178, true, (8883/62500)⟩, ⟨356, true, (25659/125000)⟩, ⟨168, true, (36203/250000)⟩, ⟨149, true, (100981/1000000)⟩, ⟨389, true, (28977/250000)⟩, ⟨358, true, (26211/250000)⟩, ⟨478, true, (171719/1000000)⟩, ⟨16, true, (39397/250000)⟩, ⟨189, true, (120971/1000000)⟩, ⟨139, true, (62569/500000)⟩, ⟨129, true, (104801/1000000)⟩, ⟨138, true, (138241/1000000)⟩, ⟨38, true, (5061/50000)⟩, ⟨126, true, (85459/500000)⟩, ⟨29, true, (27229/250000)⟩, ⟨36, true, (27681/250000)⟩, ⟨247, false, (134893/250000)⟩, ⟨237, true, (169423/500000)⟩, ⟨249, true, (712807/1000000)⟩, ⟨124, true, (747721/1000000)⟩, ⟨58, true, (186917/250000)⟩, ⟨35, true, (715181/1000000)⟩, ⟨367, true, (115331/1000000)⟩, ⟨127, true, (243923/1000000)⟩, ⟨378, true, (109139/1000000)⟩, ⟨237, false, (589643/1000000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 45, 46, 48, 49, 51, 56, 57, 63, 64, 65, 66, 67, 70, 73, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 78, 34, 42, 47, 32, 4], ⟨568, true, (250401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [71, 79, 35, 43, 12, 52, 28], ⟨678, true, (14989/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [68, 75, 19, 91, 49, 1], ⟨578, true, (35747/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [68, 2, 90, 17, 51, 42], ⟨36, true, (55509/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [69, 3, 91, 18, 75, 36], ⟨356, false, (22143/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [70, 4, 92, 19, 69, 9], ⟨168, false, (365827/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [71, 3, 17, 95, 71], ⟨78, false, (15119/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 94, 24, 99, 51, 93], ⟨236, true, (65403/500000)⟩⟩]
def state62 : List Endpoint := [⟨236, true, (65403/500000)⟩, ⟨78, false, (15119/25000)⟩, ⟨168, false, (365827/1000000)⟩, ⟨356, false, (22143/50000)⟩, ⟨36, true, (55509/500000)⟩, ⟨578, true, (35747/200000)⟩, ⟨678, true, (14989/100000)⟩, ⟨568, true, (250401/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 86, 48, 0, 32, 27, 9], ⟨679, true, (113521/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [70, 87, 49, 1, 16, 40, 44], ⟨689, true, (160231/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,9, true⟩, [62, 59, 92, 2, 51, 25, 28], ⟨69, true, (3319/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 17, 51, 96, 97, 91, 49], ⟨368, true, (489/5000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [72, 87, 62, 21, 72], ⟨127, false, (91217/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [73, 88, 63, 22, 99, 93, 51], ⟨378, true, (109899/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [74, 89, 64, 23, 59, 44], ⟨479, true, (113353/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [75, 90, 65, 24, 23, 70], ⟨178, false, (173329/500000)⟩⟩]
def state63 : List Endpoint := [⟨178, false, (173329/500000)⟩, ⟨479, true, (113353/1000000)⟩, ⟨378, true, (109899/1000000)⟩, ⟨127, false, (91217/200000)⟩, ⟨368, true, (489/5000)⟩, ⟨69, true, (3319/20000)⟩, ⟨689, true, (160231/1000000)⟩, ⟨679, true, (113521/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [59, 42, 98, 101, 61, 40], ⟨269, true, (155813/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [72, 44, 50, 92, 93, 91, 20], ⟨579, true, (65607/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [72, 90, 3, 51, 64, 26, 55], ⟨127, true, (49053/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [73, 91, 4, 52, 25, 48, 21], ⟨167, true, (148671/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [73, 92, 2, 17, 99, 58, 56], ⟨137, true, (45611/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [74, 93, 3, 18, 49, 9, 46], ⟨367, true, (4631/40000)⟩⟩, ⟨.polynomial 73, [0, 95], ⟨35, true, (229/320)⟩⟩, ⟨.polynomial 0, [96, 21], ⟨58, true, (37487/50000)⟩⟩]
def state64 : List Endpoint := [⟨58, true, (37487/50000)⟩, ⟨35, true, (229/320)⟩, ⟨367, true, (4631/40000)⟩, ⟨137, true, (45611/250000)⟩, ⟨167, true, (148671/1000000)⟩, ⟨127, true, (49053/200000)⟩, ⟨579, true, (65607/500000)⟩, ⟨269, true, (155813/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 1, [106, 4], ⟨124, true, (748521/1000000)⟩⟩, ⟨.polynomial 74, [107, 16], ⟨249, true, (713371/1000000)⟩⟩, ⟨.polynomial 76, [22, 60, 104], ⟨13, true, (180803/500000)⟩⟩, ⟨.polynomial 78, [117, 114, 27], ⟨48, true, (92627/250000)⟩⟩, ⟨.polynomial 111, [45, 115, 26], ⟨78, true, (90283/250000)⟩⟩, ⟨.polynomial 80, [116, 18, 19], ⟨89, true, (419181/1000000)⟩⟩, ⟨.polynomial 81, [22, 114, 58], ⟨235, true, (214539/500000)⟩⟩, ⟨.polynomial 83, [23, 113, 9], ⟨237, true, (339581/1000000)⟩⟩]
def state65 : List Endpoint := [⟨237, true, (339581/1000000)⟩, ⟨235, true, (214539/500000)⟩, ⟨89, true, (419181/1000000)⟩, ⟨78, true, (90283/250000)⟩, ⟨48, true, (92627/250000)⟩, ⟨13, true, (180803/500000)⟩, ⟨249, true, (713371/1000000)⟩, ⟨124, true, (748521/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨237, true, (339581/1000000)⟩, ⟨235, true, (214539/500000)⟩, ⟨89, true, (419181/1000000)⟩, ⟨78, true, (90283/250000)⟩, ⟨48, true, (92627/250000)⟩, ⟨13, true, (180803/500000)⟩, ⟨249, true, (713371/1000000)⟩, ⟨124, true, (748521/1000000)⟩, ⟨58, true, (37487/50000)⟩, ⟨35, true, (229/320)⟩, ⟨367, true, (4631/40000)⟩, ⟨137, true, (45611/250000)⟩, ⟨167, true, (148671/1000000)⟩, ⟨127, true, (49053/200000)⟩, ⟨579, true, (65607/500000)⟩, ⟨269, true, (155813/1000000)⟩, ⟨178, false, (173329/500000)⟩, ⟨479, true, (113353/1000000)⟩, ⟨378, true, (109899/1000000)⟩, ⟨127, false, (91217/200000)⟩, ⟨368, true, (489/5000)⟩, ⟨689, true, (160231/1000000)⟩, ⟨679, true, (113521/1000000)⟩, ⟨236, true, (65403/500000)⟩, ⟨168, false, (365827/1000000)⟩, ⟨356, false, (22143/50000)⟩, ⟨578, true, (35747/200000)⟩, ⟨678, true, (14989/100000)⟩, ⟨568, true, (250401/1000000)⟩, ⟨179, true, (96409/1000000)⟩, ⟨148, true, (406847/1000000)⟩, ⟨128, true, (212809/500000)⟩, ⟨247, true, (32741/100000)⟩, ⟨245, true, (384761/1000000)⟩, ⟨18, true, (1977/5000)⟩, ⟨568, false, (479253/1000000)⟩, ⟨56, true, (152121/500000)⟩, ⟨25, true, (86291/250000)⟩, ⟨59, true, (11633/62500)⟩, ⟨268, true, (1717/15625)⟩, ⟨157, true, (14001/125000)⟩, ⟨234, true, (180341/1000000)⟩, ⟨279, true, (191197/1000000)⟩, ⟨467, true, (14141/100000)⟩, ⟨178, true, (8883/62500)⟩, ⟨356, true, (25659/125000)⟩, ⟨168, true, (36203/250000)⟩, ⟨149, true, (100981/1000000)⟩, ⟨358, true, (26211/250000)⟩, ⟨478, true, (171719/1000000)⟩, ⟨38, true, (5061/50000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (648488009/787512500)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 30, 31, 33, 37, 40, 41, 42, 44, 45, 46, 48, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 64, 65, 71, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 85, [58, 13, 73], ⟨247, false, (53823/100000)⟩⟩, ⟨.polynomial 87, [82, 43, 15], ⟨259, true, (415411/1000000)⟩⟩, ⟨.polynomial 88, [82, 41, 29], ⟨278, true, (176389/500000)⟩⟩, ⟨.polynomial 89, [42, 18, 24], ⟨289, true, (106483/250000)⟩⟩, ⟨.polynomial 91, [77, 47, 16], ⟨146, true, (383081/1000000)⟩⟩, ⟨.polynomial 93, [54, 22, 75], ⟨489, true, (47259/125000)⟩⟩, ⟨.polynomial 94, [46, 77, 18], ⟨156, true, (353679/1000000)⟩⟩, ⟨.polynomial 95, [78, 21, 29], ⟨569, true, (67547/200000)⟩⟩]
def state66 : List Endpoint := [⟨569, true, (67547/200000)⟩, ⟨156, true, (353679/1000000)⟩, ⟨489, true, (47259/125000)⟩, ⟨146, true, (383081/1000000)⟩, ⟨289, true, (106483/250000)⟩, ⟨278, true, (176389/500000)⟩, ⟨259, true, (415411/1000000)⟩, ⟨247, false, (53823/100000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 96, [34, 22, 78], ⟨589, true, (402949/1000000)⟩⟩, ⟨.polynomial 8, [18, 94, 59, 45, 72], ⟨36, true, (22213/200000)⟩⟩, ⟨.polynomial 119, [18, 96, 48, 44, 71], ⟨15, true, (40879/250000)⟩⟩, ⟨.polynomial 99, [18, 91, 94, 24, 10], ⟨126, true, (85857/500000)⟩⟩, ⟨.polynomial 116, [95, 54, 18, 92, 11], ⟨269, true, (156299/1000000)⟩⟩, ⟨.polynomial 12, [103, 61, 22, 97, 73], ⟨38, true, (50667/500000)⟩⟩, ⟨.polynomial 15, [91, 34, 62, 90, 39], ⟨138, true, (139317/1000000)⟩⟩, ⟨.polynomial 16, [56, 9, 21, 93, 69], ⟨248, true, (32673/200000)⟩⟩]
def state67 : List Endpoint := [⟨248, true, (32673/200000)⟩, ⟨138, true, (139317/1000000)⟩, ⟨38, true, (50667/500000)⟩, ⟨269, true, (156299/1000000)⟩, ⟨126, true, (85857/500000)⟩, ⟨15, true, (40879/250000)⟩, ⟨36, true, (22213/200000)⟩, ⟨589, true, (402949/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 122, [49, 63, 23, 90, 73], ⟨145, true, (123749/1000000)⟩⟩, ⟨.polynomial 18, [26, 88, 104, 62, 81], ⟨357, true, (32983/200000)⟩⟩, ⟨.polynomial 21, [105, 46, 26, 89, 82], ⟨578, true, (89553/500000)⟩⟩, ⟨.polynomial 22, [108, 66, 105, 26, 86], ⟨129, true, (2623/25000)⟩⟩, ⟨.polynomial 23, [25, 92, 106, 97, 85], ⟨139, true, (125801/1000000)⟩⟩, ⟨.polynomial 120, [52, 50, 1, 65, 40], ⟨189, true, (15333/125000)⟩⟩, ⟨.polynomial 117, [58, 68, 107, 15, 57], ⟨16, true, (80281/500000)⟩⟩, ⟨.polynomial 123, [59, 44, 108, 15, 58], ⟨69, true, (20907/125000)⟩⟩]
def state68 : List Endpoint := [⟨69, true, (20907/125000)⟩, ⟨16, true, (80281/500000)⟩, ⟨189, true, (15333/125000)⟩, ⟨139, true, (125801/1000000)⟩, ⟨129, true, (2623/25000)⟩, ⟨578, true, (89553/500000)⟩, ⟨357, true, (32983/200000)⟩, ⟨145, true, (123749/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 118, [56, 68, 21, 97, 43], ⟨478, true, (43491/250000)⟩⟩, ⟨.polynomial 25, [11, 100, 33, 103, 91], ⟨358, true, (52557/500000)⟩⟩, ⟨.polynomial 121, [0, 47, 46, 17, 61], ⟨389, true, (29343/250000)⟩⟩, ⟨.polynomial 26, [33, 99, 7, 101, 83], ⟨149, true, (20213/200000)⟩⟩, ⟨.polynomial 27, [104, 36, 48, 17, 13, 64, 97], ⟨168, true, (73077/500000)⟩⟩, ⟨.polynomial 28, [47, 67, 99, 38, 2, 116, 92], ⟨379, true, (55861/500000)⟩⟩, ⟨.polynomial 31, [107, 115, 23, 16, 106, 38, 92], ⟨356, true, (102899/500000)⟩⟩, ⟨.polynomial 113, [101, 38, 9, 63, 60, 15, 88], ⟨178, true, (143211/1000000)⟩⟩]
def state69 : List Endpoint := [⟨178, true, (143211/1000000)⟩, ⟨356, true, (102899/500000)⟩, ⟨379, true, (55861/500000)⟩, ⟨168, true, (73077/500000)⟩, ⟨149, true, (20213/200000)⟩, ⟨389, true, (29343/250000)⟩, ⟨358, true, (52557/500000)⟩, ⟨478, true, (43491/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 37, [65, 108, 114, 111, 115, 109, 91], ⟨456, true, (99383/500000)⟩⟩, ⟨.polynomial 38, [116, 44, 113, 112, 65, 109, 92], ⟨467, true, (70773/500000)⟩⟩, ⟨.polynomial 102, [41, 54, 64, 57, 18, 110, 89], ⟨346, true, (17313/100000)⟩⟩, ⟨.polynomial 39, [7, 58, 15, 0, 41, 111, 93], ⟨369, true, (111499/1000000)⟩⟩, ⟨.polynomial 40, [33, 8, 106, 43, 32, 109, 89], ⟨279, true, (192403/1000000)⟩⟩, ⟨.polynomial 103, [115, 25, 21, 113, 121, 32, 61], ⟨234, true, (182569/1000000)⟩⟩, ⟨.polynomial 104, [71, 67, 112, 51, 36, 111, 95], ⟨157, true, (56211/500000)⟩⟩, ⟨.polynomial 105, [129, 67, 40, 124, 76, 59, 108], ⟨268, true, (110609/1000000)⟩⟩]
def state70 : List Endpoint := [⟨268, true, (110609/1000000)⟩, ⟨157, true, (56211/500000)⟩, ⟨234, true, (182569/1000000)⟩, ⟨279, true, (192403/1000000)⟩, ⟨369, true, (111499/1000000)⟩, ⟨346, true, (17313/100000)⟩, ⟨467, true, (70773/500000)⟩, ⟨456, true, (99383/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨268, true, (110609/1000000)⟩, ⟨157, true, (56211/500000)⟩, ⟨234, true, (182569/1000000)⟩, ⟨279, true, (192403/1000000)⟩, ⟨369, true, (111499/1000000)⟩, ⟨467, true, (70773/500000)⟩, ⟨456, true, (99383/500000)⟩, ⟨178, true, (143211/1000000)⟩, ⟨356, true, (102899/500000)⟩, ⟨379, true, (55861/500000)⟩, ⟨168, true, (73077/500000)⟩, ⟨149, true, (20213/200000)⟩, ⟨389, true, (29343/250000)⟩, ⟨358, true, (52557/500000)⟩, ⟨478, true, (43491/250000)⟩, ⟨69, true, (20907/125000)⟩, ⟨16, true, (80281/500000)⟩, ⟨189, true, (15333/125000)⟩, ⟨139, true, (125801/1000000)⟩, ⟨129, true, (2623/25000)⟩, ⟨578, true, (89553/500000)⟩, ⟨357, true, (32983/200000)⟩, ⟨145, true, (123749/1000000)⟩, ⟨138, true, (139317/1000000)⟩, ⟨38, true, (50667/500000)⟩, ⟨269, true, (156299/1000000)⟩, ⟨126, true, (85857/500000)⟩, ⟨15, true, (40879/250000)⟩, ⟨36, true, (22213/200000)⟩, ⟨289, true, (106483/250000)⟩, ⟨247, false, (53823/100000)⟩, ⟨237, true, (339581/1000000)⟩, ⟨89, true, (419181/1000000)⟩, ⟨78, true, (90283/250000)⟩, ⟨48, true, (92627/250000)⟩, ⟨249, true, (713371/1000000)⟩, ⟨124, true, (748521/1000000)⟩, ⟨58, true, (37487/50000)⟩, ⟨35, true, (229/320)⟩, ⟨367, true, (4631/40000)⟩, ⟨167, true, (148671/1000000)⟩, ⟨127, true, (49053/200000)⟩, ⟨579, true, (65607/500000)⟩, ⟨178, false, (173329/500000)⟩, ⟨378, true, (109899/1000000)⟩, ⟨689, true, (160231/1000000)⟩, ⟨678, true, (14989/100000)⟩, ⟨56, true, (152121/500000)⟩, ⟨25, true, (86291/250000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 36, 39, 40, 42, 43, 44, 46, 47, 48, 49, 50, 52, 53, 54, 56, 58, 61, 67, 76, 77, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 114, [27, 67, 69, 33, 83, 20, 43], ⟨59, true, (118/625)⟩⟩, ⟨.polynomial 48, [49, 68, 79, 33, 85, 30, 50], ⟨27, true, (4017/25000)⟩⟩, ⟨.polynomial 107, [49, 69, 70, 34, 86, 47, 51], ⟨67, true, (14911/125000)⟩⟩, ⟨.polynomial 50, [1, 87, 81], ⟨25, true, (8667/25000)⟩⟩, ⟨.polynomial 52, [32, 1, 43], ⟨37, true, (21633/62500)⟩⟩, ⟨.polynomial 109, [89, 2, 73], ⟨56, true, (38161/125000)⟩⟩, ⟨.polynomial 115, [0, 66, 88], ⟨568, false, (478207/1000000)⟩⟩, ⟨.polynomial 57, [23, 89, 17], ⟨18, true, (99929/250000)⟩⟩]
def state71 : List Endpoint := [⟨18, true, (99929/250000)⟩, ⟨568, false, (478207/1000000)⟩, ⟨56, true, (38161/125000)⟩, ⟨37, true, (21633/62500)⟩, ⟨25, true, (8667/25000)⟩, ⟨67, true, (14911/125000)⟩, ⟨27, true, (4017/25000)⟩, ⟨59, true, (118/625)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 110, [5, 90, 54], ⟨78, true, (181089/500000)⟩⟩, ⟨.polynomial 59, [89, 88, 15], ⟨245, true, (192383/500000)⟩⟩, ⟨.polynomial 60, [90, 87, 15], ⟨247, true, (163773/500000)⟩⟩, ⟨.polynomial 62, [37, 11, 21], ⟨128, true, (428477/1000000)⟩⟩, ⟨.polynomial 64, [12, 37, 57], ⟨289, true, (427139/1000000)⟩⟩, ⟨.polynomial 65, [83, 18, 53], ⟨146, true, (383217/1000000)⟩⟩, ⟨.polynomial 66, [84, 28, 21], ⟨148, true, (16407/40000)⟩⟩, ⟨.polynomial 67, [16, 35, 22], ⟨158, true, (434739/1000000)⟩⟩]
def state72 : List Endpoint := [⟨158, true, (434739/1000000)⟩, ⟨148, true, (16407/40000)⟩, ⟨146, true, (383217/1000000)⟩, ⟨289, true, (427139/1000000)⟩, ⟨128, true, (428477/1000000)⟩, ⟨247, true, (163773/500000)⟩, ⟨245, true, (192383/500000)⟩, ⟨78, true, (181089/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 68, [36, 58, 83], ⟨589, true, (10083/25000)⟩⟩, ⟨.polynomial 124, [39], ⟨134, false, (876251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 26, 12, 46, 101, 36, 87], ⟨169, true, (13053/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [85, 40, 103, 14, 102, 37, 88], ⟨179, true, (603/6250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [85, 93, 36, 48, 54, 95, 5], ⟨468, true, (185479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [86, 94, 37, 49, 58, 34, 5], ⟨568, true, (251419/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [87, 95, 38, 50, 13, 66, 29], ⟨678, true, (151053/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [84, 91, 20, 107, 60, 1], ⟨578, true, (179289/1000000)⟩⟩]
def state73 : List Endpoint := [⟨578, true, (179289/1000000)⟩, ⟨678, true, (151053/1000000)⟩, ⟨568, true, (251419/1000000)⟩, ⟨468, true, (185479/1000000)⟩, ⟨179, true, (603/6250)⟩, ⟨169, true, (13053/125000)⟩, ⟨134, false, (876251/1000000)⟩, ⟨589, true, (10083/25000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [84, 2, 106, 18, 62, 48], ⟨36, true, (55613/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [85, 3, 107, 19, 91, 38], ⟨356, false, (88319/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [86, 4, 108, 20, 85, 10], ⟨168, false, (72939/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [87, 3, 18, 111, 87], ⟨78, false, (302103/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 110, 25, 115, 59, 109], ⟨236, true, (130953/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [85, 102, 55, 0, 32, 38, 9], ⟨679, true, (56981/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [86, 103, 56, 1, 17, 42, 47], ⟨689, true, (162071/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [86, 17, 57, 111, 112, 106, 54], ⟨368, true, (48957/500000)⟩⟩]
def state74 : List Endpoint := [⟨368, true, (48957/500000)⟩, ⟨689, true, (162071/1000000)⟩, ⟨679, true, (56981/500000)⟩, ⟨236, true, (130953/1000000)⟩, ⟨78, false, (302103/500000)⟩, ⟨168, false, (72939/200000)⟩, ⟨356, false, (88319/200000)⟩, ⟨36, true, (55613/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨368, true, (48957/500000)⟩, ⟨689, true, (162071/1000000)⟩, ⟨679, true, (56981/500000)⟩, ⟨236, true, (130953/1000000)⟩, ⟨168, false, (72939/200000)⟩, ⟨356, false, (88319/200000)⟩, ⟨36, true, (55613/500000)⟩, ⟨578, true, (179289/1000000)⟩, ⟨678, true, (151053/1000000)⟩, ⟨568, true, (251419/1000000)⟩, ⟨468, true, (185479/1000000)⟩, ⟨179, true, (603/6250)⟩, ⟨169, true, (13053/125000)⟩, ⟨134, false, (876251/1000000)⟩, ⟨589, true, (10083/25000)⟩, ⟨148, true, (16407/40000)⟩, ⟨146, true, (383217/1000000)⟩, ⟨128, true, (428477/1000000)⟩, ⟨247, true, (163773/500000)⟩, ⟨245, true, (192383/500000)⟩, ⟨18, true, (99929/250000)⟩, ⟨568, false, (478207/1000000)⟩, ⟨56, true, (38161/125000)⟩, ⟨25, true, (8667/25000)⟩, ⟨67, true, (14911/125000)⟩, ⟨59, true, (118/625)⟩, ⟨268, true, (110609/1000000)⟩, ⟨157, true, (56211/500000)⟩, ⟨234, true, (182569/1000000)⟩, ⟨279, true, (192403/1000000)⟩, ⟨369, true, (111499/1000000)⟩, ⟨467, true, (70773/500000)⟩, ⟨178, true, (143211/1000000)⟩, ⟨356, true, (102899/500000)⟩, ⟨168, true, (73077/500000)⟩, ⟨149, true, (20213/200000)⟩, ⟨358, true, (52557/500000)⟩, ⟨478, true, (43491/250000)⟩, ⟨69, true, (20907/125000)⟩, ⟨16, true, (80281/500000)⟩, ⟨139, true, (125801/1000000)⟩, ⟨129, true, (2623/25000)⟩, ⟨138, true, (139317/1000000)⟩, ⟨38, true, (50667/500000)⟩, ⟨247, false, (53823/100000)⟩, ⟨249, true, (713371/1000000)⟩, ⟨124, true, (748521/1000000)⟩, ⟨127, true, (49053/200000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 31, 32, 33, 34, 35, 36, 37, 39, 40, 42, 43, 45, 46, 47, 48, 50, 51, 55, 56, 62, 67, 68, 73, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [54, 69, 47, 18, 54], ⟨127, false, (455949/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [55, 70, 48, 19, 81, 75, 43], ⟨378, true, (27577/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [56, 71, 49, 20, 47, 37], ⟨479, true, (113459/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [57, 72, 50, 21, 20, 53], ⟨178, false, (173119/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [48, 35, 80, 83, 49, 33], ⟨269, true, (156507/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [55, 37, 42, 74, 75, 73, 19], ⟨579, true, (65663/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [55, 72, 3, 43, 52, 23, 47], ⟨127, true, (12299/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [56, 73, 4, 44, 23, 41, 19], ⟨167, true, (29843/200000)⟩⟩]
def state75 : List Endpoint := [⟨167, true, (29843/200000)⟩, ⟨127, true, (12299/50000)⟩, ⟨579, true, (65663/500000)⟩, ⟨269, true, (156507/1000000)⟩, ⟨178, false, (173119/500000)⟩, ⟨479, true, (113459/1000000)⟩, ⟨378, true, (27577/250000)⟩, ⟨127, false, (455949/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [56, 74, 2, 15, 81, 50, 48], ⟨137, true, (91549/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [57, 75, 3, 16, 42, 9, 39], ⟨367, true, (116013/1000000)⟩⟩, ⟨.polynomial 73, [0, 77], ⟨35, true, (715863/1000000)⟩⟩, ⟨.polynomial 0, [78, 19], ⟨58, true, (750903/1000000)⟩⟩, ⟨.polynomial 1, [88, 4], ⟨124, true, (149813/200000)⟩⟩, ⟨.polynomial 74, [89, 15], ⟨249, true, (178453/250000)⟩⟩, ⟨.polynomial 76, [20, 53, 86], ⟨13, true, (91197/250000)⟩⟩, ⟨.polynomial 78, [99, 96, 25], ⟨48, true, (371479/1000000)⟩⟩]
def state76 : List Endpoint := [⟨48, true, (371479/1000000)⟩, ⟨13, true, (91197/250000)⟩, ⟨249, true, (178453/250000)⟩, ⟨124, true, (149813/200000)⟩, ⟨58, true, (750903/1000000)⟩, ⟨35, true, (715863/1000000)⟩, ⟨367, true, (116013/1000000)⟩, ⟨137, true, (91549/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 111, [40, 97, 24], ⟨78, true, (363341/1000000)⟩⟩, ⟨.polynomial 80, [98, 55, 18], ⟨89, true, (422327/1000000)⟩⟩, ⟨.polynomial 81, [21, 96, 51], ⟨235, true, (429751/1000000)⟩⟩, ⟨.polynomial 83, [22, 95, 9], ⟨237, true, (169983/500000)⟩⟩, ⟨.polynomial 85, [74, 13, 89], ⟨247, false, (107503/200000)⟩⟩, ⟨.polynomial 87, [98, 50, 15], ⟨259, true, (416729/1000000)⟩⟩, ⟨.polynomial 88, [98, 48, 30], ⟨278, true, (177331/500000)⟩⟩, ⟨.polynomial 89, [49, 18, 24], ⟨289, true, (429187/1000000)⟩⟩]
def state77 : List Endpoint := [⟨289, true, (429187/1000000)⟩, ⟨278, true, (177331/500000)⟩, ⟨259, true, (416729/1000000)⟩, ⟨247, false, (107503/200000)⟩, ⟨237, true, (169983/500000)⟩, ⟨235, true, (429751/1000000)⟩, ⟨89, true, (422327/1000000)⟩, ⟨78, true, (363341/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 91, [93, 55, 16], ⟨146, true, (383761/1000000)⟩⟩, ⟨.polynomial 94, [52, 92, 17], ⟨156, true, (354637/1000000)⟩⟩, ⟨.polynomial 95, [93, 20, 28], ⟨569, true, (21143/62500)⟩⟩, ⟨.polynomial 96, [34, 21, 93], ⟨589, true, (80723/200000)⟩⟩, ⟨.polynomial 8, [17, 109, 71, 50, 87], ⟨36, true, (111251/1000000)⟩⟩, ⟨.polynomial 119, [17, 111, 54, 49, 86], ⟨15, true, (82887/500000)⟩⟩, ⟨.polynomial 99, [17, 106, 109, 23, 9], ⟨126, true, (172161/1000000)⟩⟩, ⟨.polynomial 116, [110, 60, 17, 107, 10], ⟨269, true, (156791/1000000)⟩⟩]
def state78 : List Endpoint := [⟨269, true, (156791/1000000)⟩, ⟨126, true, (172161/1000000)⟩, ⟨15, true, (82887/500000)⟩, ⟨36, true, (111251/1000000)⟩, ⟨589, true, (80723/200000)⟩, ⟨569, true, (21143/62500)⟩, ⟨156, true, (354637/1000000)⟩, ⟨146, true, (383761/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 12, [118, 68, 21, 112, 88], ⟨38, true, (101397/1000000)⟩⟩, ⟨.polynomial 15, [106, 33, 69, 105, 38], ⟨138, true, (13991/100000)⟩⟩, ⟨.polynomial 125, [62, 49, 21, 108, 47], ⟨248, true, (82481/500000)⟩⟩, ⟨.polynomial 122, [54, 70, 22, 105, 88], ⟨145, true, (24769/200000)⟩⟩, ⟨.polynomial 18, [25, 103, 119, 69, 96], ⟨357, true, (41263/250000)⟩⟩, ⟨.polynomial 21, [120, 46, 25, 104, 97], ⟨578, true, (179497/1000000)⟩⟩, ⟨.polynomial 22, [123, 73, 120, 25, 101], ⟨129, true, (104997/1000000)⟩⟩, ⟨.polynomial 23, [24, 107, 121, 112, 100], ⟨139, true, (126249/1000000)⟩⟩]
def state79 : List Endpoint := [⟨139, true, (126249/1000000)⟩, ⟨129, true, (104997/1000000)⟩, ⟨578, true, (179497/1000000)⟩, ⟨357, true, (41263/250000)⟩, ⟨145, true, (24769/200000)⟩, ⟨248, true, (82481/500000)⟩, ⟨138, true, (13991/100000)⟩, ⟨38, true, (101397/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨139, true, (126249/1000000)⟩, ⟨129, true, (104997/1000000)⟩, ⟨578, true, (179497/1000000)⟩, ⟨357, true, (41263/250000)⟩, ⟨145, true, (24769/200000)⟩, ⟨248, true, (82481/500000)⟩, ⟨138, true, (13991/100000)⟩, ⟨38, true, (101397/1000000)⟩, ⟨269, true, (156791/1000000)⟩, ⟨126, true, (172161/1000000)⟩, ⟨15, true, (82887/500000)⟩, ⟨36, true, (111251/1000000)⟩, ⟨589, true, (80723/200000)⟩, ⟨569, true, (21143/62500)⟩, ⟨156, true, (354637/1000000)⟩, ⟨146, true, (383761/1000000)⟩, ⟨289, true, (429187/1000000)⟩, ⟨278, true, (177331/500000)⟩, ⟨259, true, (416729/1000000)⟩, ⟨247, false, (107503/200000)⟩, ⟨237, true, (169983/500000)⟩, ⟨235, true, (429751/1000000)⟩, ⟨89, true, (422327/1000000)⟩, ⟨78, true, (363341/1000000)⟩, ⟨48, true, (371479/1000000)⟩, ⟨249, true, (178453/250000)⟩, ⟨124, true, (149813/200000)⟩, ⟨58, true, (750903/1000000)⟩, ⟨35, true, (715863/1000000)⟩, ⟨367, true, (116013/1000000)⟩, ⟨137, true, (91549/500000)⟩, ⟨167, true, (29843/200000)⟩, ⟨127, true, (12299/50000)⟩, ⟨579, true, (65663/500000)⟩, ⟨178, false, (173119/500000)⟩, ⟨378, true, (27577/250000)⟩, ⟨127, false, (455949/1000000)⟩, ⟨368, true, (48957/500000)⟩, ⟨689, true, (162071/1000000)⟩, ⟨236, true, (130953/1000000)⟩, ⟨168, false, (72939/200000)⟩, ⟨678, true, (151053/1000000)⟩, ⟨568, true, (251419/1000000)⟩, ⟨179, true, (603/6250)⟩, ⟨148, true, (16407/40000)⟩, ⟨128, true, (428477/1000000)⟩, ⟨247, true, (163773/500000)⟩, ⟨245, true, (192383/500000)⟩, ⟨568, false, (478207/1000000)⟩, ⟨56, true, (38161/125000)⟩, ⟨25, true, (8667/25000)⟩, ⟨59, true, (118/625)⟩, ⟨178, true, (143211/1000000)⟩, ⟨168, true, (73077/500000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 38, 39, 40, 41, 43, 44, 48, 49, 51, 55, 57, 58, 59, 61, 62, 63, 65, 72, 74, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 120, [45, 43, 1, 52, 36], ⟨189, true, (24729/200000)⟩⟩, ⟨.polynomial 117, [50, 54, 88, 15, 49], ⟨16, true, (162273/1000000)⟩⟩, ⟨.polynomial 123, [51, 40, 89, 15, 50], ⟨69, true, (33851/200000)⟩⟩, ⟨.polynomial 118, [49, 55, 20, 78, 39], ⟨478, true, (8761/50000)⟩⟩, ⟨.polynomial 25, [11, 81, 31, 84, 72], ⟨358, true, (21053/200000)⟩⟩, ⟨.polynomial 121, [0, 43, 42, 17, 53], ⟨389, true, (29579/250000)⟩⟩, ⟨.polynomial 26, [31, 80, 7, 82, 64], ⟨149, true, (101129/1000000)⟩⟩, ⟨.polynomial 27, [85, 34, 44, 17, 13, 56, 78], ⟨168, true, (36731/250000)⟩⟩]
def state80 : List Endpoint := [⟨168, true, (36731/250000)⟩, ⟨149, true, (101129/1000000)⟩, ⟨389, true, (29579/250000)⟩, ⟨358, true, (21053/200000)⟩, ⟨478, true, (8761/50000)⟩, ⟨69, true, (33851/200000)⟩, ⟨16, true, (162273/1000000)⟩, ⟨189, true, (24729/200000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 28, [43, 59, 80, 36, 2, 97, 73], ⟨379, true, (11227/100000)⟩⟩, ⟨.polynomial 31, [88, 96, 23, 16, 87, 36, 73], ⟨356, true, (2061/10000)⟩⟩, ⟨.polynomial 113, [82, 36, 9, 56, 53, 15, 69], ⟨178, true, (143843/1000000)⟩⟩, ⟨.polynomial 38, [96, 41, 93, 92, 57, 89, 72], ⟨467, true, (141657/1000000)⟩⟩, ⟨.polynomial 102, [38, 49, 56, 51, 17, 90, 69], ⟨346, true, (174087/1000000)⟩⟩, ⟨.polynomial 39, [6, 52, 14, 0, 38, 91, 73], ⟨369, true, (55851/500000)⟩⟩, ⟨.polynomial 40, [31, 7, 86, 40, 30, 89, 70], ⟨279, true, (38631/200000)⟩⟩, ⟨.polynomial 103, [95, 24, 20, 93, 101, 30, 55], ⟨234, true, (18383/100000)⟩⟩]
def state81 : List Endpoint := [⟨234, true, (18383/100000)⟩, ⟨279, true, (38631/200000)⟩, ⟨369, true, (55851/500000)⟩, ⟨346, true, (174087/1000000)⟩, ⟨467, true, (141657/1000000)⟩, ⟨178, true, (143843/1000000)⟩, ⟨356, true, (2061/10000)⟩, ⟨379, true, (11227/100000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 104, [63, 59, 92, 48, 34, 91, 75], ⟨157, true, (112669/1000000)⟩⟩, ⟨.polynomial 105, [109, 59, 38, 104, 67, 54, 88], ⟨268, true, (111003/1000000)⟩⟩, ⟨.polynomial 114, [28, 90, 92, 41, 106, 20, 52], ⟨59, true, (95167/500000)⟩⟩, ⟨.polynomial 48, [69, 91, 102, 41, 108, 35, 73], ⟨27, true, (161749/1000000)⟩⟩, ⟨.polynomial 107, [69, 92, 93, 42, 109, 58, 74], ⟨67, true, (60051/500000)⟩⟩, ⟨.polynomial 50, [1, 110, 104], ⟨25, true, (347749/1000000)⟩⟩, ⟨.polynomial 52, [33, 1, 51], ⟨37, true, (173683/500000)⟩⟩, ⟨.polynomial 109, [112, 2, 96], ⟨56, true, (153051/500000)⟩⟩]
def state82 : List Endpoint := [⟨56, true, (153051/500000)⟩, ⟨37, true, (173683/500000)⟩, ⟨25, true, (347749/1000000)⟩, ⟨67, true, (60051/500000)⟩, ⟨27, true, (161749/1000000)⟩, ⟨59, true, (95167/500000)⟩, ⟨268, true, (111003/1000000)⟩, ⟨157, true, (112669/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨56, true, (153051/500000)⟩, ⟨37, true, (173683/500000)⟩, ⟨25, true, (347749/1000000)⟩, ⟨67, true, (60051/500000)⟩, ⟨59, true, (95167/500000)⟩, ⟨268, true, (111003/1000000)⟩, ⟨157, true, (112669/1000000)⟩, ⟨234, true, (18383/100000)⟩, ⟨279, true, (38631/200000)⟩, ⟨369, true, (55851/500000)⟩, ⟨467, true, (141657/1000000)⟩, ⟨178, true, (143843/1000000)⟩, ⟨356, true, (2061/10000)⟩, ⟨379, true, (11227/100000)⟩, ⟨168, true, (36731/250000)⟩, ⟨149, true, (101129/1000000)⟩, ⟨389, true, (29579/250000)⟩, ⟨358, true, (21053/200000)⟩, ⟨478, true, (8761/50000)⟩, ⟨69, true, (33851/200000)⟩, ⟨16, true, (162273/1000000)⟩, ⟨189, true, (24729/200000)⟩, ⟨139, true, (126249/1000000)⟩, ⟨129, true, (104997/1000000)⟩, ⟨578, true, (179497/1000000)⟩, ⟨357, true, (41263/250000)⟩, ⟨145, true, (24769/200000)⟩, ⟨138, true, (13991/100000)⟩, ⟨38, true, (101397/1000000)⟩, ⟨269, true, (156791/1000000)⟩, ⟨126, true, (172161/1000000)⟩, ⟨36, true, (111251/1000000)⟩, ⟨247, false, (107503/200000)⟩, ⟨237, true, (169983/500000)⟩, ⟨48, true, (371479/1000000)⟩, ⟨249, true, (178453/250000)⟩, ⟨124, true, (149813/200000)⟩, ⟨58, true, (750903/1000000)⟩, ⟨35, true, (715863/1000000)⟩, ⟨167, true, (29843/200000)⟩, ⟨127, true, (12299/50000)⟩, ⟨579, true, (65663/500000)⟩, ⟨378, true, (27577/250000)⟩, ⟨689, true, (162071/1000000)⟩, ⟨678, true, (151053/1000000)⟩, ⟨245, true, (192383/500000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 35, 43, 44, 48, 49, 50, 51, 52, 55, 56, 57, 59, 62, 65, 71, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 115, [0, 57, 79], ⟨568, false, (477393/1000000)⟩⟩, ⟨.polynomial 57, [21, 80, 15], ⟨18, true, (402197/1000000)⟩⟩, ⟨.polynomial 110, [5, 81, 46], ⟨78, true, (72831/200000)⟩⟩, ⟨.polynomial 60, [80, 77, 13], ⟨247, true, (327657/1000000)⟩⟩, ⟨.polynomial 62, [34, 9, 18], ⟨128, true, (53761/125000)⟩⟩, ⟨.polynomial 64, [10, 34, 48], ⟨289, true, (85973/200000)⟩⟩, ⟨.polynomial 65, [73, 16, 45], ⟨146, true, (5998/15625)⟩⟩, ⟨.polynomial 66, [74, 25, 18], ⟨148, true, (412063/1000000)⟩⟩]
def state83 : List Endpoint := [⟨148, true, (412063/1000000)⟩, ⟨146, true, (5998/15625)⟩, ⟨289, true, (85973/200000)⟩, ⟨128, true, (53761/125000)⟩, ⟨247, true, (327657/1000000)⟩, ⟨78, true, (72831/200000)⟩, ⟨18, true, (402197/1000000)⟩, ⟨568, false, (477393/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 67, [14, 32, 19], ⟨158, true, (436009/1000000)⟩⟩, ⟨.polynomial 68, [33, 50, 73], ⟨589, true, (403823/1000000)⟩⟩, ⟨.polynomial 124, [36], ⟨134, false, (175231/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 23, 11, 42, 91, 33, 77], ⟨169, true, (104611/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 37, 93, 13, 92, 34, 78], ⟨179, true, (96527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [75, 83, 33, 44, 47, 85, 5], ⟨468, true, (186023/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [76, 84, 34, 45, 51, 31, 5], ⟨568, true, (125997/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [77, 85, 35, 46, 12, 57, 26], ⟨678, true, (15173/100000)⟩⟩]
def state84 : List Endpoint := [⟨678, true, (15173/100000)⟩, ⟨568, true, (125997/500000)⟩, ⟨468, true, (186023/1000000)⟩, ⟨179, true, (96527/1000000)⟩, ⟨169, true, (104611/1000000)⟩, ⟨134, false, (175231/200000)⟩, ⟨589, true, (403823/1000000)⟩, ⟨158, true, (436009/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [74, 81, 19, 97, 53, 1], ⟨578, true, (449/2500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [74, 2, 96, 17, 55, 45], ⟨36, true, (111367/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [75, 3, 97, 18, 81, 35], ⟨356, false, (44063/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [76, 4, 98, 19, 75, 10], ⟨168, false, (363861/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [77, 3, 17, 101, 77], ⟨78, false, (120779/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 100, 24, 105, 54, 99], ⟨236, true, (16379/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 92, 52, 0, 30, 35, 9], ⟨679, true, (114249/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [76, 93, 53, 1, 17, 39, 44], ⟨689, true, (81637/500000)⟩⟩]
def state85 : List Endpoint := [⟨689, true, (81637/500000)⟩, ⟨679, true, (114249/1000000)⟩, ⟨236, true, (16379/125000)⟩, ⟨78, false, (120779/200000)⟩, ⟨168, false, (363861/1000000)⟩, ⟨356, false, (44063/100000)⟩, ⟨36, true, (111367/1000000)⟩, ⟨578, true, (449/2500)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [76, 17, 54, 101, 102, 96, 51], ⟨368, true, (97977/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [77, 92, 65, 21, 77], ⟨127, false, (227919/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [78, 93, 66, 22, 104, 98, 53], ⟨378, true, (13817/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [79, 94, 67, 23, 62, 42], ⟨479, true, (113543/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [80, 95, 68, 24, 23, 76], ⟨178, false, (86493/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [61, 39, 103, 106, 64, 37], ⟨269, true, (78461/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [78, 41, 48, 97, 98, 96, 20], ⟨579, true, (131389/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [78, 95, 3, 49, 67, 26, 54], ⟨127, true, (49283/200000)⟩⟩]
def state86 : List Endpoint := [⟨127, true, (49283/200000)⟩, ⟨579, true, (131389/1000000)⟩, ⟨269, true, (78461/500000)⟩, ⟨178, false, (86493/250000)⟩, ⟨479, true, (113543/1000000)⟩, ⟨378, true, (13817/125000)⟩, ⟨127, false, (227919/500000)⟩, ⟨368, true, (97977/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [79, 96, 4, 50, 25, 46, 20], ⟨167, true, (149567/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [79, 97, 2, 16, 104, 60, 55], ⟨137, true, (36703/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [80, 98, 3, 17, 46, 9, 43], ⟨367, true, (116151/1000000)⟩⟩, ⟨.polynomial 73, [0, 100], ⟨35, true, (716001/1000000)⟩⟩, ⟨.polynomial 0, [101, 20], ⟨58, true, (37579/50000)⟩⟩, ⟨.polynomial 1, [111, 4], ⟨124, true, (749417/1000000)⟩⟩, ⟨.polynomial 74, [112, 15], ⟨249, true, (714099/1000000)⟩⟩, ⟨.polynomial 76, [21, 59, 109], ⟨13, true, (4583/12500)⟩⟩]
def state87 : List Endpoint := [⟨13, true, (4583/12500)⟩, ⟨249, true, (714099/1000000)⟩, ⟨124, true, (749417/1000000)⟩, ⟨58, true, (37579/50000)⟩, ⟨35, true, (716001/1000000)⟩, ⟨367, true, (116151/1000000)⟩, ⟨137, true, (36703/200000)⟩, ⟨167, true, (149567/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨13, true, (4583/12500)⟩, ⟨249, true, (714099/1000000)⟩, ⟨124, true, (749417/1000000)⟩, ⟨58, true, (37579/50000)⟩, ⟨35, true, (716001/1000000)⟩, ⟨367, true, (116151/1000000)⟩, ⟨137, true, (36703/200000)⟩, ⟨167, true, (149567/1000000)⟩, ⟨127, true, (49283/200000)⟩, ⟨579, true, (131389/1000000)⟩, ⟨269, true, (78461/500000)⟩, ⟨178, false, (86493/250000)⟩, ⟨378, true, (13817/125000)⟩, ⟨127, false, (227919/500000)⟩, ⟨368, true, (97977/1000000)⟩, ⟨689, true, (81637/500000)⟩, ⟨679, true, (114249/1000000)⟩, ⟨236, true, (16379/125000)⟩, ⟨168, false, (363861/1000000)⟩, ⟨356, false, (44063/100000)⟩, ⟨578, true, (449/2500)⟩, ⟨678, true, (15173/100000)⟩, ⟨568, true, (125997/500000)⟩, ⟨468, true, (186023/1000000)⟩, ⟨179, true, (96527/1000000)⟩, ⟨134, false, (175231/200000)⟩, ⟨148, true, (412063/1000000)⟩, ⟨128, true, (53761/125000)⟩, ⟨247, true, (327657/1000000)⟩, ⟨18, true, (402197/1000000)⟩, ⟨568, false, (477393/1000000)⟩, ⟨56, true, (153051/500000)⟩, ⟨25, true, (347749/1000000)⟩, ⟨67, true, (60051/500000)⟩, ⟨59, true, (95167/500000)⟩, ⟨268, true, (111003/1000000)⟩, ⟨157, true, (112669/1000000)⟩, ⟨234, true, (18383/100000)⟩, ⟨279, true, (38631/200000)⟩, ⟨467, true, (141657/1000000)⟩, ⟨178, true, (143843/1000000)⟩, ⟨356, true, (2061/10000)⟩, ⟨168, true, (36731/250000)⟩, ⟨149, true, (101129/1000000)⟩, ⟨358, true, (21053/200000)⟩, ⟨69, true, (33851/200000)⟩, ⟨38, true, (101397/1000000)⟩, ⟨245, true, (192383/500000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 29, 32, 35, 36, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 54, 55, 57, 59, 68, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 78, [84, 81, 23], ⟨48, true, (372023/1000000)⟩⟩, ⟨.polynomial 111, [34, 82, 22], ⟨78, true, (11401/31250)⟩⟩, ⟨.polynomial 80, [83, 47, 17], ⟨89, true, (425529/1000000)⟩⟩, ⟨.polynomial 81, [20, 81, 44], ⟨235, true, (107533/250000)⟩⟩, ⟨.polynomial 83, [21, 80, 9], ⟨237, true, (340183/1000000)⟩⟩, ⟨.polynomial 85, [59, 13, 74], ⟨247, false, (13427/25000)⟩⟩, ⟨.polynomial 87, [83, 44, 15], ⟨259, true, (52193/125000)⟩⟩, ⟨.polynomial 88, [83, 42, 28], ⟨278, true, (355733/1000000)⟩⟩]
def state88 : List Endpoint := [⟨278, true, (355733/1000000)⟩, ⟨259, true, (52193/125000)⟩, ⟨247, false, (13427/25000)⟩, ⟨237, true, (340183/1000000)⟩, ⟨235, true, (107533/250000)⟩, ⟨89, true, (425529/1000000)⟩, ⟨78, true, (11401/31250)⟩, ⟨48, true, (372023/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 89, [43, 18, 23], ⟨289, true, (431199/1000000)⟩⟩, ⟨.polynomial 91, [78, 48, 16], ⟨146, true, (12007/31250)⟩⟩, ⟨.polynomial 94, [46, 77, 17], ⟨156, true, (88809/250000)⟩⟩, ⟨.polynomial 95, [78, 20, 27], ⟨569, true, (169319/500000)⟩⟩, ⟨.polynomial 96, [32, 21, 78], ⟨589, true, (403989/1000000)⟩⟩, ⟨.polynomial 8, [17, 94, 59, 44, 72], ⟨36, true, (55691/500000)⟩⟩, ⟨.polynomial 119, [17, 96, 48, 43, 71], ⟨15, true, (41771/250000)⟩⟩, ⟨.polynomial 99, [17, 91, 94, 23, 9], ⟨126, true, (43109/250000)⟩⟩]
def state89 : List Endpoint := [⟨126, true, (43109/250000)⟩, ⟨15, true, (41771/250000)⟩, ⟨36, true, (55691/500000)⟩, ⟨589, true, (403989/1000000)⟩, ⟨569, true, (169319/500000)⟩, ⟨156, true, (88809/250000)⟩, ⟨146, true, (12007/31250)⟩, ⟨289, true, (431199/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 116, [95, 54, 17, 92, 10], ⟨269, true, (78549/500000)⟩⟩, ⟨.polynomial 12, [103, 61, 21, 97, 73], ⟨38, true, (12679/125000)⟩⟩, ⟨.polynomial 15, [91, 32, 62, 90, 37], ⟨138, true, (35081/250000)⟩⟩, ⟨.polynomial 125, [56, 45, 21, 93, 44], ⟨248, true, (41501/250000)⟩⟩, ⟨.polynomial 122, [67, 63, 22, 90, 73], ⟨145, true, (12391/100000)⟩⟩, ⟨.polynomial 18, [25, 88, 104, 62, 81], ⟨357, true, (165131/1000000)⟩⟩, ⟨.polynomial 21, [105, 44, 25, 89, 82], ⟨578, true, (179721/1000000)⟩⟩, ⟨.polynomial 22, [108, 66, 105, 25, 86], ⟨129, true, (105049/1000000)⟩⟩]
def state90 : List Endpoint := [⟨129, true, (105049/1000000)⟩, ⟨578, true, (179721/1000000)⟩, ⟨357, true, (165131/1000000)⟩, ⟨145, true, (12391/100000)⟩, ⟨248, true, (41501/250000)⟩, ⟨138, true, (35081/250000)⟩, ⟨38, true, (12679/125000)⟩, ⟨269, true, (78549/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 23, [24, 92, 106, 97, 85], ⟨139, true, (12651/100000)⟩⟩, ⟨.polynomial 120, [52, 49, 1, 65, 38], ⟨189, true, (124223/1000000)⟩⟩, ⟨.polynomial 117, [57, 68, 107, 15, 56], ⟨16, true, (163409/1000000)⟩⟩, ⟨.polynomial 123, [58, 42, 108, 15, 57], ⟨69, true, (170659/1000000)⟩⟩, ⟨.polynomial 118, [56, 68, 20, 97, 41], ⟨478, true, (175971/1000000)⟩⟩, ⟨.polynomial 25, [11, 100, 32, 103, 91], ⟨358, true, (105353/1000000)⟩⟩, ⟨.polynomial 121, [0, 45, 44, 17, 60], ⟨389, true, (3717/31250)⟩⟩, ⟨.polynomial 26, [32, 99, 7, 101, 83], ⟨149, true, (101171/1000000)⟩⟩]
def state91 : List Endpoint := [⟨149, true, (101171/1000000)⟩, ⟨389, true, (3717/31250)⟩, ⟨358, true, (105353/1000000)⟩, ⟨478, true, (175971/1000000)⟩, ⟨69, true, (170659/1000000)⟩, ⟨16, true, (163409/1000000)⟩, ⟨189, true, (124223/1000000)⟩, ⟨139, true, (12651/100000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 27, [104, 35, 46, 17, 13, 63, 97], ⟨168, true, (147429/1000000)⟩⟩, ⟨.polynomial 28, [45, 67, 99, 37, 2, 116, 92], ⟨379, true, (56297/500000)⟩⟩, ⟨.polynomial 31, [107, 115, 23, 16, 106, 37, 92], ⟨356, true, (206281/1000000)⟩⟩, ⟨.polynomial 113, [101, 37, 9, 63, 59, 15, 88], ⟨178, true, (36059/250000)⟩⟩, ⟨.polynomial 38, [115, 42, 112, 111, 64, 108, 91], ⟨467, true, (35433/250000)⟩⟩, ⟨.polynomial 102, [39, 51, 63, 54, 17, 109, 88], ⟨346, true, (21831/125000)⟩⟩, ⟨.polynomial 39, [6, 55, 14, 0, 39, 110, 92], ⟨369, true, (4473/40000)⟩⟩, ⟨.polynomial 40, [31, 7, 105, 41, 30, 108, 89], ⟨279, true, (193611/1000000)⟩⟩]
def state92 : List Endpoint := [⟨279, true, (193611/1000000)⟩, ⟨369, true, (4473/40000)⟩, ⟨346, true, (21831/125000)⟩, ⟨467, true, (35433/250000)⟩, ⟨178, true, (36059/250000)⟩, ⟨356, true, (206281/1000000)⟩, ⟨379, true, (56297/500000)⟩, ⟨168, true, (147429/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨279, true, (193611/1000000)⟩, ⟨369, true, (4473/40000)⟩, ⟨467, true, (35433/250000)⟩, ⟨178, true, (36059/250000)⟩, ⟨356, true, (206281/1000000)⟩, ⟨379, true, (56297/500000)⟩, ⟨168, true, (147429/1000000)⟩, ⟨149, true, (101171/1000000)⟩, ⟨389, true, (3717/31250)⟩, ⟨358, true, (105353/1000000)⟩, ⟨478, true, (175971/1000000)⟩, ⟨69, true, (170659/1000000)⟩, ⟨16, true, (163409/1000000)⟩, ⟨189, true, (124223/1000000)⟩, ⟨139, true, (12651/100000)⟩, ⟨129, true, (105049/1000000)⟩, ⟨578, true, (179721/1000000)⟩, ⟨357, true, (165131/1000000)⟩, ⟨145, true, (12391/100000)⟩, ⟨248, true, (41501/250000)⟩, ⟨138, true, (35081/250000)⟩, ⟨38, true, (12679/125000)⟩, ⟨269, true, (78549/500000)⟩, ⟨126, true, (43109/250000)⟩, ⟨15, true, (41771/250000)⟩, ⟨36, true, (55691/500000)⟩, ⟨146, true, (12007/31250)⟩, ⟨289, true, (431199/1000000)⟩, ⟨259, true, (52193/125000)⟩, ⟨247, false, (13427/25000)⟩, ⟨237, true, (340183/1000000)⟩, ⟨235, true, (107533/250000)⟩, ⟨89, true, (425529/1000000)⟩, ⟨78, true, (11401/31250)⟩, ⟨48, true, (372023/1000000)⟩, ⟨249, true, (714099/1000000)⟩, ⟨124, true, (749417/1000000)⟩, ⟨58, true, (37579/50000)⟩, ⟨35, true, (716001/1000000)⟩, ⟨367, true, (116151/1000000)⟩, ⟨167, true, (149567/1000000)⟩, ⟨127, true, (49283/200000)⟩, ⟨579, true, (131389/1000000)⟩, ⟨178, false, (86493/250000)⟩, ⟨378, true, (13817/125000)⟩, ⟨368, true, (97977/1000000)⟩, ⟨689, true, (81637/500000)⟩, ⟨168, false, (363861/1000000)⟩, ⟨678, true, (15173/100000)⟩, ⟨568, true, (125997/500000)⟩, ⟨179, true, (96527/1000000)⟩, ⟨56, true, (153051/500000)⟩, ⟨25, true, (347749/1000000)⟩, ⟨245, true, (192383/500000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 47, 48, 49, 51, 52, 54, 55, 58, 61, 62, 64, 71, 72, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 103, [80, 23, 19, 78, 86, 26, 47], ⟨234, true, (184707/1000000)⟩⟩, ⟨.polynomial 104, [54, 51, 77, 42, 29, 76, 60], ⟨157, true, (56411/500000)⟩⟩, ⟨.polynomial 105, [94, 51, 33, 89, 54, 47, 73], ⟨268, true, (111249/1000000)⟩⟩, ⟨.polynomial 114, [27, 75, 77, 36, 91, 19, 46], ⟨59, true, (191293/1000000)⟩⟩, ⟨.polynomial 48, [56, 76, 87, 36, 93, 31, 58], ⟨27, true, (162597/1000000)⟩⟩, ⟨.polynomial 107, [56, 77, 78, 37, 94, 51, 59], ⟨67, true, (120807/1000000)⟩⟩, ⟨.polynomial 50, [1, 95, 89], ⟨25, true, (348597/1000000)⟩⟩, ⟨.polynomial 52, [32, 1, 46], ⟨37, true, (17417/50000)⟩⟩]
def state93 : List Endpoint := [⟨37, true, (17417/50000)⟩, ⟨25, true, (348597/1000000)⟩, ⟨67, true, (120807/1000000)⟩, ⟨27, true, (162597/1000000)⟩, ⟨59, true, (191293/1000000)⟩, ⟨268, true, (111249/1000000)⟩, ⟨157, true, (56411/500000)⟩, ⟨234, true, (184707/1000000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 109, [97, 2, 81], ⟨56, true, (306807/1000000)⟩⟩, ⟨.polynomial 115, [0, 74, 96], ⟨568, false, (29793/62500)⟩⟩, ⟨.polynomial 57, [22, 97, 16], ⟨18, true, (201919/500000)⟩⟩, ⟨.polynomial 110, [5, 98, 59], ⟨78, true, (365537/1000000)⟩⟩, ⟨.polynomial 60, [97, 94, 14], ⟨247, true, (81933/250000)⟩⟩, ⟨.polynomial 62, [36, 10, 19], ⟨128, true, (215557/500000)⟩⟩, ⟨.polynomial 64, [11, 36, 60], ⟨289, true, (431621/1000000)⟩⟩, ⟨.polynomial 65, [90, 17, 55], ⟨146, true, (384299/1000000)⟩⟩]
def state94 : List Endpoint := [⟨146, true, (384299/1000000)⟩, ⟨289, true, (431621/1000000)⟩, ⟨128, true, (215557/500000)⟩, ⟨247, true, (81933/250000)⟩, ⟨78, true, (365537/1000000)⟩, ⟨18, true, (201919/500000)⟩, ⟨568, false, (29793/62500)⟩, ⟨56, true, (306807/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 66, [91, 26, 19], ⟨148, true, (413207/1000000)⟩⟩, ⟨.polynomial 67, [15, 33, 20], ⟨158, true, (436779/1000000)⟩⟩, ⟨.polynomial 68, [34, 60, 90], ⟨589, true, (40411/100000)⟩⟩, ⟨.polynomial 124, [37], ⟨134, false, (87609/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [91, 24, 11, 45, 108, 34, 94], ⟨169, true, (104729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [92, 38, 110, 13, 109, 35, 95], ⟨179, true, (19311/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [92, 100, 34, 47, 56, 102, 5], ⟨468, true, (46589/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [93, 101, 35, 48, 60, 32, 5], ⟨568, true, (126173/500000)⟩⟩]
def state95 : List Endpoint := [⟨568, true, (126173/500000)⟩, ⟨468, true, (46589/250000)⟩, ⟨179, true, (19311/200000)⟩, ⟨169, true, (104729/1000000)⟩, ⟨134, false, (87609/100000)⟩, ⟨589, true, (40411/100000)⟩, ⟨158, true, (436779/1000000)⟩, ⟨148, true, (413207/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [94, 102, 36, 49, 12, 68, 27], ⟨678, true, (30431/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [91, 98, 19, 114, 62, 1], ⟨578, true, (22473/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [91, 2, 113, 17, 64, 47], ⟨36, true, (27869/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [92, 3, 114, 18, 98, 36], ⟨356, false, (43981/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [93, 4, 115, 19, 92, 10], ⟨168, false, (181587/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [94, 3, 17, 118, 94], ⟨78, false, (603711/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 117, 24, 122, 60, 116], ⟨236, true, (131077/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [92, 109, 54, 0, 31, 36, 9], ⟨679, true, (114421/1000000)⟩⟩]
def state96 : List Endpoint := [⟨679, true, (114421/1000000)⟩, ⟨236, true, (131077/1000000)⟩, ⟨78, false, (603711/1000000)⟩, ⟨168, false, (181587/500000)⟩, ⟨356, false, (43981/100000)⟩, ⟨36, true, (27869/250000)⟩, ⟨578, true, (22473/125000)⟩, ⟨678, true, (30431/200000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨679, true, (114421/1000000)⟩, ⟨236, true, (131077/1000000)⟩, ⟨168, false, (181587/500000)⟩, ⟨356, false, (43981/100000)⟩, ⟨36, true, (27869/250000)⟩, ⟨578, true, (22473/125000)⟩, ⟨678, true, (30431/200000)⟩, ⟨568, true, (126173/500000)⟩, ⟨468, true, (46589/250000)⟩, ⟨179, true, (19311/200000)⟩, ⟨169, true, (104729/1000000)⟩, ⟨134, false, (87609/100000)⟩, ⟨589, true, (40411/100000)⟩, ⟨148, true, (413207/1000000)⟩, ⟨146, true, (384299/1000000)⟩, ⟨289, true, (431621/1000000)⟩, ⟨128, true, (215557/500000)⟩, ⟨247, true, (81933/250000)⟩, ⟨18, true, (201919/500000)⟩, ⟨568, false, (29793/62500)⟩, ⟨56, true, (306807/1000000)⟩, ⟨25, true, (348597/1000000)⟩, ⟨67, true, (120807/1000000)⟩, ⟨59, true, (191293/1000000)⟩, ⟨268, true, (111249/1000000)⟩, ⟨157, true, (56411/500000)⟩, ⟨234, true, (184707/1000000)⟩, ⟨279, true, (193611/1000000)⟩, ⟨369, true, (4473/40000)⟩, ⟨467, true, (35433/250000)⟩, ⟨178, true, (36059/250000)⟩, ⟨356, true, (206281/1000000)⟩, ⟨168, true, (147429/1000000)⟩, ⟨149, true, (101171/1000000)⟩, ⟨389, true, (3717/31250)⟩, ⟨358, true, (105353/1000000)⟩, ⟨478, true, (175971/1000000)⟩, ⟨69, true, (170659/1000000)⟩, ⟨16, true, (163409/1000000)⟩, ⟨189, true, (124223/1000000)⟩, ⟨139, true, (12651/100000)⟩, ⟨129, true, (105049/1000000)⟩, ⟨138, true, (35081/250000)⟩, ⟨38, true, (12679/125000)⟩, ⟨126, true, (43109/250000)⟩, ⟨247, false, (13427/25000)⟩, ⟨249, true, (714099/1000000)⟩, ⟨124, true, (749417/1000000)⟩, ⟨127, true, (49283/200000)⟩, ⟨245, true, (192383/500000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 52, 53, 55, 61, 67, 68, 73, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [57, 74, 44, 1, 15, 34, 39], ⟨689, true, (41013/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 15, 45, 82, 83, 77, 43], ⟨368, true, (98021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [58, 73, 50, 19, 58], ⟨127, false, (455763/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 74, 51, 20, 85, 79, 45], ⟨378, true, (22139/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [60, 75, 52, 21, 50, 37], ⟨479, true, (56799/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [61, 76, 53, 22, 21, 57], ⟨178, false, (172899/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [51, 35, 84, 87, 52, 33], ⟨269, true, (157177/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [59, 37, 43, 78, 79, 77, 19], ⟨579, true, (4107/31250)⟩⟩]
def state97 : List Endpoint := [⟨579, true, (4107/31250)⟩, ⟨269, true, (157177/1000000)⟩, ⟨178, false, (172899/500000)⟩, ⟨479, true, (56799/500000)⟩, ⟨378, true, (22139/200000)⟩, ⟨127, false, (455763/1000000)⟩, ⟨368, true, (98021/1000000)⟩, ⟨689, true, (41013/250000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [59, 76, 3, 44, 55, 24, 49], ⟨127, true, (49339/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [60, 77, 4, 45, 23, 41, 19], ⟨167, true, (29959/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [60, 78, 2, 15, 85, 52, 50], ⟨137, true, (18377/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [61, 79, 3, 16, 42, 9, 39], ⟨367, true, (116237/1000000)⟩⟩, ⟨.polynomial 73, [0, 81], ⟨35, true, (716087/1000000)⟩⟩, ⟨.polynomial 0, [82, 19], ⟨58, true, (150401/200000)⟩⟩, ⟨.polynomial 1, [92, 4], ⟨124, true, (149929/200000)⟩⟩, ⟨.polynomial 74, [93, 15], ⟨249, true, (714271/1000000)⟩⟩]
def state98 : List Endpoint := [⟨249, true, (714271/1000000)⟩, ⟨124, true, (149929/200000)⟩, ⟨58, true, (150401/200000)⟩, ⟨35, true, (716087/1000000)⟩, ⟨367, true, (116237/1000000)⟩, ⟨137, true, (18377/100000)⟩, ⟨167, true, (29959/200000)⟩, ⟨127, true, (49339/200000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 76, [20, 54, 90], ⟨13, true, (73577/200000)⟩⟩, ⟨.polynomial 78, [103, 100, 25], ⟨48, true, (93089/250000)⟩⟩, ⟨.polynomial 111, [40, 101, 24], ⟨78, true, (182981/500000)⟩⟩, ⟨.polynomial 80, [102, 56, 18], ⟨89, true, (427711/1000000)⟩⟩, ⟨.polynomial 81, [21, 100, 51], ⟨235, true, (215179/500000)⟩⟩, ⟨.polynomial 83, [22, 99, 9], ⟨237, true, (170157/500000)⟩⟩, ⟨.polynomial 85, [78, 13, 93], ⟨247, false, (671/1250)⟩⟩, ⟨.polynomial 87, [102, 50, 15], ⟨259, true, (83607/200000)⟩⟩]
def state99 : List Endpoint := [⟨259, true, (83607/200000)⟩, ⟨247, false, (671/1250)⟩, ⟨237, true, (170157/500000)⟩, ⟨235, true, (215179/500000)⟩, ⟨89, true, (427711/1000000)⟩, ⟨78, true, (182981/500000)⟩, ⟨48, true, (93089/250000)⟩, ⟨13, true, (73577/200000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 88, [102, 48, 30], ⟨278, true, (89101/250000)⟩⟩, ⟨.polynomial 89, [49, 18, 24], ⟨289, true, (216239/500000)⟩⟩, ⟨.polynomial 91, [97, 55, 16], ⟨146, true, (384527/1000000)⟩⟩, ⟨.polynomial 94, [52, 96, 17], ⟨156, true, (355617/1000000)⟩⟩, ⟨.polynomial 95, [97, 20, 28], ⟨569, true, (67769/200000)⟩⟩, ⟨.polynomial 96, [34, 21, 97], ⟨589, true, (25263/62500)⟩⟩, ⟨.polynomial 8, [17, 113, 73, 50, 91], ⟨36, true, (22297/200000)⟩⟩, ⟨.polynomial 119, [17, 115, 54, 49, 90], ⟨15, true, (167927/1000000)⟩⟩]
def state100 : List Endpoint := [⟨15, true, (167927/1000000)⟩, ⟨36, true, (22297/200000)⟩, ⟨589, true, (25263/62500)⟩, ⟨569, true, (67769/200000)⟩, ⟨156, true, (355617/1000000)⟩, ⟨146, true, (384527/1000000)⟩, ⟨289, true, (216239/500000)⟩, ⟨278, true, (89101/250000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 99, [17, 110, 113, 23, 9], ⟨126, true, (86307/500000)⟩⟩, ⟨.polynomial 116, [114, 60, 17, 111, 10], ⟨269, true, (157289/1000000)⟩⟩, ⟨.polynomial 12, [122, 69, 21, 116, 92], ⟨38, true, (50727/500000)⟩⟩, ⟨.polynomial 15, [110, 33, 70, 109, 38], ⟨138, true, (70329/500000)⟩⟩, ⟨.polynomial 125, [62, 49, 21, 112, 47], ⟨248, true, (83347/500000)⟩⟩, ⟨.polynomial 122, [86, 70, 22, 109, 92], ⟨145, true, (123953/1000000)⟩⟩, ⟨.polynomial 18, [25, 107, 123, 69, 100], ⟨357, true, (165179/1000000)⟩⟩, ⟨.polynomial 21, [124, 46, 25, 108, 101], ⟨578, true, (8993/50000)⟩⟩]
def state101 : List Endpoint := [⟨578, true, (8993/50000)⟩, ⟨357, true, (165179/1000000)⟩, ⟨145, true, (123953/1000000)⟩, ⟨248, true, (83347/500000)⟩, ⟨138, true, (70329/500000)⟩, ⟨38, true, (50727/500000)⟩, ⟨269, true, (157289/1000000)⟩, ⟨126, true, (86307/500000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨578, true, (8993/50000)⟩, ⟨357, true, (165179/1000000)⟩, ⟨145, true, (123953/1000000)⟩, ⟨248, true, (83347/500000)⟩, ⟨138, true, (70329/500000)⟩, ⟨38, true, (50727/500000)⟩, ⟨269, true, (157289/1000000)⟩, ⟨126, true, (86307/500000)⟩, ⟨15, true, (167927/1000000)⟩, ⟨36, true, (22297/200000)⟩, ⟨589, true, (25263/62500)⟩, ⟨569, true, (67769/200000)⟩, ⟨156, true, (355617/1000000)⟩, ⟨146, true, (384527/1000000)⟩, ⟨289, true, (216239/500000)⟩, ⟨278, true, (89101/250000)⟩, ⟨259, true, (83607/200000)⟩, ⟨247, false, (671/1250)⟩, ⟨237, true, (170157/500000)⟩, ⟨235, true, (215179/500000)⟩, ⟨89, true, (427711/1000000)⟩, ⟨78, true, (182981/500000)⟩, ⟨48, true, (93089/250000)⟩, ⟨13, true, (73577/200000)⟩, ⟨249, true, (714271/1000000)⟩, ⟨124, true, (149929/200000)⟩, ⟨58, true, (150401/200000)⟩, ⟨35, true, (716087/1000000)⟩, ⟨367, true, (116237/1000000)⟩, ⟨137, true, (18377/100000)⟩, ⟨167, true, (29959/200000)⟩, ⟨127, true, (49339/200000)⟩, ⟨579, true, (4107/31250)⟩, ⟨178, false, (172899/500000)⟩, ⟨378, true, (22139/200000)⟩, ⟨127, false, (455763/1000000)⟩, ⟨368, true, (98021/1000000)⟩, ⟨689, true, (41013/250000)⟩, ⟨236, true, (131077/1000000)⟩, ⟨168, false, (181587/500000)⟩, ⟨678, true, (30431/200000)⟩, ⟨568, true, (126173/500000)⟩, ⟨179, true, (19311/200000)⟩, ⟨148, true, (413207/1000000)⟩, ⟨128, true, (215557/500000)⟩, ⟨247, true, (81933/250000)⟩, ⟨568, false, (29793/62500)⟩, ⟨56, true, (306807/1000000)⟩, ⟨25, true, (348597/1000000)⟩, ⟨59, true, (191293/1000000)⟩, ⟨178, true, (36059/250000)⟩, ⟨168, true, (147429/1000000)⟩, ⟨149, true, (101171/1000000)⟩, ⟨245, true, (192383/500000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 38, 39, 41, 42, 46, 47, 49, 53, 56, 57, 59, 60, 61, 63, 70, 72, 73, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.polynomial 22, [90, 52, 87, 25, 68], ⟨129, true, (52541/500000)⟩⟩, ⟨.polynomial 23, [24, 74, 88, 79, 67], ⟨139, true, (25337/200000)⟩⟩, ⟨.polynomial 120, [46, 44, 1, 52, 37], ⟨189, true, (31147/250000)⟩⟩, ⟨.polynomial 117, [50, 54, 89, 15, 49], ⟨16, true, (41067/250000)⟩⟩, ⟨.polynomial 123, [51, 41, 90, 15, 50], ⟨69, true, (85847/500000)⟩⟩, ⟨.polynomial 118, [50, 55, 20, 79, 40], ⟨478, true, (176443/1000000)⟩⟩, ⟨.polynomial 25, [11, 82, 32, 85, 73], ⟨358, true, (1647/15625)⟩⟩, ⟨.polynomial 121, [0, 44, 43, 17, 53], ⟨389, true, (119393/1000000)⟩⟩]
def state102 : List Endpoint := [⟨389, true, (119393/1000000)⟩, ⟨358, true, (1647/15625)⟩, ⟨478, true, (176443/1000000)⟩, ⟨69, true, (85847/500000)⟩, ⟨16, true, (41067/250000)⟩, ⟨189, true, (31147/250000)⟩, ⟨139, true, (25337/200000)⟩, ⟨129, true, (52541/500000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 26, [32, 81, 7, 83, 66], ⟨149, true, (25299/250000)⟩⟩, ⟨.polynomial 27, [86, 35, 45, 17, 13, 56, 79], ⟨168, true, (73903/500000)⟩⟩, ⟨.polynomial 28, [44, 59, 81, 37, 2, 98, 74], ⟨379, true, (112807/1000000)⟩⟩, ⟨.polynomial 31, [89, 97, 23, 16, 88, 37, 74], ⟨356, true, (41279/200000)⟩⟩, ⟨.polynomial 113, [83, 37, 9, 57, 54, 15, 71], ⟨178, true, (18061/125000)⟩⟩, ⟨.polynomial 38, [97, 42, 94, 93, 58, 90, 74], ⟨467, true, (70889/500000)⟩⟩, ⟨.polynomial 102, [39, 50, 57, 52, 17, 91, 71], ⟨346, true, (7/40)⟩⟩, ⟨.polynomial 39, [6, 53, 14, 0, 39, 92, 75], ⟨369, true, (111901/1000000)⟩⟩]
def state103 : List Endpoint := [⟨369, true, (111901/1000000)⟩, ⟨346, true, (7/40)⟩, ⟨467, true, (70889/500000)⟩, ⟨178, true, (18061/125000)⟩, ⟨356, true, (41279/200000)⟩, ⟨379, true, (112807/1000000)⟩, ⟨168, true, (73903/500000)⟩, ⟨149, true, (25299/250000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 40, [31, 7, 87, 41, 30, 90, 72], ⟨279, true, (193899/1000000)⟩⟩, ⟨.polynomial 103, [96, 24, 20, 94, 102, 30, 56], ⟨234, true, (46339/250000)⟩⟩, ⟨.polynomial 104, [71, 60, 93, 49, 34, 92, 77], ⟨157, true, (28229/250000)⟩⟩, ⟨.polynomial 105, [110, 60, 38, 105, 67, 55, 89], ⟨268, true, (55711/500000)⟩⟩, ⟨.polynomial 114, [28, 91, 93, 41, 107, 20, 53], ⟨59, true, (191957/1000000)⟩⟩, ⟨.polynomial 107, [68, 92, 93, 41, 109, 58, 75], ⟨67, true, (121301/1000000)⟩⟩, ⟨.polynomial 52, [31, 0, 50], ⟨37, true, (349023/1000000)⟩⟩, ⟨.polynomial 109, [111, 1, 95], ⟨56, true, (307301/1000000)⟩⟩]
def state104 : List Endpoint := [⟨56, true, (307301/1000000)⟩, ⟨37, true, (349023/1000000)⟩, ⟨67, true, (121301/1000000)⟩, ⟨59, true, (191957/1000000)⟩, ⟨268, true, (55711/500000)⟩, ⟨157, true, (28229/250000)⟩, ⟨234, true, (46339/250000)⟩, ⟨279, true, (193899/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨56, true, (307301/1000000)⟩, ⟨37, true, (349023/1000000)⟩, ⟨67, true, (121301/1000000)⟩, ⟨59, true, (191957/1000000)⟩, ⟨268, true, (55711/500000)⟩, ⟨157, true, (28229/250000)⟩, ⟨234, true, (46339/250000)⟩, ⟨279, true, (193899/1000000)⟩, ⟨369, true, (111901/1000000)⟩, ⟨467, true, (70889/500000)⟩, ⟨178, true, (18061/125000)⟩, ⟨356, true, (41279/200000)⟩, ⟨379, true, (112807/1000000)⟩, ⟨168, true, (73903/500000)⟩, ⟨149, true, (25299/250000)⟩, ⟨389, true, (119393/1000000)⟩, ⟨358, true, (1647/15625)⟩, ⟨478, true, (176443/1000000)⟩, ⟨69, true, (85847/500000)⟩, ⟨16, true, (41067/250000)⟩, ⟨189, true, (31147/250000)⟩, ⟨139, true, (25337/200000)⟩, ⟨129, true, (52541/500000)⟩, ⟨578, true, (8993/50000)⟩, ⟨357, true, (165179/1000000)⟩, ⟨145, true, (123953/1000000)⟩, ⟨138, true, (70329/500000)⟩, ⟨38, true, (50727/500000)⟩, ⟨269, true, (157289/1000000)⟩, ⟨126, true, (86307/500000)⟩, ⟨36, true, (22297/200000)⟩, ⟨247, false, (671/1250)⟩, ⟨237, true, (170157/500000)⟩, ⟨48, true, (93089/250000)⟩, ⟨249, true, (714271/1000000)⟩, ⟨124, true, (149929/200000)⟩, ⟨58, true, (150401/200000)⟩, ⟨35, true, (716087/1000000)⟩, ⟨167, true, (29959/200000)⟩, ⟨127, true, (49339/200000)⟩, ⟨579, true, (4107/31250)⟩, ⟨378, true, (22139/200000)⟩, ⟨689, true, (41013/250000)⟩, ⟨678, true, (30431/200000)⟩, ⟨245, true, (192383/500000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨489, false, (10782081407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 41, 42, 46, 48, 49, 50, 51, 54, 55, 56, 58, 61, 64, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 115, [0, 55, 77], ⟨568, false, (238097/500000)⟩⟩, ⟨.polynomial 110, [3, 78, 44], ⟨78, true, (45807/125000)⟩⟩, ⟨.polynomial 60, [77, 74, 11], ⟨247, true, (163889/500000)⟩⟩, ⟨.polynomial 62, [32, 7, 16], ⟨128, true, (215921/500000)⟩⟩, ⟨.polynomial 64, [8, 32, 46], ⟨289, true, (432763/1000000)⟩⟩, ⟨.polynomial 65, [70, 14, 43], ⟨146, true, (384573/1000000)⟩⟩, ⟨.polynomial 66, [71, 23, 16], ⟨148, true, (413931/1000000)⟩⟩, ⟨.polynomial 67, [12, 30, 17], ⟨158, true, (27329/62500)⟩⟩]
def state105 : List Endpoint := [⟨158, true, (27329/62500)⟩, ⟨148, true, (413931/1000000)⟩, ⟨146, true, (384573/1000000)⟩, ⟨289, true, (432763/1000000)⟩, ⟨128, true, (215921/500000)⟩, ⟨247, true, (163889/500000)⟩, ⟨78, true, (45807/125000)⟩, ⟨568, false, (238097/500000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 68, [31, 48, 70], ⟨589, true, (101071/250000)⟩⟩, ⟨.polynomial 124, [34], ⟨134, false, (876047/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 21, 10, 40, 88, 31, 74], ⟨169, true, (10481/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 35, 90, 12, 89, 32, 75], ⟨179, true, (48287/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [72, 80, 31, 42, 45, 82, 5], ⟨468, true, (7463/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [73, 81, 32, 43, 49, 29, 5], ⟨568, true, (252577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [74, 82, 33, 44, 12, 55, 24], ⟨678, true, (76221/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [71, 78, 17, 94, 51, 1], ⟨578, true, (89951/500000)⟩⟩]
def state106 : List Endpoint := [⟨578, true, (89951/500000)⟩, ⟨678, true, (76221/500000)⟩, ⟨568, true, (252577/1000000)⟩, ⟨468, true, (7463/40000)⟩, ⟨179, true, (48287/500000)⟩, ⟨169, true, (10481/100000)⟩, ⟨134, false, (876047/1000000)⟩, ⟨589, true, (101071/250000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [71, 2, 93, 16, 53, 43], ⟨36, true, (2231/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [72, 3, 94, 17, 78, 33], ⟨356, false, (439237/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [73, 2, 16, 97, 73], ⟨78, false, (603593/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 4, 96, 21, 101, 51, 95], ⟨236, true, (26221/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [72, 88, 49, 0, 27, 32, 8], ⟨679, true, (114533/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [73, 89, 50, 1, 16, 36, 41], ⟨689, true, (82291/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 16, 51, 97, 98, 92, 48], ⟨368, true, (12257/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [74, 88, 62, 20, 74], ⟨127, false, (455717/1000000)⟩⟩]
def state107 : List Endpoint := [⟨127, false, (455717/1000000)⟩, ⟨368, true, (12257/125000)⟩, ⟨689, true, (82291/500000)⟩, ⟨679, true, (114533/1000000)⟩, ⟨236, true, (26221/200000)⟩, ⟨78, false, (603593/1000000)⟩, ⟨356, false, (439237/1000000)⟩, ⟨36, true, (2231/20000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [75, 89, 63, 21, 100, 94, 50], ⟨378, true, (55411/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [76, 90, 64, 22, 59, 39], ⟨479, true, (113631/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [57, 35, 98, 101, 60, 33], ⟨269, true, (157339/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [74, 37, 44, 92, 93, 91, 18], ⟨579, true, (65723/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [74, 90, 2, 45, 63, 24, 50], ⟨127, true, (123443/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [75, 91, 3, 46, 23, 42, 18], ⟨167, true, (149953/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [75, 92, 2, 14, 99, 56, 51], ⟨137, true, (183953/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [76, 93, 3, 15, 42, 8, 39], ⟨367, true, (14537/125000)⟩⟩]
def state108 : List Endpoint := [⟨367, true, (14537/125000)⟩, ⟨137, true, (183953/1000000)⟩, ⟨167, true, (149953/1000000)⟩, ⟨127, true, (123443/500000)⟩, ⟨579, true, (65723/500000)⟩, ⟨269, true, (157339/1000000)⟩, ⟨479, true, (113631/1000000)⟩, ⟨378, true, (55411/500000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨367, true, (14537/125000)⟩, ⟨137, true, (183953/1000000)⟩, ⟨167, true, (149953/1000000)⟩, ⟨127, true, (123443/500000)⟩, ⟨579, true, (65723/500000)⟩, ⟨269, true, (157339/1000000)⟩, ⟨378, true, (55411/500000)⟩, ⟨127, false, (455717/1000000)⟩, ⟨368, true, (12257/125000)⟩, ⟨689, true, (82291/500000)⟩, ⟨679, true, (114533/1000000)⟩, ⟨236, true, (26221/200000)⟩, ⟨356, false, (439237/1000000)⟩, ⟨36, true, (2231/20000)⟩, ⟨578, true, (89951/500000)⟩, ⟨678, true, (76221/500000)⟩, ⟨568, true, (252577/1000000)⟩, ⟨468, true, (7463/40000)⟩, ⟨179, true, (48287/500000)⟩, ⟨134, false, (876047/1000000)⟩, ⟨148, true, (413931/1000000)⟩, ⟨128, true, (215921/500000)⟩, ⟨247, true, (163889/500000)⟩, ⟨568, false, (238097/500000)⟩, ⟨56, true, (307301/1000000)⟩, ⟨59, true, (191957/1000000)⟩, ⟨268, true, (55711/500000)⟩, ⟨157, true, (28229/250000)⟩, ⟨234, true, (46339/250000)⟩, ⟨279, true, (193899/1000000)⟩, ⟨178, true, (18061/125000)⟩, ⟨356, true, (41279/200000)⟩, ⟨168, true, (73903/500000)⟩, ⟨149, true, (25299/250000)⟩, ⟨358, true, (1647/15625)⟩, ⟨69, true, (85847/500000)⟩, ⟨16, true, (41067/250000)⟩, ⟨38, true, (50727/500000)⟩, ⟨245, true, (192383/500000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (266643/502000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 25, 28, 29, 31, 32, 35, 36, 37, 38, 39, 42, 43, 45, 46, 48, 50, 51, 59, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.polynomial 73, [0, 56], ⟨35, true, (358073/500000)⟩⟩, ⟨.polynomial 0, [57, 16], ⟨58, true, (188073/250000)⟩⟩, ⟨.polynomial 1, [67, 4], ⟨124, true, (749803/1000000)⟩⟩, ⟨.polynomial 74, [68, 13], ⟨249, true, (714383/1000000)⟩⟩, ⟨.polynomial 76, [17, 40, 65], ⟨13, true, (184409/500000)⟩⟩, ⟨.polynomial 78, [78, 75, 22], ⟨48, true, (14903/40000)⟩⟩, ⟨.polynomial 80, [76, 41, 15], ⟨89, true, (107319/250000)⟩⟩, ⟨.polynomial 83, [18, 72, 7], ⟨237, true, (340401/1000000)⟩⟩]
def state109 : List Endpoint := [⟨237, true, (340401/1000000)⟩, ⟨89, true, (107319/250000)⟩, ⟨48, true, (14903/40000)⟩, ⟨13, true, (184409/500000)⟩, ⟨249, true, (714383/1000000)⟩, ⟨124, true, (749803/1000000)⟩, ⟨58, true, (188073/250000)⟩, ⟨35, true, (358073/500000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 85, [52, 11, 66], ⟨247, false, (536609/1000000)⟩⟩, ⟨.polynomial 87, [75, 38, 13], ⟨259, true, (83669/200000)⟩⟩, ⟨.polynomial 88, [75, 36, 25], ⟨278, true, (5576/15625)⟩⟩, ⟨.polynomial 89, [37, 16, 20], ⟨289, true, (433343/1000000)⟩⟩, ⟨.polynomial 94, [39, 68, 14], ⟨156, true, (355869/1000000)⟩⟩, ⟨.polynomial 95, [69, 17, 23], ⟨569, true, (338979/1000000)⟩⟩, ⟨.polynomial 96, [28, 18, 69], ⟨589, true, (101087/250000)⟩⟩, ⟨.polynomial 8, [14, 85, 52, 39, 63], ⟨36, true, (27889/250000)⟩⟩]
def state110 : List Endpoint := [⟨36, true, (27889/250000)⟩, ⟨589, true, (101087/250000)⟩, ⟨569, true, (338979/1000000)⟩, ⟨156, true, (355869/1000000)⟩, ⟨289, true, (433343/1000000)⟩, ⟨278, true, (5576/15625)⟩, ⟨259, true, (83669/200000)⟩, ⟨247, false, (536609/1000000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 99, [13, 81, 84, 19, 7], ⟨126, true, (2699/15625)⟩⟩, ⟨.polynomial 12, [92, 51, 16, 86, 63], ⟨38, true, (25367/250000)⟩⟩, ⟨.polynomial 15, [80, 26, 52, 79, 30], ⟨138, true, (28179/200000)⟩⟩, ⟨.polynomial 125, [47, 39, 16, 82, 38], ⟨248, true, (83589/500000)⟩⟩, ⟨.polynomial 18, [19, 76, 92, 51, 69], ⟨357, true, (16521/100000)⟩⟩, ⟨.polynomial 21, [93, 37, 19, 77, 70], ⟨578, true, (179953/1000000)⟩⟩, ⟨.polynomial 22, [96, 55, 93, 19, 74], ⟨129, true, (21021/200000)⟩⟩, ⟨.polynomial 23, [18, 80, 94, 85, 73], ⟨139, true, (126817/1000000)⟩⟩]
def state111 : List Endpoint := [⟨139, true, (126817/1000000)⟩, ⟨129, true, (21021/200000)⟩, ⟨578, true, (179953/1000000)⟩, ⟨357, true, (16521/100000)⟩, ⟨248, true, (83589/500000)⟩, ⟨138, true, (28179/200000)⟩, ⟨38, true, (25367/250000)⟩, ⟨126, true, (2699/15625)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 120, [45, 42, 1, 54, 31], ⟨189, true, (62419/500000)⟩⟩, ⟨.polynomial 117, [49, 57, 95, 12, 48], ⟨16, true, (164883/1000000)⟩⟩, ⟨.polynomial 118, [48, 56, 15, 84, 33], ⟨478, true, (707/4000)⟩⟩, ⟨.polynomial 25, [9, 87, 25, 90, 78], ⟨358, true, (52723/500000)⟩⟩, ⟨.polynomial 121, [0, 37, 36, 13, 51], ⟨389, true, (23941/200000)⟩⟩, ⟨.polynomial 26, [25, 86, 6, 88, 71], ⟨149, true, (101213/1000000)⟩⟩, ⟨.polynomial 28, [36, 55, 85, 29, 1, 102, 78], ⟨379, true, (56479/500000)⟩⟩, ⟨.polynomial 31, [93, 101, 18, 13, 92, 29, 78], ⟨356, true, (206471/1000000)⟩⟩]
def state112 : List Endpoint := [⟨356, true, (206471/1000000)⟩, ⟨379, true, (56479/500000)⟩, ⟨149, true, (101213/1000000)⟩, ⟨389, true, (23941/200000)⟩, ⟨358, true, (52723/500000)⟩, ⟨478, true, (707/4000)⟩, ⟨16, true, (164883/1000000)⟩, ⟨189, true, (62419/500000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def kept113 : List Endpoint := [⟨356, true, (206471/1000000)⟩, ⟨379, true, (56479/500000)⟩, ⟨149, true, (101213/1000000)⟩, ⟨358, true, (52723/500000)⟩, ⟨478, true, (707/4000)⟩, ⟨16, true, (164883/1000000)⟩, ⟨189, true, (62419/500000)⟩, ⟨139, true, (126817/1000000)⟩, ⟨129, true, (21021/200000)⟩, ⟨578, true, (179953/1000000)⟩, ⟨357, true, (16521/100000)⟩, ⟨248, true, (83589/500000)⟩, ⟨138, true, (28179/200000)⟩, ⟨126, true, (2699/15625)⟩, ⟨36, true, (27889/250000)⟩, ⟨569, true, (338979/1000000)⟩, ⟨289, true, (433343/1000000)⟩, ⟨278, true, (5576/15625)⟩, ⟨259, true, (83669/200000)⟩, ⟨237, true, (340401/1000000)⟩, ⟨89, true, (107319/250000)⟩, ⟨48, true, (14903/40000)⟩, ⟨249, true, (714383/1000000)⟩, ⟨124, true, (749803/1000000)⟩, ⟨58, true, (188073/250000)⟩, ⟨35, true, (358073/500000)⟩, ⟨367, true, (14537/125000)⟩, ⟨137, true, (183953/1000000)⟩, ⟨167, true, (149953/1000000)⟩, ⟨127, true, (123443/500000)⟩, ⟨579, true, (65723/500000)⟩, ⟨378, true, (55411/500000)⟩, ⟨368, true, (12257/125000)⟩, ⟨689, true, (82291/500000)⟩, ⟨236, true, (26221/200000)⟩, ⟨678, true, (76221/500000)⟩, ⟨179, true, (48287/500000)⟩, ⟨148, true, (413931/1000000)⟩, ⟨247, true, (163889/500000)⟩, ⟨56, true, (307301/1000000)⟩, ⟨245, true, (192383/500000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨128, false, (51533105241/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (26069674076191/50200000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (15519781/31375000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked113 : references state112 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 40, 41, 43, 47, 50, 52, 54, 56, 70, 71, 72, 73, 75, 76, 77, 78, 80, 81, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 107] = some kept113 := by decide +kernel

def steps113 : List Step := [⟨.polynomial 113, [52, 23, 6, 38, 36, 11, 44], ⟨178, true, (72331/500000)⟩⟩, ⟨.polynomial 38, [64, 28, 61, 60, 39, 58, 47], ⟨467, true, (141811/1000000)⟩⟩, ⟨.polynomial 102, [25, 34, 39, 36, 13, 59, 45], ⟨346, true, (43809/250000)⟩⟩, ⟨.polynomial 39, [5, 37, 11, 0, 25, 60, 48], ⟨369, true, (6997/62500)⟩⟩, ⟨.polynomial 40, [21, 6, 56, 27, 20, 59, 46], ⟨279, true, (38819/200000)⟩⟩, ⟨.polynomial 104, [45, 41, 61, 34, 23, 60, 49], ⟨157, true, (56489/500000)⟩⟩, ⟨.polynomial 107, [45, 58, 59, 26, 73, 39, 47], ⟨67, true, (121651/1000000)⟩⟩, ⟨.polynomial 51, [21, 12, 64], ⟨13, true, (369439/1000000)⟩⟩]
def state113 : List Endpoint := [⟨13, true, (369439/1000000)⟩, ⟨67, true, (121651/1000000)⟩, ⟨157, true, (56489/500000)⟩, ⟨279, true, (38819/200000)⟩, ⟨369, true, (6997/62500)⟩, ⟨346, true, (43809/250000)⟩, ⟨467, true, (141811/1000000)⟩, ⟨178, true, (72331/500000)⟩] ++ kept113
theorem checked113 : replayWithCorners facts clauses kept113 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 52, [22, 1, 34], ⟨37, true, (349503/1000000)⟩⟩, ⟨.polynomial 109, [76, 2, 62], ⟨56, true, (307651/1000000)⟩⟩, ⟨.polynomial 110, [3, 75, 45], ⟨78, true, (367093/1000000)⟩⟩, ⟨.polynomial 126, [45, 24, 68], ⟨123, true, (396841/1000000)⟩⟩, ⟨.polynomial 61, [73, 7, 42], ⟨259, true, (418541/1000000)⟩⟩, ⟨.polynomial 65, [68, 11, 41], ⟨146, true, (96191/250000)⟩⟩, ⟨.polynomial 67, [8, 23, 13], ⟨158, true, (437593/1000000)⟩⟩, ⟨.polynomial 68, [24, 45, 67], ⟨589, true, (404399/1000000)⟩⟩]
def state114 : List Endpoint := [⟨589, true, (404399/1000000)⟩, ⟨158, true, (437593/1000000)⟩, ⟨146, true, (96191/250000)⟩, ⟨259, true, (418541/1000000)⟩, ⟨123, true, (396841/1000000)⟩, ⟨78, true, (367093/1000000)⟩, ⟨56, true, (307651/1000000)⟩, ⟨37, true, (349503/1000000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 26, 83, 7, 82, 23, 70], ⟨179, true, (24147/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [67, 74, 22, 31, 41, 20, 2], ⟨568, true, (50547/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [68, 75, 23, 32, 7, 49, 17], ⟨678, true, (152653/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [68, 72, 12, 86, 43, 1], ⟨578, true, (179981/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [68, 0, 9, 87, 68], ⟨78, false, (301757/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 2, 86, 14, 89, 40, 85], ⟨236, true, (131123/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 79, 35, 0, 17, 23, 5], ⟨679, true, (28653/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 9, 36, 86, 87, 81, 35], ⟨368, true, (98081/1000000)⟩⟩]
def state115 : List Endpoint := [⟨368, true, (98081/1000000)⟩, ⟨679, true, (28653/250000)⟩, ⟨236, true, (131123/1000000)⟩, ⟨78, false, (301757/500000)⟩, ⟨578, true, (179981/1000000)⟩, ⟨678, true, (152653/1000000)⟩, ⟨568, true, (50547/200000)⟩, ⟨179, true, (24147/250000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def kept116 : List Endpoint := [⟨368, true, (98081/1000000)⟩, ⟨679, true, (28653/250000)⟩, ⟨578, true, (179981/1000000)⟩, ⟨589, true, (404399/1000000)⟩, ⟨259, true, (418541/1000000)⟩, ⟨123, true, (396841/1000000)⟩, ⟨78, true, (367093/1000000)⟩, ⟨56, true, (307651/1000000)⟩, ⟨13, true, (369439/1000000)⟩, ⟨279, true, (38819/200000)⟩, ⟨369, true, (6997/62500)⟩, ⟨178, true, (72331/500000)⟩, ⟨356, true, (206471/1000000)⟩, ⟨478, true, (707/4000)⟩, ⟨569, true, (338979/1000000)⟩, ⟨48, true, (14903/40000)⟩, ⟨249, true, (714383/1000000)⟩, ⟨124, true, (749803/1000000)⟩, ⟨58, true, (188073/250000)⟩, ⟨35, true, (358073/500000)⟩, ⟨589, false, (43402520287/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩]
theorem retainChecked116 : references state115 [0, 1, 4, 8, 11, 12, 13, 14, 16, 19, 20, 23, 24, 28, 39, 45, 46, 47, 48, 49, 65, 66, 71, 76, 78, 79, 80, 84, 86] = some kept116 := by decide +kernel

def steps116 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [21, 11, 13, 25, 26, 24, 3], ⟨579, true, (6573/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [21, 24, 0, 3, 13, 1, 11], ⟨367, true, (7271/62500)⟩⟩]
def state116 : List Endpoint := [⟨367, true, (7271/62500)⟩, ⟨579, true, (6573/50000)⟩] ++ kept116
theorem checked116 : replayWithCorners facts clauses kept116 steps116 = some state116 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-358073/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-369439/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-14903/40000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-188073/250000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-396841/1000000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-714383/1000000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-749803/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-418541/1000000),[])]
def factor8 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-404399/1000000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-338979/1000000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-38819/200000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-28653/250000),[])]
def factor13 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-307651/1000000),[])]
def factor14 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-367093/1000000),[])]
def factor16 : Polynomial := [(1,[9]), (-1,[7]), ((-6567917/23625000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state116, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (358073/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((358073/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (369439/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((369439/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (14903/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((14903/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (188073/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((188073/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (396841/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((396841/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (714383/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((714383/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (749803/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((749803/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (418541/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((418541/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (404399/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((404399/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (338979/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((338979/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (38819/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((38819/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (28653/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((28653/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (307651/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((307651/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (367093/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((367093/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hd := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    have hp : 0 ≤ (X 1).2-(X 0).2 := by linarith only [hd]
    have hu := hb (⟨235, false, (189/251)⟩) (by decide +kernel)
    change areaVars W (areaIndex (2,3,5)) ≤ (((189/251):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,2)) at hl
    rw [← signed_areaVars_index (6,7,2) true hs (by decide) (by decide +kernel)] at hl
    have hr := hb (⟨367, true, (7271/62500)⟩) (by decide +kernel)
    change (((7271/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,3)) at hr
    rw [← signed_areaVars_index (6,7,3) false hs (by decide) (by decide +kernel)] at hr
    have hbnd : c-b ≤ (((189/251):ℚ):ℝ) := by
      norm_num [sgArea,Bracket.eval,sarea,vertices,sixConfig,nConfig] at hu ⊢
      linarith only [hu]
    have he := bc_line_difference b c (X 0) (X 1)
    have hm := mul_le_mul_of_nonneg_right hbnd hp
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hr he hm ⊢
    nlinarith only [hl,hr,he,hm]

def terminalBox : Box := [((31/251),(227499/500000)), ((31/251),(84747/200000)), ((291139/500000),(220/251)), ((6201/12500),(220/251)), ((111231/200000),(220/251)), ((131329/200000),(220/251)), ((9693/31250),(110777/200000)), ((43301/200000),(448401/1000000)), ((321371/1000000),(83581/125000)), ((30907/62500),(156699/200000)), ((211807/250000),1), ((31/251),(346829/1000000)), ((31/251),(17669/40000)), ((811131/1000000),1)]

def box0 : Box := [((31/251),(227499/500000)), ((31/251),(84747/200000)), ((115253/200000),(220/251)), ((6201/12500),(220/251)), ((528101/1000000),(220/251)), ((75481/125000),(220/251)), ((152051/500000),(110777/200000)), ((43301/200000),(29143/62500)), ((296393/1000000),(83581/125000)), ((115879/250000),(156699/200000)), ((211807/250000),1), ((31/251),(358693/1000000)), ((31/251),(450291/1000000)), ((765773/1000000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(283749/500000)⟩, ⟨1,0,false,(227499/500000)⟩, ⟨2,3,true,(6201/12500)⟩, ⟨3,10,true,(211807/250000)⟩, ⟨3,11,false,(358693/1000000)⟩, ⟨4,1,false,(84747/200000)⟩, ⟨4,2,true,(115253/200000)⟩, ⟨5,12,false,(450291/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmpmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(227499/500000)), ((31/251),(84747/200000)), ((115253/200000),(220/251)), ((6201/12500),(220/251)), ((111231/200000),(220/251)), ((131329/200000),(220/251)), ((152051/500000),(110777/200000)), ((43301/200000),(29143/62500)), ((397/1250),(83581/125000)), ((115879/250000),(156699/200000)), ((211807/250000),1), ((31/251),(358693/1000000)), ((31/251),(88769/200000)), ((811131/1000000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(97879/125000)⟩, ⟨6,5,true,(131329/200000)⟩, ⟨7,4,true,(271023/500000)⟩, ⟨8,12,false,(89137/200000)⟩, ⟨9,13,true,(811131/1000000)⟩, ⟨10,4,true,(111231/200000)⟩, ⟨10,12,false,(88769/200000)⟩, ⟨11,8,true,(397/1250)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(227499/500000)), ((31/251),(84747/200000)), ((291139/500000),(220/251)), ((6201/12500),(220/251)), ((111231/200000),(220/251)), ((131329/200000),(220/251)), ((9693/31250),(110777/200000)), ((43301/200000),(448401/1000000)), ((319693/1000000),(83581/125000)), ((30907/62500),(156699/200000)), ((211807/250000),1), ((31/251),(346829/1000000)), ((31/251),(17669/40000)), ((811131/1000000),1)]
def cutGroup2 : List Cut := [⟨12,8,true,(319693/1000000)⟩, ⟨13,7,false,(448401/1000000)⟩, ⟨14,6,true,(9693/31250)⟩, ⟨15,9,true,(245299/500000)⟩, ⟨16,9,true,(30907/62500)⟩, ⟨0,2,true,(291139/500000)⟩, ⟨3,11,false,(346829/1000000)⟩, ⟨8,12,false,(17669/40000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨12,8,true,(321371/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state116, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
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
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hkept113 := retain_endpoints hstate112 retainChecked113
  have hstate113 := replayWithCorners_sound hs hx hr hkept113 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hkept116 := retain_endpoints hstate115 retainChecked116
  have hstate116 := replayWithCorners_sound hs hx hr hkept116 checked116
  exact coordinate_bounds p hbox hs hstate116


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-3384625903/20000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-17512401770081/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-68239746891/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((8854139208387/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((17473687/393756250))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-375937157779/3137500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-74511963449/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-124479439539/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-4772378199/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-16716697059/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-162038273897/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1786150254777/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((421145265293299/12600200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,1) true) :: tb13
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((415320598819/627500000000))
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

def seeds : List Endpoint := [⟨589, false, (43049589689/63001000000)⟩, ⟨158, false, (10214329051/12600200000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (1186738277351/2008000000000)⟩, ⟨138, false, (71294257505981/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25825147441/31500500000)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10370711589/12600200000)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2073482489/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨24, false, (15903375503997/25100000000000)⟩, ⟨23, false, (42997311/125500000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨568, true, (162038273897/1000000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (20040521338751/50200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (3401106317/31500500000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨289, true, (337268846873/1000000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (4092332055749/10040000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (19771606795081/62750000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (22429397457/200000000000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (747634974539693/7875125000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (43049589689/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43049589689/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (10214329051/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((10214329051/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (10692179733/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((10692179733/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (1186738277351/2008000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((1186738277351/2008000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (71294257505981/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((71294257505981/125500000000000))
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
    cap_seed hs (3,4,9) true (25825147441/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((25825147441/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (51098676449/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((51098676449/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (10370711589/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((10370711589/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (10339416407/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((10339416407/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (2,4,5) true (415320598819/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((415320598819/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,5,6) false (12823743662527/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((12823743662527/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cap_seed hs (0,3,9) true (2073482489/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2073482489/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cap_seed hs (0,2,5) true (15806460203997/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((15806460203997/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (15903375503997/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((15903375503997/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (42997311/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((42997311/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (162038273897/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-162038273897/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (20040521338751/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-20040521338751/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (3401106317/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-3401106317/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (70202359/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-70202359/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (25898719/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-25898719/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (337268846873/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-337268846873/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (4092332055749/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-4092332055749/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (19771606795081/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-19771606795081/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,1) true (22429397457/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-22429397457/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (747634974539693/7875125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-747634974539693/7875125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 1 4 7 8 9
def clause : Clause := [[(-1,[478, 19]), (-1,[789, 14]), (1,[489, 17]), (-1,[479, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (-1,[257, 89]), (-1,[57, 289]), (1,[27, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 8 9 2 4 1 7
def clause : Clause := [[(-1,[124, 789]), (-1,[147, 289]), (1,[127, 489]), (-1,[247, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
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
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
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
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (0,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (6,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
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
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [[(1,[16, 258]), (-1,[168, 25]), (-1,[68, 125]), (-1,[18, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 7 8 0 5 1 9
def clause : Clause := [[(-1,[15, 789]), (-1,[159, 78]), (-1,[19, 578]), (1,[59, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨9,2,1,7,8⟩
def clause : Clause := [[(-1,[129, 789]), (1,[279, 189]), (-1,[289, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [[(1,[127, 189]), (-1,[128, 179]), (-1,[129, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨8,3,5,6,9⟩
def clause : Clause := [[(-1,[358, 689]), (-1,[368, 589]), (1,[389, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause]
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
    signed_clause hs C1.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C1.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,1,9,7,8) false (by decide +kernel) (by decide +kernel),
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
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    signed_clause hs C126.terms (by
      have h := p.upper_area.1
      norm_num [C126.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 40], ⟨678, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [15, 65], ⟨167, false, (55329/200000)⟩⟩, ⟨.polynomial 2, [30, 93, 86], ⟨356, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [24, 87, 81], ⟨568, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [76, 72, 55], ⟨245, true, (293969/1000000)⟩⟩, ⟨.polynomial 5, [18, 76, 51], ⟨279, false, (100899/200000)⟩⟩, ⟨.polynomial 6, [74, 69, 45], ⟨258, true, (174019/500000)⟩⟩, ⟨.polynomial 7, [100, 85, 97, 91, 28], ⟨36, true, (6491/62500)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (6491/62500)⟩, ⟨258, true, (174019/500000)⟩, ⟨279, false, (100899/200000)⟩, ⟨245, true, (293969/1000000)⟩, ⟨568, false, (100899/200000)⟩, ⟨356, false, (100899/200000)⟩, ⟨167, false, (55329/200000)⟩, ⟨678, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [105, 73, 103, 78, 22], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [82, 77, 81, 78, 24], ⟨126, true, (38697/250000)⟩⟩, ⟨.polynomial 10, [82, 76, 80, 78, 25], ⟨269, true, (68359/500000)⟩⟩, ⟨.polynomial 11, [109, 68, 104, 85, 28], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 12, [105, 68, 4, 70, 39], ⟨356, true, (23227/125000)⟩⟩, ⟨.polynomial 13, [89, 72, 87, 73, 19], ⟨234, true, (130133/1000000)⟩⟩, ⟨.polynomial 14, [72, 68, 71, 70, 11], ⟨138, true, (120261/1000000)⟩⟩, ⟨.polynomial 15, [86, 62, 85, 63, 29], ⟨479, true, (103239/1000000)⟩⟩]
def state1 : List Endpoint := [⟨479, true, (103239/1000000)⟩, ⟨138, true, (120261/1000000)⟩, ⟨234, true, (130133/1000000)⟩, ⟨356, true, (23227/125000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (68359/500000)⟩, ⟨126, true, (38697/250000)⟩, ⟨29, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [109, 56, 99, 3, 38], ⟨357, true, (20019/125000)⟩⟩, ⟨.polynomial 17, [101, 74, 99, 4, 45], ⟨568, true, (17673/100000)⟩⟩, ⟨.polynomial 18, [103, 54, 100, 59, 19], ⟨59, true, (23643/200000)⟩⟩, ⟨.polynomial 19, [102, 1, 101, 59, 41], ⟨578, true, (79249/500000)⟩⟩, ⟨.polynomial 20, [115, 67, 100, 93, 45], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 21, [113, 62, 101, 79, 26], ⟨15, true, (65963/500000)⟩⟩, ⟨.polynomial 21, [114, 63, 102, 80, 45], ⟨139, true, (118137/1000000)⟩⟩, ⟨.polynomial 22, [104, 64, 103, 65, 46], ⟨189, true, (95567/1000000)⟩⟩]
def state2 : List Endpoint := [⟨189, true, (95567/1000000)⟩, ⟨139, true, (118137/1000000)⟩, ⟨15, true, (65963/500000)⟩, ⟨129, true, (243/2500)⟩, ⟨578, true, (79249/500000)⟩, ⟨59, true, (23643/200000)⟩, ⟨568, true, (17673/100000)⟩, ⟨357, true, (20019/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [95, 56, 86, 8, 18], ⟨478, true, (4341/40000)⟩⟩, ⟨.polynomial 24, [13, 75, 107, 84, 49], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 25, [96, 67, 5, 75, 36], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 26, [83, 109, 81, 5, 12, 111, 55], ⟨168, true, (25183/200000)⟩⟩, ⟨.polynomial 27, [81, 9, 60, 121, 80, 111, 49], ⟨379, true, (96047/1000000)⟩⟩, ⟨.polynomial 28, [4, 109, 61, 118, 13, 110, 32], ⟨17, true, (47759/500000)⟩⟩, ⟨.polynomial 29, [88, 108, 74, 18, 86, 112, 50], ⟨356, true, (190817/1000000)⟩⟩, ⟨.polynomial 29, [89, 109, 75, 19, 87, 113, 28], ⟨18, true, (142403/500000)⟩⟩]
def state3 : List Endpoint := [⟨18, true, (142403/500000)⟩, ⟨356, true, (190817/1000000)⟩, ⟨17, true, (47759/500000)⟩, ⟨379, true, (96047/1000000)⟩, ⟨168, true, (25183/200000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨478, true, (4341/40000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [88, 102, 67, 18, 9, 104, 46], ⟨369, true, (99979/1000000)⟩⟩, ⟨.polynomial 31, [67, 19, 4, 106, 10, 104, 46], ⟨137, true, (127461/1000000)⟩⟩, ⟨.polynomial 32, [126, 102, 90, 130, 26, 103, 51], ⟨16, true, (7821/62500)⟩⟩, ⟨.polynomial 33, [67, 30, 80, 102, 19, 28, 45], ⟨478, true, (29621/250000)⟩⟩, ⟨.polynomial 34, [124, 21, 114, 96, 122, 92, 63], ⟨468, true, (64479/500000)⟩⟩, ⟨.polynomial 35, [121, 22, 115, 95, 119, 93, 33], ⟨13, true, (297559/1000000)⟩⟩, ⟨.polynomial 36, [33, 94, 106, 98, 110, 96, 54], ⟨456, true, (12059/62500)⟩⟩, ⟨.polynomial 37, [111, 5, 103, 99, 110, 95, 55], ⟨467, true, (32493/250000)⟩⟩]
def state4 : List Endpoint := [⟨467, true, (32493/250000)⟩, ⟨456, true, (12059/62500)⟩, ⟨13, true, (297559/1000000)⟩, ⟨468, true, (64479/500000)⟩, ⟨478, true, (29621/250000)⟩, ⟨16, true, (7821/62500)⟩, ⟨137, true, (127461/1000000)⟩, ⟨369, true, (99979/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨467, true, (32493/250000)⟩, ⟨456, true, (12059/62500)⟩, ⟨13, true, (297559/1000000)⟩, ⟨468, true, (64479/500000)⟩, ⟨478, true, (29621/250000)⟩, ⟨16, true, (7821/62500)⟩, ⟨369, true, (99979/1000000)⟩, ⟨18, true, (142403/500000)⟩, ⟨356, true, (190817/1000000)⟩, ⟨17, true, (47759/500000)⟩, ⟨379, true, (96047/1000000)⟩, ⟨168, true, (25183/200000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨189, true, (95567/1000000)⟩, ⟨139, true, (118137/1000000)⟩, ⟨15, true, (65963/500000)⟩, ⟨129, true, (243/2500)⟩, ⟨578, true, (79249/500000)⟩, ⟨357, true, (20019/125000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨138, true, (120261/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (68359/500000)⟩, ⟨126, true, (38697/250000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨36, true, (6491/62500)⟩, ⟨167, false, (55329/200000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨158, false, (10214329051/12600200000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (1186738277351/2008000000000)⟩, ⟨138, false, (71294257505981/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25825147441/31500500000)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10370711589/12600200000)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2073482489/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨24, false, (15903375503997/25100000000000)⟩, ⟨23, false, (42997311/125500000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (20040521338751/50200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨289, true, (337268846873/1000000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (19771606795081/62750000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 23, 24, 25, 28, 29, 30, 31, 32, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 77, 78, 80, 81, 82, 83, 88, 89, 90, 92, 95, 96, 98, 99, 100, 101, 102, 103, 104, 107, 108, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 122, 123, 124, 127, 128, 133, 134, 135, 136, 137, 138] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [80, 12, 61, 88, 79, 70, 33], ⟨279, true, (163577/1000000)⟩⟩, ⟨.polynomial 39, [14, 94, 96, 75, 23, 67, 58], ⟨678, true, (47159/500000)⟩⟩, ⟨.polynomial 40, [90, 64, 14, 84, 19, 2, 44], ⟨167, true, (49209/500000)⟩⟩, ⟨.polynomial 41, [15, 84, 20, 6, 88, 14, 46], ⟨689, true, (124367/1000000)⟩⟩, ⟨.polynomial 42, [92, 65, 16, 84, 21, 8, 46], ⟨178, true, (117881/1000000)⟩⟩, ⟨.polynomial 43, [105, 68, 21, 15, 7, 69, 41], ⟨79, true, (23933/200000)⟩⟩, ⟨.polynomial 44, [106, 67, 19, 0, 28, 70, 56], ⟨379, true, (97291/1000000)⟩⟩, ⟨.polynomial 45, [23, 68, 14, 71, 102, 70, 37], ⟨79, true, (63713/500000)⟩⟩]
def state5 : List Endpoint := [⟨79, true, (63713/500000)⟩, ⟨379, true, (97291/1000000)⟩, ⟨79, true, (23933/200000)⟩, ⟨178, true, (117881/1000000)⟩, ⟨689, true, (124367/1000000)⟩, ⟨167, true, (49209/500000)⟩, ⟨678, true, (47159/500000)⟩, ⟨279, true, (163577/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [111, 69, 91, 99, 104, 87, 37], ⟨27, true, (63379/500000)⟩⟩, ⟨.polynomial 47, [106, 70, 75, 100, 105, 5, 38], ⟨67, true, (48891/500000)⟩⟩, ⟨.polynomial 48, [98, 71, 80, 89, 96, 24, 42], ⟨127, true, (36111/200000)⟩⟩, ⟨.polynomial 49, [2, 107, 94], ⟨25, true, (156379/500000)⟩⟩, ⟨.polynomial 50, [38, 17, 87], ⟨13, true, (40249/125000)⟩⟩, ⟨.polynomial 51, [39, 3, 87], ⟨37, true, (147319/500000)⟩⟩, ⟨.polynomial 52, [112, 23, 84], ⟨14, true, (140759/500000)⟩⟩, ⟨.polynomial 53, [114, 107, 18], ⟨48, true, (157479/500000)⟩⟩]
def state6 : List Endpoint := [⟨48, true, (157479/500000)⟩, ⟨14, true, (140759/500000)⟩, ⟨37, true, (147319/500000)⟩, ⟨13, true, (40249/125000)⟩, ⟨25, true, (156379/500000)⟩, ⟨127, true, (36111/200000)⟩, ⟨67, true, (48891/500000)⟩, ⟨27, true, (63379/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [114, 8, 36], ⟨49, true, (64733/200000)⟩⟩, ⟨.polynomial 55, [113, 7, 83], ⟨56, true, (141891/500000)⟩⟩, ⟨.polynomial 56, [114, 68, 36], ⟨78, false, (624997/1000000)⟩⟩, ⟨.polynomial 57, [24, 111, 30], ⟨18, true, (344051/1000000)⟩⟩, ⟨.polynomial 58, [110, 104, 28], ⟨235, true, (376817/1000000)⟩⟩, ⟨.polynomial 59, [111, 45, 96], ⟨123, true, (85197/250000)⟩⟩, ⟨.polynomial 60, [109, 106, 23], ⟨245, true, (5921/15625)⟩⟩, ⟨.polynomial 61, [110, 105, 23], ⟨247, true, (78993/250000)⟩⟩]
def state7 : List Endpoint := [⟨247, true, (78993/250000)⟩, ⟨245, true, (5921/15625)⟩, ⟨123, true, (85197/250000)⟩, ⟨235, true, (376817/1000000)⟩, ⟨18, true, (344051/1000000)⟩, ⟨78, false, (624997/1000000)⟩, ⟨56, true, (141891/500000)⟩, ⟨49, true, (64733/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 62, [107, 23, 88], ⟨259, true, (349577/1000000)⟩⟩, ⟨.polynomial 63, [49, 106, 36], ⟨128, true, (373703/1000000)⟩⟩, ⟨.polynomial 64, [108, 107, 24], ⟨278, true, (140159/500000)⟩⟩, ⟨.polynomial 65, [108, 50, 23], ⟨289, true, (70817/200000)⟩⟩, ⟨.polynomial 66, [98, 28, 25], ⟨146, true, (32139/100000)⟩⟩, ⟨.polynomial 67, [99, 33, 24], ⟨148, true, (65873/200000)⟩⟩, ⟨.polynomial 68, [48, 94, 91], ⟨589, true, (172249/500000)⟩⟩, ⟨.polynomial 69, [96, 82], ⟨59, true, (139661/1000000)⟩⟩]
def state8 : List Endpoint := [⟨59, true, (139661/1000000)⟩, ⟨589, true, (172249/500000)⟩, ⟨148, true, (65873/200000)⟩, ⟨146, true, (32139/100000)⟩, ⟨289, true, (70817/200000)⟩, ⟨278, true, (140159/500000)⟩, ⟨128, true, (373703/1000000)⟩, ⟨259, true, (349577/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 70, [12, 13], ⟨17, true, (66927/500000)⟩⟩, ⟨.polynomial 71, [12, 77], ⟨234, true, (66511/500000)⟩⟩, ⟨.polynomial 72, [61, 62], ⟨168, false, (379187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [93, 118, 131, 26, 95, 81], ⟨237, false, (290591/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [94, 119, 132, 27, 95, 80], ⟨247, false, (559947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [94, 45, 19, 63, 131, 52, 104], ⟨169, true, (50569/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [95, 57, 134, 24, 132, 53, 105], ⟨179, true, (95667/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [95, 114, 44, 65, 23, 116, 9], ⟨468, true, (16147/100000)⟩⟩]
def state9 : List Endpoint := [⟨468, true, (16147/100000)⟩, ⟨179, true, (95667/1000000)⟩, ⟨169, true, (50569/500000)⟩, ⟨247, false, (559947/1000000)⟩, ⟨237, false, (290591/500000)⟩, ⟨168, false, (379187/1000000)⟩, ⟨234, true, (66511/500000)⟩, ⟨17, true, (66927/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨468, true, (16147/100000)⟩, ⟨179, true, (95667/1000000)⟩, ⟨169, true, (50569/500000)⟩, ⟨247, false, (559947/1000000)⟩, ⟨237, false, (290591/500000)⟩, ⟨168, false, (379187/1000000)⟩, ⟨234, true, (66511/500000)⟩, ⟨17, true, (66927/500000)⟩, ⟨59, true, (139661/1000000)⟩, ⟨589, true, (172249/500000)⟩, ⟨146, true, (32139/100000)⟩, ⟨289, true, (70817/200000)⟩, ⟨278, true, (140159/500000)⟩, ⟨128, true, (373703/1000000)⟩, ⟨259, true, (349577/1000000)⟩, ⟨247, true, (78993/250000)⟩, ⟨245, true, (5921/15625)⟩, ⟨123, true, (85197/250000)⟩, ⟨18, true, (344051/1000000)⟩, ⟨56, true, (141891/500000)⟩, ⟨49, true, (64733/200000)⟩, ⟨48, true, (157479/500000)⟩, ⟨14, true, (140759/500000)⟩, ⟨13, true, (40249/125000)⟩, ⟨25, true, (156379/500000)⟩, ⟨127, true, (36111/200000)⟩, ⟨67, true, (48891/500000)⟩, ⟨79, true, (63713/500000)⟩, ⟨379, true, (97291/1000000)⟩, ⟨178, true, (117881/1000000)⟩, ⟨279, true, (163577/1000000)⟩, ⟨467, true, (32493/250000)⟩, ⟨456, true, (12059/62500)⟩, ⟨16, true, (7821/62500)⟩, ⟨369, true, (99979/1000000)⟩, ⟨356, true, (190817/1000000)⟩, ⟨168, true, (25183/200000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨189, true, (95567/1000000)⟩, ⟨139, true, (118137/1000000)⟩, ⟨15, true, (65963/500000)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (120261/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (38697/250000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨36, true, (6491/62500)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨158, false, (10214329051/12600200000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (1186738277351/2008000000000)⟩, ⟨138, false, (71294257505981/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25825147441/31500500000)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10370711589/12600200000)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2073482489/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (20040521338751/50200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 27, 28, 29, 30, 32, 33, 35, 39, 40, 41, 45, 46, 48, 51, 52, 53, 54, 55, 56, 57, 61, 62, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 101, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 121, 122, 123, 124, 125, 127, 128, 129, 132, 134, 135, 136, 138, 139, 140, 141, 142, 144, 145] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [75, 88, 33, 47, 102, 38, 81], ⟨568, true, (3581/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [74, 84, 8, 105, 45, 91, 44], ⟨378, true, (19377/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [72, 81, 28, 105, 23, 87, 2], ⟨478, true, (72933/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [73, 82, 29, 106, 105, 2], ⟨578, true, (84023/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [73, 3, 104, 23, 110, 48], ⟨36, true, (52553/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [74, 4, 105, 24, 46, 23], ⟨16, true, (125391/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [75, 5, 106, 25, 82, 44], ⟨356, false, (234037/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [75, 43, 107, 1, 117, 24, 106], ⟨236, true, (123603/1000000)⟩⟩]
def state10 : List Endpoint := [⟨236, true, (123603/1000000)⟩, ⟨356, false, (234037/500000)⟩, ⟨16, true, (125391/1000000)⟩, ⟨36, true, (52553/500000)⟩, ⟨578, true, (84023/500000)⟩, ⟨478, true, (72933/500000)⟩, ⟨378, true, (19377/200000)⟩, ⟨568, true, (3581/15625)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [72, 96, 53, 0, 20, 6, 37], ⟨678, true, (15833/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [73, 97, 54, 1, 39, 37, 10], ⟨679, true, (105617/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [74, 98, 55, 2, 21, 96, 49], ⟨689, true, (13027/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [15, 98, 104, 3, 119, 34, 18], ⟨16, true, (138331/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [75, 44, 107, 109, 108, 26], ⟨269, true, (29327/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 23, 58, 110, 112, 103, 56], ⟨368, true, (23973/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [76, 97, 39, 29, 20, 105], ⟨347, true, (200097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [77, 98, 40, 30, 114, 105, 58], ⟨378, true, (102827/1000000)⟩⟩]
def state11 : List Endpoint := [⟨378, true, (102827/1000000)⟩, ⟨347, true, (200097/1000000)⟩, ⟨368, true, (23973/250000)⟩, ⟨269, true, (29327/200000)⟩, ⟨16, true, (138331/1000000)⟩, ⟨689, true, (13027/100000)⟩, ⟨679, true, (105617/1000000)⟩, ⟨678, true, (15833/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [78, 99, 41, 31, 112, 53], ⟨479, true, (108863/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [79, 100, 42, 32, 30, 69], ⟨178, false, (361993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [21, 49, 111, 115, 64, 38, 45], ⟨69, true, (71933/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [71, 48, 16, 102, 103, 99, 28], ⟨579, true, (124061/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [71, 98, 3, 17, 42, 38, 121], ⟨17, true, (31817/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [72, 99, 4, 18, 119, 34, 63], ⟨127, true, (223299/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [73, 100, 5, 19, 32, 58, 24], ⟨167, true, (33821/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [73, 0, 102, 105, 47, 131, 130], ⟨27, true, (69479/500000)⟩⟩]
def state12 : List Endpoint := [⟨27, true, (69479/500000)⟩, ⟨167, true, (33821/250000)⟩, ⟨127, true, (223299/1000000)⟩, ⟨17, true, (31817/200000)⟩, ⟨579, true, (124061/1000000)⟩, ⟨69, true, (71933/500000)⟩, ⟨178, false, (361993/1000000)⟩, ⟨479, true, (108863/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨27, true, (69479/500000)⟩, ⟨167, true, (33821/250000)⟩, ⟨127, true, (223299/1000000)⟩, ⟨17, true, (31817/200000)⟩, ⟨579, true, (124061/1000000)⟩, ⟨69, true, (71933/500000)⟩, ⟨178, false, (361993/1000000)⟩, ⟨479, true, (108863/1000000)⟩, ⟨378, true, (102827/1000000)⟩, ⟨347, true, (200097/1000000)⟩, ⟨368, true, (23973/250000)⟩, ⟨269, true, (29327/200000)⟩, ⟨16, true, (138331/1000000)⟩, ⟨689, true, (13027/100000)⟩, ⟨679, true, (105617/1000000)⟩, ⟨678, true, (15833/125000)⟩, ⟨236, true, (123603/1000000)⟩, ⟨356, false, (234037/500000)⟩, ⟨36, true, (52553/500000)⟩, ⟨578, true, (84023/500000)⟩, ⟨478, true, (72933/500000)⟩, ⟨568, true, (3581/15625)⟩, ⟨468, true, (16147/100000)⟩, ⟨179, true, (95667/1000000)⟩, ⟨237, false, (290591/500000)⟩, ⟨168, false, (379187/1000000)⟩, ⟨59, true, (139661/1000000)⟩, ⟨247, true, (78993/250000)⟩, ⟨245, true, (5921/15625)⟩, ⟨56, true, (141891/500000)⟩, ⟨67, true, (48891/500000)⟩, ⟨379, true, (97291/1000000)⟩, ⟨178, true, (117881/1000000)⟩, ⟨279, true, (163577/1000000)⟩, ⟨467, true, (32493/250000)⟩, ⟨369, true, (99979/1000000)⟩, ⟨356, true, (190817/1000000)⟩, ⟨168, true, (25183/200000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨139, true, (118137/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (120261/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (38697/250000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨158, false, (10214329051/12600200000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (1186738277351/2008000000000)⟩, ⟨138, false, (71294257505981/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25825147441/31500500000)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10370711589/12600200000)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2073482489/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (20040521338751/50200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 28, 29, 32, 39, 40, 43, 50, 52, 53, 54, 55, 58, 59, 60, 61, 62, 64, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 112, 113, 114, 115, 116, 117, 118, 119, 121, 123, 124, 125, 127, 128, 129, 131, 132, 133, 134] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [45, 75, 4, 19, 84, 42, 40], ⟨137, true, (11161/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [46, 76, 5, 20, 37, 11, 36], ⟨367, true, (13727/125000)⟩⟩, ⟨.polynomial 73, [0, 78], ⟨35, true, (354833/500000)⟩⟩, ⟨.polynomial 0, [79, 18], ⟨58, true, (363257/500000)⟩⟩, ⟨.polynomial 1, [92, 5], ⟨124, true, (367567/500000)⟩⟩, ⟨.polynomial 74, [93, 19], ⟨249, true, (705467/1000000)⟩⟩, ⟨.polynomial 75, [6, 101, 95], ⟨25, true, (162479/500000)⟩⟩, ⟨.polynomial 76, [25, 19, 90], ⟨13, true, (336437/1000000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (336437/1000000)⟩, ⟨25, true, (162479/500000)⟩, ⟨249, true, (705467/1000000)⟩, ⟨124, true, (367567/500000)⟩, ⟨58, true, (363257/500000)⟩, ⟨35, true, (354833/500000)⟩, ⟨367, true, (13727/125000)⟩, ⟨137, true, (11161/62500)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 77, [104, 11, 88], ⟨14, true, (69017/200000)⟩⟩, ⟨.polynomial 78, [106, 102, 31], ⟨48, true, (34747/100000)⟩⟩, ⟨.polynomial 79, [22, 103, 47], ⟨18, true, (178623/500000)⟩⟩, ⟨.polynomial 80, [41, 104, 26], ⟨78, true, (158723/500000)⟩⟩, ⟨.polynomial 81, [105, 17, 25], ⟨89, true, (11473/31250)⟩⟩, ⟨.polynomial 82, [29, 103, 49], ⟨235, true, (20371/50000)⟩⟩, ⟨.polynomial 83, [30, 58, 97], ⟨123, true, (371391/1000000)⟩⟩, ⟨.polynomial 84, [31, 103, 13], ⟨237, true, (326419/1000000)⟩⟩]
def state14 : List Endpoint := [⟨237, true, (326419/1000000)⟩, ⟨123, true, (371391/1000000)⟩, ⟨235, true, (20371/50000)⟩, ⟨89, true, (11473/31250)⟩, ⟨78, true, (158723/500000)⟩, ⟨18, true, (178623/500000)⟩, ⟨48, true, (34747/100000)⟩, ⟨14, true, (69017/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 85, [32, 27, 51], ⟨239, true, (370217/1000000)⟩⟩, ⟨.polynomial 86, [106, 19, 96], ⟨125, true, (409299/1000000)⟩⟩, ⟨.polynomial 6, [108, 105, 39], ⟨258, true, (25949/62500)⟩⟩, ⟨.polynomial 87, [108, 52, 23], ⟨259, true, (190319/500000)⟩⟩, ⟨.polynomial 88, [108, 107, 35], ⟨278, true, (39083/125000)⟩⟩, ⟨.polynomial 89, [108, 32, 34], ⟨289, true, (73981/200000)⟩⟩, ⟨.polynomial 90, [31, 53, 29], ⟨349, true, (406251/1000000)⟩⟩, ⟨.polynomial 91, [103, 57, 24], ⟨146, true, (22391/62500)⟩⟩]
def state15 : List Endpoint := [⟨146, true, (22391/62500)⟩, ⟨349, true, (406251/1000000)⟩, ⟨289, true, (73981/200000)⟩, ⟨278, true, (39083/125000)⟩, ⟨259, true, (190319/500000)⟩, ⟨258, true, (25949/62500)⟩, ⟨125, true, (409299/1000000)⟩, ⟨239, true, (370217/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 92, [104, 44, 56], ⟨148, true, (356747/1000000)⟩⟩, ⟨.polynomial 93, [45, 32, 100], ⟨489, true, (347729/1000000)⟩⟩, ⟨.polynomial 94, [105, 102, 27], ⟨156, true, (80321/250000)⟩⟩, ⟨.polynomial 95, [103, 31, 41], ⟨569, true, (161339/500000)⟩⟩, ⟨.polynomial 96, [47, 32, 103], ⟨589, true, (385107/1000000)⟩⟩, ⟨.polynomial 97, [130, 25, 22, 72, 102], ⟨28, true, (113123/1000000)⟩⟩, ⟨.polynomial 98, [27, 124, 22, 56, 101], ⟨15, true, (137319/1000000)⟩⟩, ⟨.polynomial 7, [28, 124, 74, 60, 97], ⟨36, true, (106769/1000000)⟩⟩]
def state16 : List Endpoint := [⟨36, true, (106769/1000000)⟩, ⟨15, true, (137319/1000000)⟩, ⟨28, true, (113123/1000000)⟩, ⟨589, true, (385107/1000000)⟩, ⟨569, true, (161339/500000)⟩, ⟨156, true, (80321/250000)⟩, ⟨489, true, (347729/1000000)⟩, ⟨148, true, (356747/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 8, [132, 73, 131, 26, 91], ⟨29, true, (105793/1000000)⟩⟩, ⟨.polynomial 9, [28, 123, 124, 15, 93], ⟨126, true, (80403/500000)⟩⟩, ⟨.polynomial 10, [125, 14, 28, 124, 94], ⟨269, true, (15261/100000)⟩⟩, ⟨.polynomial 11, [136, 74, 32, 127, 97], ⟨38, true, (49859/500000)⟩⟩, ⟨.polynomial 13, [21, 121, 128, 122, 87], ⟨234, true, (145259/1000000)⟩⟩, ⟨.polynomial 99, [129, 14, 20, 122, 100], ⟨389, true, (109413/1000000)⟩⟩, ⟨.polynomial 14, [122, 48, 77, 121, 55], ⟨138, true, (134013/1000000)⟩⟩, ⟨.polynomial 100, [2, 13, 33, 124, 92], ⟨248, true, (141637/1000000)⟩⟩]
def state17 : List Endpoint := [⟨248, true, (141637/1000000)⟩, ⟨138, true, (134013/1000000)⟩, ⟨389, true, (109413/1000000)⟩, ⟨234, true, (145259/1000000)⟩, ⟨38, true, (49859/500000)⟩, ⟨269, true, (15261/100000)⟩, ⟨126, true, (80403/500000)⟩, ⟨29, true, (105793/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨248, true, (141637/1000000)⟩, ⟨138, true, (134013/1000000)⟩, ⟨389, true, (109413/1000000)⟩, ⟨38, true, (49859/500000)⟩, ⟨269, true, (15261/100000)⟩, ⟨126, true, (80403/500000)⟩, ⟨29, true, (105793/1000000)⟩, ⟨36, true, (106769/1000000)⟩, ⟨15, true, (137319/1000000)⟩, ⟨28, true, (113123/1000000)⟩, ⟨589, true, (385107/1000000)⟩, ⟨569, true, (161339/500000)⟩, ⟨156, true, (80321/250000)⟩, ⟨489, true, (347729/1000000)⟩, ⟨148, true, (356747/1000000)⟩, ⟨146, true, (22391/62500)⟩, ⟨289, true, (73981/200000)⟩, ⟨278, true, (39083/125000)⟩, ⟨259, true, (190319/500000)⟩, ⟨258, true, (25949/62500)⟩, ⟨125, true, (409299/1000000)⟩, ⟨237, true, (326419/1000000)⟩, ⟨235, true, (20371/50000)⟩, ⟨89, true, (11473/31250)⟩, ⟨78, true, (158723/500000)⟩, ⟨18, true, (178623/500000)⟩, ⟨48, true, (34747/100000)⟩, ⟨14, true, (69017/200000)⟩, ⟨13, true, (336437/1000000)⟩, ⟨25, true, (162479/500000)⟩, ⟨249, true, (705467/1000000)⟩, ⟨124, true, (367567/500000)⟩, ⟨58, true, (363257/500000)⟩, ⟨35, true, (354833/500000)⟩, ⟨367, true, (13727/125000)⟩, ⟨137, true, (11161/62500)⟩, ⟨167, true, (33821/250000)⟩, ⟨127, true, (223299/1000000)⟩, ⟨17, true, (31817/200000)⟩, ⟨579, true, (124061/1000000)⟩, ⟨69, true, (71933/500000)⟩, ⟨178, false, (361993/1000000)⟩, ⟨378, true, (102827/1000000)⟩, ⟨368, true, (23973/250000)⟩, ⟨678, true, (15833/125000)⟩, ⟨236, true, (123603/1000000)⟩, ⟨568, true, (3581/15625)⟩, ⟨179, true, (95667/1000000)⟩, ⟨237, false, (290591/500000)⟩, ⟨168, false, (379187/1000000)⟩, ⟨247, true, (78993/250000)⟩, ⟨245, true, (5921/15625)⟩, ⟨56, true, (141891/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨158, false, (10214329051/12600200000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (1186738277351/2008000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25825147441/31500500000)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10370711589/12600200000)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2073482489/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (20040521338751/50200000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 48, 50, 55, 56, 61, 63, 64, 65, 67, 68, 69, 78, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 133, 134, 135, 137, 138, 139, 140, 141] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 15, [50, 53, 30, 87, 67], ⟨479, true, (344/3125)⟩⟩, ⟨.polynomial 18, [9, 11, 33, 86, 56], ⟨59, true, (74291/500000)⟩⟩, ⟨.polynomial 19, [103, 48, 34, 86, 77], ⟨578, true, (34793/200000)⟩⟩, ⟨.polynomial 20, [107, 56, 103, 34, 81], ⟨129, true, (102863/1000000)⟩⟩, ⟨.polynomial 21, [32, 89, 104, 95, 63], ⟨15, true, (28193/200000)⟩⟩, ⟨.polynomial 21, [33, 90, 105, 96, 81], ⟨139, true, (12623/100000)⟩⟩, ⟨.polynomial 22, [31, 91, 106, 92, 82], ⟨189, true, (106593/1000000)⟩⟩, ⟨.polynomial 24, [10, 96, 39, 99, 84], ⟨358, true, (51023/500000)⟩⟩]
def state18 : List Endpoint := [⟨358, true, (51023/500000)⟩, ⟨189, true, (106593/1000000)⟩, ⟨139, true, (12623/100000)⟩, ⟨15, true, (28193/200000)⟩, ⟨129, true, (102863/1000000)⟩, ⟨578, true, (34793/200000)⟩, ⟨59, true, (74291/500000)⟩, ⟨479, true, (344/3125)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 25, [38, 93, 4, 96, 71], ⟨149, true, (19967/200000)⟩⟩, ⟨.polynomial 26, [99, 41, 52, 4, 10, 61, 90], ⟨168, true, (135897/1000000)⟩⟩, ⟨.polynomial 27, [52, 8, 93, 43, 12, 111, 84], ⟨379, true, (104339/1000000)⟩⟩, ⟨.polynomial 29, [102, 110, 23, 14, 101, 43, 84], ⟨356, true, (40273/200000)⟩⟩, ⟨.polynomial 101, [95, 43, 5, 62, 59, 12, 78], ⟨178, true, (65943/500000)⟩⟩, ⟨.polynomial 102, [3, 42, 112, 33, 38, 109, 77], ⟨16, true, (35067/250000)⟩⟩, ⟨.polynomial 33, [97, 65, 27, 109, 13, 33, 77], ⟨478, true, (75223/500000)⟩⟩, ⟨.polynomial 35, [67, 16, 114, 106, 47, 105, 95], ⟨568, true, (11941/50000)⟩⟩]
def state19 : List Endpoint := [⟨568, true, (11941/50000)⟩, ⟨478, true, (75223/500000)⟩, ⟨16, true, (35067/250000)⟩, ⟨178, true, (65943/500000)⟩, ⟨356, true, (40273/200000)⟩, ⟨379, true, (104339/1000000)⟩, ⟨168, true, (135897/1000000)⟩, ⟨149, true, (19967/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 36, [67, 106, 112, 109, 113, 107, 85], ⟨456, true, (102459/500000)⟩⟩, ⟨.polynomial 37, [114, 52, 111, 110, 67, 107, 86], ⟨467, true, (28477/200000)⟩⟩, ⟨.polynomial 103, [49, 61, 32, 63, 18, 108, 80], ⟨346, true, (157519/1000000)⟩⟩, ⟨.polynomial 104, [10, 64, 15, 0, 49, 109, 86], ⟨369, true, (107417/1000000)⟩⟩, ⟨.polynomial 38, [37, 11, 103, 51, 36, 107, 78], ⟨279, true, (35587/200000)⟩⟩, ⟨.polynomial 105, [113, 26, 21, 111, 119, 36, 70], ⟨234, true, (40511/250000)⟩⟩, ⟨.polynomial 106, [73, 69, 110, 59, 40, 109, 88], ⟨157, true, (105441/1000000)⟩⟩, ⟨.polynomial 107, [129, 7, 45, 122, 52, 66, 104], ⟨268, true, (2603/25000)⟩⟩]
def state20 : List Endpoint := [⟨268, true, (2603/25000)⟩, ⟨157, true, (105441/1000000)⟩, ⟨234, true, (40511/250000)⟩, ⟨279, true, (35587/200000)⟩, ⟨369, true, (107417/1000000)⟩, ⟨346, true, (157519/1000000)⟩, ⟨467, true, (28477/200000)⟩, ⟨456, true, (102459/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 108, [16, 64, 56, 4, 27, 35, 105], ⟨689, true, (4453/31250)⟩⟩, ⟨.polynomial 109, [20, 108, 110, 49, 125, 22, 66], ⟨59, true, (5077/31250)⟩⟩, ⟨.polynomial 43, [59, 73, 21, 15, 54, 65, 86], ⟨79, true, (70929/500000)⟩⟩, ⟨.polynomial 44, [60, 110, 19, 0, 30, 66, 101], ⟨379, true, (13241/125000)⟩⟩, ⟨.polynomial 45, [23, 111, 53, 67, 60, 75, 83], ⟨79, true, (78291/500000)⟩⟩, ⟨.polynomial 46, [58, 112, 124, 52, 130, 45, 83], ⟨27, true, (144539/1000000)⟩⟩, ⟨.polynomial 47, [82, 113, 114, 53, 131, 5, 84], ⟨67, true, (6749/62500)⟩⟩, ⟨.polynomial 49, [1, 132, 126], ⟨25, true, (330539/1000000)⟩⟩]
def state21 : List Endpoint := [⟨25, true, (330539/1000000)⟩, ⟨67, true, (6749/62500)⟩, ⟨27, true, (144539/1000000)⟩, ⟨79, true, (78291/500000)⟩, ⟨379, true, (13241/125000)⟩, ⟨79, true, (70929/500000)⟩, ⟨59, true, (5077/31250)⟩, ⟨689, true, (4453/31250)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨25, true, (330539/1000000)⟩, ⟨67, true, (6749/62500)⟩, ⟨27, true, (144539/1000000)⟩, ⟨79, true, (78291/500000)⟩, ⟨379, true, (13241/125000)⟩, ⟨59, true, (5077/31250)⟩, ⟨689, true, (4453/31250)⟩, ⟨268, true, (2603/25000)⟩, ⟨157, true, (105441/1000000)⟩, ⟨234, true, (40511/250000)⟩, ⟨279, true, (35587/200000)⟩, ⟨369, true, (107417/1000000)⟩, ⟨467, true, (28477/200000)⟩, ⟨456, true, (102459/500000)⟩, ⟨478, true, (75223/500000)⟩, ⟨16, true, (35067/250000)⟩, ⟨178, true, (65943/500000)⟩, ⟨356, true, (40273/200000)⟩, ⟨168, true, (135897/1000000)⟩, ⟨149, true, (19967/200000)⟩, ⟨358, true, (51023/500000)⟩, ⟨189, true, (106593/1000000)⟩, ⟨139, true, (12623/100000)⟩, ⟨129, true, (102863/1000000)⟩, ⟨578, true, (34793/200000)⟩, ⟨248, true, (141637/1000000)⟩, ⟨138, true, (134013/1000000)⟩, ⟨389, true, (109413/1000000)⟩, ⟨38, true, (49859/500000)⟩, ⟨269, true, (15261/100000)⟩, ⟨126, true, (80403/500000)⟩, ⟨29, true, (105793/1000000)⟩, ⟨36, true, (106769/1000000)⟩, ⟨28, true, (113123/1000000)⟩, ⟨237, true, (326419/1000000)⟩, ⟨48, true, (34747/100000)⟩, ⟨14, true, (69017/200000)⟩, ⟨249, true, (705467/1000000)⟩, ⟨124, true, (367567/500000)⟩, ⟨58, true, (363257/500000)⟩, ⟨35, true, (354833/500000)⟩, ⟨367, true, (13727/125000)⟩, ⟨167, true, (33821/250000)⟩, ⟨127, true, (223299/1000000)⟩, ⟨17, true, (31817/200000)⟩, ⟨579, true, (124061/1000000)⟩, ⟨69, true, (71933/500000)⟩, ⟨378, true, (102827/1000000)⟩, ⟨678, true, (15833/125000)⟩, ⟨236, true, (123603/1000000)⟩, ⟨237, false, (290591/500000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨158, false, (10214329051/12600200000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (25825147441/31500500000)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10370711589/12600200000)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2073482489/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 41, 53, 58, 59, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 74, 76, 77, 80, 86, 87, 88, 89, 90, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 50, [32, 15, 84], ⟨13, true, (340037/1000000)⟩⟩, ⟨.polynomial 51, [33, 2, 42], ⟨37, true, (324569/1000000)⟩⟩, ⟨.polynomial 110, [34, 48, 13], ⟨39, true, (89513/250000)⟩⟩, ⟨.polynomial 55, [98, 4, 82], ⟨56, true, (9187/31250)⟩⟩, ⟨.polynomial 57, [19, 97, 22], ⟨18, true, (73833/200000)⟩⟩, ⟨.polynomial 111, [6, 98, 53], ⟨78, true, (10239/31250)⟩⟩, ⟨.polynomial 58, [55, 96, 23], ⟨235, true, (26123/62500)⟩⟩, ⟨.polynomial 60, [98, 97, 20], ⟨245, true, (195459/500000)⟩⟩]
def state22 : List Endpoint := [⟨245, true, (195459/500000)⟩, ⟨235, true, (26123/62500)⟩, ⟨78, true, (10239/31250)⟩, ⟨18, true, (73833/200000)⟩, ⟨56, true, (9187/31250)⟩, ⟨39, true, (89513/250000)⟩, ⟨37, true, (324569/1000000)⟩, ⟨13, true, (340037/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 61, [99, 96, 20], ⟨247, true, (65677/200000)⟩⟩, ⟨.polynomial 112, [98, 52, 17], ⟨125, true, (21087/50000)⟩⟩, ⟨.polynomial 62, [99, 20, 55], ⟨259, true, (98749/250000)⟩⟩, ⟨.polynomial 63, [41, 18, 29], ⟨128, true, (400823/1000000)⟩⟩, ⟨.polynomial 64, [100, 19, 60], ⟨278, true, (40473/125000)⟩⟩, ⟨.polynomial 65, [20, 42, 19], ⟨289, true, (199613/500000)⟩⟩, ⟨.polynomial 66, [95, 26, 56], ⟨146, true, (370669/1000000)⟩⟩, ⟨.polynomial 67, [96, 29, 31], ⟨148, true, (93833/250000)⟩⟩]
def state23 : List Endpoint := [⟨148, true, (93833/250000)⟩, ⟨146, true, (370669/1000000)⟩, ⟨289, true, (199613/500000)⟩, ⟨278, true, (40473/125000)⟩, ⟨128, true, (400823/1000000)⟩, ⟨259, true, (98749/250000)⟩, ⟨125, true, (21087/50000)⟩, ⟨247, true, (65677/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 113, [24, 40, 32], ⟨158, true, (102823/250000)⟩⟩, ⟨.polynomial 68, [41, 62, 95], ⟨589, true, (195513/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [95, 107, 113, 20, 51, 87], ⟨78, false, (600907/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [96, 108, 114, 21, 59, 12], ⟨357, true, (166529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [96, 37, 16, 52, 114, 42, 100], ⟨169, true, (20829/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [97, 1, 116, 19, 115, 43, 101], ⟨179, true, (3861/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [97, 106, 37, 54, 57, 108, 6], ⟨468, true, (174531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [98, 107, 38, 55, 62, 43, 6], ⟨568, true, (60017/250000)⟩⟩]
def state24 : List Endpoint := [⟨568, true, (60017/250000)⟩, ⟨468, true, (174531/1000000)⟩, ⟨179, true, (3861/40000)⟩, ⟨169, true, (20829/200000)⟩, ⟨357, true, (166529/1000000)⟩, ⟨78, false, (600907/1000000)⟩, ⟨589, true, (195513/500000)⟩, ⟨158, true, (102823/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [99, 108, 39, 56, 18, 71, 40], ⟨678, true, (139207/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [95, 104, 26, 120, 64, 1], ⟨578, true, (87973/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [95, 2, 119, 22, 66, 54], ⟨36, true, (21749/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [96, 3, 120, 23, 103, 47], ⟨356, false, (455283/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [97, 4, 121, 24, 96, 11], ⟨168, false, (188447/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 4, 122, 30, 129, 63, 121], ⟨236, true, (1033/8000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [94, 114, 60, 0, 17, 77, 46], ⟨678, true, (139647/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [95, 115, 61, 1, 41, 35, 9], ⟨679, true, (110287/1000000)⟩⟩]
def state25 : List Endpoint := [⟨679, true, (110287/1000000)⟩, ⟨678, true, (139647/1000000)⟩, ⟨236, true, (1033/8000)⟩, ⟨168, false, (188447/500000)⟩, ⟨356, false, (455283/1000000)⟩, ⟨36, true, (21749/200000)⟩, ⟨578, true, (87973/500000)⟩, ⟨678, true, (139207/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [96, 116, 62, 2, 18, 59, 53], ⟨689, true, (29703/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [83, 74, 121, 3, 131, 32, 77], ⟨16, true, (147213/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,9, true⟩, [84, 75, 122, 4, 65, 31, 37], ⟨69, true, (157443/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [98, 48, 125, 126, 73, 25], ⟨126, true, (81277/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [99, 49, 126, 127, 73, 25], ⟨269, true, (38657/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [99, 22, 1, 128, 129, 123, 63], ⟨368, true, (97351/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [100, 119, 81, 29, 99, 61], ⟨279, false, (416571/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [101, 120, 82, 30, 48, 126], ⟨347, true, (210483/1000000)⟩⟩]
def state26 : List Endpoint := [⟨347, true, (210483/1000000)⟩, ⟨279, false, (416571/1000000)⟩, ⟨368, true, (97351/1000000)⟩, ⟨269, true, (38657/250000)⟩, ⟨126, true, (81277/500000)⟩, ⟨69, true, (157443/1000000)⟩, ⟨16, true, (147213/1000000)⟩, ⟨689, true, (29703/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨347, true, (210483/1000000)⟩, ⟨279, false, (416571/1000000)⟩, ⟨368, true, (97351/1000000)⟩, ⟨269, true, (38657/250000)⟩, ⟨69, true, (157443/1000000)⟩, ⟨16, true, (147213/1000000)⟩, ⟨689, true, (29703/200000)⟩, ⟨679, true, (110287/1000000)⟩, ⟨678, true, (139647/1000000)⟩, ⟨236, true, (1033/8000)⟩, ⟨168, false, (188447/500000)⟩, ⟨356, false, (455283/1000000)⟩, ⟨36, true, (21749/200000)⟩, ⟨578, true, (87973/500000)⟩, ⟨568, true, (60017/250000)⟩, ⟨468, true, (174531/1000000)⟩, ⟨179, true, (3861/40000)⟩, ⟨169, true, (20829/200000)⟩, ⟨589, true, (195513/500000)⟩, ⟨148, true, (93833/250000)⟩, ⟨146, true, (370669/1000000)⟩, ⟨128, true, (400823/1000000)⟩, ⟨247, true, (65677/200000)⟩, ⟨245, true, (195459/500000)⟩, ⟨18, true, (73833/200000)⟩, ⟨56, true, (9187/31250)⟩, ⟨25, true, (330539/1000000)⟩, ⟨67, true, (6749/62500)⟩, ⟨79, true, (78291/500000)⟩, ⟨379, true, (13241/125000)⟩, ⟨59, true, (5077/31250)⟩, ⟨268, true, (2603/25000)⟩, ⟨157, true, (105441/1000000)⟩, ⟨234, true, (40511/250000)⟩, ⟨279, true, (35587/200000)⟩, ⟨369, true, (107417/1000000)⟩, ⟨467, true, (28477/200000)⟩, ⟨178, true, (65943/500000)⟩, ⟨356, true, (40273/200000)⟩, ⟨168, true, (135897/1000000)⟩, ⟨149, true, (19967/200000)⟩, ⟨358, true, (51023/500000)⟩, ⟨139, true, (12623/100000)⟩, ⟨129, true, (102863/1000000)⟩, ⟨248, true, (141637/1000000)⟩, ⟨138, true, (134013/1000000)⟩, ⟨38, true, (49859/500000)⟩, ⟨14, true, (69017/200000)⟩, ⟨249, true, (705467/1000000)⟩, ⟨124, true, (367567/500000)⟩, ⟨127, true, (223299/1000000)⟩, ⟨237, false, (290591/500000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨158, false, (10214329051/12600200000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (25825147441/31500500000)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10370711589/12600200000)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2073482489/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 24, 25, 28, 31, 32, 35, 36, 40, 41, 43, 44, 45, 47, 48, 49, 50, 51, 52, 56, 57, 58, 59, 60, 62, 63, 65, 66, 68, 76, 77, 78, 83, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [63, 82, 50, 22, 93, 87, 45], ⟨378, true, (21673/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [64, 83, 51, 23, 45, 20], ⟨478, true, (155649/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [65, 84, 52, 24, 50, 42], ⟨479, true, (112257/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [66, 85, 53, 25, 24, 59], ⟨178, false, (348451/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [60, 41, 2, 86, 87, 85, 22], ⟨579, true, (8113/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [60, 84, 2, 3, 52, 29, 100], ⟨17, true, (173201/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [61, 85, 3, 4, 55, 27, 49], ⟨127, true, (238751/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [62, 86, 4, 5, 27, 46, 24], ⟨167, true, (145907/1000000)⟩⟩]
def state27 : List Endpoint := [⟨167, true, (145907/1000000)⟩, ⟨127, true, (238751/1000000)⟩, ⟨17, true, (173201/1000000)⟩, ⟨579, true, (8113/62500)⟩, ⟨178, false, (348451/1000000)⟩, ⟨479, true, (112257/1000000)⟩, ⟨478, true, (155649/1000000)⟩, ⟨378, true, (21673/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [62, 0, 88, 40, 34, 107, 106], ⟨27, true, (146577/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [61, 88, 4, 22, 95, 54, 51], ⟨137, true, (9333/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [62, 89, 5, 23, 48, 12, 45], ⟨367, true, (114099/1000000)⟩⟩, ⟨.polynomial 73, [0, 91], ⟨35, true, (713949/1000000)⟩⟩, ⟨.polynomial 0, [92, 20], ⟨58, true, (739497/1000000)⟩⟩, ⟨.polynomial 1, [102, 5], ⟨124, true, (745757/1000000)⟩⟩, ⟨.polynomial 74, [103, 21], ⟨249, true, (710137/1000000)⟩⟩, ⟨.polynomial 75, [6, 111, 105], ⟨25, true, (332577/1000000)⟩⟩]
def state28 : List Endpoint := [⟨25, true, (332577/1000000)⟩, ⟨249, true, (710137/1000000)⟩, ⟨124, true, (745757/1000000)⟩, ⟨58, true, (739497/1000000)⟩, ⟨35, true, (713949/1000000)⟩, ⟨367, true, (114099/1000000)⟩, ⟨137, true, (9333/50000)⟩, ⟨27, true, (146577/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 76, [28, 21, 101], ⟨13, true, (174479/500000)⟩⟩, ⟨.polynomial 78, [114, 111, 32], ⟨48, true, (360531/1000000)⟩⟩, ⟨.polynomial 79, [23, 112, 57], ⟨18, true, (37611/100000)⟩⟩, ⟨.polynomial 80, [46, 113, 27], ⟨78, true, (340631/1000000)⟩⟩, ⟨.polynomial 81, [114, 24, 26], ⟨89, true, (199479/500000)⟩⟩, ⟨.polynomial 82, [30, 112, 59], ⟨235, true, (42349/100000)⟩⟩, ⟨.polynomial 84, [31, 111, 11], ⟨237, true, (10507/31250)⟩⟩, ⟨.polynomial 85, [32, 26, 58], ⟨239, true, (39117/100000)⟩⟩]
def state29 : List Endpoint := [⟨239, true, (39117/100000)⟩, ⟨237, true, (10507/31250)⟩, ⟨235, true, (42349/100000)⟩, ⟨89, true, (199479/500000)⟩, ⟨78, true, (340631/1000000)⟩, ⟨18, true, (37611/100000)⟩, ⟨48, true, (360531/1000000)⟩, ⟨13, true, (174479/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 114, [87, 17, 106], ⟨247, false, (68093/125000)⟩⟩, ⟨.polynomial 86, [115, 18, 57], ⟨125, true, (54649/125000)⟩⟩, ⟨.polynomial 87, [116, 60, 21], ⟨259, true, (400743/1000000)⟩⟩, ⟨.polynomial 88, [116, 58, 35], ⟨278, true, (336767/1000000)⟩⟩, ⟨.polynomial 89, [59, 31, 34], ⟨289, true, (407263/1000000)⟩⟩, ⟨.polynomial 90, [29, 58, 26], ⟨349, true, (107167/250000)⟩⟩, ⟨.polynomial 91, [112, 66, 22], ⟨146, true, (95323/250000)⟩⟩, ⟨.polynomial 92, [113, 29, 68], ⟨148, true, (76107/200000)⟩⟩]
def state30 : List Endpoint := [⟨148, true, (76107/200000)⟩, ⟨146, true, (95323/250000)⟩, ⟨349, true, (107167/250000)⟩, ⟨289, true, (407263/1000000)⟩, ⟨278, true, (336767/1000000)⟩, ⟨259, true, (400743/1000000)⟩, ⟨125, true, (54649/125000)⟩, ⟨247, false, (68093/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨148, true, (76107/200000)⟩, ⟨146, true, (95323/250000)⟩, ⟨349, true, (107167/250000)⟩, ⟨289, true, (407263/1000000)⟩, ⟨278, true, (336767/1000000)⟩, ⟨259, true, (400743/1000000)⟩, ⟨125, true, (54649/125000)⟩, ⟨247, false, (68093/125000)⟩, ⟨239, true, (39117/100000)⟩, ⟨237, true, (10507/31250)⟩, ⟨235, true, (42349/100000)⟩, ⟨89, true, (199479/500000)⟩, ⟨78, true, (340631/1000000)⟩, ⟨18, true, (37611/100000)⟩, ⟨48, true, (360531/1000000)⟩, ⟨13, true, (174479/500000)⟩, ⟨25, true, (332577/1000000)⟩, ⟨249, true, (710137/1000000)⟩, ⟨124, true, (745757/1000000)⟩, ⟨58, true, (739497/1000000)⟩, ⟨35, true, (713949/1000000)⟩, ⟨367, true, (114099/1000000)⟩, ⟨137, true, (9333/50000)⟩, ⟨167, true, (145907/1000000)⟩, ⟨127, true, (238751/1000000)⟩, ⟨17, true, (173201/1000000)⟩, ⟨579, true, (8113/62500)⟩, ⟨178, false, (348451/1000000)⟩, ⟨479, true, (112257/1000000)⟩, ⟨478, true, (155649/1000000)⟩, ⟨378, true, (21673/200000)⟩, ⟨279, false, (416571/1000000)⟩, ⟨368, true, (97351/1000000)⟩, ⟨69, true, (157443/1000000)⟩, ⟨679, true, (110287/1000000)⟩, ⟨678, true, (139647/1000000)⟩, ⟨236, true, (1033/8000)⟩, ⟨168, false, (188447/500000)⟩, ⟨356, false, (455283/1000000)⟩, ⟨568, true, (60017/250000)⟩, ⟨179, true, (3861/40000)⟩, ⟨247, true, (65677/200000)⟩, ⟨245, true, (195459/500000)⟩, ⟨56, true, (9187/31250)⟩, ⟨79, true, (78291/500000)⟩, ⟨59, true, (5077/31250)⟩, ⟨157, true, (105441/1000000)⟩, ⟨234, true, (40511/250000)⟩, ⟨149, true, (19967/200000)⟩, ⟨358, true, (51023/500000)⟩, ⟨129, true, (102863/1000000)⟩, ⟨38, true, (49859/500000)⟩, ⟨237, false, (290591/500000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨158, false, (10214329051/12600200000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (25825147441/31500500000)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10370711589/12600200000)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2073482489/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 36, 39, 40, 41, 42, 43, 46, 48, 54, 55, 57, 60, 62, 64, 65, 72, 73, 75, 78, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 93, [29, 28, 79], ⟨489, true, (180453/500000)⟩⟩, ⟨.polynomial 94, [47, 81, 24], ⟨156, true, (86087/250000)⟩⟩, ⟨.polynomial 95, [82, 28, 36], ⟨569, true, (66619/200000)⟩⟩, ⟨.polynomial 97, [103, 22, 19, 54, 80], ⟨28, true, (116301/1000000)⟩⟩, ⟨.polynomial 98, [24, 99, 19, 49, 79], ⟨15, true, (149599/1000000)⟩⟩, ⟨.polynomial 7, [25, 99, 56, 48, 75], ⟨36, true, (109199/1000000)⟩⟩, ⟨.polynomial 8, [105, 56, 104, 23, 69], ⟨29, true, (108091/1000000)⟩⟩, ⟨.polynomial 10, [99, 12, 24, 98, 71], ⟨269, true, (156091/1000000)⟩⟩]
def state31 : List Endpoint := [⟨269, true, (156091/1000000)⟩, ⟨29, true, (108091/1000000)⟩, ⟨36, true, (109199/1000000)⟩, ⟨15, true, (149599/1000000)⟩, ⟨28, true, (116301/1000000)⟩, ⟨569, true, (66619/200000)⟩, ⟨156, true, (86087/250000)⟩, ⟨489, true, (180453/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 115, [26, 97, 100, 32, 15], ⟨126, true, (168077/1000000)⟩⟩, ⟨.polynomial 11, [109, 58, 29, 102, 75], ⟨38, true, (100781/1000000)⟩⟩, ⟨.polynomial 99, [103, 12, 18, 97, 77], ⟨389, true, (28881/250000)⟩⟩, ⟨.polynomial 14, [97, 43, 60, 96, 49], ⟨138, true, (70227/500000)⟩⟩, ⟨.polynomial 100, [59, 11, 29, 99, 69], ⟨248, true, (151891/1000000)⟩⟩, ⟨.polynomial 15, [54, 61, 30, 95, 76], ⟨479, true, (7047/62500)⟩⟩, ⟨.polynomial 19, [110, 53, 33, 94, 85], ⟨578, true, (178309/1000000)⟩⟩, ⟨.polynomial 20, [113, 63, 110, 33, 89], ⟨129, true, (104437/1000000)⟩⟩]
def state32 : List Endpoint := [⟨129, true, (104437/1000000)⟩, ⟨578, true, (178309/1000000)⟩, ⟨479, true, (7047/62500)⟩, ⟨248, true, (151891/1000000)⟩, ⟨138, true, (70227/500000)⟩, ⟨389, true, (28881/250000)⟩, ⟨38, true, (100781/1000000)⟩, ⟨126, true, (168077/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 21, [31, 97, 111, 102, 88], ⟨139, true, (25599/200000)⟩⟩, ⟨.polynomial 23, [58, 96, 21, 3, 48], ⟨478, true, (10279/62500)⟩⟩, ⟨.polynomial 24, [8, 102, 37, 105, 91], ⟨358, true, (103781/1000000)⟩⟩, ⟨.polynomial 25, [36, 100, 3, 102, 78], ⟨149, true, (50303/500000)⟩⟩, ⟨.polynomial 116, [4, 99, 23, 60, 51], ⟨189, true, (117683/1000000)⟩⟩, ⟨.polynomial 26, [106, 40, 53, 16, 9, 64, 98], ⟨168, true, (142189/1000000)⟩⟩, ⟨.polynomial 29, [108, 116, 20, 12, 107, 41, 91], ⟨356, true, (206509/1000000)⟩⟩, ⟨.polynomial 101, [102, 41, 2, 64, 63, 10, 85], ⟨178, true, (69973/500000)⟩⟩]
def state33 : List Endpoint := [⟨178, true, (69973/500000)⟩, ⟨356, true, (206509/1000000)⟩, ⟨168, true, (142189/1000000)⟩, ⟨189, true, (117683/1000000)⟩, ⟨149, true, (50303/500000)⟩, ⟨358, true, (103781/1000000)⟩, ⟨478, true, (10279/62500)⟩, ⟨139, true, (25599/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 102, [2, 40, 118, 30, 37, 115, 84], ⟨16, true, (18669/125000)⟩⟩, ⟨.polynomial 35, [68, 13, 119, 111, 44, 110, 101], ⟨568, true, (24559/100000)⟩⟩, ⟨.polynomial 36, [68, 111, 117, 114, 118, 112, 91], ⟨456, true, (41321/200000)⟩⟩, ⟨.polynomial 37, [119, 49, 116, 115, 68, 112, 92], ⟨467, true, (145273/1000000)⟩⟩, ⟨.polynomial 103, [46, 60, 28, 64, 15, 113, 86], ⟨346, true, (41877/250000)⟩⟩, ⟨.polynomial 104, [9, 65, 13, 0, 46, 114, 92], ⟨369, true, (110129/1000000)⟩⟩, ⟨.polynomial 38, [34, 10, 109, 48, 33, 112, 86], ⟨279, true, (93701/500000)⟩⟩, ⟨.polynomial 105, [118, 22, 18, 116, 124, 32, 68], ⟨234, true, (86519/500000)⟩⟩]
def state34 : List Endpoint := [⟨234, true, (86519/500000)⟩, ⟨279, true, (93701/500000)⟩, ⟨369, true, (110129/1000000)⟩, ⟨346, true, (41877/250000)⟩, ⟨467, true, (145273/1000000)⟩, ⟨456, true, (41321/200000)⟩, ⟨568, true, (24559/100000)⟩, ⟨16, true, (18669/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 106, [74, 72, 115, 56, 37, 114, 94], ⟨157, true, (110903/1000000)⟩⟩, ⟨.polynomial 107, [133, 7, 43, 127, 49, 65, 110], ⟨268, true, (107931/1000000)⟩⟩, ⟨.polynomial 108, [15, 67, 53, 4, 24, 31, 111], ⟨689, true, (149857/1000000)⟩⟩, ⟨.polynomial 109, [30, 114, 116, 47, 130, 20, 62], ⟨59, true, (17843/100000)⟩⟩, ⟨.polynomial 44, [56, 115, 17, 80, 26, 62, 106], ⟨379, true, (54609/500000)⟩⟩, ⟨.polynomial 45, [32, 116, 50, 63, 56, 77, 91], ⟨79, true, (165441/1000000)⟩⟩, ⟨.polynomial 46, [54, 117, 128, 49, 134, 41, 91], ⟨27, true, (154991/1000000)⟩⟩, ⟨.polynomial 47, [82, 118, 119, 50, 135, 4, 92], ⟨67, true, (22941/200000)⟩⟩]
def state35 : List Endpoint := [⟨67, true, (22941/200000)⟩, ⟨27, true, (154991/1000000)⟩, ⟨79, true, (165441/1000000)⟩, ⟨379, true, (54609/500000)⟩, ⟨59, true, (17843/100000)⟩, ⟨689, true, (149857/1000000)⟩, ⟨268, true, (107931/1000000)⟩, ⟨157, true, (110903/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨67, true, (22941/200000)⟩, ⟨27, true, (154991/1000000)⟩, ⟨79, true, (165441/1000000)⟩, ⟨379, true, (54609/500000)⟩, ⟨59, true, (17843/100000)⟩, ⟨689, true, (149857/1000000)⟩, ⟨268, true, (107931/1000000)⟩, ⟨157, true, (110903/1000000)⟩, ⟨234, true, (86519/500000)⟩, ⟨279, true, (93701/500000)⟩, ⟨369, true, (110129/1000000)⟩, ⟨467, true, (145273/1000000)⟩, ⟨456, true, (41321/200000)⟩, ⟨16, true, (18669/125000)⟩, ⟨178, true, (69973/500000)⟩, ⟨356, true, (206509/1000000)⟩, ⟨168, true, (142189/1000000)⟩, ⟨189, true, (117683/1000000)⟩, ⟨149, true, (50303/500000)⟩, ⟨358, true, (103781/1000000)⟩, ⟨478, true, (10279/62500)⟩, ⟨139, true, (25599/200000)⟩, ⟨129, true, (104437/1000000)⟩, ⟨578, true, (178309/1000000)⟩, ⟨248, true, (151891/1000000)⟩, ⟨138, true, (70227/500000)⟩, ⟨389, true, (28881/250000)⟩, ⟨38, true, (100781/1000000)⟩, ⟨126, true, (168077/1000000)⟩, ⟨269, true, (156091/1000000)⟩, ⟨29, true, (108091/1000000)⟩, ⟨36, true, (109199/1000000)⟩, ⟨28, true, (116301/1000000)⟩, ⟨237, true, (10507/31250)⟩, ⟨48, true, (360531/1000000)⟩, ⟨249, true, (710137/1000000)⟩, ⟨124, true, (745757/1000000)⟩, ⟨58, true, (739497/1000000)⟩, ⟨35, true, (713949/1000000)⟩, ⟨367, true, (114099/1000000)⟩, ⟨167, true, (145907/1000000)⟩, ⟨127, true, (238751/1000000)⟩, ⟨17, true, (173201/1000000)⟩, ⟨579, true, (8113/62500)⟩, ⟨378, true, (21673/200000)⟩, ⟨69, true, (157443/1000000)⟩, ⟨678, true, (139647/1000000)⟩, ⟨236, true, (1033/8000)⟩, ⟨237, false, (290591/500000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨158, false, (10214329051/12600200000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (25825147441/31500500000)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36, 49, 54, 57, 58, 59, 60, 61, 63, 64, 65, 66, 70, 73, 75, 76, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 49, [1, 90, 84], ⟨25, true, (340991/1000000)⟩⟩, ⟨.polynomial 50, [32, 14, 80], ⟨13, true, (351551/1000000)⟩⟩, ⟨.polynomial 51, [33, 2, 41], ⟨37, true, (338003/1000000)⟩⟩, ⟨.polynomial 110, [34, 48, 13], ⟨39, true, (376771/1000000)⟩⟩, ⟨.polynomial 55, [94, 4, 78], ⟨56, true, (60141/200000)⟩⟩, ⟨.polynomial 117, [0, 70, 93], ⟨568, false, (48279/100000)⟩⟩, ⟨.polynomial 111, [6, 94, 52], ⟨78, true, (43419/125000)⟩⟩, ⟨.polynomial 58, [54, 92, 22], ⟨235, true, (214317/500000)⟩⟩]
def state36 : List Endpoint := [⟨235, true, (214317/500000)⟩, ⟨78, true, (43419/125000)⟩, ⟨568, false, (48279/100000)⟩, ⟨56, true, (60141/200000)⟩, ⟨39, true, (376771/1000000)⟩, ⟨37, true, (338003/1000000)⟩, ⟨13, true, (351551/1000000)⟩, ⟨25, true, (340991/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 60, [94, 93, 20], ⟨245, true, (78521/200000)⟩⟩, ⟨.polynomial 61, [95, 92, 20], ⟨247, true, (331273/1000000)⟩⟩, ⟨.polynomial 62, [94, 19, 53], ⟨259, true, (41021/100000)⟩⟩, ⟨.polynomial 63, [39, 17, 27], ⟨128, true, (418197/1000000)⟩⟩, ⟨.polynomial 64, [95, 18, 58], ⟨278, true, (170289/500000)⟩⟩, ⟨.polynomial 65, [19, 42, 18], ⟨289, true, (413879/1000000)⟩⟩, ⟨.polynomial 66, [90, 25, 54], ⟨146, true, (19209/50000)⟩⟩, ⟨.polynomial 67, [91, 35, 29], ⟨148, true, (39741/100000)⟩⟩]
def state37 : List Endpoint := [⟨148, true, (39741/100000)⟩, ⟨146, true, (19209/50000)⟩, ⟨289, true, (413879/1000000)⟩, ⟨278, true, (170289/500000)⟩, ⟨128, true, (418197/1000000)⟩, ⟨259, true, (41021/100000)⟩, ⟨247, true, (331273/1000000)⟩, ⟨245, true, (78521/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 113, [23, 39, 30], ⟨158, true, (214579/500000)⟩⟩, ⟨.polynomial 68, [40, 60, 90], ⟨589, true, (401117/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [90, 102, 108, 19, 50, 83], ⟨78, false, (300219/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [91, 103, 109, 20, 57, 11], ⟨357, true, (5273/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [91, 35, 15, 51, 109, 41, 95], ⟨169, true, (21001/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [92, 1, 111, 18, 110, 42, 96], ⟨179, true, (96713/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [92, 101, 35, 53, 56, 103, 6], ⟨468, true, (22633/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [93, 102, 36, 54, 60, 42, 6], ⟨568, true, (61799/250000)⟩⟩]
def state38 : List Endpoint := [⟨568, true, (61799/250000)⟩, ⟨468, true, (22633/125000)⟩, ⟨179, true, (96713/1000000)⟩, ⟨169, true, (21001/200000)⟩, ⟨357, true, (5273/31250)⟩, ⟨78, false, (300219/500000)⟩, ⟨589, true, (401117/1000000)⟩, ⟨158, true, (214579/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [94, 103, 37, 55, 17, 68, 38], ⟨678, true, (73633/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [91, 99, 25, 115, 62, 1], ⟨578, true, (179607/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [91, 2, 114, 21, 64, 53], ⟨36, true, (13791/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [92, 3, 115, 22, 98, 46], ⟨356, false, (89437/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [93, 4, 116, 23, 92, 11], ⟨168, false, (14769/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 4, 117, 29, 123, 62, 116], ⟨236, true, (8167/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [90, 109, 58, 0, 17, 74, 44], ⟨678, true, (147339/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [91, 110, 59, 1, 40, 34, 9], ⟨679, true, (28169/250000)⟩⟩]
def state39 : List Endpoint := [⟨679, true, (28169/250000)⟩, ⟨678, true, (147339/1000000)⟩, ⟨236, true, (8167/62500)⟩, ⟨168, false, (14769/40000)⟩, ⟨356, false, (89437/200000)⟩, ⟨36, true, (13791/125000)⟩, ⟨578, true, (179607/1000000)⟩, ⟨678, true, (73633/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [92, 111, 60, 2, 18, 58, 49], ⟨689, true, (157993/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [81, 72, 116, 3, 125, 31, 75], ⟨16, true, (30481/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,9, true⟩, [82, 73, 117, 4, 64, 30, 36], ⟨69, true, (163979/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [94, 47, 120, 121, 70, 24], ⟨269, true, (78711/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [94, 21, 64, 122, 123, 117, 61], ⟨368, true, (19607/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [95, 113, 78, 27, 95], ⟨127, false, (226111/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [96, 114, 79, 28, 95, 60], ⟨279, false, (412749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [97, 115, 80, 29, 47, 121], ⟨347, true, (213349/1000000)⟩⟩]
def state40 : List Endpoint := [⟨347, true, (213349/1000000)⟩, ⟨279, false, (412749/1000000)⟩, ⟨127, false, (226111/500000)⟩, ⟨368, true, (19607/200000)⟩, ⟨269, true, (78711/500000)⟩, ⟨69, true, (163979/1000000)⟩, ⟨16, true, (30481/200000)⟩, ⟨689, true, (157993/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨347, true, (213349/1000000)⟩, ⟨279, false, (412749/1000000)⟩, ⟨127, false, (226111/500000)⟩, ⟨368, true, (19607/200000)⟩, ⟨269, true, (78711/500000)⟩, ⟨69, true, (163979/1000000)⟩, ⟨16, true, (30481/200000)⟩, ⟨689, true, (157993/1000000)⟩, ⟨679, true, (28169/250000)⟩, ⟨678, true, (147339/1000000)⟩, ⟨236, true, (8167/62500)⟩, ⟨168, false, (14769/40000)⟩, ⟨356, false, (89437/200000)⟩, ⟨36, true, (13791/125000)⟩, ⟨578, true, (179607/1000000)⟩, ⟨568, true, (61799/250000)⟩, ⟨468, true, (22633/125000)⟩, ⟨179, true, (96713/1000000)⟩, ⟨169, true, (21001/200000)⟩, ⟨589, true, (401117/1000000)⟩, ⟨148, true, (39741/100000)⟩, ⟨146, true, (19209/50000)⟩, ⟨128, true, (418197/1000000)⟩, ⟨247, true, (331273/1000000)⟩, ⟨245, true, (78521/200000)⟩, ⟨568, false, (48279/100000)⟩, ⟨56, true, (60141/200000)⟩, ⟨25, true, (340991/1000000)⟩, ⟨67, true, (22941/200000)⟩, ⟨379, true, (54609/500000)⟩, ⟨59, true, (17843/100000)⟩, ⟨268, true, (107931/1000000)⟩, ⟨157, true, (110903/1000000)⟩, ⟨234, true, (86519/500000)⟩, ⟨279, true, (93701/500000)⟩, ⟨369, true, (110129/1000000)⟩, ⟨467, true, (145273/1000000)⟩, ⟨178, true, (69973/500000)⟩, ⟨356, true, (206509/1000000)⟩, ⟨168, true, (142189/1000000)⟩, ⟨149, true, (50303/500000)⟩, ⟨358, true, (103781/1000000)⟩, ⟨139, true, (25599/200000)⟩, ⟨129, true, (104437/1000000)⟩, ⟨248, true, (151891/1000000)⟩, ⟨138, true, (70227/500000)⟩, ⟨38, true, (100781/1000000)⟩, ⟨249, true, (710137/1000000)⟩, ⟨124, true, (745757/1000000)⟩, ⟨127, true, (238751/1000000)⟩, ⟨237, false, (290591/500000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨158, false, (10214329051/12600200000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (25825147441/31500500000)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 24, 25, 28, 30, 31, 34, 35, 39, 40, 43, 44, 46, 47, 48, 49, 50, 51, 54, 55, 56, 58, 59, 61, 62, 64, 65, 67, 75, 76, 81, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [60, 78, 49, 23, 89, 83, 45], ⟨378, true, (22187/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [61, 79, 50, 24, 45, 21], ⟨478, true, (83159/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [62, 80, 51, 25, 49, 42], ⟨479, true, (113373/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [63, 81, 52, 26, 25, 57], ⟨178, false, (344127/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [58, 41, 2, 82, 83, 81, 23], ⟨579, true, (65527/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [58, 80, 2, 3, 53, 27, 48], ⟨127, true, (122347/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [59, 81, 3, 4, 27, 45, 24], ⟨167, true, (7473/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [58, 82, 2, 21, 89, 52, 49], ⟨137, true, (23637/125000)⟩⟩]
def state41 : List Endpoint := [⟨137, true, (23637/125000)⟩, ⟨167, true, (7473/50000)⟩, ⟨127, true, (122347/500000)⟩, ⟨579, true, (65527/500000)⟩, ⟨178, false, (344127/1000000)⟩, ⟨479, true, (113373/1000000)⟩, ⟨478, true, (83159/500000)⟩, ⟨378, true, (22187/200000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [59, 83, 3, 22, 46, 11, 43], ⟨367, true, (115977/1000000)⟩⟩, ⟨.polynomial 73, [0, 85], ⟨35, true, (715827/1000000)⟩⟩, ⟨.polynomial 0, [86, 19], ⟨58, true, (747189/1000000)⟩⟩, ⟨.polynomial 1, [96, 4], ⟨124, true, (74931/100000)⟩⟩, ⟨.polynomial 74, [97, 20], ⟨249, true, (356263/500000)⟩⟩, ⟨.polynomial 76, [26, 19, 94], ⟨13, true, (355733/1000000)⟩⟩, ⟨.polynomial 78, [107, 104, 30], ⟨48, true, (45883/125000)⟩⟩, ⟨.polynomial 79, [21, 105, 54], ⟨18, true, (193797/500000)⟩⟩]
def state42 : List Endpoint := [⟨18, true, (193797/500000)⟩, ⟨48, true, (45883/125000)⟩, ⟨13, true, (355733/1000000)⟩, ⟨249, true, (356263/500000)⟩, ⟨124, true, (74931/100000)⟩, ⟨58, true, (747189/1000000)⟩, ⟨35, true, (715827/1000000)⟩, ⟨367, true, (115977/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 80, [44, 106, 25], ⟨78, true, (88761/250000)⟩⟩, ⟨.polynomial 81, [107, 22, 24], ⟨89, true, (103743/250000)⟩⟩, ⟨.polynomial 82, [28, 105, 56], ⟨235, true, (430181/1000000)⟩⟩, ⟨.polynomial 84, [29, 104, 10], ⟨237, true, (339649/1000000)⟩⟩, ⟨.polynomial 85, [30, 24, 55], ⟨239, true, (398223/1000000)⟩⟩, ⟨.polynomial 114, [81, 15, 99], ⟨247, false, (538801/1000000)⟩⟩, ⟨.polynomial 87, [108, 56, 17], ⟨259, true, (6429/15625)⟩⟩, ⟨.polynomial 88, [108, 54, 32], ⟨278, true, (34827/100000)⟩⟩]
def state43 : List Endpoint := [⟨278, true, (34827/100000)⟩, ⟨259, true, (6429/15625)⟩, ⟨247, false, (538801/1000000)⟩, ⟨239, true, (398223/1000000)⟩, ⟨237, true, (339649/1000000)⟩, ⟨235, true, (430181/1000000)⟩, ⟨89, true, (103743/250000)⟩, ⟨78, true, (88761/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 89, [55, 28, 31], ⟨289, true, (211673/500000)⟩⟩, ⟨.polynomial 90, [25, 54, 22], ⟨349, true, (21797/50000)⟩⟩, ⟨.polynomial 91, [104, 62, 19], ⟨146, true, (387733/1000000)⟩⟩, ⟨.polynomial 92, [105, 25, 64], ⟨148, true, (12477/31250)⟩⟩, ⟨.polynomial 93, [26, 25, 103], ⟨489, true, (372691/1000000)⟩⟩, ⟨.polynomial 94, [61, 105, 22], ⟨156, true, (353363/1000000)⟩⟩, ⟨.polynomial 97, [126, 19, 57, 76, 103], ⟨28, true, (118487/1000000)⟩⟩, ⟨.polynomial 7, [21, 121, 77, 57, 98], ⟨36, true, (1727/15625)⟩⟩]
def state44 : List Endpoint := [⟨36, true, (1727/15625)⟩, ⟨28, true, (118487/1000000)⟩, ⟨156, true, (353363/1000000)⟩, ⟨489, true, (372691/1000000)⟩, ⟨148, true, (12477/31250)⟩, ⟨146, true, (387733/1000000)⟩, ⟨349, true, (21797/50000)⟩, ⟨289, true, (211673/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 118, [21, 123, 62, 16, 97], ⟨15, true, (158183/1000000)⟩⟩, ⟨.polynomial 8, [128, 76, 127, 20, 93], ⟨29, true, (21769/200000)⟩⟩, ⟨.polynomial 10, [122, 11, 21, 121, 95], ⟨269, true, (39483/250000)⟩⟩, ⟨.polynomial 115, [23, 120, 123, 29, 13], ⟨126, true, (17157/100000)⟩⟩, ⟨.polynomial 11, [132, 77, 26, 125, 99], ⟨38, true, (25307/250000)⟩⟩, ⟨.polynomial 99, [126, 11, 16, 120, 101], ⟨389, true, (117543/1000000)⟩⟩, ⟨.polynomial 14, [120, 41, 79, 119, 50], ⟨138, true, (72107/500000)⟩⟩, ⟨.polynomial 100, [72, 10, 26, 122, 94], ⟨248, true, (159489/1000000)⟩⟩]
def state45 : List Endpoint := [⟨248, true, (159489/1000000)⟩, ⟨138, true, (72107/500000)⟩, ⟨389, true, (117543/1000000)⟩, ⟨38, true, (25307/250000)⟩, ⟨126, true, (17157/100000)⟩, ⟨269, true, (39483/250000)⟩, ⟨29, true, (21769/200000)⟩, ⟨15, true, (158183/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨248, true, (159489/1000000)⟩, ⟨138, true, (72107/500000)⟩, ⟨389, true, (117543/1000000)⟩, ⟨38, true, (25307/250000)⟩, ⟨126, true, (17157/100000)⟩, ⟨269, true, (39483/250000)⟩, ⟨29, true, (21769/200000)⟩, ⟨15, true, (158183/1000000)⟩, ⟨36, true, (1727/15625)⟩, ⟨28, true, (118487/1000000)⟩, ⟨156, true, (353363/1000000)⟩, ⟨148, true, (12477/31250)⟩, ⟨146, true, (387733/1000000)⟩, ⟨289, true, (211673/500000)⟩, ⟨278, true, (34827/100000)⟩, ⟨259, true, (6429/15625)⟩, ⟨237, true, (339649/1000000)⟩, ⟨235, true, (430181/1000000)⟩, ⟨89, true, (103743/250000)⟩, ⟨78, true, (88761/250000)⟩, ⟨18, true, (193797/500000)⟩, ⟨48, true, (45883/125000)⟩, ⟨13, true, (355733/1000000)⟩, ⟨249, true, (356263/500000)⟩, ⟨124, true, (74931/100000)⟩, ⟨58, true, (747189/1000000)⟩, ⟨35, true, (715827/1000000)⟩, ⟨367, true, (115977/1000000)⟩, ⟨137, true, (23637/125000)⟩, ⟨167, true, (7473/50000)⟩, ⟨127, true, (122347/500000)⟩, ⟨579, true, (65527/500000)⟩, ⟨178, false, (344127/1000000)⟩, ⟨378, true, (22187/200000)⟩, ⟨279, false, (412749/1000000)⟩, ⟨127, false, (226111/500000)⟩, ⟨368, true, (19607/200000)⟩, ⟨69, true, (163979/1000000)⟩, ⟨689, true, (157993/1000000)⟩, ⟨678, true, (147339/1000000)⟩, ⟨236, true, (8167/62500)⟩, ⟨168, false, (14769/40000)⟩, ⟨568, true, (61799/250000)⟩, ⟨179, true, (96713/1000000)⟩, ⟨247, true, (331273/1000000)⟩, ⟨245, true, (78521/200000)⟩, ⟨568, false, (48279/100000)⟩, ⟨56, true, (60141/200000)⟩, ⟨25, true, (340991/1000000)⟩, ⟨59, true, (17843/100000)⟩, ⟨178, true, (69973/500000)⟩, ⟨168, true, (142189/1000000)⟩, ⟨149, true, (50303/500000)⟩, ⟨237, false, (290591/500000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨158, false, (10214329051/12600200000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (25825147441/31500500000)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 41, 42, 43, 45, 47, 49, 50, 51, 55, 57, 63, 64, 65, 66, 67, 70, 77, 79, 80, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 136] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 19, [94, 42, 25, 78, 70], ⟨578, true, (181007/1000000)⟩⟩, ⟨.polynomial 20, [97, 53, 94, 25, 74], ⟨129, true, (104971/1000000)⟩⟩, ⟨.polynomial 21, [24, 81, 95, 86, 73], ⟨139, true, (128949/1000000)⟩⟩, ⟨.polynomial 119, [50, 54, 95, 13, 49], ⟨16, true, (15663/100000)⟩⟩, ⟨.polynomial 120, [48, 54, 18, 84, 39], ⟨478, true, (87069/500000)⟩⟩, ⟨.polynomial 24, [8, 87, 30, 90, 77], ⟨358, true, (52393/500000)⟩⟩, ⟨.polynomial 25, [29, 85, 4, 87, 66], ⟨149, true, (100967/1000000)⟩⟩, ⟨.polynomial 116, [5, 84, 20, 50, 41], ⟨189, true, (122847/1000000)⟩⟩]
def state46 : List Endpoint := [⟨189, true, (122847/1000000)⟩, ⟨149, true, (100967/1000000)⟩, ⟨358, true, (52393/500000)⟩, ⟨478, true, (87069/500000)⟩, ⟨16, true, (15663/100000)⟩, ⟨139, true, (128949/1000000)⟩, ⟨129, true, (104971/1000000)⟩, ⟨578, true, (181007/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 26, [91, 33, 44, 15, 9, 55, 83], ⟨168, true, (146449/1000000)⟩⟩, ⟨.polynomial 27, [42, 58, 86, 35, 11, 103, 78], ⟨379, true, (111007/1000000)⟩⟩, ⟨.polynomial 29, [94, 102, 20, 13, 93, 35, 78], ⟨356, true, (52219/250000)⟩⟩, ⟨.polynomial 101, [88, 35, 3, 55, 54, 11, 73], ⟨178, true, (143533/1000000)⟩⟩, ⟨.polynomial 35, [59, 13, 104, 96, 37, 95, 86], ⟨568, true, (249817/1000000)⟩⟩, ⟨.polynomial 36, [58, 96, 102, 99, 103, 97, 78], ⟨456, true, (206843/1000000)⟩⟩, ⟨.polynomial 37, [104, 42, 101, 100, 58, 97, 79], ⟨467, true, (146023/1000000)⟩⟩, ⟨.polynomial 103, [39, 51, 26, 55, 15, 98, 74], ⟨346, true, (173181/1000000)⟩⟩]
def state47 : List Endpoint := [⟨346, true, (173181/1000000)⟩, ⟨467, true, (146023/1000000)⟩, ⟨456, true, (206843/1000000)⟩, ⟨568, true, (249817/1000000)⟩, ⟨178, true, (143533/1000000)⟩, ⟨356, true, (52219/250000)⟩, ⟨379, true, (111007/1000000)⟩, ⟨168, true, (146449/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 104, [9, 56, 14, 0, 39, 99, 79], ⟨369, true, (22279/200000)⟩⟩, ⟨.polynomial 38, [31, 10, 94, 41, 30, 97, 74], ⟨279, true, (191531/1000000)⟩⟩, ⟨.polynomial 105, [103, 22, 18, 101, 109, 30, 59], ⟨234, true, (22631/125000)⟩⟩, ⟨.polynomial 106, [64, 62, 100, 49, 34, 99, 81], ⟨157, true, (5647/50000)⟩⟩, ⟨.polynomial 107, [117, 7, 37, 112, 68, 56, 95], ⟨268, true, (11029/100000)⟩⟩, ⟨.polynomial 109, [28, 98, 100, 40, 114, 20, 53], ⟨59, true, (5863/31250)⟩⟩, ⟨.polynomial 45, [29, 99, 42, 53, 47, 65, 77], ⟨79, true, (169949/1000000)⟩⟩, ⟨.polynomial 46, [71, 100, 111, 41, 117, 36, 77], ⟨27, true, (32101/200000)⟩⟩]
def state48 : List Endpoint := [⟨27, true, (32101/200000)⟩, ⟨79, true, (169949/1000000)⟩, ⟨59, true, (5863/31250)⟩, ⟨268, true, (11029/100000)⟩, ⟨157, true, (5647/50000)⟩, ⟨234, true, (22631/125000)⟩, ⟨279, true, (191531/1000000)⟩, ⟨369, true, (22279/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 47, [71, 101, 102, 42, 118, 62, 78], ⟨67, true, (118907/1000000)⟩⟩, ⟨.polynomial 49, [1, 119, 113], ⟨25, true, (69301/200000)⟩⟩, ⟨.polynomial 51, [34, 1, 53], ⟨37, true, (86353/250000)⟩⟩, ⟨.polynomial 110, [35, 64, 10], ⟨39, true, (192951/500000)⟩⟩, ⟨.polynomial 55, [122, 3, 106], ⟨56, true, (304907/1000000)⟩⟩, ⟨.polynomial 117, [0, 98, 121], ⟨568, false, (119647/250000)⟩⟩, ⟨.polynomial 57, [26, 122, 21], ⟨18, true, (396079/1000000)⟩⟩, ⟨.polynomial 111, [6, 123, 70], ⟨78, true, (179623/500000)⟩⟩]
def state49 : List Endpoint := [⟨78, true, (179623/500000)⟩, ⟨18, true, (396079/1000000)⟩, ⟨568, false, (119647/250000)⟩, ⟨56, true, (304907/1000000)⟩, ⟨39, true, (192951/500000)⟩, ⟨37, true, (86353/250000)⟩, ⟨25, true, (69301/200000)⟩, ⟨67, true, (118907/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨78, true, (179623/500000)⟩, ⟨18, true, (396079/1000000)⟩, ⟨568, false, (119647/250000)⟩, ⟨56, true, (304907/1000000)⟩, ⟨39, true, (192951/500000)⟩, ⟨37, true, (86353/250000)⟩, ⟨25, true, (69301/200000)⟩, ⟨67, true, (118907/1000000)⟩, ⟨27, true, (32101/200000)⟩, ⟨79, true, (169949/1000000)⟩, ⟨59, true, (5863/31250)⟩, ⟨268, true, (11029/100000)⟩, ⟨157, true, (5647/50000)⟩, ⟨234, true, (22631/125000)⟩, ⟨279, true, (191531/1000000)⟩, ⟨369, true, (22279/200000)⟩, ⟨467, true, (146023/1000000)⟩, ⟨456, true, (206843/1000000)⟩, ⟨178, true, (143533/1000000)⟩, ⟨356, true, (52219/250000)⟩, ⟨379, true, (111007/1000000)⟩, ⟨168, true, (146449/1000000)⟩, ⟨189, true, (122847/1000000)⟩, ⟨149, true, (100967/1000000)⟩, ⟨358, true, (52393/500000)⟩, ⟨478, true, (87069/500000)⟩, ⟨16, true, (15663/100000)⟩, ⟨139, true, (128949/1000000)⟩, ⟨129, true, (104971/1000000)⟩, ⟨578, true, (181007/1000000)⟩, ⟨138, true, (72107/500000)⟩, ⟨389, true, (117543/1000000)⟩, ⟨38, true, (25307/250000)⟩, ⟨126, true, (17157/100000)⟩, ⟨269, true, (39483/250000)⟩, ⟨29, true, (21769/200000)⟩, ⟨36, true, (1727/15625)⟩, ⟨28, true, (118487/1000000)⟩, ⟨237, true, (339649/1000000)⟩, ⟨48, true, (45883/125000)⟩, ⟨249, true, (356263/500000)⟩, ⟨124, true, (74931/100000)⟩, ⟨58, true, (747189/1000000)⟩, ⟨35, true, (715827/1000000)⟩, ⟨367, true, (115977/1000000)⟩, ⟨167, true, (7473/50000)⟩, ⟨127, true, (122347/500000)⟩, ⟨579, true, (65527/500000)⟩, ⟨378, true, (22187/200000)⟩, ⟨689, true, (157993/1000000)⟩, ⟨236, true, (8167/62500)⟩, ⟨237, false, (290591/500000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (25825147441/31500500000)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 48, 53, 55, 56, 57, 58, 59, 61, 62, 63, 65, 70, 72, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 58, [50, 86, 19], ⟨235, true, (108137/250000)⟩⟩, ⟨.polynomial 60, [88, 87, 18], ⟨245, true, (392843/1000000)⟩⟩, ⟨.polynomial 61, [89, 86, 18], ⟨247, true, (332023/1000000)⟩⟩, ⟨.polynomial 62, [88, 17, 50], ⟨259, true, (83117/200000)⟩⟩, ⟨.polynomial 63, [37, 15, 25], ⟨128, true, (428309/1000000)⟩⟩, ⟨.polynomial 65, [16, 39, 54], ⟨289, true, (85243/200000)⟩⟩, ⟨.polynomial 66, [83, 22, 51], ⟨146, true, (388483/1000000)⟩⟩, ⟨.polynomial 67, [84, 32, 25], ⟨148, true, (410671/1000000)⟩⟩]
def state50 : List Endpoint := [⟨148, true, (410671/1000000)⟩, ⟨146, true, (388483/1000000)⟩, ⟨289, true, (85243/200000)⟩, ⟨128, true, (428309/1000000)⟩, ⟨259, true, (83117/200000)⟩, ⟨247, true, (332023/1000000)⟩, ⟨245, true, (392843/1000000)⟩, ⟨235, true, (108137/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 113, [20, 37, 26], ⟨158, true, (10937/25000)⟩⟩, ⟨.polynomial 68, [38, 56, 83], ⟨589, true, (405061/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [83, 95, 101, 18, 47, 76], ⟨78, false, (120023/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [84, 96, 102, 19, 54, 10], ⟨357, true, (21199/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 31, 15, 48, 102, 39, 88], ⟨169, true, (21101/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [85, 1, 104, 18, 103, 40, 89], ⟨179, true, (48407/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [85, 94, 40, 50, 53, 96, 6], ⟨468, true, (92409/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [86, 95, 41, 51, 57, 39, 6], ⟨568, true, (251023/1000000)⟩⟩]
def state51 : List Endpoint := [⟨568, true, (251023/1000000)⟩, ⟨468, true, (92409/500000)⟩, ⟨179, true, (48407/500000)⟩, ⟨169, true, (21101/200000)⟩, ⟨357, true, (21199/125000)⟩, ⟨78, false, (120023/200000)⟩, ⟨589, true, (405061/1000000)⟩, ⟨158, true, (10937/25000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [87, 96, 42, 52, 16, 64, 34], ⟨678, true, (151383/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [84, 92, 24, 108, 59, 1], ⟨578, true, (22713/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [84, 2, 107, 21, 61, 50], ⟨36, true, (55583/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [85, 3, 108, 22, 91, 43], ⟨356, false, (88427/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [86, 4, 109, 23, 85, 11], ⟨168, false, (91183/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 4, 110, 28, 115, 59, 109], ⟨236, true, (131223/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [84, 102, 55, 0, 36, 42, 8], ⟨679, true, (2277/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [85, 103, 56, 1, 17, 54, 45], ⟨689, true, (40523/250000)⟩⟩]
def state52 : List Endpoint := [⟨689, true, (40523/250000)⟩, ⟨679, true, (2277/20000)⟩, ⟨236, true, (131223/1000000)⟩, ⟨168, false, (91183/250000)⟩, ⟨356, false, (88427/200000)⟩, ⟨36, true, (55583/500000)⟩, ⟨578, true, (22713/125000)⟩, ⟨678, true, (151383/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,9, true⟩, [75, 68, 108, 2, 59, 28, 33], ⟨69, true, (6679/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [86, 42, 111, 112, 65, 21], ⟨269, true, (158513/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [86, 19, 59, 113, 114, 108, 56], ⟨368, true, (49217/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [87, 104, 73, 24, 87], ⟨127, false, (28217/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [88, 105, 74, 25, 116, 110, 58], ⟨378, true, (281/2500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [89, 106, 75, 26, 69, 52], ⟨479, true, (113849/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [90, 107, 76, 27, 25, 84], ⟨178, false, (34241/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [85, 49, 56, 108, 109, 107, 21], ⟨579, true, (65771/500000)⟩⟩]
def state53 : List Endpoint := [⟨579, true, (65771/500000)⟩, ⟨178, false, (34241/100000)⟩, ⟨479, true, (113849/1000000)⟩, ⟨378, true, (281/2500)⟩, ⟨127, false, (28217/62500)⟩, ⟨368, true, (49217/500000)⟩, ⟨269, true, (158513/1000000)⟩, ⟨69, true, (6679/40000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨579, true, (65771/500000)⟩, ⟨178, false, (34241/100000)⟩, ⟨479, true, (113849/1000000)⟩, ⟨378, true, (281/2500)⟩, ⟨127, false, (28217/62500)⟩, ⟨368, true, (49217/500000)⟩, ⟨269, true, (158513/1000000)⟩, ⟨69, true, (6679/40000)⟩, ⟨689, true, (40523/250000)⟩, ⟨679, true, (2277/20000)⟩, ⟨236, true, (131223/1000000)⟩, ⟨168, false, (91183/250000)⟩, ⟨356, false, (88427/200000)⟩, ⟨36, true, (55583/500000)⟩, ⟨578, true, (22713/125000)⟩, ⟨678, true, (151383/1000000)⟩, ⟨568, true, (251023/1000000)⟩, ⟨468, true, (92409/500000)⟩, ⟨179, true, (48407/500000)⟩, ⟨169, true, (21101/200000)⟩, ⟨148, true, (410671/1000000)⟩, ⟨146, true, (388483/1000000)⟩, ⟨128, true, (428309/1000000)⟩, ⟨247, true, (332023/1000000)⟩, ⟨245, true, (392843/1000000)⟩, ⟨18, true, (396079/1000000)⟩, ⟨568, false, (119647/250000)⟩, ⟨56, true, (304907/1000000)⟩, ⟨25, true, (69301/200000)⟩, ⟨67, true, (118907/1000000)⟩, ⟨59, true, (5863/31250)⟩, ⟨268, true, (11029/100000)⟩, ⟨157, true, (5647/50000)⟩, ⟨234, true, (22631/125000)⟩, ⟨279, true, (191531/1000000)⟩, ⟨369, true, (22279/200000)⟩, ⟨467, true, (146023/1000000)⟩, ⟨178, true, (143533/1000000)⟩, ⟨356, true, (52219/250000)⟩, ⟨168, true, (146449/1000000)⟩, ⟨149, true, (100967/1000000)⟩, ⟨358, true, (52393/500000)⟩, ⟨478, true, (87069/500000)⟩, ⟨16, true, (15663/100000)⟩, ⟨139, true, (128949/1000000)⟩, ⟨129, true, (104971/1000000)⟩, ⟨138, true, (72107/500000)⟩, ⟨38, true, (25307/250000)⟩, ⟨124, true, (74931/100000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (25825147441/31500500000)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 27, 29, 30, 33, 34, 35, 38, 39, 42, 43, 44, 45, 46, 47, 48, 50, 51, 53, 55, 56, 57, 58, 59, 60, 62, 64, 73, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [50, 71, 2, 42, 48, 22, 45], ⟨127, true, (61867/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [51, 72, 3, 43, 22, 40, 20], ⟨167, true, (75569/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [51, 73, 2, 16, 80, 48, 46], ⟨137, true, (190469/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [52, 74, 3, 17, 41, 8, 38], ⟨367, true, (116911/1000000)⟩⟩, ⟨.polynomial 73, [0, 76], ⟨35, true, (716761/1000000)⟩⟩, ⟨.polynomial 0, [77, 20], ⟨58, true, (751233/1000000)⟩⟩, ⟨.polynomial 1, [87, 4], ⟨124, true, (187747/250000)⟩⟩, ⟨.polynomial 74, [88, 16], ⟨249, true, (7137/10000)⟩⟩]
def state54 : List Endpoint := [⟨249, true, (7137/10000)⟩, ⟨124, true, (187747/250000)⟩, ⟨58, true, (751233/1000000)⟩, ⟨35, true, (716761/1000000)⟩, ⟨367, true, (116911/1000000)⟩, ⟨137, true, (190469/1000000)⟩, ⟨167, true, (75569/500000)⟩, ⟨127, true, (61867/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 76, [21, 51, 85], ⟨13, true, (90199/250000)⟩⟩, ⟨.polynomial 78, [98, 95, 26], ⟨48, true, (185409/500000)⟩⟩, ⟨.polynomial 80, [39, 96, 25], ⟨78, true, (36329/100000)⟩⟩, ⟨.polynomial 81, [97, 18, 19], ⟨89, true, (422067/1000000)⟩⟩, ⟨.polynomial 82, [22, 95, 50], ⟨235, true, (433099/1000000)⟩⟩, ⟨.polynomial 84, [23, 94, 9], ⟨237, true, (170567/500000)⟩⟩, ⟨.polynomial 114, [71, 13, 88], ⟨247, false, (536027/1000000)⟩⟩, ⟨.polynomial 87, [97, 49, 15], ⟨259, true, (416073/1000000)⟩⟩]
def state55 : List Endpoint := [⟨259, true, (416073/1000000)⟩, ⟨247, false, (536027/1000000)⟩, ⟨237, true, (170567/500000)⟩, ⟨235, true, (433099/1000000)⟩, ⟨89, true, (422067/1000000)⟩, ⟨78, true, (36329/100000)⟩, ⟨48, true, (185409/500000)⟩, ⟨13, true, (90199/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 88, [97, 47, 31], ⟨278, true, (354673/1000000)⟩⟩, ⟨.polynomial 89, [48, 23, 25], ⟨289, true, (86179/200000)⟩⟩, ⟨.polynomial 91, [92, 54, 16], ⟨146, true, (390161/1000000)⟩⟩, ⟨.polynomial 93, [61, 21, 90], ⟨489, true, (380987/1000000)⟩⟩, ⟨.polynomial 94, [52, 92, 18], ⟨156, true, (178539/500000)⟩⟩, ⟨.polynomial 95, [93, 21, 30], ⟨569, true, (42299/125000)⟩⟩, ⟨.polynomial 96, [36, 22, 93], ⟨589, true, (203123/500000)⟩⟩, ⟨.polynomial 97, [114, 17, 51, 70, 92], ⟨28, true, (119727/1000000)⟩⟩]
def state56 : List Endpoint := [⟨28, true, (119727/1000000)⟩, ⟨589, true, (203123/500000)⟩, ⟨569, true, (42299/125000)⟩, ⟨156, true, (178539/500000)⟩, ⟨489, true, (380987/1000000)⟩, ⟨146, true, (390161/1000000)⟩, ⟨289, true, (86179/200000)⟩, ⟨278, true, (354673/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 7, [19, 110, 71, 51, 87], ⟨36, true, (22253/200000)⟩⟩, ⟨.polynomial 118, [19, 112, 55, 50, 86], ⟨15, true, (164491/1000000)⟩⟩, ⟨.polynomial 10, [110, 10, 18, 109, 84], ⟨269, true, (79373/500000)⟩⟩, ⟨.polynomial 115, [20, 108, 111, 26, 12], ⟨126, true, (17323/100000)⟩⟩, ⟨.polynomial 11, [119, 69, 23, 113, 88], ⟨38, true, (101467/1000000)⟩⟩, ⟨.polynomial 14, [107, 34, 70, 106, 41], ⟨138, true, (146577/1000000)⟩⟩, ⟨.polynomial 100, [63, 10, 22, 109, 82], ⟨248, true, (33019/200000)⟩⟩, ⟨.polynomial 19, [119, 47, 25, 103, 95], ⟨578, true, (4561/25000)⟩⟩]
def state57 : List Endpoint := [⟨578, true, (4561/25000)⟩, ⟨248, true, (33019/200000)⟩, ⟨138, true, (146577/1000000)⟩, ⟨38, true, (101467/1000000)⟩, ⟨126, true, (17323/100000)⟩, ⟨269, true, (79373/500000)⟩, ⟨15, true, (164491/1000000)⟩, ⟨36, true, (22253/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 20, [122, 72, 119, 25, 99], ⟨129, true, (105223/1000000)⟩⟩, ⟨.polynomial 21, [24, 106, 120, 111, 98], ⟨139, true, (129663/1000000)⟩⟩, ⟨.polynomial 121, [56, 52, 1, 71, 38], ⟨189, true, (125299/1000000)⟩⟩, ⟨.polynomial 119, [62, 74, 121, 14, 61], ⟨16, true, (16269/100000)⟩⟩, ⟨.polynomial 122, [63, 44, 122, 14, 62], ⟨69, true, (6761/40000)⟩⟩, ⟨.polynomial 120, [60, 74, 20, 111, 41], ⟨478, true, (178617/1000000)⟩⟩, ⟨.polynomial 24, [9, 114, 32, 117, 104], ⟨358, true, (21063/200000)⟩⟩, ⟨.polynomial 123, [0, 47, 44, 16, 65], ⟨389, true, (119223/1000000)⟩⟩]
def state58 : List Endpoint := [⟨389, true, (119223/1000000)⟩, ⟨358, true, (21063/200000)⟩, ⟨478, true, (178617/1000000)⟩, ⟨69, true, (6761/40000)⟩, ⟨16, true, (16269/100000)⟩, ⟨189, true, (125299/1000000)⟩, ⟨139, true, (129663/1000000)⟩, ⟨129, true, (105223/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨389, true, (119223/1000000)⟩, ⟨358, true, (21063/200000)⟩, ⟨478, true, (178617/1000000)⟩, ⟨69, true, (6761/40000)⟩, ⟨16, true, (16269/100000)⟩, ⟨189, true, (125299/1000000)⟩, ⟨139, true, (129663/1000000)⟩, ⟨129, true, (105223/1000000)⟩, ⟨578, true, (4561/25000)⟩, ⟨248, true, (33019/200000)⟩, ⟨138, true, (146577/1000000)⟩, ⟨38, true, (101467/1000000)⟩, ⟨126, true, (17323/100000)⟩, ⟨269, true, (79373/500000)⟩, ⟨15, true, (164491/1000000)⟩, ⟨36, true, (22253/200000)⟩, ⟨28, true, (119727/1000000)⟩, ⟨156, true, (178539/500000)⟩, ⟨146, true, (390161/1000000)⟩, ⟨289, true, (86179/200000)⟩, ⟨278, true, (354673/1000000)⟩, ⟨259, true, (416073/1000000)⟩, ⟨237, true, (170567/500000)⟩, ⟨235, true, (433099/1000000)⟩, ⟨89, true, (422067/1000000)⟩, ⟨78, true, (36329/100000)⟩, ⟨48, true, (185409/500000)⟩, ⟨249, true, (7137/10000)⟩, ⟨124, true, (187747/250000)⟩, ⟨58, true, (751233/1000000)⟩, ⟨35, true, (716761/1000000)⟩, ⟨367, true, (116911/1000000)⟩, ⟨137, true, (190469/1000000)⟩, ⟨167, true, (75569/500000)⟩, ⟨127, true, (61867/250000)⟩, ⟨579, true, (65771/500000)⟩, ⟨178, false, (34241/100000)⟩, ⟨378, true, (281/2500)⟩, ⟨368, true, (49217/500000)⟩, ⟨689, true, (40523/250000)⟩, ⟨236, true, (131223/1000000)⟩, ⟨168, false, (91183/250000)⟩, ⟨678, true, (151383/1000000)⟩, ⟨179, true, (48407/500000)⟩, ⟨148, true, (410671/1000000)⟩, ⟨247, true, (332023/1000000)⟩, ⟨245, true, (392843/1000000)⟩, ⟨56, true, (304907/1000000)⟩, ⟨25, true, (69301/200000)⟩, ⟨59, true, (5863/31250)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (25825147441/31500500000)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 45, 48, 50, 51, 55, 58, 60, 63, 64, 67, 68, 70, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 25, [27, 74, 7, 76, 55], ⟨149, true, (101143/1000000)⟩⟩, ⟨.polynomial 26, [79, 30, 39, 15, 11, 48, 71], ⟨168, true, (37293/250000)⟩⟩, ⟨.polynomial 27, [39, 51, 74, 32, 2, 91, 66], ⟨379, true, (112761/1000000)⟩⟩, ⟨.polynomial 29, [82, 90, 20, 14, 81, 32, 66], ⟨356, true, (52497/250000)⟩⟩, ⟨.polynomial 101, [76, 32, 9, 49, 47, 13, 61], ⟨178, true, (145383/1000000)⟩⟩, ⟨.polynomial 35, [52, 15, 92, 84, 34, 83, 74], ⟨568, true, (252397/1000000)⟩⟩, ⟨.polynomial 36, [52, 84, 90, 87, 91, 85, 66], ⟨456, true, (51719/250000)⟩⟩, ⟨.polynomial 37, [92, 39, 89, 88, 52, 85, 67], ⟨467, true, (73161/500000)⟩⟩]
def state59 : List Endpoint := [⟨467, true, (73161/500000)⟩, ⟨456, true, (51719/250000)⟩, ⟨568, true, (252397/1000000)⟩, ⟨178, true, (145383/1000000)⟩, ⟨356, true, (52497/250000)⟩, ⟨379, true, (112761/1000000)⟩, ⟨168, true, (37293/250000)⟩, ⟨149, true, (101143/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 103, [36, 46, 52, 48, 17, 86, 62], ⟨346, true, (176513/1000000)⟩⟩, ⟨.polynomial 104, [8, 49, 16, 0, 36, 87, 67], ⟨369, true, (112059/1000000)⟩⟩, ⟨.polynomial 38, [30, 9, 82, 38, 29, 85, 62], ⟨279, true, (48403/250000)⟩⟩, ⟨.polynomial 105, [91, 23, 20, 89, 97, 29, 52], ⟨234, true, (743/4000)⟩⟩, ⟨.polynomial 106, [58, 55, 88, 46, 33, 87, 69], ⟨157, true, (28449/250000)⟩⟩, ⟨.polynomial 107, [105, 7, 36, 100, 61, 51, 83], ⟨268, true, (3489/31250)⟩⟩, ⟨.polynomial 109, [28, 86, 88, 39, 102, 22, 50], ⟨59, true, (192899/1000000)⟩⟩, ⟨.polynomial 46, [63, 87, 98, 39, 104, 34, 65], ⟨27, true, (10203/62500)⟩⟩]
def state60 : List Endpoint := [⟨27, true, (10203/62500)⟩, ⟨59, true, (192899/1000000)⟩, ⟨268, true, (3489/31250)⟩, ⟨157, true, (28449/250000)⟩, ⟨234, true, (743/4000)⟩, ⟨279, true, (48403/250000)⟩, ⟨369, true, (112059/1000000)⟩, ⟨346, true, (176513/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 47, [63, 88, 89, 40, 105, 55, 66], ⟨67, true, (60501/500000)⟩⟩, ⟨.polynomial 49, [1, 106, 100], ⟨25, true, (5457/15625)⟩⟩, ⟨.polynomial 51, [33, 1, 49], ⟨37, true, (174589/500000)⟩⟩, ⟨.polynomial 55, [108, 2, 92], ⟨56, true, (153501/500000)⟩⟩, ⟨.polynomial 117, [0, 84, 107], ⟨568, false, (476493/1000000)⟩⟩, ⟨.polynomial 57, [25, 108, 19], ⟨18, true, (202431/500000)⟩⟩, ⟨.polynomial 111, [5, 109, 64], ⟨78, true, (73077/200000)⟩⟩, ⟨.polynomial 58, [63, 107, 19], ⟨235, true, (434211/1000000)⟩⟩]
def state61 : List Endpoint := [⟨235, true, (434211/1000000)⟩, ⟨78, true, (73077/200000)⟩, ⟨18, true, (202431/500000)⟩, ⟨568, false, (476493/1000000)⟩, ⟨56, true, (153501/500000)⟩, ⟨37, true, (174589/500000)⟩, ⟨25, true, (5457/15625)⟩, ⟨67, true, (60501/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 60, [109, 108, 17], ⟨245, true, (98219/250000)⟩⟩, ⟨.polynomial 61, [110, 107, 17], ⟨247, true, (166161/500000)⟩⟩, ⟨.polynomial 62, [109, 15, 61], ⟨259, true, (209077/500000)⟩⟩, ⟨.polynomial 63, [39, 13, 25], ⟨128, true, (8681/20000)⟩⟩, ⟨.polynomial 65, [14, 41, 67], ⟨289, true, (216243/500000)⟩⟩, ⟨.polynomial 66, [104, 21, 62], ⟨146, true, (19523/50000)⟩⟩, ⟨.polynomial 67, [105, 32, 25], ⟨148, true, (417/1000)⟩⟩, ⟨.polynomial 113, [18, 39, 26], ⟨158, true, (441619/1000000)⟩⟩]
def state62 : List Endpoint := [⟨158, true, (441619/1000000)⟩, ⟨148, true, (417/1000)⟩, ⟨146, true, (19523/50000)⟩, ⟨289, true, (216243/500000)⟩, ⟨128, true, (8681/20000)⟩, ⟨259, true, (209077/500000)⟩, ⟨247, true, (166161/500000)⟩, ⟨245, true, (98219/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 68, [40, 67, 104], ⟨589, true, (203491/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [104, 116, 122, 17, 49, 97], ⟨78, false, (149983/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [105, 117, 123, 18, 64, 10], ⟨357, true, (6799/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [105, 31, 15, 50, 123, 41, 109], ⟨169, true, (105841/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [106, 1, 125, 17, 124, 42, 110], ⟨179, true, (9689/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [106, 115, 41, 52, 63, 117, 6], ⟨468, true, (186769/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [107, 116, 42, 53, 67, 39, 6], ⟨568, true, (63257/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [108, 117, 43, 54, 16, 76, 34], ⟨678, true, (19201/125000)⟩⟩]
def state63 : List Endpoint := [⟨678, true, (19201/125000)⟩, ⟨568, true, (63257/250000)⟩, ⟨468, true, (186769/1000000)⟩, ⟨179, true, (9689/100000)⟩, ⟨169, true, (105841/1000000)⟩, ⟨357, true, (6799/40000)⟩, ⟨78, false, (149983/250000)⟩, ⟨589, true, (203491/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨678, true, (19201/125000)⟩, ⟨568, true, (63257/250000)⟩, ⟨468, true, (186769/1000000)⟩, ⟨179, true, (9689/100000)⟩, ⟨169, true, (105841/1000000)⟩, ⟨78, false, (149983/250000)⟩, ⟨589, true, (203491/500000)⟩, ⟨158, true, (441619/1000000)⟩, ⟨148, true, (417/1000)⟩, ⟨146, true, (19523/50000)⟩, ⟨289, true, (216243/500000)⟩, ⟨128, true, (8681/20000)⟩, ⟨259, true, (209077/500000)⟩, ⟨247, true, (166161/500000)⟩, ⟨245, true, (98219/250000)⟩, ⟨18, true, (202431/500000)⟩, ⟨568, false, (476493/1000000)⟩, ⟨56, true, (153501/500000)⟩, ⟨25, true, (5457/15625)⟩, ⟨67, true, (60501/500000)⟩, ⟨59, true, (192899/1000000)⟩, ⟨268, true, (3489/31250)⟩, ⟨157, true, (28449/250000)⟩, ⟨234, true, (743/4000)⟩, ⟨279, true, (48403/250000)⟩, ⟨369, true, (112059/1000000)⟩, ⟨467, true, (73161/500000)⟩, ⟨456, true, (51719/250000)⟩, ⟨178, true, (145383/1000000)⟩, ⟨356, true, (52497/250000)⟩, ⟨379, true, (112761/1000000)⟩, ⟨168, true, (37293/250000)⟩, ⟨149, true, (101143/1000000)⟩, ⟨389, true, (119223/1000000)⟩, ⟨358, true, (21063/200000)⟩, ⟨478, true, (178617/1000000)⟩, ⟨69, true, (6761/40000)⟩, ⟨16, true, (16269/100000)⟩, ⟨189, true, (125299/1000000)⟩, ⟨139, true, (129663/1000000)⟩, ⟨129, true, (105223/1000000)⟩, ⟨138, true, (146577/1000000)⟩, ⟨38, true, (101467/1000000)⟩, ⟨126, true, (17323/100000)⟩, ⟨237, true, (170567/500000)⟩, ⟨249, true, (7137/10000)⟩, ⟨124, true, (187747/250000)⟩, ⟨58, true, (751233/1000000)⟩, ⟨35, true, (716761/1000000)⟩, ⟨127, true, (61867/250000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (25825147441/31500500000)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 50, 51, 52, 62, 67, 68, 69, 70, 74, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [64, 72, 19, 88, 47, 1], ⟨578, true, (36561/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [64, 2, 87, 18, 49, 43], ⟨36, true, (111591/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [65, 3, 88, 19, 71, 36], ⟨356, false, (87921/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [66, 4, 89, 20, 65, 10], ⟨168, false, (362493/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 4, 90, 23, 95, 48, 89], ⟨236, true, (26293/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [64, 82, 48, 0, 29, 35, 8], ⟨679, true, (28671/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [65, 83, 49, 1, 16, 39, 44], ⟨689, true, (6583/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [65, 34, 90, 91, 52, 19], ⟨269, true, (79519/500000)⟩⟩]
def state64 : List Endpoint := [⟨269, true, (79519/500000)⟩, ⟨689, true, (6583/40000)⟩, ⟨679, true, (28671/250000)⟩, ⟨236, true, (26293/200000)⟩, ⟨168, false, (362493/1000000)⟩, ⟨356, false, (87921/200000)⟩, ⟨36, true, (111591/1000000)⟩, ⟨578, true, (36561/200000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 17, 51, 92, 93, 87, 49], ⟨368, true, (24671/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [66, 83, 58, 22, 66], ⟨127, false, (451173/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [67, 84, 59, 23, 95, 89, 51], ⟨378, true, (113313/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [68, 85, 60, 24, 56, 43], ⟨479, true, (4563/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [69, 86, 61, 25, 23, 64], ⟨178, false, (42693/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [65, 41, 48, 87, 88, 86, 19], ⟨579, true, (131779/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [65, 85, 2, 49, 60, 25, 54], ⟨127, true, (49789/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [66, 86, 3, 50, 24, 46, 19], ⟨167, true, (152113/1000000)⟩⟩]
def state65 : List Endpoint := [⟨167, true, (152113/1000000)⟩, ⟨127, true, (49789/200000)⟩, ⟨579, true, (131779/1000000)⟩, ⟨178, false, (42693/125000)⟩, ⟨479, true, (4563/40000)⟩, ⟨378, true, (113313/1000000)⟩, ⟨127, false, (451173/1000000)⟩, ⟨368, true, (24671/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [66, 87, 2, 15, 94, 57, 55], ⟨137, true, (19141/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [67, 88, 3, 16, 46, 8, 42], ⟨367, true, (11741/100000)⟩⟩, ⟨.polynomial 73, [0, 90], ⟨35, true, (35863/50000)⟩⟩, ⟨.polynomial 0, [91, 19], ⟨58, true, (376729/500000)⟩⟩, ⟨.polynomial 1, [101, 4], ⟨124, true, (751963/1000000)⟩⟩, ⟨.polynomial 74, [102, 15], ⟨249, true, (357267/500000)⟩⟩, ⟨.polynomial 76, [20, 59, 99], ⟨13, true, (367281/1000000)⟩⟩, ⟨.polynomial 78, [112, 109, 25], ⟨48, true, (372769/1000000)⟩⟩]
def state66 : List Endpoint := [⟨48, true, (372769/1000000)⟩, ⟨13, true, (367281/1000000)⟩, ⟨249, true, (357267/500000)⟩, ⟨124, true, (751963/1000000)⟩, ⟨58, true, (376729/500000)⟩, ⟨35, true, (35863/50000)⟩, ⟨367, true, (11741/100000)⟩, ⟨137, true, (19141/100000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 80, [43, 110, 24], ⟨78, true, (36761/100000)⟩⟩, ⟨.polynomial 81, [111, 61, 18], ⟨89, true, (2133/5000)⟩⟩, ⟨.polynomial 82, [21, 109, 55], ⟨235, true, (434453/1000000)⟩⟩, ⟨.polynomial 84, [22, 108, 9], ⟨237, true, (547/1600)⟩⟩, ⟨.polynomial 114, [85, 13, 102], ⟨247, false, (10691/20000)⟩⟩, ⟨.polynomial 87, [111, 53, 15], ⟨259, true, (418391/1000000)⟩⟩, ⟨.polynomial 88, [111, 51, 30], ⟨278, true, (22391/62500)⟩⟩, ⟨.polynomial 89, [52, 23, 24], ⟨289, true, (435261/1000000)⟩⟩]
def state67 : List Endpoint := [⟨289, true, (435261/1000000)⟩, ⟨278, true, (22391/62500)⟩, ⟨259, true, (418391/1000000)⟩, ⟨247, false, (10691/20000)⟩, ⟨237, true, (547/1600)⟩, ⟨235, true, (434453/1000000)⟩, ⟨89, true, (2133/5000)⟩, ⟨78, true, (36761/100000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 91, [106, 58, 16], ⟨146, true, (78287/200000)⟩⟩, ⟨.polynomial 93, [68, 21, 104], ⟨489, true, (96423/250000)⟩⟩, ⟨.polynomial 94, [56, 106, 18], ⟨156, true, (358909/1000000)⟩⟩, ⟨.polynomial 95, [107, 21, 29], ⟨569, true, (339463/1000000)⟩⟩, ⟨.polynomial 96, [35, 22, 107], ⟨589, true, (12737/31250)⟩⟩, ⟨.polynomial 97, [128, 17, 55, 79, 106], ⟨28, true, (963/8000)⟩⟩, ⟨.polynomial 7, [19, 124, 80, 55, 101], ⟨36, true, (27911/250000)⟩⟩, ⟨.polynomial 118, [19, 126, 59, 54, 100], ⟨15, true, (169047/1000000)⟩⟩]
def state68 : List Endpoint := [⟨15, true, (169047/1000000)⟩, ⟨36, true, (27911/250000)⟩, ⟨28, true, (963/8000)⟩, ⟨589, true, (12737/31250)⟩, ⟨569, true, (339463/1000000)⟩, ⟨156, true, (358909/1000000)⟩, ⟨489, true, (96423/250000)⟩, ⟨146, true, (78287/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨15, true, (169047/1000000)⟩, ⟨36, true, (27911/250000)⟩, ⟨28, true, (963/8000)⟩, ⟨589, true, (12737/31250)⟩, ⟨569, true, (339463/1000000)⟩, ⟨156, true, (358909/1000000)⟩, ⟨489, true, (96423/250000)⟩, ⟨146, true, (78287/200000)⟩, ⟨289, true, (435261/1000000)⟩, ⟨278, true, (22391/62500)⟩, ⟨259, true, (418391/1000000)⟩, ⟨247, false, (10691/20000)⟩, ⟨237, true, (547/1600)⟩, ⟨235, true, (434453/1000000)⟩, ⟨89, true, (2133/5000)⟩, ⟨78, true, (36761/100000)⟩, ⟨48, true, (372769/1000000)⟩, ⟨13, true, (367281/1000000)⟩, ⟨249, true, (357267/500000)⟩, ⟨124, true, (751963/1000000)⟩, ⟨58, true, (376729/500000)⟩, ⟨35, true, (35863/50000)⟩, ⟨367, true, (11741/100000)⟩, ⟨137, true, (19141/100000)⟩, ⟨167, true, (152113/1000000)⟩, ⟨127, true, (49789/200000)⟩, ⟨579, true, (131779/1000000)⟩, ⟨178, false, (42693/125000)⟩, ⟨378, true, (113313/1000000)⟩, ⟨127, false, (451173/1000000)⟩, ⟨368, true, (24671/250000)⟩, ⟨689, true, (6583/40000)⟩, ⟨236, true, (26293/200000)⟩, ⟨168, false, (362493/1000000)⟩, ⟨356, false, (87921/200000)⟩, ⟨678, true, (19201/125000)⟩, ⟨568, true, (63257/250000)⟩, ⟨179, true, (9689/100000)⟩, ⟨148, true, (417/1000)⟩, ⟨128, true, (8681/20000)⟩, ⟨247, true, (166161/500000)⟩, ⟨245, true, (98219/250000)⟩, ⟨568, false, (476493/1000000)⟩, ⟨56, true, (153501/500000)⟩, ⟨25, true, (5457/15625)⟩, ⟨59, true, (192899/1000000)⟩, ⟨234, true, (743/4000)⟩, ⟨178, true, (145383/1000000)⟩, ⟨168, true, (37293/250000)⟩, ⟨149, true, (101143/1000000)⟩, ⟨358, true, (21063/200000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (25825147441/31500500000)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 35, 36, 37, 40, 41, 43, 48, 51, 53, 54, 56, 57, 58, 60, 63, 68, 71, 72, 74, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 10, [85, 10, 18, 84, 59], ⟨269, true, (159189/1000000)⟩⟩, ⟨.polynomial 115, [20, 83, 86, 26, 12], ⟨126, true, (21767/125000)⟩⟩, ⟨.polynomial 11, [94, 52, 23, 88, 63], ⟨38, true, (50797/500000)⟩⟩, ⟨.polynomial 14, [82, 33, 53, 81, 37], ⟨138, true, (147851/1000000)⟩⟩, ⟨.polynomial 100, [50, 10, 22, 84, 58], ⟨248, true, (168441/1000000)⟩⟩, ⟨.polynomial 124, [46, 54, 24, 81, 62], ⟨145, true, (62561/500000)⟩⟩, ⟨.polynomial 19, [95, 42, 26, 79, 71], ⟨578, true, (18321/100000)⟩⟩, ⟨.polynomial 20, [98, 56, 95, 26, 75], ⟨129, true, (21073/200000)⟩⟩]
def state69 : List Endpoint := [⟨129, true, (21073/200000)⟩, ⟨578, true, (18321/100000)⟩, ⟨145, true, (62561/500000)⟩, ⟨248, true, (168441/1000000)⟩, ⟨138, true, (147851/1000000)⟩, ⟨38, true, (50797/500000)⟩, ⟨126, true, (21767/125000)⟩, ⟨269, true, (159189/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 21, [25, 82, 96, 87, 74], ⟨139, true, (130577/1000000)⟩⟩, ⟨.polynomial 125, [28, 83, 1, 3, 65], ⟨149, true, (101289/1000000)⟩⟩, ⟨.polynomial 121, [49, 47, 2, 57, 39], ⟨189, true, (31791/250000)⟩⟩, ⟨.polynomial 119, [54, 59, 98, 16, 53], ⟨16, true, (166161/1000000)⟩⟩, ⟨.polynomial 122, [55, 43, 99, 16, 54], ⟨69, true, (172289/1000000)⟩⟩, ⟨.polynomial 120, [53, 60, 22, 88, 42], ⟨478, true, (45233/250000)⟩⟩, ⟨.polynomial 24, [11, 91, 34, 94, 81], ⟨358, true, (21121/200000)⟩⟩, ⟨.polynomial 123, [0, 46, 45, 18, 57], ⟨389, true, (120887/1000000)⟩⟩]
def state70 : List Endpoint := [⟨389, true, (120887/1000000)⟩, ⟨358, true, (21121/200000)⟩, ⟨478, true, (45233/250000)⟩, ⟨69, true, (172289/1000000)⟩, ⟨16, true, (166161/1000000)⟩, ⟨189, true, (31791/250000)⟩, ⟨149, true, (101289/1000000)⟩, ⟨139, true, (130577/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 26, [94, 36, 46, 16, 12, 59, 86], ⟨168, true, (37691/250000)⟩⟩, ⟨.polynomial 27, [45, 62, 89, 38, 1, 106, 81], ⟨379, true, (113869/1000000)⟩⟩, ⟨.polynomial 29, [97, 105, 23, 15, 96, 38, 81], ⟨356, true, (21057/100000)⟩⟩, ⟨.polynomial 101, [91, 38, 8, 59, 56, 14, 76], ⟨178, true, (7331/50000)⟩⟩, ⟨.polynomial 35, [63, 16, 107, 99, 40, 98, 89], ⟨568, true, (31721/125000)⟩⟩, ⟨.polynomial 36, [62, 99, 105, 102, 106, 100, 81], ⟨456, true, (206881/1000000)⟩⟩, ⟨.polynomial 37, [107, 45, 104, 103, 62, 100, 82], ⟨467, true, (146497/1000000)⟩⟩, ⟨.polynomial 103, [42, 53, 61, 55, 18, 101, 78], ⟨346, true, (35679/200000)⟩⟩]
def state71 : List Endpoint := [⟨346, true, (35679/200000)⟩, ⟨467, true, (146497/1000000)⟩, ⟨456, true, (206881/1000000)⟩, ⟨568, true, (31721/125000)⟩, ⟨178, true, (7331/50000)⟩, ⟨356, true, (21057/100000)⟩, ⟨379, true, (113869/1000000)⟩, ⟨168, true, (37691/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 104, [14, 56, 16, 0, 42, 102, 82], ⟨369, true, (28113/250000)⟩⟩, ⟨.polynomial 38, [34, 15, 97, 44, 33, 100, 78], ⟨279, true, (97411/500000)⟩⟩, ⟨.polynomial 105, [106, 24, 21, 104, 112, 33, 59], ⟨234, true, (37663/200000)⟩⟩, ⟨.polynomial 106, [68, 64, 103, 52, 37, 102, 84], ⟨157, true, (28559/250000)⟩⟩, ⟨.polynomial 107, [120, 7, 41, 115, 72, 58, 98], ⟨268, true, (22469/200000)⟩⟩, ⟨.polynomial 109, [29, 101, 103, 44, 117, 22, 56], ⟨59, true, (98007/500000)⟩⟩, ⟨.polynomial 46, [74, 102, 113, 44, 119, 38, 81], ⟨27, true, (164833/1000000)⟩⟩, ⟨.polynomial 47, [74, 103, 104, 45, 120, 62, 82], ⟨67, true, (61121/500000)⟩⟩]
def state72 : List Endpoint := [⟨67, true, (61121/500000)⟩, ⟨27, true, (164833/1000000)⟩, ⟨59, true, (98007/500000)⟩, ⟨268, true, (22469/200000)⟩, ⟨157, true, (28559/250000)⟩, ⟨234, true, (37663/200000)⟩, ⟨279, true, (97411/500000)⟩, ⟨369, true, (28113/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨67, true, (61121/500000)⟩, ⟨27, true, (164833/1000000)⟩, ⟨59, true, (98007/500000)⟩, ⟨268, true, (22469/200000)⟩, ⟨157, true, (28559/250000)⟩, ⟨234, true, (37663/200000)⟩, ⟨279, true, (97411/500000)⟩, ⟨369, true, (28113/250000)⟩, ⟨467, true, (146497/1000000)⟩, ⟨456, true, (206881/1000000)⟩, ⟨178, true, (7331/50000)⟩, ⟨356, true, (21057/100000)⟩, ⟨379, true, (113869/1000000)⟩, ⟨168, true, (37691/250000)⟩, ⟨389, true, (120887/1000000)⟩, ⟨358, true, (21121/200000)⟩, ⟨478, true, (45233/250000)⟩, ⟨69, true, (172289/1000000)⟩, ⟨16, true, (166161/1000000)⟩, ⟨189, true, (31791/250000)⟩, ⟨149, true, (101289/1000000)⟩, ⟨139, true, (130577/1000000)⟩, ⟨129, true, (21073/200000)⟩, ⟨578, true, (18321/100000)⟩, ⟨145, true, (62561/500000)⟩, ⟨138, true, (147851/1000000)⟩, ⟨38, true, (50797/500000)⟩, ⟨126, true, (21767/125000)⟩, ⟨269, true, (159189/1000000)⟩, ⟨36, true, (27911/250000)⟩, ⟨28, true, (963/8000)⟩, ⟨237, true, (547/1600)⟩, ⟨48, true, (372769/1000000)⟩, ⟨249, true, (357267/500000)⟩, ⟨124, true, (751963/1000000)⟩, ⟨58, true, (376729/500000)⟩, ⟨35, true, (35863/50000)⟩, ⟨367, true, (11741/100000)⟩, ⟨167, true, (152113/1000000)⟩, ⟨127, true, (49789/200000)⟩, ⟨579, true, (131779/1000000)⟩, ⟨378, true, (113313/1000000)⟩, ⟨689, true, (6583/40000)⟩, ⟨236, true, (26293/200000)⟩, ⟨678, true, (19201/125000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 44, 48, 50, 51, 52, 53, 54, 56, 57, 58, 60, 63, 64, 67, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 49, [1, 82, 76], ⟨25, true, (350833/1000000)⟩⟩, ⟨.polynomial 51, [30, 1, 38], ⟨37, true, (5489/15625)⟩⟩, ⟨.polynomial 55, [84, 2, 68], ⟨56, true, (154121/500000)⟩⟩, ⟨.polynomial 117, [0, 60, 83], ⟨568, false, (475253/1000000)⟩⟩, ⟨.polynomial 57, [22, 84, 17], ⟨18, true, (16397/40000)⟩⟩, ⟨.polynomial 111, [5, 85, 49], ⟨78, true, (7377/20000)⟩⟩, ⟨.polynomial 58, [49, 83, 17], ⟨235, true, (87007/200000)⟩⟩, ⟨.polynomial 60, [85, 84, 16], ⟨245, true, (392881/1000000)⟩⟩]
def state73 : List Endpoint := [⟨245, true, (392881/1000000)⟩, ⟨235, true, (87007/200000)⟩, ⟨78, true, (7377/20000)⟩, ⟨18, true, (16397/40000)⟩, ⟨568, false, (475253/1000000)⟩, ⟨56, true, (154121/500000)⟩, ⟨37, true, (5489/15625)⟩, ⟨25, true, (350833/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 61, [86, 83, 16], ⟨247, true, (332497/1000000)⟩⟩, ⟨.polynomial 62, [85, 15, 49], ⟨259, true, (419601/1000000)⟩⟩, ⟨.polynomial 63, [37, 13, 23], ⟨128, true, (87449/200000)⟩⟩, ⟨.polynomial 65, [14, 39, 53], ⟨289, true, (436109/1000000)⟩⟩, ⟨.polynomial 66, [80, 20, 50], ⟨146, true, (39161/100000)⟩⟩, ⟨.polynomial 67, [81, 29, 23], ⟨148, true, (52569/125000)⟩⟩, ⟨.polynomial 113, [18, 37, 24], ⟨158, true, (222033/500000)⟩⟩, ⟨.polynomial 68, [38, 55, 80], ⟨589, true, (407989/1000000)⟩⟩]
def state74 : List Endpoint := [⟨589, true, (407989/1000000)⟩, ⟨158, true, (222033/500000)⟩, ⟨148, true, (52569/125000)⟩, ⟨146, true, (39161/100000)⟩, ⟨289, true, (436109/1000000)⟩, ⟨128, true, (87449/200000)⟩, ⟨259, true, (419601/1000000)⟩, ⟨247, true, (332497/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 126, [40], ⟨134, false, (437439/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [81, 93, 99, 18, 47, 74], ⟨78, false, (149959/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [82, 94, 100, 19, 54, 11], ⟨357, true, (170171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 30, 16, 48, 100, 40, 86], ⟨169, true, (53107/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 1, 102, 18, 101, 41, 87], ⟨179, true, (96987/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [83, 92, 39, 50, 53, 94, 7], ⟨468, true, (187831/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [84, 93, 40, 51, 57, 37, 7], ⟨568, true, (63537/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [85, 94, 41, 52, 17, 64, 33], ⟨678, true, (30991/200000)⟩⟩]
def state75 : List Endpoint := [⟨678, true, (30991/200000)⟩, ⟨568, true, (63537/250000)⟩, ⟨468, true, (187831/1000000)⟩, ⟨179, true, (96987/1000000)⟩, ⟨169, true, (53107/500000)⟩, ⟨357, true, (170171/1000000)⟩, ⟨78, false, (149959/250000)⟩, ⟨134, false, (437439/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [82, 90, 24, 106, 59, 1], ⟨578, true, (91707/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [82, 2, 105, 22, 61, 51], ⟨36, true, (13979/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [83, 3, 106, 23, 89, 41], ⟨356, false, (219057/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [84, 4, 107, 24, 83, 12], ⟨168, false, (22573/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 4, 108, 28, 113, 59, 107], ⟨236, true, (65793/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [82, 100, 56, 0, 35, 41, 8], ⟨679, true, (115227/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [83, 101, 57, 1, 18, 44, 49], ⟨689, true, (41639/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [83, 40, 108, 109, 64, 21], ⟨269, true, (159359/1000000)⟩⟩]
def state76 : List Endpoint := [⟨269, true, (159359/1000000)⟩, ⟨689, true, (41639/250000)⟩, ⟨679, true, (115227/1000000)⟩, ⟨236, true, (65793/500000)⟩, ⟨168, false, (22573/62500)⟩, ⟨356, false, (219057/500000)⟩, ⟨36, true, (13979/125000)⟩, ⟨578, true, (91707/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [83, 19, 59, 110, 111, 105, 57], ⟨368, true, (98819/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [84, 101, 72, 24, 84], ⟨127, false, (225499/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [85, 102, 73, 25, 113, 107, 59], ⟨378, true, (113807/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [86, 103, 74, 26, 68, 55], ⟨479, true, (114239/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [87, 104, 75, 27, 25, 83], ⟨178, false, (170527/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [84, 47, 53, 105, 106, 104, 21], ⟨579, true, (131903/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [84, 103, 2, 54, 72, 27, 60], ⟨127, true, (124897/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [85, 104, 3, 55, 26, 52, 19], ⟨167, true, (19101/125000)⟩⟩]
def state77 : List Endpoint := [⟨167, true, (19101/125000)⟩, ⟨127, true, (124897/500000)⟩, ⟨579, true, (131903/1000000)⟩, ⟨178, false, (170527/500000)⟩, ⟨479, true, (114239/1000000)⟩, ⟨378, true, (113807/1000000)⟩, ⟨127, false, (225499/500000)⟩, ⟨368, true, (98819/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨167, true, (19101/125000)⟩, ⟨127, true, (124897/500000)⟩, ⟨579, true, (131903/1000000)⟩, ⟨178, false, (170527/500000)⟩, ⟨378, true, (113807/1000000)⟩, ⟨127, false, (225499/500000)⟩, ⟨368, true, (98819/1000000)⟩, ⟨269, true, (159359/1000000)⟩, ⟨689, true, (41639/250000)⟩, ⟨679, true, (115227/1000000)⟩, ⟨236, true, (65793/500000)⟩, ⟨168, false, (22573/62500)⟩, ⟨356, false, (219057/500000)⟩, ⟨36, true, (13979/125000)⟩, ⟨578, true, (91707/500000)⟩, ⟨678, true, (30991/200000)⟩, ⟨568, true, (63537/250000)⟩, ⟨468, true, (187831/1000000)⟩, ⟨179, true, (96987/1000000)⟩, ⟨134, false, (437439/500000)⟩, ⟨148, true, (52569/125000)⟩, ⟨128, true, (87449/200000)⟩, ⟨247, true, (332497/1000000)⟩, ⟨245, true, (392881/1000000)⟩, ⟨18, true, (16397/40000)⟩, ⟨568, false, (475253/1000000)⟩, ⟨56, true, (154121/500000)⟩, ⟨25, true, (350833/1000000)⟩, ⟨67, true, (61121/500000)⟩, ⟨59, true, (98007/500000)⟩, ⟨268, true, (22469/200000)⟩, ⟨157, true, (28559/250000)⟩, ⟨234, true, (37663/200000)⟩, ⟨279, true, (97411/500000)⟩, ⟨369, true, (28113/250000)⟩, ⟨467, true, (146497/1000000)⟩, ⟨178, true, (7331/50000)⟩, ⟨356, true, (21057/100000)⟩, ⟨168, true, (37691/250000)⟩, ⟨358, true, (21121/200000)⟩, ⟨69, true, (172289/1000000)⟩, ⟨16, true, (166161/1000000)⟩, ⟨149, true, (101289/1000000)⟩, ⟨139, true, (130577/1000000)⟩, ⟨138, true, (147851/1000000)⟩, ⟨38, true, (50797/500000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 26, 29, 31, 32, 35, 36, 37, 39, 40, 42, 43, 44, 45, 46, 47, 48, 50, 51, 53, 55, 57, 58, 60, 61, 65, 66, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [46, 66, 2, 14, 73, 44, 43], ⟨137, true, (12017/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [47, 67, 3, 15, 38, 7, 35], ⟨367, true, (117687/1000000)⟩⟩, ⟨.polynomial 73, [0, 69], ⟨35, true, (717537/1000000)⟩⟩, ⟨.polynomial 0, [70, 18], ⟨58, true, (150961/200000)⟩⟩, ⟨.polynomial 1, [80, 4], ⟨124, true, (376329/500000)⟩⟩, ⟨.polynomial 74, [81, 14], ⟨249, true, (715077/1000000)⟩⟩, ⟨.polynomial 76, [19, 47, 78], ⟨13, true, (370993/1000000)⟩⟩, ⟨.polynomial 78, [91, 88, 24], ⟨48, true, (373831/1000000)⟩⟩]
def state78 : List Endpoint := [⟨48, true, (373831/1000000)⟩, ⟨13, true, (370993/1000000)⟩, ⟨249, true, (715077/1000000)⟩, ⟨124, true, (376329/500000)⟩, ⟨58, true, (150961/200000)⟩, ⟨35, true, (717537/1000000)⟩, ⟨367, true, (117687/1000000)⟩, ⟨137, true, (12017/62500)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 80, [36, 89, 23], ⟨78, true, (370197/1000000)⟩⟩, ⟨.polynomial 81, [90, 49, 17], ⟨89, true, (86369/200000)⟩⟩, ⟨.polynomial 82, [20, 88, 47], ⟨235, true, (108789/250000)⟩⟩, ⟨.polynomial 84, [21, 87, 9], ⟨237, true, (342273/1000000)⟩⟩, ⟨.polynomial 114, [64, 13, 81], ⟨247, false, (533701/1000000)⟩⟩, ⟨.polynomial 87, [90, 46, 15], ⟨259, true, (16789/40000)⟩⟩, ⟨.polynomial 88, [90, 44, 29], ⟨278, true, (3603/10000)⟩⟩, ⟨.polynomial 89, [45, 22, 23], ⟨289, true, (21913/50000)⟩⟩]
def state79 : List Endpoint := [⟨289, true, (21913/50000)⟩, ⟨278, true, (3603/10000)⟩, ⟨259, true, (16789/40000)⟩, ⟨247, false, (533701/1000000)⟩, ⟨237, true, (342273/1000000)⟩, ⟨235, true, (108789/250000)⟩, ⟨89, true, (86369/200000)⟩, ⟨78, true, (370197/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 91, [85, 51, 16], ⟨146, true, (78461/200000)⟩⟩, ⟨.polynomial 94, [48, 84, 17], ⟨156, true, (90011/250000)⟩⟩, ⟨.polynomial 95, [85, 20, 27], ⟨569, true, (34013/100000)⟩⟩, ⟨.polynomial 96, [33, 21, 85], ⟨589, true, (408317/1000000)⟩⟩, ⟨.polynomial 7, [17, 101, 65, 46, 78], ⟨36, true, (55931/500000)⟩⟩, ⟨.polynomial 118, [17, 103, 50, 45, 77], ⟨15, true, (171761/1000000)⟩⟩, ⟨.polynomial 10, [101, 8, 16, 100, 75], ⟨269, true, (159453/1000000)⟩⟩, ⟨.polynomial 115, [18, 99, 102, 24, 10], ⟨126, true, (87341/500000)⟩⟩]
def state80 : List Endpoint := [⟨126, true, (87341/500000)⟩, ⟨269, true, (159453/1000000)⟩, ⟨15, true, (171761/1000000)⟩, ⟨36, true, (55931/500000)⟩, ⟨589, true, (408317/1000000)⟩, ⟨569, true, (34013/100000)⟩, ⟨156, true, (90011/250000)⟩, ⟨146, true, (78461/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 11, [110, 63, 21, 104, 79], ⟨38, true, (3177/31250)⟩⟩, ⟨.polynomial 14, [98, 31, 64, 97, 37], ⟨138, true, (37147/250000)⟩⟩, ⟨.polynomial 127, [58, 46, 21, 100, 45], ⟨248, true, (17053/100000)⟩⟩, ⟨.polynomial 124, [50, 69, 22, 97, 78], ⟨145, true, (62631/500000)⟩⟩, ⟨.polynomial 19, [111, 44, 24, 95, 87], ⟨578, true, (183659/1000000)⟩⟩, ⟨.polynomial 20, [114, 71, 111, 24, 91], ⟨129, true, (105469/1000000)⟩⟩, ⟨.polynomial 21, [23, 98, 112, 103, 90], ⟨139, true, (1311/10000)⟩⟩, ⟨.polynomial 125, [26, 99, 1, 3, 81], ⟨149, true, (50701/500000)⟩⟩]
def state81 : List Endpoint := [⟨149, true, (50701/500000)⟩, ⟨139, true, (1311/10000)⟩, ⟨129, true, (105469/1000000)⟩, ⟨578, true, (183659/1000000)⟩, ⟨145, true, (62631/500000)⟩, ⟨248, true, (17053/100000)⟩, ⟨138, true, (37147/250000)⟩, ⟨38, true, (3177/31250)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 121, [53, 50, 2, 68, 37], ⟨189, true, (128317/1000000)⟩⟩, ⟨.polynomial 119, [59, 71, 114, 15, 58], ⟨16, true, (84119/500000)⟩⟩, ⟨.polynomial 122, [60, 42, 115, 15, 59], ⟨69, true, (21823/125000)⟩⟩, ⟨.polynomial 120, [57, 71, 20, 104, 40], ⟨478, true, (22799/125000)⟩⟩, ⟨.polynomial 24, [11, 107, 32, 110, 97], ⟨358, true, (5289/50000)⟩⟩, ⟨.polynomial 123, [0, 45, 43, 17, 62], ⟨389, true, (30493/250000)⟩⟩, ⟨.polynomial 26, [110, 34, 44, 16, 12, 64, 102], ⟨168, true, (37927/250000)⟩⟩, ⟨.polynomial 27, [43, 68, 105, 36, 1, 122, 97], ⟨379, true, (57263/500000)⟩⟩]
def state82 : List Endpoint := [⟨379, true, (57263/500000)⟩, ⟨168, true, (37927/250000)⟩, ⟨389, true, (30493/250000)⟩, ⟨358, true, (5289/50000)⟩, ⟨478, true, (22799/125000)⟩, ⟨69, true, (21823/125000)⟩, ⟨16, true, (84119/500000)⟩, ⟨189, true, (128317/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨379, true, (57263/500000)⟩, ⟨168, true, (37927/250000)⟩, ⟨389, true, (30493/250000)⟩, ⟨358, true, (5289/50000)⟩, ⟨478, true, (22799/125000)⟩, ⟨69, true, (21823/125000)⟩, ⟨16, true, (84119/500000)⟩, ⟨189, true, (128317/1000000)⟩, ⟨149, true, (50701/500000)⟩, ⟨139, true, (1311/10000)⟩, ⟨129, true, (105469/1000000)⟩, ⟨578, true, (183659/1000000)⟩, ⟨145, true, (62631/500000)⟩, ⟨248, true, (17053/100000)⟩, ⟨138, true, (37147/250000)⟩, ⟨38, true, (3177/31250)⟩, ⟨126, true, (87341/500000)⟩, ⟨269, true, (159453/1000000)⟩, ⟨15, true, (171761/1000000)⟩, ⟨36, true, (55931/500000)⟩, ⟨156, true, (90011/250000)⟩, ⟨146, true, (78461/200000)⟩, ⟨289, true, (21913/50000)⟩, ⟨278, true, (3603/10000)⟩, ⟨259, true, (16789/40000)⟩, ⟨237, true, (342273/1000000)⟩, ⟨235, true, (108789/250000)⟩, ⟨89, true, (86369/200000)⟩, ⟨78, true, (370197/1000000)⟩, ⟨48, true, (373831/1000000)⟩, ⟨249, true, (715077/1000000)⟩, ⟨124, true, (376329/500000)⟩, ⟨58, true, (150961/200000)⟩, ⟨35, true, (717537/1000000)⟩, ⟨367, true, (117687/1000000)⟩, ⟨137, true, (12017/62500)⟩, ⟨167, true, (19101/125000)⟩, ⟨127, true, (124897/500000)⟩, ⟨579, true, (131903/1000000)⟩, ⟨178, false, (170527/500000)⟩, ⟨378, true, (113807/1000000)⟩, ⟨368, true, (98819/1000000)⟩, ⟨689, true, (41639/250000)⟩, ⟨236, true, (65793/500000)⟩, ⟨168, false, (22573/62500)⟩, ⟨678, true, (30991/200000)⟩, ⟨179, true, (96987/1000000)⟩, ⟨148, true, (52569/125000)⟩, ⟨247, true, (332497/1000000)⟩, ⟨245, true, (392881/1000000)⟩, ⟨56, true, (154121/500000)⟩, ⟨25, true, (350833/1000000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨128, false, (51098676449/63001000000)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 48, 50, 51, 55, 58, 60, 62, 63, 66, 67, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 29, [79, 87, 20, 15, 78, 32, 63], ⟨356, true, (210923/1000000)⟩⟩, ⟨.polynomial 101, [73, 32, 8, 49, 47, 14, 58], ⟨178, true, (147407/1000000)⟩⟩, ⟨.polynomial 35, [52, 16, 89, 81, 34, 80, 71], ⟨568, true, (12729/50000)⟩⟩, ⟨.polynomial 36, [52, 81, 87, 84, 88, 82, 63], ⟨456, true, (103441/500000)⟩⟩, ⟨.polynomial 37, [89, 39, 86, 85, 52, 82, 64], ⟨467, true, (146643/1000000)⟩⟩, ⟨.polynomial 103, [36, 46, 52, 48, 18, 83, 60], ⟨346, true, (179483/1000000)⟩⟩, ⟨.polynomial 104, [14, 49, 16, 0, 36, 84, 64], ⟨369, true, (112693/1000000)⟩⟩, ⟨.polynomial 38, [30, 15, 79, 38, 29, 82, 61], ⟨279, true, (24451/125000)⟩⟩]
def state83 : List Endpoint := [⟨279, true, (24451/125000)⟩, ⟨369, true, (112693/1000000)⟩, ⟨346, true, (179483/1000000)⟩, ⟨467, true, (146643/1000000)⟩, ⟨456, true, (103441/500000)⟩, ⟨568, true, (12729/50000)⟩, ⟨178, true, (147407/1000000)⟩, ⟨356, true, (210923/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 105, [88, 24, 21, 86, 94, 29, 52], ⟨234, true, (189909/1000000)⟩⟩, ⟨.polynomial 106, [58, 55, 85, 46, 33, 84, 66], ⟨157, true, (7157/62500)⟩⟩, ⟨.polynomial 107, [102, 7, 36, 97, 61, 51, 80], ⟨268, true, (56369/500000)⟩⟩, ⟨.polynomial 109, [29, 83, 85, 39, 99, 22, 50], ⟨59, true, (24733/125000)⟩⟩, ⟨.polynomial 46, [63, 84, 95, 39, 101, 34, 64], ⟨27, true, (16617/100000)⟩⟩, ⟨.polynomial 47, [63, 85, 86, 40, 102, 55, 65], ⟨67, true, (24679/200000)⟩⟩, ⟨.polynomial 49, [1, 103, 97], ⟨25, true, (35217/100000)⟩⟩, ⟨.polynomial 51, [34, 1, 49], ⟨37, true, (22059/62500)⟩⟩]
def state84 : List Endpoint := [⟨37, true, (22059/62500)⟩, ⟨25, true, (35217/100000)⟩, ⟨67, true, (24679/200000)⟩, ⟨27, true, (16617/100000)⟩, ⟨59, true, (24733/125000)⟩, ⟨268, true, (56369/500000)⟩, ⟨157, true, (7157/62500)⟩, ⟨234, true, (189909/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 55, [105, 2, 89], ⟨56, true, (61879/200000)⟩⟩, ⟨.polynomial 117, [0, 81, 104], ⟨568, false, (4741/10000)⟩⟩, ⟨.polynomial 57, [24, 105, 19], ⟨18, true, (206473/500000)⟩⟩, ⟨.polynomial 111, [5, 106, 64], ⟨78, true, (7427/20000)⟩⟩, ⟨.polynomial 58, [63, 104, 19], ⟨235, true, (435509/1000000)⟩⟩, ⟨.polynomial 60, [106, 105, 17], ⟨245, true, (196441/500000)⟩⟩, ⟨.polynomial 61, [107, 104, 17], ⟨247, true, (332643/1000000)⟩⟩, ⟨.polynomial 62, [106, 15, 61], ⟨259, true, (420511/1000000)⟩⟩]
def state85 : List Endpoint := [⟨259, true, (420511/1000000)⟩, ⟨247, true, (332643/1000000)⟩, ⟨245, true, (196441/500000)⟩, ⟨235, true, (435509/1000000)⟩, ⟨78, true, (7427/20000)⟩, ⟨18, true, (206473/500000)⟩, ⟨568, false, (4741/10000)⟩, ⟨56, true, (61879/200000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 63, [40, 13, 25], ⟨128, true, (54891/125000)⟩⟩, ⟨.polynomial 65, [14, 42, 67], ⟨289, true, (438747/1000000)⟩⟩, ⟨.polynomial 66, [101, 21, 62], ⟨146, true, (392451/1000000)⟩⟩, ⟨.polynomial 67, [102, 31, 25], ⟨148, true, (422799/1000000)⟩⟩, ⟨.polynomial 113, [18, 39, 26], ⟨158, true, (222789/500000)⟩⟩, ⟨.polynomial 68, [40, 67, 101], ⟨589, true, (204281/500000)⟩⟩, ⟨.polynomial 126, [42], ⟨134, false, (437369/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [102, 114, 120, 18, 64, 10], ⟨357, true, (170281/1000000)⟩⟩]
def state86 : List Endpoint := [⟨357, true, (170281/1000000)⟩, ⟨134, false, (437369/500000)⟩, ⟨589, true, (204281/500000)⟩, ⟨158, true, (222789/500000)⟩, ⟨148, true, (422799/1000000)⟩, ⟨146, true, (392451/1000000)⟩, ⟨289, true, (438747/1000000)⟩, ⟨128, true, (54891/125000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨357, true, (170281/1000000)⟩, ⟨134, false, (437369/500000)⟩, ⟨589, true, (204281/500000)⟩, ⟨158, true, (222789/500000)⟩, ⟨148, true, (422799/1000000)⟩, ⟨146, true, (392451/1000000)⟩, ⟨289, true, (438747/1000000)⟩, ⟨128, true, (54891/125000)⟩, ⟨259, true, (420511/1000000)⟩, ⟨247, true, (332643/1000000)⟩, ⟨245, true, (196441/500000)⟩, ⟨78, true, (7427/20000)⟩, ⟨18, true, (206473/500000)⟩, ⟨568, false, (4741/10000)⟩, ⟨56, true, (61879/200000)⟩, ⟨37, true, (22059/62500)⟩, ⟨25, true, (35217/100000)⟩, ⟨67, true, (24679/200000)⟩, ⟨59, true, (24733/125000)⟩, ⟨268, true, (56369/500000)⟩, ⟨157, true, (7157/62500)⟩, ⟨234, true, (189909/1000000)⟩, ⟨279, true, (24451/125000)⟩, ⟨369, true, (112693/1000000)⟩, ⟨467, true, (146643/1000000)⟩, ⟨456, true, (103441/500000)⟩, ⟨178, true, (147407/1000000)⟩, ⟨356, true, (210923/1000000)⟩, ⟨379, true, (57263/500000)⟩, ⟨168, true, (37927/250000)⟩, ⟨389, true, (30493/250000)⟩, ⟨358, true, (5289/50000)⟩, ⟨478, true, (22799/125000)⟩, ⟨69, true, (21823/125000)⟩, ⟨16, true, (84119/500000)⟩, ⟨189, true, (128317/1000000)⟩, ⟨149, true, (50701/500000)⟩, ⟨139, true, (1311/10000)⟩, ⟨129, true, (105469/1000000)⟩, ⟨138, true, (37147/250000)⟩, ⟨38, true, (3177/31250)⟩, ⟨126, true, (87341/500000)⟩, ⟨36, true, (55931/500000)⟩, ⟨237, true, (342273/1000000)⟩, ⟨48, true, (373831/1000000)⟩, ⟨249, true, (715077/1000000)⟩, ⟨124, true, (376329/500000)⟩, ⟨58, true, (150961/200000)⟩, ⟨35, true, (717537/1000000)⟩, ⟨127, true, (124897/500000)⟩, ⟨378, true, (113807/1000000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 46, 47, 48, 51, 57, 61, 62, 63, 64, 65, 69, 72, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 27, 14, 42, 86, 37, 72], ⟨169, true, (6653/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 1, 88, 16, 87, 38, 73], ⟨179, true, (48521/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [69, 78, 36, 44, 46, 80, 6], ⟨468, true, (18847/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 79, 37, 45, 50, 34, 6], ⟨568, true, (254827/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [71, 80, 38, 46, 15, 54, 30], ⟨678, true, (9737/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [68, 76, 22, 92, 52, 1], ⟨578, true, (91891/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [68, 2, 91, 20, 54, 46], ⟨36, true, (5601/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [69, 3, 92, 21, 75, 38], ⟨356, false, (10919/25000)⟩⟩]
def state87 : List Endpoint := [⟨356, false, (10919/25000)⟩, ⟨36, true, (5601/50000)⟩, ⟨578, true, (91891/500000)⟩, ⟨678, true, (9737/62500)⟩, ⟨568, true, (254827/1000000)⟩, ⟨468, true, (18847/100000)⟩, ⟨179, true, (48521/500000)⟩, ⟨169, true, (6653/62500)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [70, 4, 93, 22, 69, 11], ⟨168, false, (360017/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [71, 3, 20, 96, 71], ⟨78, false, (599713/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 95, 27, 100, 53, 94], ⟨236, true, (26331/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 87, 52, 0, 33, 39, 9], ⟨679, true, (57779/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [70, 88, 53, 1, 18, 42, 47], ⟨689, true, (83937/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [70, 38, 95, 96, 58, 21], ⟨269, true, (159563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 19, 55, 97, 98, 92, 53], ⟨368, true, (49449/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [71, 88, 64, 24, 71], ⟨127, false, (112713/250000)⟩⟩]
def state88 : List Endpoint := [⟨127, false, (112713/250000)⟩, ⟨368, true, (49449/500000)⟩, ⟨269, true, (159563/1000000)⟩, ⟨689, true, (83937/500000)⟩, ⟨679, true, (57779/500000)⟩, ⟨236, true, (26331/200000)⟩, ⟨78, false, (599713/1000000)⟩, ⟨168, false, (360017/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [72, 89, 65, 25, 100, 94, 55], ⟨378, true, (7131/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [73, 90, 66, 26, 62, 53], ⟨479, true, (28589/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [74, 91, 67, 27, 25, 71], ⟨178, false, (340729/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [72, 45, 51, 92, 93, 91, 21], ⟨579, true, (65987/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [72, 90, 2, 52, 66, 27, 58], ⟨127, true, (7823/31250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [73, 91, 3, 53, 26, 50, 20], ⟨167, true, (153253/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [73, 92, 2, 16, 99, 61, 59], ⟨137, true, (192767/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [74, 93, 3, 17, 50, 8, 46], ⟨367, true, (58927/500000)⟩⟩]
def state89 : List Endpoint := [⟨367, true, (58927/500000)⟩, ⟨137, true, (192767/1000000)⟩, ⟨167, true, (153253/1000000)⟩, ⟨127, true, (7823/31250)⟩, ⟨579, true, (65987/500000)⟩, ⟨178, false, (340729/1000000)⟩, ⟨479, true, (28589/250000)⟩, ⟨378, true, (7131/62500)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 73, [0, 95], ⟨35, true, (89713/125000)⟩⟩, ⟨.polynomial 0, [96, 20], ⟨58, true, (377821/500000)⟩⟩, ⟨.polynomial 1, [106, 4], ⟨124, true, (753103/1000000)⟩⟩, ⟨.polynomial 74, [107, 15], ⟨249, true, (44713/62500)⟩⟩, ⟨.polynomial 76, [21, 62, 104], ⟨13, true, (186629/500000)⟩⟩, ⟨.polynomial 78, [117, 114, 26], ⟨48, true, (37447/100000)⟩⟩, ⟨.polynomial 80, [47, 115, 25], ⟨78, true, (372187/1000000)⟩⟩, ⟨.polynomial 81, [116, 64, 18], ⟨89, true, (217729/500000)⟩⟩]
def state90 : List Endpoint := [⟨89, true, (217729/500000)⟩, ⟨78, true, (372187/1000000)⟩, ⟨48, true, (37447/100000)⟩, ⟨13, true, (186629/500000)⟩, ⟨249, true, (44713/62500)⟩, ⟨124, true, (753103/1000000)⟩, ⟨58, true, (377821/500000)⟩, ⟨35, true, (89713/125000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨89, true, (217729/500000)⟩, ⟨78, true, (372187/1000000)⟩, ⟨48, true, (37447/100000)⟩, ⟨13, true, (186629/500000)⟩, ⟨249, true, (44713/62500)⟩, ⟨124, true, (753103/1000000)⟩, ⟨58, true, (377821/500000)⟩, ⟨35, true, (89713/125000)⟩, ⟨367, true, (58927/500000)⟩, ⟨137, true, (192767/1000000)⟩, ⟨167, true, (153253/1000000)⟩, ⟨127, true, (7823/31250)⟩, ⟨579, true, (65987/500000)⟩, ⟨178, false, (340729/1000000)⟩, ⟨378, true, (7131/62500)⟩, ⟨127, false, (112713/250000)⟩, ⟨368, true, (49449/500000)⟩, ⟨269, true, (159563/1000000)⟩, ⟨689, true, (83937/500000)⟩, ⟨679, true, (57779/500000)⟩, ⟨236, true, (26331/200000)⟩, ⟨168, false, (360017/1000000)⟩, ⟨356, false, (10919/25000)⟩, ⟨578, true, (91891/500000)⟩, ⟨678, true, (9737/62500)⟩, ⟨568, true, (254827/1000000)⟩, ⟨179, true, (48521/500000)⟩, ⟨169, true, (6653/62500)⟩, ⟨134, false, (437369/500000)⟩, ⟨148, true, (422799/1000000)⟩, ⟨128, true, (54891/125000)⟩, ⟨247, true, (332643/1000000)⟩, ⟨245, true, (196441/500000)⟩, ⟨18, true, (206473/500000)⟩, ⟨568, false, (4741/10000)⟩, ⟨56, true, (61879/200000)⟩, ⟨25, true, (35217/100000)⟩, ⟨59, true, (24733/125000)⟩, ⟨268, true, (56369/500000)⟩, ⟨157, true, (7157/62500)⟩, ⟨234, true, (189909/1000000)⟩, ⟨279, true, (24451/125000)⟩, ⟨467, true, (146643/1000000)⟩, ⟨456, true, (103441/500000)⟩, ⟨178, true, (147407/1000000)⟩, ⟨356, true, (210923/1000000)⟩, ⟨168, true, (37927/250000)⟩, ⟨358, true, (5289/50000)⟩, ⟨149, true, (50701/500000)⟩, ⟨38, true, (3177/31250)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 30, 31, 33, 36, 39, 41, 42, 44, 45, 46, 48, 50, 51, 52, 53, 54, 56, 57, 58, 59, 61, 63, 68, 72, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 82, [20, 81, 45], ⟨235, true, (217789/500000)⟩⟩, ⟨.polynomial 84, [21, 80, 9], ⟨237, true, (342509/1000000)⟩⟩, ⟨.polynomial 114, [57, 13, 74], ⟨247, false, (533159/1000000)⟩⟩, ⟨.polynomial 87, [83, 44, 15], ⟨259, true, (210291/500000)⟩⟩, ⟨.polynomial 88, [83, 42, 28], ⟨278, true, (36153/100000)⟩⟩, ⟨.polynomial 89, [43, 22, 23], ⟨289, true, (17607/40000)⟩⟩, ⟨.polynomial 91, [78, 48, 16], ⟨146, true, (6139/15625)⟩⟩, ⟨.polynomial 94, [46, 77, 17], ⟨156, true, (72153/200000)⟩⟩]
def state91 : List Endpoint := [⟨156, true, (72153/200000)⟩, ⟨146, true, (6139/15625)⟩, ⟨289, true, (17607/40000)⟩, ⟨278, true, (36153/100000)⟩, ⟨259, true, (210291/500000)⟩, ⟨247, false, (533159/1000000)⟩, ⟨237, true, (342509/1000000)⟩, ⟨235, true, (217789/500000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 95, [78, 20, 27], ⟨569, true, (85133/250000)⟩⟩, ⟨.polynomial 96, [32, 21, 78], ⟨589, true, (102189/250000)⟩⟩, ⟨.polynomial 7, [17, 94, 59, 45, 71], ⟨36, true, (56019/500000)⟩⟩, ⟨.polynomial 118, [17, 96, 48, 44, 70], ⟨15, true, (173397/1000000)⟩⟩, ⟨.polynomial 10, [94, 8, 16, 93, 68], ⟨269, true, (7981/50000)⟩⟩, ⟨.polynomial 115, [18, 92, 95, 24, 10], ⟨126, true, (175031/1000000)⟩⟩, ⟨.polynomial 11, [103, 61, 21, 97, 72], ⟨38, true, (50853/500000)⟩⟩, ⟨.polynomial 14, [91, 31, 62, 90, 37], ⟨138, true, (149187/1000000)⟩⟩]
def state92 : List Endpoint := [⟨138, true, (149187/1000000)⟩, ⟨38, true, (50853/500000)⟩, ⟨126, true, (175031/1000000)⟩, ⟨269, true, (7981/50000)⟩, ⟨15, true, (173397/1000000)⟩, ⟨36, true, (56019/500000)⟩, ⟨589, true, (102189/250000)⟩, ⟨569, true, (85133/250000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 127, [56, 45, 21, 93, 44], ⟨248, true, (171859/1000000)⟩⟩, ⟨.polynomial 124, [49, 65, 22, 90, 71], ⟨145, true, (1567/12500)⟩⟩, ⟨.polynomial 19, [104, 43, 24, 88, 80], ⟨578, true, (36787/200000)⟩⟩, ⟨.polynomial 20, [107, 67, 104, 24, 84], ⟨129, true, (52769/500000)⟩⟩, ⟨.polynomial 21, [23, 91, 105, 96, 83], ⟨139, true, (131419/1000000)⟩⟩, ⟨.polynomial 125, [26, 92, 1, 3, 74], ⟨149, true, (25369/250000)⟩⟩, ⟨.polynomial 121, [52, 48, 2, 66, 37], ⟨189, true, (2016/15625)⟩⟩, ⟨.polynomial 119, [58, 69, 107, 15, 57], ⟨16, true, (169771/1000000)⟩⟩]
def state93 : List Endpoint := [⟨16, true, (169771/1000000)⟩, ⟨189, true, (2016/15625)⟩, ⟨149, true, (25369/250000)⟩, ⟨139, true, (131419/1000000)⟩, ⟨129, true, (52769/500000)⟩, ⟨578, true, (36787/200000)⟩, ⟨145, true, (1567/12500)⟩, ⟨248, true, (171859/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 122, [59, 42, 108, 15, 58], ⟨69, true, (5511/31250)⟩⟩, ⟨.polynomial 120, [56, 69, 20, 97, 40], ⟨478, true, (183333/1000000)⟩⟩, ⟨.polynomial 24, [11, 100, 32, 103, 90], ⟨358, true, (105889/1000000)⟩⟩, ⟨.polynomial 123, [0, 45, 43, 17, 61], ⟨389, true, (122761/1000000)⟩⟩, ⟨.polynomial 26, [103, 34, 44, 16, 12, 63, 95], ⟨168, true, (152403/1000000)⟩⟩, ⟨.polynomial 27, [43, 66, 98, 36, 1, 115, 90], ⟨379, true, (114933/1000000)⟩⟩, ⟨.polynomial 29, [106, 114, 22, 15, 105, 36, 90], ⟨356, true, (26393/125000)⟩⟩, ⟨.polynomial 30, [106, 35, 58, 71, 10, 113, 86], ⟨369, true, (28229/250000)⟩⟩]
def state94 : List Endpoint := [⟨369, true, (28229/250000)⟩, ⟨356, true, (26393/125000)⟩, ⟨379, true, (114933/1000000)⟩, ⟨168, true, (152403/1000000)⟩, ⟨389, true, (122761/1000000)⟩, ⟨358, true, (105889/1000000)⟩, ⟨478, true, (183333/1000000)⟩, ⟨69, true, (5511/31250)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 101, [101, 37, 9, 63, 58, 15, 86], ⟨178, true, (147901/1000000)⟩⟩, ⟨.polynomial 35, [68, 17, 117, 109, 39, 108, 99], ⟨568, true, (127619/500000)⟩⟩, ⟨.polynomial 37, [116, 43, 113, 112, 65, 109, 91], ⟨467, true, (146733/1000000)⟩⟩, ⟨.polynomial 38, [30, 13, 104, 40, 29, 107, 87], ⟨279, true, (1961/10000)⟩⟩, ⟨.polynomial 105, [113, 22, 19, 111, 119, 29, 57], ⟨234, true, (95551/500000)⟩⟩, ⟨.polynomial 106, [69, 63, 110, 48, 33, 109, 91], ⟨157, true, (22937/200000)⟩⟩, ⟨.polynomial 107, [127, 4, 37, 122, 74, 54, 105], ⟨268, true, (22607/200000)⟩⟩, ⟨.polynomial 109, [27, 108, 110, 40, 124, 20, 52], ⟨59, true, (199117/1000000)⟩⟩]
def state95 : List Endpoint := [⟨59, true, (199117/1000000)⟩, ⟨268, true, (22607/200000)⟩, ⟨157, true, (22937/200000)⟩, ⟨234, true, (95551/500000)⟩, ⟨279, true, (1961/10000)⟩, ⟨467, true, (146733/1000000)⟩, ⟨568, true, (127619/500000)⟩, ⟨178, true, (147901/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨59, true, (199117/1000000)⟩, ⟨268, true, (22607/200000)⟩, ⟨157, true, (22937/200000)⟩, ⟨234, true, (95551/500000)⟩, ⟨279, true, (1961/10000)⟩, ⟨467, true, (146733/1000000)⟩, ⟨178, true, (147901/1000000)⟩, ⟨369, true, (28229/250000)⟩, ⟨356, true, (26393/125000)⟩, ⟨379, true, (114933/1000000)⟩, ⟨168, true, (152403/1000000)⟩, ⟨389, true, (122761/1000000)⟩, ⟨358, true, (105889/1000000)⟩, ⟨478, true, (183333/1000000)⟩, ⟨69, true, (5511/31250)⟩, ⟨16, true, (169771/1000000)⟩, ⟨189, true, (2016/15625)⟩, ⟨149, true, (25369/250000)⟩, ⟨139, true, (131419/1000000)⟩, ⟨129, true, (52769/500000)⟩, ⟨578, true, (36787/200000)⟩, ⟨145, true, (1567/12500)⟩, ⟨138, true, (149187/1000000)⟩, ⟨38, true, (50853/500000)⟩, ⟨126, true, (175031/1000000)⟩, ⟨269, true, (7981/50000)⟩, ⟨36, true, (56019/500000)⟩, ⟨289, true, (17607/40000)⟩, ⟨237, true, (342509/1000000)⟩, ⟨89, true, (217729/500000)⟩, ⟨48, true, (37447/100000)⟩, ⟨249, true, (44713/62500)⟩, ⟨124, true, (753103/1000000)⟩, ⟨58, true, (377821/500000)⟩, ⟨35, true, (89713/125000)⟩, ⟨367, true, (58927/500000)⟩, ⟨167, true, (153253/1000000)⟩, ⟨127, true, (7823/31250)⟩, ⟨579, true, (65987/500000)⟩, ⟨378, true, (7131/62500)⟩, ⟨689, true, (83937/500000)⟩, ⟨236, true, (26331/200000)⟩, ⟨678, true, (9737/62500)⟩, ⟨245, true, (196441/500000)⟩, ⟨56, true, (61879/200000)⟩, ⟨25, true, (35217/100000)⟩, ⟨456, true, (103441/500000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 34, 38, 40, 42, 44, 45, 46, 47, 48, 50, 51, 52, 54, 58, 60, 64, 72, 75, 76, 83, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 46, [45, 66, 77, 29, 83, 27, 47], ⟨27, true, (33421/200000)⟩⟩, ⟨.polynomial 47, [45, 67, 68, 30, 84, 41, 48], ⟨67, true, (124223/1000000)⟩⟩, ⟨.polynomial 49, [1, 85, 79], ⟨25, true, (70621/200000)⟩⟩, ⟨.polynomial 51, [29, 1, 38], ⟨37, true, (70823/200000)⟩⟩, ⟨.polynomial 55, [87, 2, 71], ⟨56, true, (310223/1000000)⟩⟩, ⟨.polynomial 117, [0, 63, 86], ⟨568, false, (59159/125000)⟩⟩, ⟨.polynomial 57, [21, 87, 16], ⟨18, true, (207587/500000)⟩⟩, ⟨.polynomial 111, [5, 88, 49], ⟨78, true, (74603/200000)⟩⟩]
def state96 : List Endpoint := [⟨78, true, (74603/200000)⟩, ⟨18, true, (207587/500000)⟩, ⟨568, false, (59159/125000)⟩, ⟨56, true, (310223/1000000)⟩, ⟨37, true, (70823/200000)⟩, ⟨25, true, (70621/200000)⟩, ⟨67, true, (124223/1000000)⟩, ⟨27, true, (33421/200000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 58, [49, 86, 16], ⟨235, true, (435799/1000000)⟩⟩, ⟨.polynomial 61, [88, 85, 14], ⟨247, true, (332733/1000000)⟩⟩, ⟨.polynomial 62, [87, 14, 48], ⟨259, true, (210537/500000)⟩⟩, ⟨.polynomial 63, [35, 12, 21], ⟨128, true, (440469/1000000)⟩⟩, ⟨.polynomial 65, [13, 37, 52], ⟨289, true, (440529/1000000)⟩⟩, ⟨.polynomial 66, [82, 18, 49], ⟨146, true, (196493/500000)⟩⟩, ⟨.polynomial 67, [83, 27, 20], ⟨148, true, (212117/500000)⟩⟩, ⟨.polynomial 113, [17, 35, 21], ⟨158, true, (446521/1000000)⟩⟩]
def state97 : List Endpoint := [⟨158, true, (446521/1000000)⟩, ⟨148, true, (212117/500000)⟩, ⟨146, true, (196493/500000)⟩, ⟨289, true, (440529/1000000)⟩, ⟨128, true, (440469/1000000)⟩, ⟨259, true, (210537/500000)⟩, ⟨247, true, (332733/1000000)⟩, ⟨235, true, (435799/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 68, [36, 54, 82], ⟨589, true, (408909/1000000)⟩⟩, ⟨.polynomial 126, [38], ⟨134, false, (10933/12500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [83, 95, 101, 17, 52, 9], ⟨357, true, (170349/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 27, 14, 45, 101, 37, 87], ⟨169, true, (106597/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [84, 1, 103, 16, 102, 38, 88], ⟨179, true, (24269/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [84, 93, 36, 47, 51, 95, 6], ⟨468, true, (188891/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [85, 94, 37, 48, 55, 34, 6], ⟨568, true, (255271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [86, 95, 38, 49, 15, 62, 29], ⟨678, true, (156319/1000000)⟩⟩]
def state98 : List Endpoint := [⟨678, true, (156319/1000000)⟩, ⟨568, true, (255271/1000000)⟩, ⟨468, true, (188891/1000000)⟩, ⟨179, true, (24269/250000)⟩, ⟨169, true, (106597/1000000)⟩, ⟨357, true, (170349/1000000)⟩, ⟨134, false, (10933/12500)⟩, ⟨589, true, (408909/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [83, 91, 22, 107, 57, 1], ⟨578, true, (11501/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [83, 2, 106, 20, 59, 48], ⟨36, true, (112149/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [84, 3, 107, 21, 90, 38], ⟨356, false, (217897/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [85, 4, 108, 22, 84, 11], ⟨168, false, (71841/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [86, 3, 20, 111, 86], ⟨78, false, (599479/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 5, 110, 27, 115, 57, 109], ⟨236, true, (131707/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [84, 102, 54, 0, 34, 39, 9], ⟨679, true, (23153/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [85, 103, 55, 1, 18, 42, 47], ⟨689, true, (168787/1000000)⟩⟩]
def state99 : List Endpoint := [⟨689, true, (168787/1000000)⟩, ⟨679, true, (23153/200000)⟩, ⟨236, true, (131707/1000000)⟩, ⟨78, false, (599479/1000000)⟩, ⟨168, false, (71841/200000)⟩, ⟨356, false, (217897/500000)⟩, ⟨36, true, (112149/1000000)⟩, ⟨578, true, (11501/62500)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [85, 78, 110, 111, 63, 21], ⟨269, true, (159689/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [85, 19, 57, 112, 113, 107, 55], ⟨368, true, (98961/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [86, 103, 71, 24, 86], ⟨127, false, (225381/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [87, 104, 72, 25, 115, 109, 57], ⟨378, true, (114329/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [88, 105, 73, 26, 67, 53], ⟨479, true, (11443/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [89, 106, 74, 27, 25, 86], ⟨178, false, (340509/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [87, 44, 51, 107, 108, 106, 21], ⟨579, true, (132017/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [87, 105, 2, 52, 71, 27, 58], ⟨127, true, (250707/1000000)⟩⟩]
def state100 : List Endpoint := [⟨127, true, (250707/1000000)⟩, ⟨579, true, (132017/1000000)⟩, ⟨178, false, (340509/1000000)⟩, ⟨479, true, (11443/100000)⟩, ⟨378, true, (114329/1000000)⟩, ⟨127, false, (225381/500000)⟩, ⟨368, true, (98961/1000000)⟩, ⟨269, true, (159689/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨127, true, (250707/1000000)⟩, ⟨579, true, (132017/1000000)⟩, ⟨178, false, (340509/1000000)⟩, ⟨479, true, (11443/100000)⟩, ⟨378, true, (114329/1000000)⟩, ⟨127, false, (225381/500000)⟩, ⟨368, true, (98961/1000000)⟩, ⟨269, true, (159689/1000000)⟩, ⟨689, true, (168787/1000000)⟩, ⟨679, true, (23153/200000)⟩, ⟨236, true, (131707/1000000)⟩, ⟨168, false, (71841/200000)⟩, ⟨356, false, (217897/500000)⟩, ⟨36, true, (112149/1000000)⟩, ⟨578, true, (11501/62500)⟩, ⟨678, true, (156319/1000000)⟩, ⟨568, true, (255271/1000000)⟩, ⟨468, true, (188891/1000000)⟩, ⟨179, true, (24269/250000)⟩, ⟨169, true, (106597/1000000)⟩, ⟨134, false, (10933/12500)⟩, ⟨148, true, (212117/500000)⟩, ⟨146, true, (196493/500000)⟩, ⟨128, true, (440469/1000000)⟩, ⟨247, true, (332733/1000000)⟩, ⟨18, true, (207587/500000)⟩, ⟨568, false, (59159/125000)⟩, ⟨56, true, (310223/1000000)⟩, ⟨25, true, (70621/200000)⟩, ⟨67, true, (124223/1000000)⟩, ⟨59, true, (199117/1000000)⟩, ⟨268, true, (22607/200000)⟩, ⟨157, true, (22937/200000)⟩, ⟨234, true, (95551/500000)⟩, ⟨279, true, (1961/10000)⟩, ⟨467, true, (146733/1000000)⟩, ⟨178, true, (147901/1000000)⟩, ⟨369, true, (28229/250000)⟩, ⟨356, true, (26393/125000)⟩, ⟨168, true, (152403/1000000)⟩, ⟨358, true, (105889/1000000)⟩, ⟨478, true, (183333/1000000)⟩, ⟨69, true, (5511/31250)⟩, ⟨16, true, (169771/1000000)⟩, ⟨149, true, (25369/250000)⟩, ⟨139, true, (131419/1000000)⟩, ⟨138, true, (149187/1000000)⟩, ⟨38, true, (50853/500000)⟩, ⟨245, true, (196441/500000)⟩, ⟨456, true, (103441/500000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 25, 26, 28, 30, 33, 34, 35, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 52, 53, 54, 55, 57, 58, 62, 63, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [51, 69, 3, 41, 22, 39, 19], ⟨167, true, (153551/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [51, 70, 2, 15, 77, 47, 46], ⟨137, true, (193097/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [52, 71, 3, 16, 40, 8, 39], ⟨367, true, (117987/1000000)⟩⟩, ⟨.polynomial 73, [0, 73], ⟨35, true, (717837/1000000)⟩⟩, ⟨.polynomial 0, [74, 19], ⟨58, true, (756169/1000000)⟩⟩, ⟨.polynomial 1, [84, 4], ⟨124, true, (753401/1000000)⟩⟩, ⟨.polynomial 74, [85, 15], ⟨249, true, (143123/200000)⟩⟩, ⟨.polynomial 76, [20, 50, 82], ⟨13, true, (9373/25000)⟩⟩]
def state101 : List Endpoint := [⟨13, true, (9373/25000)⟩, ⟨249, true, (143123/200000)⟩, ⟨124, true, (753401/1000000)⟩, ⟨58, true, (756169/1000000)⟩, ⟨35, true, (717837/1000000)⟩, ⟨367, true, (117987/1000000)⟩, ⟨137, true, (193097/1000000)⟩, ⟨167, true, (153551/1000000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 78, [95, 92, 25], ⟨48, true, (374891/1000000)⟩⟩, ⟨.polynomial 80, [38, 93, 24], ⟨78, true, (186771/500000)⟩⟩, ⟨.polynomial 81, [94, 52, 18], ⟨89, true, (438139/1000000)⟩⟩, ⟨.polynomial 82, [21, 92, 49], ⟨235, true, (435851/1000000)⟩⟩, ⟨.polynomial 84, [22, 91, 9], ⟨237, true, (171347/500000)⟩⟩, ⟨.polynomial 114, [68, 13, 85], ⟨247, false, (133197/250000)⟩⟩, ⟨.polynomial 87, [94, 48, 15], ⟨259, true, (421117/1000000)⟩⟩, ⟨.polynomial 88, [94, 46, 30], ⟨278, true, (181177/500000)⟩⟩]
def state102 : List Endpoint := [⟨278, true, (181177/500000)⟩, ⟨259, true, (421117/1000000)⟩, ⟨247, false, (133197/250000)⟩, ⟨237, true, (171347/500000)⟩, ⟨235, true, (435851/1000000)⟩, ⟨89, true, (438139/1000000)⟩, ⟨78, true, (186771/500000)⟩, ⟨48, true, (374891/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 89, [47, 23, 24], ⟨289, true, (441511/1000000)⟩⟩, ⟨.polynomial 91, [89, 52, 16], ⟨146, true, (98321/250000)⟩⟩, ⟨.polynomial 94, [50, 88, 17], ⟨156, true, (90309/250000)⟩⟩, ⟨.polynomial 95, [89, 20, 28], ⟨569, true, (170391/500000)⟩⟩, ⟨.polynomial 96, [34, 21, 89], ⟨589, true, (409033/1000000)⟩⟩, ⟨.polynomial 7, [17, 105, 68, 48, 82], ⟨36, true, (112163/1000000)⟩⟩, ⟨.polynomial 118, [17, 107, 52, 47, 81], ⟨15, true, (174549/1000000)⟩⟩, ⟨.polynomial 10, [105, 8, 16, 104, 79], ⟨269, true, (39931/250000)⟩⟩]
def state103 : List Endpoint := [⟨269, true, (39931/250000)⟩, ⟨15, true, (174549/1000000)⟩, ⟨36, true, (112163/1000000)⟩, ⟨589, true, (409033/1000000)⟩, ⟨569, true, (170391/500000)⟩, ⟨156, true, (90309/250000)⟩, ⟨146, true, (98321/250000)⟩, ⟨289, true, (441511/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 115, [18, 103, 106, 24, 10], ⟨126, true, (17527/100000)⟩⟩, ⟨.polynomial 11, [114, 65, 21, 108, 83], ⟨38, true, (12717/125000)⟩⟩, ⟨.polynomial 14, [102, 32, 66, 101, 38], ⟨138, true, (74811/500000)⟩⟩, ⟨.polynomial 127, [60, 48, 21, 104, 47], ⟨248, true, (108/625)⟩⟩, ⟨.polynomial 124, [76, 72, 22, 101, 82], ⟨145, true, (5017/40000)⟩⟩, ⟨.polynomial 19, [115, 45, 24, 99, 91], ⟨578, true, (184111/1000000)⟩⟩, ⟨.polynomial 20, [118, 74, 115, 24, 95], ⟨129, true, (6599/62500)⟩⟩, ⟨.polynomial 21, [23, 102, 116, 107, 94], ⟨139, true, (131653/1000000)⟩⟩]
def state104 : List Endpoint := [⟨139, true, (131653/1000000)⟩, ⟨129, true, (6599/62500)⟩, ⟨578, true, (184111/1000000)⟩, ⟨145, true, (5017/40000)⟩, ⟨248, true, (108/625)⟩, ⟨138, true, (74811/500000)⟩, ⟨38, true, (12717/125000)⟩, ⟨126, true, (17527/100000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 125, [26, 103, 1, 3, 85], ⟨149, true, (4061/40000)⟩⟩, ⟨.polynomial 121, [56, 51, 2, 69, 38], ⟨189, true, (64751/500000)⟩⟩, ⟨.polynomial 119, [61, 73, 118, 15, 60], ⟨16, true, (85441/500000)⟩⟩, ⟨.polynomial 122, [62, 43, 119, 15, 61], ⟨69, true, (88801/500000)⟩⟩, ⟨.polynomial 120, [60, 72, 20, 108, 41], ⟨478, true, (91967/500000)⟩⟩, ⟨.polynomial 24, [11, 111, 32, 114, 101], ⟨358, true, (52979/500000)⟩⟩, ⟨.polynomial 123, [0, 46, 44, 17, 64], ⟨389, true, (123317/1000000)⟩⟩, ⟨.polynomial 26, [114, 34, 45, 16, 12, 66, 106], ⟨168, true, (152897/1000000)⟩⟩]
def state105 : List Endpoint := [⟨168, true, (152897/1000000)⟩, ⟨389, true, (123317/1000000)⟩, ⟨358, true, (52979/500000)⟩, ⟨478, true, (91967/500000)⟩, ⟨69, true, (88801/500000)⟩, ⟨16, true, (85441/500000)⟩, ⟨189, true, (64751/500000)⟩, ⟨149, true, (4061/40000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨168, true, (152897/1000000)⟩, ⟨389, true, (123317/1000000)⟩, ⟨358, true, (52979/500000)⟩, ⟨478, true, (91967/500000)⟩, ⟨69, true, (88801/500000)⟩, ⟨16, true, (85441/500000)⟩, ⟨189, true, (64751/500000)⟩, ⟨149, true, (4061/40000)⟩, ⟨139, true, (131653/1000000)⟩, ⟨129, true, (6599/62500)⟩, ⟨578, true, (184111/1000000)⟩, ⟨145, true, (5017/40000)⟩, ⟨248, true, (108/625)⟩, ⟨138, true, (74811/500000)⟩, ⟨38, true, (12717/125000)⟩, ⟨126, true, (17527/100000)⟩, ⟨269, true, (39931/250000)⟩, ⟨15, true, (174549/1000000)⟩, ⟨36, true, (112163/1000000)⟩, ⟨156, true, (90309/250000)⟩, ⟨146, true, (98321/250000)⟩, ⟨289, true, (441511/1000000)⟩, ⟨278, true, (181177/500000)⟩, ⟨259, true, (421117/1000000)⟩, ⟨237, true, (171347/500000)⟩, ⟨235, true, (435851/1000000)⟩, ⟨89, true, (438139/1000000)⟩, ⟨78, true, (186771/500000)⟩, ⟨48, true, (374891/1000000)⟩, ⟨249, true, (143123/200000)⟩, ⟨124, true, (753401/1000000)⟩, ⟨58, true, (756169/1000000)⟩, ⟨35, true, (717837/1000000)⟩, ⟨367, true, (117987/1000000)⟩, ⟨137, true, (193097/1000000)⟩, ⟨167, true, (153551/1000000)⟩, ⟨127, true, (250707/1000000)⟩, ⟨579, true, (132017/1000000)⟩, ⟨178, false, (340509/1000000)⟩, ⟨378, true, (114329/1000000)⟩, ⟨368, true, (98961/1000000)⟩, ⟨689, true, (168787/1000000)⟩, ⟨236, true, (131707/1000000)⟩, ⟨168, false, (71841/200000)⟩, ⟨678, true, (156319/1000000)⟩, ⟨179, true, (24269/250000)⟩, ⟨169, true, (106597/1000000)⟩, ⟨247, true, (332733/1000000)⟩, ⟨56, true, (310223/1000000)⟩, ⟨25, true, (70621/200000)⟩, ⟨59, true, (199117/1000000)⟩, ⟨234, true, (95551/500000)⟩, ⟨245, true, (196441/500000)⟩, ⟨456, true, (103441/500000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (25898719/50200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 46, 48, 50, 51, 55, 58, 59, 64, 67, 68, 70, 73, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.polynomial 27, [39, 50, 72, 32, 1, 89, 64], ⟨379, true, (57611/500000)⟩⟩, ⟨.polynomial 29, [80, 88, 20, 15, 79, 32, 64], ⟨356, true, (211287/1000000)⟩⟩, ⟨.polynomial 30, [80, 31, 48, 53, 10, 87, 61], ⟨369, true, (5657/50000)⟩⟩, ⟨.polynomial 101, [75, 33, 9, 50, 48, 15, 61], ⟨178, true, (148239/1000000)⟩⟩, ⟨.polynomial 35, [52, 17, 91, 83, 35, 82, 73], ⟨568, true, (31963/125000)⟩⟩, ⟨.polynomial 37, [90, 39, 87, 86, 52, 83, 66], ⟨467, true, (146793/1000000)⟩⟩, ⟨.polynomial 38, [28, 13, 78, 36, 27, 81, 62], ⟨279, true, (196437/1000000)⟩⟩, ⟨.polynomial 105, [87, 22, 19, 85, 93, 27, 50], ⟨234, true, (9597/50000)⟩⟩]
def state106 : List Endpoint := [⟨234, true, (9597/50000)⟩, ⟨279, true, (196437/1000000)⟩, ⟨467, true, (146793/1000000)⟩, ⟨568, true, (31963/125000)⟩, ⟨178, true, (148239/1000000)⟩, ⟨369, true, (5657/50000)⟩, ⟨356, true, (211287/1000000)⟩, ⟨379, true, (57611/500000)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 106, [60, 53, 84, 44, 31, 83, 66], ⟨157, true, (114797/1000000)⟩⟩, ⟨.polynomial 107, [101, 4, 34, 96, 58, 49, 79], ⟨268, true, (28311/250000)⟩⟩, ⟨.polynomial 109, [27, 82, 84, 37, 98, 20, 48], ⟨59, true, (199979/1000000)⟩⟩, ⟨.polynomial 46, [60, 83, 94, 37, 100, 32, 65], ⟨27, true, (167779/1000000)⟩⟩, ⟨.polynomial 47, [60, 84, 85, 38, 101, 53, 66], ⟨67, true, (15603/125000)⟩⟩, ⟨.polynomial 49, [1, 102, 96], ⟨25, true, (353779/1000000)⟩⟩, ⟨.polynomial 51, [32, 1, 47], ⟨37, true, (177487/500000)⟩⟩, ⟨.polynomial 55, [104, 2, 88], ⟨56, true, (38853/125000)⟩⟩]
def state107 : List Endpoint := [⟨56, true, (38853/125000)⟩, ⟨37, true, (177487/500000)⟩, ⟨25, true, (353779/1000000)⟩, ⟨67, true, (15603/125000)⟩, ⟨27, true, (167779/1000000)⟩, ⟨59, true, (199979/1000000)⟩, ⟨268, true, (28311/250000)⟩, ⟨157, true, (114797/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 117, [0, 80, 103], ⟨568, false, (472671/1000000)⟩⟩, ⟨.polynomial 111, [4, 104, 61], ⟨78, true, (374143/1000000)⟩⟩, ⟨.polynomial 58, [60, 102, 16], ⟨235, true, (217997/500000)⟩⟩, ⟨.polynomial 61, [104, 101, 13], ⟨247, true, (332793/1000000)⟩⟩, ⟨.polynomial 62, [103, 13, 57], ⟨259, true, (210727/500000)⟩⟩, ⟨.polynomial 63, [36, 11, 21], ⟨128, true, (441411/1000000)⟩⟩, ⟨.polynomial 65, [12, 38, 63], ⟨289, true, (88351/200000)⟩⟩, ⟨.polynomial 66, [98, 17, 58], ⟨146, true, (6146/15625)⟩⟩]
def state108 : List Endpoint := [⟨146, true, (6146/15625)⟩, ⟨289, true, (88351/200000)⟩, ⟨128, true, (441411/1000000)⟩, ⟨259, true, (210727/500000)⟩, ⟨247, true, (332793/1000000)⟩, ⟨235, true, (217997/500000)⟩, ⟨78, true, (374143/1000000)⟩, ⟨568, false, (472671/1000000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 67, [99, 27, 20], ⟨148, true, (425173/1000000)⟩⟩, ⟨.polynomial 68, [35, 62, 97], ⟨589, true, (51141/125000)⟩⟩, ⟨.polynomial 126, [37], ⟨134, false, (34983/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [98, 110, 116, 15, 59, 8], ⟨357, true, (170397/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [98, 26, 12, 46, 116, 36, 102], ⟨169, true, (106707/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [99, 1, 118, 14, 117, 37, 103], ⟨179, true, (97101/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [99, 108, 35, 48, 58, 110, 5], ⟨468, true, (189173/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [100, 109, 36, 49, 13, 70, 27], ⟨678, true, (78351/500000)⟩⟩]
def state109 : List Endpoint := [⟨678, true, (78351/500000)⟩, ⟨468, true, (189173/1000000)⟩, ⟨179, true, (97101/1000000)⟩, ⟨169, true, (106707/1000000)⟩, ⟨357, true, (170397/1000000)⟩, ⟨134, false, (34983/40000)⟩, ⟨589, true, (51141/125000)⟩, ⟨148, true, (425173/1000000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def kept110 : List Endpoint := [⟨678, true, (78351/500000)⟩, ⟨468, true, (189173/1000000)⟩, ⟨179, true, (97101/1000000)⟩, ⟨169, true, (106707/1000000)⟩, ⟨134, false, (34983/40000)⟩, ⟨589, true, (51141/125000)⟩, ⟨148, true, (425173/1000000)⟩, ⟨146, true, (6146/15625)⟩, ⟨289, true, (88351/200000)⟩, ⟨128, true, (441411/1000000)⟩, ⟨259, true, (210727/500000)⟩, ⟨247, true, (332793/1000000)⟩, ⟨78, true, (374143/1000000)⟩, ⟨568, false, (472671/1000000)⟩, ⟨56, true, (38853/125000)⟩, ⟨25, true, (353779/1000000)⟩, ⟨67, true, (15603/125000)⟩, ⟨59, true, (199979/1000000)⟩, ⟨268, true, (28311/250000)⟩, ⟨157, true, (114797/1000000)⟩, ⟨234, true, (9597/50000)⟩, ⟨279, true, (196437/1000000)⟩, ⟨568, true, (31963/125000)⟩, ⟨178, true, (148239/1000000)⟩, ⟨369, true, (5657/50000)⟩, ⟨356, true, (211287/1000000)⟩, ⟨379, true, (57611/500000)⟩, ⟨168, true, (152897/1000000)⟩, ⟨389, true, (123317/1000000)⟩, ⟨358, true, (52979/500000)⟩, ⟨478, true, (91967/500000)⟩, ⟨69, true, (88801/500000)⟩, ⟨16, true, (85441/500000)⟩, ⟨189, true, (64751/500000)⟩, ⟨149, true, (4061/40000)⟩, ⟨129, true, (6599/62500)⟩, ⟨138, true, (74811/500000)⟩, ⟨38, true, (12717/125000)⟩, ⟨126, true, (17527/100000)⟩, ⟨237, true, (171347/500000)⟩, ⟨249, true, (143123/200000)⟩, ⟨124, true, (753401/1000000)⟩, ⟨58, true, (756169/1000000)⟩, ⟨35, true, (717837/1000000)⟩, ⟨127, true, (250707/1000000)⟩, ⟨245, true, (196441/500000)⟩, ⟨456, true, (103441/500000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨489, false, (10692179733/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (415320598819/627500000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked110 : references state109 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 45, 46, 47, 56, 61, 62, 63, 64, 68, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept110 := by decide +kernel

def steps110 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [58, 66, 16, 81, 42, 22], ⟨578, true, (18419/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [58, 23, 80, 15, 44, 38], ⟨36, true, (112243/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [59, 24, 81, 16, 65, 31], ⟨356, false, (87019/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [60, 2, 15, 84, 60], ⟨78, false, (119861/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 4, 83, 20, 88, 43, 82], ⟨236, true, (131747/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [59, 76, 43, 0, 26, 31, 7], ⟨679, true, (11591/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [60, 77, 44, 1, 14, 34, 39], ⟨689, true, (169423/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [60, 53, 83, 84, 47, 17], ⟨269, true, (159771/1000000)⟩⟩]
def state110 : List Endpoint := [⟨269, true, (159771/1000000)⟩, ⟨689, true, (169423/1000000)⟩, ⟨679, true, (11591/100000)⟩, ⟨236, true, (131747/1000000)⟩, ⟨78, false, (119861/200000)⟩, ⟨356, false, (87019/200000)⟩, ⟨36, true, (112243/1000000)⟩, ⟨578, true, (18419/100000)⟩] ++ kept110
theorem checked110 : replayWithCorners facts clauses kept110 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 15, 46, 85, 86, 81, 44], ⟨368, true, (99007/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [61, 77, 53, 20, 61], ⟨127, false, (225351/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 78, 54, 21, 88, 83, 46], ⟨378, true, (57249/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [63, 79, 55, 22, 51, 45], ⟨479, true, (114477/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [61, 35, 42, 80, 81, 79, 17], ⟨579, true, (33011/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [61, 78, 1, 43, 54, 22, 48], ⟨127, true, (125481/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [62, 79, 2, 44, 21, 41, 17], ⟨167, true, (153763/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [62, 80, 2, 14, 40, 6, 39], ⟨367, true, (59049/500000)⟩⟩]
def state111 : List Endpoint := [⟨367, true, (59049/500000)⟩, ⟨167, true, (153763/1000000)⟩, ⟨127, true, (125481/500000)⟩, ⟨579, true, (33011/250000)⟩, ⟨479, true, (114477/1000000)⟩, ⟨378, true, (57249/500000)⟩, ⟨127, false, (225351/500000)⟩, ⟨368, true, (99007/1000000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 73, [0, 82], ⟨35, true, (179487/250000)⟩⟩, ⟨.polynomial 0, [83, 17], ⟨58, true, (94569/125000)⟩⟩, ⟨.polynomial 1, [92, 3], ⟨124, true, (753613/1000000)⟩⟩, ⟨.polynomial 76, [17, 51, 90], ⟨13, true, (3009/8000)⟩⟩, ⟨.polynomial 78, [102, 99, 21], ⟨48, true, (375173/1000000)⟩⟩, ⟨.polynomial 81, [100, 52, 14], ⟨89, true, (17601/40000)⟩⟩, ⟨.polynomial 84, [17, 96, 6], ⟨237, true, (68569/200000)⟩⟩, ⟨.polynomial 114, [75, 9, 91], ⟨247, false, (532533/1000000)⟩⟩]
def state112 : List Endpoint := [⟨247, false, (532533/1000000)⟩, ⟨237, true, (68569/200000)⟩, ⟨89, true, (17601/40000)⟩, ⟨48, true, (375173/1000000)⟩, ⟨13, true, (3009/8000)⟩, ⟨124, true, (753613/1000000)⟩, ⟨58, true, (94569/125000)⟩, ⟨35, true, (179487/250000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def kept113 : List Endpoint := [⟨247, false, (532533/1000000)⟩, ⟨237, true, (68569/200000)⟩, ⟨89, true, (17601/40000)⟩, ⟨48, true, (375173/1000000)⟩, ⟨13, true, (3009/8000)⟩, ⟨124, true, (753613/1000000)⟩, ⟨58, true, (94569/125000)⟩, ⟨35, true, (179487/250000)⟩, ⟨367, true, (59049/500000)⟩, ⟨167, true, (153763/1000000)⟩, ⟨127, true, (125481/500000)⟩, ⟨579, true, (33011/250000)⟩, ⟨378, true, (57249/500000)⟩, ⟨127, false, (225351/500000)⟩, ⟨368, true, (99007/1000000)⟩, ⟨269, true, (159771/1000000)⟩, ⟨689, true, (169423/1000000)⟩, ⟨679, true, (11591/100000)⟩, ⟨236, true, (131747/1000000)⟩, ⟨356, false, (87019/200000)⟩, ⟨578, true, (18419/100000)⟩, ⟨678, true, (78351/500000)⟩, ⟨179, true, (97101/1000000)⟩, ⟨134, false, (34983/40000)⟩, ⟨148, true, (425173/1000000)⟩, ⟨128, true, (441411/1000000)⟩, ⟨247, true, (332793/1000000)⟩, ⟨568, false, (472671/1000000)⟩, ⟨56, true, (38853/125000)⟩, ⟨25, true, (353779/1000000)⟩, ⟨59, true, (199979/1000000)⟩, ⟨268, true, (28311/250000)⟩, ⟨157, true, (114797/1000000)⟩, ⟨234, true, (9597/50000)⟩, ⟨568, true, (31963/125000)⟩, ⟨178, true, (148239/1000000)⟩, ⟨168, true, (152897/1000000)⟩, ⟨358, true, (52979/500000)⟩, ⟨149, true, (4061/40000)⟩, ⟨38, true, (12717/125000)⟩, ⟨245, true, (196441/500000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨125, false, (10339416407/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (70202359/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked113 : references state112 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 26, 28, 30, 33, 35, 37, 38, 39, 41, 42, 43, 44, 46, 47, 51, 53, 58, 61, 69, 71, 73, 74, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108] = some kept113 := by decide +kernel

def steps113 : List Step := [⟨.polynomial 88, [65, 31, 21], ⟨278, true, (181473/500000)⟩⟩, ⟨.polynomial 89, [32, 16, 17], ⟨289, true, (221219/500000)⟩⟩, ⟨.polynomial 94, [34, 59, 11], ⟨156, true, (9039/25000)⟩⟩, ⟨.polynomial 95, [60, 14, 20], ⟨569, true, (170477/500000)⟩⟩, ⟨.polynomial 96, [24, 15, 60], ⟨589, true, (204617/500000)⟩⟩, ⟨.polynomial 7, [12, 75, 44, 33, 53], ⟨36, true, (22451/200000)⟩⟩, ⟨.polynomial 115, [11, 71, 74, 16, 6], ⟨126, true, (43859/250000)⟩⟩, ⟨.polynomial 11, [81, 44, 14, 76, 53], ⟨38, true, (50879/500000)⟩⟩]
def state113 : List Endpoint := [⟨38, true, (50879/500000)⟩, ⟨126, true, (43859/250000)⟩, ⟨36, true, (22451/200000)⟩, ⟨589, true, (204617/500000)⟩, ⟨569, true, (170477/500000)⟩, ⟨156, true, (9039/25000)⟩, ⟨289, true, (221219/500000)⟩, ⟨278, true, (181473/500000)⟩] ++ kept113
theorem checked113 : replayWithCorners facts clauses kept113 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 14, [71, 22, 45, 70, 27], ⟨138, true, (9371/62500)⟩⟩, ⟨.polynomial 127, [42, 33, 14, 73, 32], ⟨248, true, (21681/125000)⟩⟩, ⟨.polynomial 124, [50, 48, 15, 70, 54], ⟨145, true, (125469/1000000)⟩⟩, ⟨.polynomial 19, [83, 45, 17, 68, 60], ⟨578, true, (9213/50000)⟩⟩, ⟨.polynomial 20, [85, 50, 83, 17, 64], ⟨129, true, (6601/62500)⟩⟩, ⟨.polynomial 21, [17, 71, 84, 76, 63], ⟨139, true, (131823/1000000)⟩⟩, ⟨.polynomial 125, [19, 72, 1, 3, 57], ⟨149, true, (101559/1000000)⟩⟩, ⟨.polynomial 121, [40, 37, 2, 50, 28], ⟨189, true, (129837/1000000)⟩⟩]
def state114 : List Endpoint := [⟨189, true, (129837/1000000)⟩, ⟨149, true, (101559/1000000)⟩, ⟨139, true, (131823/1000000)⟩, ⟨129, true, (6601/62500)⟩, ⟨578, true, (9213/50000)⟩, ⟨145, true, (125469/1000000)⟩, ⟨248, true, (21681/125000)⟩, ⟨138, true, (9371/62500)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 119, [44, 52, 86, 13, 43], ⟨16, true, (85841/500000)⟩⟩, ⟨.polynomial 24, [9, 78, 23, 81, 68], ⟨358, true, (13251/125000)⟩⟩, ⟨.polynomial 123, [0, 34, 32, 13, 45], ⟨389, true, (30929/250000)⟩⟩, ⟨.polynomial 27, [31, 49, 75, 26, 0, 91, 67], ⟨379, true, (115427/1000000)⟩⟩, ⟨.polynomial 29, [83, 90, 17, 12, 82, 26, 67], ⟨356, true, (211389/1000000)⟩⟩, ⟨.polynomial 101, [77, 26, 5, 47, 43, 11, 65], ⟨178, true, (74237/500000)⟩⟩, ⟨.polynomial 35, [50, 13, 92, 85, 28, 84, 75], ⟨568, true, (128021/500000)⟩⟩, ⟨.polynomial 38, [22, 8, 79, 28, 21, 82, 65], ⟨279, true, (98337/500000)⟩⟩]
def state115 : List Endpoint := [⟨279, true, (98337/500000)⟩, ⟨568, true, (128021/500000)⟩, ⟨178, true, (74237/500000)⟩, ⟨356, true, (211389/1000000)⟩, ⟨379, true, (115427/1000000)⟩, ⟨389, true, (30929/250000)⟩, ⟨358, true, (13251/125000)⟩, ⟨16, true, (85841/500000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def kept116 : List Endpoint := [⟨279, true, (98337/500000)⟩, ⟨568, true, (128021/500000)⟩, ⟨178, true, (74237/500000)⟩, ⟨356, true, (211389/1000000)⟩, ⟨379, true, (115427/1000000)⟩, ⟨16, true, (85841/500000)⟩, ⟨139, true, (131823/1000000)⟩, ⟨578, true, (9213/50000)⟩, ⟨126, true, (43859/250000)⟩, ⟨36, true, (22451/200000)⟩, ⟨569, true, (170477/500000)⟩, ⟨289, true, (221219/500000)⟩, ⟨237, true, (68569/200000)⟩, ⟨89, true, (17601/40000)⟩, ⟨48, true, (375173/1000000)⟩, ⟨124, true, (753613/1000000)⟩, ⟨58, true, (94569/125000)⟩, ⟨35, true, (179487/250000)⟩, ⟨367, true, (59049/500000)⟩, ⟨579, true, (33011/250000)⟩, ⟨378, true, (57249/500000)⟩, ⟨689, true, (169423/1000000)⟩, ⟨236, true, (131747/1000000)⟩, ⟨678, true, (78351/500000)⟩, ⟨56, true, (38853/125000)⟩, ⟨25, true, (353779/1000000)⟩, ⟨589, false, (43049589689/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (12823743662527/25100000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (15806460203997/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked116 : references state115 [0, 1, 2, 3, 4, 7, 10, 12, 17, 18, 20, 22, 25, 26, 27, 29, 30, 31, 32, 35, 36, 40, 42, 45, 52, 53, 65, 69, 72, 73, 77, 78, 79, 80, 81, 82, 86, 90, 91, 93, 94, 95, 96, 98] = some kept116 := by decide +kernel

def steps116 : List Step := [⟨.polynomial 46, [25, 33, 37, 13, 42, 11, 26], ⟨27, true, (168253/1000000)⟩⟩, ⟨.polynomial 47, [25, 34, 35, 14, 43, 22, 27], ⟨67, true, (125249/1000000)⟩⟩, ⟨.polynomial 50, [11, 7, 38], ⟨13, true, (376937/1000000)⟩⟩, ⟨.polynomial 51, [12, 1, 21], ⟨37, true, (177801/500000)⟩⟩, ⟨.polynomial 55, [46, 2, 38], ⟨56, true, (311249/1000000)⟩⟩, ⟨.polynomial 111, [3, 45, 28], ⟨78, true, (374951/1000000)⟩⟩, ⟨.polynomial 58, [28, 44, 9], ⟨235, true, (54517/125000)⟩⟩, ⟨.polynomial 59, [29, 15, 43], ⟨123, true, (400183/1000000)⟩⟩]
def state116 : List Endpoint := [⟨123, true, (400183/1000000)⟩, ⟨235, true, (54517/125000)⟩, ⟨78, true, (374951/1000000)⟩, ⟨56, true, (311249/1000000)⟩, ⟨37, true, (177801/500000)⟩, ⟨13, true, (376937/1000000)⟩, ⟨67, true, (125249/1000000)⟩, ⟨27, true, (168253/1000000)⟩] ++ kept116
theorem checked116 : replayWithCorners facts clauses kept116 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.polynomial 68, [15, 27, 41], ⟨589, true, (51163/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [41, 46, 51, 8, 26, 2], ⟨357, true, (34087/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [41, 0, 52, 6, 51, 16, 45], ⟨179, true, (97119/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [41, 47, 16, 20, 5, 31, 13], ⟨678, true, (156977/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [41, 46, 10, 54, 28, 13], ⟨578, true, (92161/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [41, 0, 7, 55, 41], ⟨78, false, (599173/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [0, 2, 54, 12, 57, 26, 53], ⟨236, true, (131779/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [42, 51, 23, 0, 15, 19, 4], ⟨679, true, (116013/1000000)⟩⟩]
def state117 : List Endpoint := [⟨679, true, (116013/1000000)⟩, ⟨236, true, (131779/1000000)⟩, ⟨78, false, (599173/1000000)⟩, ⟨578, true, (92161/500000)⟩, ⟨678, true, (156977/1000000)⟩, ⟨179, true, (97119/1000000)⟩, ⟨357, true, (34087/200000)⟩, ⟨589, true, (51163/125000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-179487/250000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-376937/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-375173/1000000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-94569/125000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-400183/1000000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-753613/1000000),[])]
def factor6 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-51163/125000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-170477/500000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-116013/1000000),[])]
def factor10 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-311249/1000000),[])]
def factor11 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-374951/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state117, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (179487/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((179487/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (376937/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((376937/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (375173/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((375173/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (94569/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((94569/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (400183/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((400183/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (753613/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((753613/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (51163/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((51163/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (170477/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((170477/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (116013/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((116013/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (311249/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((311249/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (374951/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((374951/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(111611/250000)), ((31/251),(209961/500000)), ((1844/3125),(220/251)), ((249339/500000),(220/251)), ((139669/250000),(220/251)), ((332329/500000),(220/251)), ((155361/500000),(110777/200000)), ((43301/200000),(110287/250000)), ((32331/100000),(83581/125000)), ((62307/125000),(156699/200000)), ((53461/62500),1), ((31/251),(84549/250000)), ((31/251),(435159/1000000)), ((163603/200000),1)]

def box0 : Box := [((31/251),(111611/250000)), ((31/251),(209961/500000)), ((36599/62500),(220/251)), ((249339/500000),(220/251)), ((111231/200000),(220/251)), ((332329/500000),(220/251)), ((9693/31250),(110777/200000)), ((43301/200000),(448401/1000000)), ((321371/1000000),(83581/125000)), ((30907/62500),(156699/200000)), ((53461/62500),1), ((31/251),(339169/1000000)), ((31/251),(436129/1000000)), ((811131/1000000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(36599/62500)⟩, ⟨1,0,false,(111611/250000)⟩, ⟨2,3,true,(249339/500000)⟩, ⟨3,10,true,(53461/62500)⟩, ⟨3,11,false,(339169/1000000)⟩, ⟨4,1,false,(209961/500000)⟩, ⟨5,5,true,(332329/500000)⟩, ⟨6,12,false,(436129/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(111611/250000)), ((31/251),(209961/500000)), ((1844/3125),(220/251)), ((249339/500000),(220/251)), ((139669/250000),(220/251)), ((332329/500000),(220/251)), ((155361/500000),(110777/200000)), ((43301/200000),(110287/250000)), ((8079/25000),(83581/125000)), ((62307/125000),(156699/200000)), ((53461/62500),1), ((31/251),(84549/250000)), ((31/251),(436129/1000000)), ((163603/200000),1)]
def cutGroup1 : List Cut := [⟨7,13,true,(163603/200000)⟩, ⟨8,4,true,(139669/250000)⟩, ⟨9,8,true,(8079/25000)⟩, ⟨10,7,false,(110287/250000)⟩, ⟨11,6,true,(155361/500000)⟩, ⟨12,9,true,(62307/125000)⟩, ⟨0,2,true,(1844/3125)⟩, ⟨3,11,false,(84549/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨6,12,false,(435159/1000000)⟩, ⟨9,8,true,(32331/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state117, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hkept110 := retain_endpoints hstate109 retainChecked110
  have hstate110 := replayWithCorners_sound hs hx hr hkept110 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hkept113 := retain_endpoints hstate112 retainChecked113
  have hstate113 := replayWithCorners_sound hs hx hr hkept113 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hkept116 := retain_endpoints hstate115 retainChecked116
  have hstate116 := replayWithCorners_sound hs hx hr hkept116 checked116
  have hstate117 := replayWithCorners_sound hs hx hr hstate116 checked117
  exact coordinate_bounds p hbox hs hstate117


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmpmpmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpmpmpmm
