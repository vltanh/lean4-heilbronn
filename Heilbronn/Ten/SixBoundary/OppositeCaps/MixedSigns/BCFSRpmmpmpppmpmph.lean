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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmpppmpmp

/-! The scalar contradiction of the BC/FS route Rpmmpmpppmpmph. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpppmpmph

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

def splitBox : Box := [((124873/1000000),(493477/1000000)), ((61979/500000),(468049/1000000)), ((110001/200000),(434349/500000)), ((1293329/2000000),(434349/500000)), ((255687/500000),(434349/500000)), ((630379/1000000),(875127/1000000)), ((67891/250000),(638481/1000000)), ((124873/1000000),(433089/1000000)), ((18121/62500),(687827/1000000)), ((110579/250000),(780337/1000000)), ((207603/250000),1), ((80293/500000),(272277/500000)), ((61979/500000),(240723/500000)), ((403209/500000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,2) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-49316644547/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-9173431511/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((86293139679/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-51154066133/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2709394019/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-100856277761/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,1,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-337008710787/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((134463989779/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,7,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-3567314973/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((19509068587/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((6855565277/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((156378456517/250000000000))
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

def seeds : List Endpoint := [⟨189, false, (297900480339/500000000000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (177300570313/250000000000)⟩, ⟨389, false, (341000299019/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (37237/50000)⟩, ⟨135, false, (434349/500000)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨134, false, (174318203571/200000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨259, false, (37237/50000)⟩, ⟨125, false, (818667757423/1000000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨239, false, (37237/50000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨235, false, (37237/50000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨18, false, (375127/500000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨45, false, (608296393479/1000000000000)⟩, ⟨38, false, (268923743873/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨35, false, (434349/500000)⟩, ⟨34, false, (409715366129/500000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨25, false, (665760066573/1000000000000)⟩, ⟨24, false, (669098813829/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (6541531291/62500000000)⟩, ⟨145, true, (64080311723/500000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨345, true, (65651/500000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (46022113833/125000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (164744373583/400000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (297900480339/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((297900480339/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (388864619757/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((388864619757/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (177300570313/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((177300570313/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (341000299019/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((341000299019/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (37237/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((37237/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (434349/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((434349/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (410050588403/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((410050588403/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (174318203571/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((174318203571/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (438021/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((438021/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (417074916033/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((417074916033/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (37237/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((37237/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (818667757423/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((818667757423/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (438021/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((438021/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (437165037009/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((437165037009/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (156378456517/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((156378456517/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (37237/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((37237/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (32587104099/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((32587104099/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (37237/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((37237/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (435350043973/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((435350043973/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (375127/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((375127/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (428432150169/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((428432150169/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (608296393479/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((608296393479/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (268923743873/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((268923743873/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (162936037323/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((162936037323/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (434349/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((434349/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (409715366129/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((409715366129/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (517383538773/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((517383538773/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (665760066573/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((665760066573/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (669098813829/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((669098813829/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (4,5,6) true (6541531291/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6541531291/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (64080311723/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-64080311723/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (516197968863/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-516197968863/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (255734442571/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-255734442571/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (65651/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-65651/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (46022113833/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-46022113833/125000000000))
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
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (164744373583/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-164744373583/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨1,0,3,8,9⟩
def clause : Clause := [[(-1,[13, 189]), (1,[18, 139]), (-1,[19, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 3 2 1 8 9
def clause : Clause := [[(1,[128, 39]), (-1,[189, 23]), (-1,[289, 13]), (-1,[129, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 3 7 8 9
def clause : Clause := [[(1,[378, 249]), (-1,[789, 234]), (-1,[389, 247]), (-1,[379, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 6 7 8
def clause : Clause := [[(-1,[267, 138]), (1,[678, 123]), (-1,[278, 136]), (-1,[268, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (8,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := earSupportTerms (9,1,0,3,8) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 7 8 0 2 4 1
def clause : Clause := [[(-1,[24, 178]), (1,[124, 78]), (-1,[14, 278]), (-1,[12, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 7 8 2 4 5 9
def clause : Clause := [[(-1,[245, 789]), (-1,[459, 278]), (-1,[259, 478]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,4,5,1)
def clause : Clause := [[(-1,[245]), (-1,[125]), (1,[124]), (1,[145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C49.terms (by
      have h := p.upper_area.1
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 1 0 3 8 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [25, 83, 79], ⟨356, false, (248349/500000)⟩⟩, ⟨.polynomial 1, [69, 65, 47], ⟨245, true, (36333/125000)⟩⟩, ⟨.polynomial 2, [16, 69, 45], ⟨127, false, (502331/1000000)⟩⟩, ⟨.polynomial 3, [92, 59, 90, 63, 13], ⟨29, true, (339/3125)⟩⟩, ⟨.polynomial 4, [73, 68, 72, 69, 19], ⟨126, true, (78961/500000)⟩⟩, ⟨.polynomial 5, [73, 66, 71, 69, 20], ⟨269, true, (144663/1000000)⟩⟩, ⟨.polynomial 6, [91, 59, 88, 61, 32], ⟨358, true, (12347/100000)⟩⟩, ⟨.polynomial 7, [91, 60, 89, 61, 33], ⟨138, true, (49869/200000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (49869/200000)⟩, ⟨358, true, (12347/100000)⟩, ⟨269, true, (144663/1000000)⟩, ⟨126, true, (78961/500000)⟩, ⟨29, true, (339/3125)⟩, ⟨127, false, (502331/1000000)⟩, ⟨245, true, (36333/125000)⟩, ⟨356, false, (248349/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [93, 59, 91, 60, 32], ⟨356, true, (10793/62500)⟩⟩, ⟨.polynomial 9, [83, 62, 80, 63, 13], ⟨234, true, (4951/40000)⟩⟩, ⟨.polynomial 10, [96, 52, 91, 63, 18], ⟨48, true, (20201/125000)⟩⟩, ⟨.polynomial 11, [1, 53, 80, 64, 19], ⟨248, true, (113671/1000000)⟩⟩, ⟨.polynomial 12, [0, 56, 78, 57, 27], ⟨489, true, (60041/500000)⟩⟩, ⟨.polynomial 13, [80, 54, 79, 56, 27], ⟨479, true, (20699/200000)⟩⟩, ⟨.polynomial 14, [98, 46, 91, 6, 34], ⟨139, true, (134661/1000000)⟩⟩, ⟨.polynomial 15, [98, 55, 94, 66, 14], ⟨16, true, (104477/1000000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (104477/1000000)⟩, ⟨139, true, (134661/1000000)⟩, ⟨479, true, (20699/200000)⟩, ⟨489, true, (60041/500000)⟩, ⟨248, true, (113671/1000000)⟩, ⟨48, true, (20201/125000)⟩, ⟨234, true, (4951/40000)⟩, ⟨356, true, (10793/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [83, 50, 73, 59, 13], ⟨478, true, (51653/500000)⟩⟩, ⟨.polynomial 17, [13, 49, 94, 73, 36], ⟨129, true, (54443/500000)⟩⟩, ⟨.polynomial 18, [84, 56, 0, 62, 29], ⟨149, true, (100261/1000000)⟩⟩, ⟨.polynomial 19, [80, 6, 75, 63, 32], ⟨589, true, (55959/500000)⟩⟩, ⟨.polynomial 20, [89, 102, 62, 111, 8, 104, 46], ⟨128, true, (15333/50000)⟩⟩, ⟨.polynomial 21, [53, 112, 77, 105, 3, 103, 31], ⟨39, true, (299649/1000000)⟩⟩, ⟨.polynomial 22, [76, 97, 64, 105, 75, 6, 26], ⟨46, true, (137857/1000000)⟩⟩, ⟨.polynomial 23, [56, 13, 72, 92, 8, 90, 36], ⟨137, true, (1297/10000)⟩⟩]
def state2 : List Endpoint := [⟨137, true, (1297/10000)⟩, ⟨46, true, (137857/1000000)⟩, ⟨39, true, (299649/1000000)⟩, ⟨128, true, (15333/50000)⟩, ⟨589, true, (55959/500000)⟩, ⟨149, true, (100261/1000000)⟩, ⟨129, true, (54443/500000)⟩, ⟨478, true, (51653/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [54, 14, 72, 91, 73, 12, 37], ⟨378, true, (57031/500000)⟩⟩, ⟨.polynomial 25, [109, 89, 76, 115, 108, 90, 43], ⟨16, true, (115657/1000000)⟩⟩, ⟨.polynomial 26, [24, 77, 90, 80, 94, 78, 43], ⟨456, true, (51591/250000)⟩⟩, ⟨.polynomial 27, [95, 3, 86, 81, 94, 78, 44], ⟨467, true, (37387/250000)⟩⟩, ⟨.polynomial 28, [87, 20, 85, 79, 86, 4, 45], ⟨678, true, (93899/1000000)⟩⟩, ⟨.polynomial 29, [61, 102, 85, 80, 11, 79, 39], ⟨369, true, (6031/50000)⟩⟩, ⟨.polynomial 30, [9, 79, 62, 102, 12, 5, 39], ⟨137, true, (135587/1000000)⟩⟩, ⟨.polynomial 31, [121, 80, 94, 9, 109, 101, 36], ⟨27, true, (107099/1000000)⟩⟩]
def state3 : List Endpoint := [⟨27, true, (107099/1000000)⟩, ⟨137, true, (135587/1000000)⟩, ⟨369, true, (6031/50000)⟩, ⟨678, true, (93899/1000000)⟩, ⟨467, true, (37387/250000)⟩, ⟨456, true, (51591/250000)⟩, ⟨16, true, (115657/1000000)⟩, ⟨378, true, (57031/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [101, 81, 75, 102, 99, 17, 39], ⟨127, true, (3123/20000)⟩⟩, ⟨.polynomial 33, [105, 14, 82, 102, 103, 76, 41], ⟨279, true, (67957/500000)⟩⟩, ⟨.polynomial 34, [97, 76, 91, 81, 96, 77, 48], ⟨578, true, (100249/1000000)⟩⟩, ⟨.polynomial 35, [123, 12, 103], ⟨24, true, (323857/1000000)⟩⟩, ⟨.polynomial 36, [119, 10, 87], ⟨13, true, (301657/1000000)⟩⟩, ⟨.polynomial 37, [110, 101, 28], ⟨235, true, (11209/31250)⟩⟩, ⟨.polynomial 38, [106, 102, 11], ⟨245, true, (98091/250000)⟩⟩, ⟨.polynomial 39, [107, 98, 11], ⟨247, true, (83887/250000)⟩⟩]
def state4 : List Endpoint := [⟨247, true, (83887/250000)⟩, ⟨245, true, (98091/250000)⟩, ⟨235, true, (11209/31250)⟩, ⟨13, true, (301657/1000000)⟩, ⟨24, true, (323857/1000000)⟩, ⟨578, true, (100249/1000000)⟩, ⟨279, true, (67957/500000)⟩, ⟨127, true, (3123/20000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨247, true, (83887/250000)⟩, ⟨245, true, (98091/250000)⟩, ⟨235, true, (11209/31250)⟩, ⟨13, true, (301657/1000000)⟩, ⟨24, true, (323857/1000000)⟩, ⟨578, true, (100249/1000000)⟩, ⟨279, true, (67957/500000)⟩, ⟨127, true, (3123/20000)⟩, ⟨27, true, (107099/1000000)⟩, ⟨137, true, (135587/1000000)⟩, ⟨369, true, (6031/50000)⟩, ⟨678, true, (93899/1000000)⟩, ⟨467, true, (37387/250000)⟩, ⟨456, true, (51591/250000)⟩, ⟨16, true, (115657/1000000)⟩, ⟨378, true, (57031/500000)⟩, ⟨46, true, (137857/1000000)⟩, ⟨589, true, (55959/500000)⟩, ⟨149, true, (100261/1000000)⟩, ⟨129, true, (54443/500000)⟩, ⟨478, true, (51653/500000)⟩, ⟨479, true, (20699/200000)⟩, ⟨248, true, (113671/1000000)⟩, ⟨48, true, (20201/125000)⟩, ⟨356, true, (10793/62500)⟩, ⟨358, true, (12347/100000)⟩, ⟨269, true, (144663/1000000)⟩, ⟨126, true, (78961/500000)⟩, ⟨189, false, (297900480339/500000000000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (177300570313/250000000000)⟩, ⟨389, false, (341000299019/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (434349/500000)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨134, false, (174318203571/200000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨259, false, (37237/50000)⟩, ⟨125, false, (818667757423/1000000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨239, false, (37237/50000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨45, false, (608296393479/1000000000000)⟩, ⟨38, false, (268923743873/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨25, false, (665760066573/1000000000000)⟩, ⟨24, false, (669098813829/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (64080311723/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 22, 23, 26, 28, 29, 31, 33, 34, 35, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 83, 84, 85, 87, 89, 91, 92, 93, 94, 96, 98, 99, 103, 104, 106, 108, 109, 111, 113, 115, 116, 117, 118, 120, 121, 122, 123, 125, 127, 128, 129, 131] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [74, 6, 57], ⟨259, true, (160957/500000)⟩⟩, ⟨.polynomial 41, [74, 73, 12], ⟨278, true, (279899/1000000)⟩⟩, ⟨.polynomial 42, [8, 38, 55], ⟨278, false, (80891/125000)⟩⟩, ⟨.polynomial 43, [18, 69, 56], ⟨389, true, (150031/500000)⟩⟩, ⟨.polynomial 44, [66, 24, 60], ⟨148, true, (144653/500000)⟩⟩, ⟨.polynomial 45, [17, 26, 59], ⟨469, true, (346043/1000000)⟩⟩, ⟨.polynomial 46, [4, 56], ⟨78, true, (138339/1000000)⟩⟩, ⟨.polynomial 47, [9, 49], ⟨234, true, (17421/125000)⟩⟩]
def state5 : List Endpoint := [⟨234, true, (17421/125000)⟩, ⟨78, true, (138339/1000000)⟩, ⟨469, true, (346043/1000000)⟩, ⟨148, true, (144653/500000)⟩, ⟨389, true, (150031/500000)⟩, ⟨278, false, (80891/125000)⟩, ⟨278, true, (279899/1000000)⟩, ⟨259, true, (160957/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [3, 36], ⟨489, true, (30203/250000)⟩⟩, ⟨.polynomial 49, [79], ⟨145, false, (45083/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [62, 87, 26, 101, 61, 57], ⟨56, false, (282619/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [63, 88, 27, 102, 98, 90, 80], ⟨368, true, (29713/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [63, 86, 96, 20, 101, 14], ⟨357, true, (147049/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 85, 94, 104, 99, 91, 8], ⟨146, true, (355449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [63, 81, 28, 102, 37, 83, 9], ⟨468, true, (130801/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [4, 74, 97, 99, 102, 40, 3], ⟨378, true, (145961/1000000)⟩⟩]
def state6 : List Endpoint := [⟨378, true, (145961/1000000)⟩, ⟨468, true, (130801/1000000)⟩, ⟨146, true, (355449/1000000)⟩, ⟨357, true, (147049/1000000)⟩, ⟨368, true, (29713/250000)⟩, ⟨56, false, (282619/500000)⟩, ⟨145, false, (45083/125000)⟩, ⟨489, true, (30203/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [62, 21, 9, 100, 99, 76, 71], ⟨179, true, (113187/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [61, 84, 44, 97, 15, 1, 73], ⟨678, true, (66251/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 85, 45, 98, 24, 84, 1], ⟨679, true, (25501/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [63, 86, 46, 99, 90, 15, 74], ⟨689, true, (343321/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [63, 30, 46, 100, 112, 23, 103], ⟨16, true, (13353/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [63, 34, 96, 98, 97, 20], ⟨269, true, (151043/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [64, 35, 97, 99, 63, 87], ⟨146, false, (595289/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [65, 36, 98, 100, 63, 86], ⟨469, false, (15043/25000)⟩⟩]
def state7 : List Endpoint := [⟨469, false, (15043/25000)⟩, ⟨146, false, (595289/1000000)⟩, ⟨269, true, (151043/1000000)⟩, ⟨16, true, (13353/100000)⟩, ⟨689, true, (343321/1000000)⟩, ⟨679, true, (25501/250000)⟩, ⟨678, true, (66251/500000)⟩, ⟨179, true, (113187/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [66, 37, 99, 101, 63, 14], ⟨156, false, (78607/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 8,9, true⟩, [67, 38, 100, 102, 61, 16, 42], ⟨689, false, (116189/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [67, 88, 33, 26, 67], ⟨127, false, (445783/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [68, 89, 34, 27, 19, 97], ⟨347, true, (130093/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [69, 90, 35, 28, 104, 46], ⟨479, true, (14037/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [69, 23, 7, 106, 51, 100], ⟨268, true, (93273/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [70, 1, 36, 30, 109, 99, 26], ⟨378, true, (17231/100000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,9, true⟩, [28, 13, 1, 104, 50, 14, 86], ⟨169, true, (133953/1000000)⟩⟩]
def state8 : List Endpoint := [⟨169, true, (133953/1000000)⟩, ⟨378, true, (17231/100000)⟩, ⟨268, true, (93273/1000000)⟩, ⟨479, true, (14037/125000)⟩, ⟨347, true, (130093/500000)⟩, ⟨127, false, (445783/1000000)⟩, ⟨689, false, (116189/200000)⟩, ⟨156, false, (78607/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨169, true, (133953/1000000)⟩, ⟨378, true, (17231/100000)⟩, ⟨268, true, (93273/1000000)⟩, ⟨479, true, (14037/125000)⟩, ⟨347, true, (130093/500000)⟩, ⟨127, false, (445783/1000000)⟩, ⟨689, false, (116189/200000)⟩, ⟨156, false, (78607/125000)⟩, ⟨469, false, (15043/25000)⟩, ⟨146, false, (595289/1000000)⟩, ⟨269, true, (151043/1000000)⟩, ⟨16, true, (13353/100000)⟩, ⟨689, true, (343321/1000000)⟩, ⟨679, true, (25501/250000)⟩, ⟨678, true, (66251/500000)⟩, ⟨179, true, (113187/1000000)⟩, ⟨468, true, (130801/1000000)⟩, ⟨146, true, (355449/1000000)⟩, ⟨357, true, (147049/1000000)⟩, ⟨368, true, (29713/250000)⟩, ⟨145, false, (45083/125000)⟩, ⟨234, true, (17421/125000)⟩, ⟨148, true, (144653/500000)⟩, ⟨247, true, (83887/250000)⟩, ⟨245, true, (98091/250000)⟩, ⟨13, true, (301657/1000000)⟩, ⟨24, true, (323857/1000000)⟩, ⟨578, true, (100249/1000000)⟩, ⟨137, true, (135587/1000000)⟩, ⟨467, true, (37387/250000)⟩, ⟨129, true, (54443/500000)⟩, ⟨248, true, (113671/1000000)⟩, ⟨356, true, (10793/62500)⟩, ⟨126, true, (78961/500000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨148, false, (177300570313/250000000000)⟩, ⟨389, false, (341000299019/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (434349/500000)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨134, false, (174318203571/200000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨259, false, (37237/50000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨239, false, (37237/50000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨38, false, (268923743873/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨24, false, (669098813829/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 27, 32, 33, 35, 36, 37, 41, 44, 51, 54, 56, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 105, 106, 107, 109, 110, 111, 112, 113, 115, 116, 117, 118, 120, 122, 124, 125] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [41, 12, 10, 2, 24, 64, 63], ⟨456, true, (2629/12500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [40, 4, 66, 5, 26, 83, 80], ⟨17, true, (142663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [41, 5, 67, 6, 68, 19, 2], ⟨167, true, (67877/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [41, 64, 31, 21, 71, 67, 25], ⟨478, true, (126229/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [13, 1, 33, 66, 67, 64, 62], ⟨579, true, (61029/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [40, 62, 1, 67, 31, 90, 89], ⟨27, true, (147663/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [14, 19, 9, 35, 81, 39, 36], ⟨127, true, (108613/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [14, 4, 66, 68, 71, 29, 23], ⟨478, true, (127621/1000000)⟩⟩]
def state9 : List Endpoint := [⟨478, true, (127621/1000000)⟩, ⟨127, true, (108613/500000)⟩, ⟨27, true, (147663/1000000)⟩, ⟨579, true, (61029/500000)⟩, ⟨478, true, (126229/1000000)⟩, ⟨167, true, (67877/500000)⟩, ⟨17, true, (142663/1000000)⟩, ⟨456, true, (2629/12500)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [42, 65, 35, 69, 40, 74, 27], ⟨367, true, (5281/50000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [15, 64, 22, 23, 19, 79], ⟨279, true, (73017/500000)⟩⟩, ⟨.polynomial 50, [66, 46], ⟨139, true, (44031/250000)⟩⟩, ⟨.polynomial 51, [2, 70], ⟨35, true, (70547/100000)⟩⟩, ⟨.polynomial 52, [83, 9], ⟨124, true, (183901/250000)⟩⟩, ⟨.polynomial 53, [84, 26], ⟨249, true, (350927/500000)⟩⟩, ⟨.polynomial 54, [85, 27], ⟨289, true, (350927/500000)⟩⟩, ⟨.polynomial 55, [9, 95, 87], ⟨25, true, (333663/1000000)⟩⟩]
def state10 : List Endpoint := [⟨25, true, (333663/1000000)⟩, ⟨289, true, (350927/500000)⟩, ⟨249, true, (350927/500000)⟩, ⟨124, true, (183901/250000)⟩, ⟨35, true, (70547/100000)⟩, ⟨139, true, (44031/250000)⟩, ⟨279, true, (73017/500000)⟩, ⟨367, true, (5281/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [99, 27, 82], ⟨13, true, (31953/100000)⟩⟩, ⟨.polynomial 57, [100, 95, 36], ⟨38, true, (76213/250000)⟩⟩, ⟨.polynomial 58, [99, 16, 80], ⟨14, true, (328663/1000000)⟩⟩, ⟨.polynomial 1, [93, 92, 18], ⟨245, true, (2477/6250)⟩⟩, ⟨.polynomial 59, [92, 13, 81], ⟨125, true, (201613/500000)⟩⟩, ⟨.polynomial 60, [93, 11, 16], ⟨259, true, (90273/250000)⟩⟩, ⟨.polynomial 61, [93, 24, 36], ⟨278, true, (12751/40000)⟩⟩, ⟨.polynomial 62, [24, 88, 78], ⟨389, true, (35831/100000)⟩⟩]
def state11 : List Endpoint := [⟨389, true, (35831/100000)⟩, ⟨278, true, (12751/40000)⟩, ⟨259, true, (90273/250000)⟩, ⟨125, true, (201613/500000)⟩, ⟨245, true, (2477/6250)⟩, ⟨14, true, (328663/1000000)⟩, ⟨38, true, (76213/250000)⟩, ⟨13, true, (31953/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨389, true, (35831/100000)⟩, ⟨278, true, (12751/40000)⟩, ⟨259, true, (90273/250000)⟩, ⟨125, true, (201613/500000)⟩, ⟨245, true, (2477/6250)⟩, ⟨14, true, (328663/1000000)⟩, ⟨38, true, (76213/250000)⟩, ⟨13, true, (31953/100000)⟩, ⟨25, true, (333663/1000000)⟩, ⟨289, true, (350927/500000)⟩, ⟨249, true, (350927/500000)⟩, ⟨124, true, (183901/250000)⟩, ⟨35, true, (70547/100000)⟩, ⟨139, true, (44031/250000)⟩, ⟨279, true, (73017/500000)⟩, ⟨478, true, (127621/1000000)⟩, ⟨127, true, (108613/500000)⟩, ⟨579, true, (61029/500000)⟩, ⟨169, true, (133953/1000000)⟩, ⟨378, true, (17231/100000)⟩, ⟨127, false, (445783/1000000)⟩, ⟨469, false, (15043/25000)⟩, ⟨146, false, (595289/1000000)⟩, ⟨16, true, (13353/100000)⟩, ⟨679, true, (25501/250000)⟩, ⟨678, true, (66251/500000)⟩, ⟨179, true, (113187/1000000)⟩, ⟨368, true, (29713/250000)⟩, ⟨145, false, (45083/125000)⟩, ⟨234, true, (17421/125000)⟩, ⟨247, true, (83887/250000)⟩, ⟨24, true, (323857/1000000)⟩, ⟨129, true, (54443/500000)⟩, ⟨248, true, (113671/1000000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨389, false, (341000299019/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨134, false, (174318203571/200000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨259, false, (37237/50000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨239, false, (37237/50000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨38, false, (268923743873/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨24, false, (669098813829/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 24, 25, 29, 32, 33, 35, 37, 38, 39, 43, 44, 45, 47, 50, 54, 55, 58, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 107, 109, 110] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [57, 15, 54], ⟨148, true, (313621/1000000)⟩⟩, ⟨.polynomial 64, [56, 18, 25], ⟨569, true, (158531/500000)⟩⟩, ⟨.polynomial 65, [56, 28, 55], ⟨189, true, (299187/1000000)⟩⟩, ⟨.polynomial 66, [34, 70, 11, 71, 47], ⟨26, true, (48879/500000)⟩⟩, ⟨.polynomial 67, [35, 36, 80, 14, 47], ⟨29, true, (57493/500000)⟩⟩, ⟨.polynomial 4, [16, 72, 73, 8, 49], ⟨126, true, (84659/500000)⟩⟩, ⟨.polynomial 5, [74, 8, 16, 73, 50], ⟨269, true, (39509/250000)⟩⟩, ⟨.polynomial 68, [75, 16, 40, 0, 49], ⟨268, true, (47507/500000)⟩⟩]
def state12 : List Endpoint := [⟨268, true, (47507/500000)⟩, ⟨269, true, (39509/250000)⟩, ⟨126, true, (84659/500000)⟩, ⟨29, true, (57493/500000)⟩, ⟨26, true, (48879/500000)⟩, ⟨189, true, (299187/1000000)⟩, ⟨569, true, (158531/500000)⟩, ⟨148, true, (313621/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 8, [20, 69, 83, 70, 58], ⟨356, true, (43581/250000)⟩⟩, ⟨.polynomial 11, [38, 8, 20, 72, 47], ⟨248, true, (64319/500000)⟩⟩, ⟨.polynomial 16, [40, 64, 11, 67, 30], ⟨478, true, (27301/200000)⟩⟩, ⟨.polynomial 69, [41, 37, 25, 68, 31], ⟨479, true, (115663/1000000)⟩⟩, ⟨.polynomial 17, [7, 9, 84, 21, 59], ⟨129, true, (28619/250000)⟩⟩, ⟨.polynomial 18, [23, 69, 0, 71, 54], ⟨149, true, (101939/1000000)⟩⟩, ⟨.polynomial 22, [78, 85, 13, 89, 77, 37, 50], ⟨46, true, (146439/1000000)⟩⟩, ⟨.polynomial 23, [41, 44, 75, 26, 28, 45, 57], ⟨137, true, (81779/500000)⟩⟩]
def state13 : List Endpoint := [⟨137, true, (81779/500000)⟩, ⟨46, true, (146439/1000000)⟩, ⟨149, true, (101939/1000000)⟩, ⟨129, true, (28619/250000)⟩, ⟨479, true, (115663/1000000)⟩, ⟨478, true, (27301/200000)⟩, ⟨248, true, (64319/500000)⟩, ⟨356, true, (43581/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 26, [20, 77, 83, 80, 84, 78, 62], ⟨456, true, (221441/1000000)⟩⟩, ⟨.polynomial 27, [85, 1, 82, 81, 47, 78, 63], ⟨467, true, (162449/1000000)⟩⟩, ⟨.polynomial 29, [15, 88, 27, 79, 5, 45, 58], ⟨369, true, (127917/1000000)⟩⟩, ⟨.polynomial 70, [84, 5, 43, 30, 12, 76, 41], ⟨279, true, (83331/500000)⟩⟩, ⟨.polynomial 71, [89, 38, 20, 14, 29, 81, 65], ⟨168, true, (92917/500000)⟩⟩, ⟨.polynomial 72, [25, 47, 79, 37, 23, 78, 63], ⟨157, true, (112599/1000000)⟩⟩, ⟨.polynomial 73, [33, 46, 79, 15, 52, 40, 43], ⟨127, true, (13989/62500)⟩⟩, ⟨.polynomial 74, [54, 77, 28, 24, 99, 12, 66], ⟨78, true, (33759/200000)⟩⟩]
def state14 : List Endpoint := [⟨78, true, (33759/200000)⟩, ⟨127, true, (13989/62500)⟩, ⟨157, true, (112599/1000000)⟩, ⟨168, true, (92917/500000)⟩, ⟨279, true, (83331/500000)⟩, ⟨369, true, (127917/1000000)⟩, ⟨467, true, (162449/1000000)⟩, ⟨456, true, (221441/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [28, 77, 82, 25, 26, 13, 66], ⟨578, true, (132179/1000000)⟩⟩, ⟨.polynomial 35, [21, 10, 93], ⟨24, true, (337197/1000000)⟩⟩, ⟨.polynomial 37, [96, 93, 17], ⟨235, true, (90081/250000)⟩⟩, ⟨.polynomial 38, [95, 94, 10], ⟨245, true, (407441/1000000)⟩⟩, ⟨.polynomial 39, [96, 93, 10], ⟨247, true, (348449/1000000)⟩⟩, ⟨.polynomial 76, [95, 6, 7], ⟨125, true, (429423/1000000)⟩⟩, ⟨.polynomial 40, [96, 10, 47], ⟨259, true, (9543/25000)⟩⟩, ⟨.polynomial 41, [96, 23, 56], ⟨278, true, (80129/250000)⟩⟩]
def state15 : List Endpoint := [⟨278, true, (80129/250000)⟩, ⟨259, true, (9543/25000)⟩, ⟨125, true, (429423/1000000)⟩, ⟨247, true, (348449/1000000)⟩, ⟨245, true, (407441/1000000)⟩, ⟨235, true, (90081/250000)⟩, ⟨24, true, (337197/1000000)⟩, ⟨578, true, (132179/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [89, 21, 86], ⟨148, true, (64501/200000)⟩⟩, ⟨.polynomial 45, [15, 21, 57], ⟨469, true, (95029/250000)⟩⟩, ⟨.polynomial 47, [7, 78], ⟨234, true, (140003/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [87, 103, 20, 31, 41, 104, 98], ⟨368, true, (24489/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [87, 28, 107, 32, 41, 47, 3], ⟨146, true, (39789/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [86, 1, 108, 112, 109, 50, 34], ⟨169, true, (5721/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [86, 13, 14, 111, 110, 94, 35], ⟨179, true, (57689/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [85, 100, 33, 109, 7, 58, 93], ⟨678, true, (146069/1000000)⟩⟩]
def state16 : List Endpoint := [⟨678, true, (146069/1000000)⟩, ⟨179, true, (57689/500000)⟩, ⟨169, true, (5721/40000)⟩, ⟨146, true, (39789/100000)⟩, ⟨368, true, (24489/200000)⟩, ⟨234, true, (140003/1000000)⟩, ⟨469, true, (95029/250000)⟩, ⟨148, true, (64501/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨678, true, (146069/1000000)⟩, ⟨179, true, (57689/500000)⟩, ⟨169, true, (5721/40000)⟩, ⟨146, true, (39789/100000)⟩, ⟨368, true, (24489/200000)⟩, ⟨234, true, (140003/1000000)⟩, ⟨469, true, (95029/250000)⟩, ⟨148, true, (64501/200000)⟩, ⟨259, true, (9543/25000)⟩, ⟨125, true, (429423/1000000)⟩, ⟨247, true, (348449/1000000)⟩, ⟨245, true, (407441/1000000)⟩, ⟨24, true, (337197/1000000)⟩, ⟨578, true, (132179/1000000)⟩, ⟨127, true, (13989/62500)⟩, ⟨157, true, (112599/1000000)⟩, ⟨168, true, (92917/500000)⟩, ⟨279, true, (83331/500000)⟩, ⟨369, true, (127917/1000000)⟩, ⟨467, true, (162449/1000000)⟩, ⟨456, true, (221441/1000000)⟩, ⟨46, true, (146439/1000000)⟩, ⟨129, true, (28619/250000)⟩, ⟨479, true, (115663/1000000)⟩, ⟨248, true, (64319/500000)⟩, ⟨356, true, (43581/250000)⟩, ⟨269, true, (39509/250000)⟩, ⟨126, true, (84659/500000)⟩, ⟨189, true, (299187/1000000)⟩, ⟨569, true, (158531/500000)⟩, ⟨389, true, (35831/100000)⟩, ⟨14, true, (328663/1000000)⟩, ⟨13, true, (31953/100000)⟩, ⟨25, true, (333663/1000000)⟩, ⟨289, true, (350927/500000)⟩, ⟨249, true, (350927/500000)⟩, ⟨124, true, (183901/250000)⟩, ⟨469, false, (15043/25000)⟩, ⟨146, false, (595289/1000000)⟩, ⟨145, false, (45083/125000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨389, false, (341000299019/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨134, false, (174318203571/200000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨259, false, (37237/50000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨239, false, (37237/50000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨38, false, (268923743873/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨24, false, (669098813829/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 30, 31, 33, 34, 37, 38, 40, 45, 47, 48, 49, 50, 51, 61, 62, 68, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [52, 67, 27, 76, 17, 66, 1], ⟨679, true, (6669/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [53, 68, 28, 77, 35, 31, 29], ⟨689, true, (74401/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [53, 20, 28, 78, 84, 34, 80], ⟨16, true, (14107/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [53, 23, 76, 77, 15, 36], ⟨26, true, (99741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [54, 24, 77, 78, 40, 13], ⟨126, true, (173213/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [55, 25, 78, 79, 40, 13], ⟨269, true, (161103/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [55, 69, 20, 16, 55], ⟨127, false, (216441/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [56, 70, 21, 17, 12, 77], ⟨347, true, (269687/1000000)⟩⟩]
def state17 : List Endpoint := [⟨347, true, (269687/1000000)⟩, ⟨127, false, (216441/500000)⟩, ⟨269, true, (161103/1000000)⟩, ⟨126, true, (173213/1000000)⟩, ⟨26, true, (99741/1000000)⟩, ⟨16, true, (14107/100000)⟩, ⟨689, true, (74401/200000)⟩, ⟨679, true, (6669/62500)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [57, 71, 22, 18, 32, 15], ⟨478, true, (142211/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [57, 15, 3, 83, 33, 43], ⟨268, true, (24541/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [58, 33, 27, 20, 85, 79, 40], ⟨378, true, (3102/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [56, 9, 5, 1, 22, 76, 75], ⟨456, true, (9061/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [55, 35, 78, 4, 44, 43, 90], ⟨17, true, (151673/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [56, 36, 79, 5, 80, 16, 15], ⟨167, true, (5761/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [52, 0, 33, 77, 26, 96, 10], ⟨27, true, (76567/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [53, 1, 34, 78, 79, 77, 44], ⟨579, true, (32001/250000)⟩⟩]
def state18 : List Endpoint := [⟨579, true, (32001/250000)⟩, ⟨27, true, (76567/500000)⟩, ⟨167, true, (5761/40000)⟩, ⟨17, true, (151673/1000000)⟩, ⟨456, true, (9061/40000)⟩, ⟨378, true, (3102/15625)⟩, ⟨268, true, (24541/250000)⟩, ⟨478, true, (142211/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [53, 15, 39, 35, 52, 11, 38], ⟨127, true, (29489/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [57, 77, 30, 32, 42, 84, 21], ⟨367, true, (106987/1000000)⟩⟩, ⟨.polynomial 50, [46, 59], ⟨139, true, (47217/250000)⟩⟩, ⟨.polynomial 51, [1, 80], ⟨35, true, (706837/1000000)⟩⟩, ⟨.polynomial 52, [91, 6], ⟨124, true, (5951/8000)⟩⟩, ⟨.polynomial 53, [92, 20], ⟨249, true, (353277/500000)⟩⟩, ⟨.polynomial 54, [93, 21], ⟨289, true, (353277/500000)⟩⟩, ⟨.polynomial 77, [19, 44, 97], ⟨24, true, (16959/50000)⟩⟩]
def state19 : List Endpoint := [⟨24, true, (16959/50000)⟩, ⟨289, true, (353277/500000)⟩, ⟨249, true, (353277/500000)⟩, ⟨124, true, (5951/8000)⟩, ⟨35, true, (706837/1000000)⟩, ⟨139, true, (47217/250000)⟩, ⟨367, true, (106987/1000000)⟩, ⟨127, true, (29489/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 55, [9, 103, 96], ⟨25, true, (169567/500000)⟩⟩, ⟨.polynomial 56, [106, 22, 92], ⟨13, true, (32707/100000)⟩⟩, ⟨.polynomial 57, [107, 103, 30], ⟨38, true, (61689/200000)⟩⟩, ⟨.polynomial 58, [107, 14, 90], ⟨14, true, (337673/1000000)⟩⟩, ⟨.polynomial 78, [104, 99, 10], ⟨237, true, (292987/1000000)⟩⟩, ⟨.polynomial 1, [103, 102, 17], ⟨245, true, (16501/40000)⟩⟩, ⟨.polynomial 59, [102, 13, 45], ⟨125, true, (441511/1000000)⟩⟩, ⟨.polynomial 60, [103, 48, 15], ⟨259, true, (193833/500000)⟩⟩]
def state20 : List Endpoint := [⟨259, true, (193833/500000)⟩, ⟨125, true, (441511/1000000)⟩, ⟨245, true, (16501/40000)⟩, ⟨237, true, (292987/1000000)⟩, ⟨14, true, (337673/1000000)⟩, ⟨38, true, (61689/200000)⟩, ⟨13, true, (32707/100000)⟩, ⟨25, true, (169567/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨259, true, (193833/500000)⟩, ⟨125, true, (441511/1000000)⟩, ⟨245, true, (16501/40000)⟩, ⟨237, true, (292987/1000000)⟩, ⟨14, true, (337673/1000000)⟩, ⟨38, true, (61689/200000)⟩, ⟨13, true, (32707/100000)⟩, ⟨25, true, (169567/500000)⟩, ⟨24, true, (16959/50000)⟩, ⟨289, true, (353277/500000)⟩, ⟨249, true, (353277/500000)⟩, ⟨124, true, (5951/8000)⟩, ⟨35, true, (706837/1000000)⟩, ⟨139, true, (47217/250000)⟩, ⟨127, true, (29489/125000)⟩, ⟨579, true, (32001/250000)⟩, ⟨17, true, (151673/1000000)⟩, ⟨456, true, (9061/40000)⟩, ⟨378, true, (3102/15625)⟩, ⟨268, true, (24541/250000)⟩, ⟨478, true, (142211/1000000)⟩, ⟨127, false, (216441/500000)⟩, ⟨126, true, (173213/1000000)⟩, ⟨16, true, (14107/100000)⟩, ⟨679, true, (6669/62500)⟩, ⟨678, true, (146069/1000000)⟩, ⟨179, true, (57689/500000)⟩, ⟨169, true, (5721/40000)⟩, ⟨234, true, (140003/1000000)⟩, ⟨247, true, (348449/1000000)⟩, ⟨168, true, (92917/500000)⟩, ⟨279, true, (83331/500000)⟩, ⟨129, true, (28619/250000)⟩, ⟨248, true, (64319/500000)⟩, ⟨469, false, (15043/25000)⟩, ⟨146, false, (595289/1000000)⟩, ⟨145, false, (45083/125000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨389, false, (341000299019/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨134, false, (174318203571/200000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨259, false, (37237/50000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨239, false, (37237/50000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨38, false, (268923743873/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨24, false, (669098813829/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 21, 22, 23, 25, 27, 29, 31, 32, 33, 34, 37, 42, 48, 49, 54, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 79, [22, 19, 30], ⟨128, true, (457211/1000000)⟩⟩, ⟨.polynomial 61, [69, 20, 26], ⟨278, true, (337233/1000000)⟩⟩, ⟨.polynomial 62, [20, 65, 58], ⟨389, true, (24033/62500)⟩⟩, ⟨.polynomial 63, [63, 23, 60], ⟨148, true, (328211/1000000)⟩⟩, ⟨.polynomial 64, [62, 19, 28], ⟨569, true, (81927/250000)⟩⟩, ⟨.polynomial 65, [62, 31, 61], ⟨189, true, (150689/500000)⟩⟩, ⟨.polynomial 66, [14, 76, 13, 77, 53], ⟨26, true, (2017/20000)⟩⟩, ⟨.polynomial 67, [15, 39, 86, 17, 53], ⟨29, true, (59781/500000)⟩⟩]
def state21 : List Endpoint := [⟨29, true, (59781/500000)⟩, ⟨26, true, (2017/20000)⟩, ⟨189, true, (150689/500000)⟩, ⟨569, true, (81927/250000)⟩, ⟨148, true, (328211/1000000)⟩, ⟨389, true, (24033/62500)⟩, ⟨278, true, (337233/1000000)⟩, ⟨128, true, (457211/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 4, [19, 78, 79, 9, 55], ⟨126, true, (2203/12500)⟩⟩, ⟨.polynomial 5, [80, 9, 19, 79, 56], ⟨269, true, (81343/500000)⟩⟩, ⟨.polynomial 68, [81, 19, 43, 0, 55], ⟨268, true, (6181/62500)⟩⟩, ⟨.polynomial 8, [23, 75, 89, 76, 64], ⟨356, true, (174519/1000000)⟩⟩, ⟨.polynomial 11, [40, 8, 23, 78, 53], ⟨248, true, (33023/250000)⟩⟩, ⟨.polynomial 16, [42, 70, 11, 73, 34], ⟨478, true, (147311/1000000)⟩⟩, ⟨.polynomial 69, [43, 40, 45, 74, 35], ⟨479, true, (128679/1000000)⟩⟩, ⟨.polynomial 17, [7, 9, 90, 24, 65], ⟨129, true, (116851/1000000)⟩⟩]
def state22 : List Endpoint := [⟨129, true, (116851/1000000)⟩, ⟨479, true, (128679/1000000)⟩, ⟨478, true, (147311/1000000)⟩, ⟨248, true, (33023/250000)⟩, ⟨356, true, (174519/1000000)⟩, ⟨268, true, (6181/62500)⟩, ⟨269, true, (81343/500000)⟩, ⟨126, true, (2203/12500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 18, [26, 75, 0, 77, 60], ⟨149, true, (102823/1000000)⟩⟩, ⟨.polynomial 22, [84, 91, 13, 95, 83, 40, 56], ⟨46, true, (74711/500000)⟩⟩, ⟨.polynomial 23, [44, 46, 81, 29, 31, 47, 63], ⟨137, true, (172531/1000000)⟩⟩, ⟨.polynomial 27, [90, 0, 87, 86, 48, 83, 68], ⟨467, true, (16557/100000)⟩⟩, ⟨.polynomial 30, [19, 83, 14, 23, 4, 38, 62], ⟨137, true, (175811/1000000)⟩⟩, ⟨.polynomial 70, [89, 4, 45, 32, 11, 81, 56], ⟨279, true, (174817/1000000)⟩⟩, ⟨.polynomial 71, [94, 49, 19, 13, 31, 86, 70], ⟨168, true, (6159/31250)⟩⟩, ⟨.polynomial 72, [25, 49, 84, 37, 23, 83, 68], ⟨157, true, (120529/1000000)⟩⟩]
def state23 : List Endpoint := [⟨157, true, (120529/1000000)⟩, ⟨168, true, (6159/31250)⟩, ⟨279, true, (174817/1000000)⟩, ⟨137, true, (175811/1000000)⟩, ⟨467, true, (16557/100000)⟩, ⟨137, true, (172531/1000000)⟩, ⟨46, true, (74711/500000)⟩, ⟨149, true, (102823/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 73, [35, 48, 84, 14, 53, 51, 58], ⟨127, true, (5997/25000)⟩⟩, ⟨.polynomial 74, [33, 82, 29, 23, 104, 11, 71], ⟨78, true, (45497/250000)⟩⟩, ⟨.polynomial 75, [28, 82, 87, 24, 26, 12, 71], ⟨578, true, (144781/1000000)⟩⟩, ⟨.polynomial 35, [20, 9, 98], ⟨24, true, (42909/125000)⟩⟩, ⟨.polynomial 37, [101, 98, 16], ⟨235, true, (360519/1000000)⟩⟩, ⟨.polynomial 80, [75, 4, 89], ⟨247, false, (541451/1000000)⟩⟩, ⟨.polynomial 39, [101, 98, 10], ⟨247, true, (35157/100000)⟩⟩, ⟨.polynomial 76, [100, 6, 7], ⟨125, true, (453409/1000000)⟩⟩]
def state24 : List Endpoint := [⟨125, true, (453409/1000000)⟩, ⟨247, true, (35157/100000)⟩, ⟨247, false, (541451/1000000)⟩, ⟨235, true, (360519/1000000)⟩, ⟨24, true, (42909/125000)⟩, ⟨578, true, (144781/1000000)⟩, ⟨78, true, (45497/250000)⟩, ⟨127, true, (5997/25000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 40, [101, 10, 47], ⟨259, true, (395821/1000000)⟩⟩, ⟨.polynomial 41, [101, 22, 58], ⟨278, true, (67593/200000)⟩⟩, ⟨.polynomial 44, [94, 20, 91], ⟨148, true, (333311/1000000)⟩⟩, ⟨.polynomial 45, [15, 20, 59], ⟨469, true, (400953/1000000)⟩⟩, ⟨.polynomial 47, [7, 83], ⟨234, true, (140079/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [92, 108, 19, 30, 42, 109, 103], ⟨368, true, (24589/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [92, 27, 112, 31, 42, 49, 3], ⟨146, true, (407943/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [91, 1, 113, 117, 114, 52, 33], ⟨169, true, (145607/1000000)⟩⟩]
def state25 : List Endpoint := [⟨169, true, (145607/1000000)⟩, ⟨146, true, (407943/1000000)⟩, ⟨368, true, (24589/200000)⟩, ⟨234, true, (140079/1000000)⟩, ⟨469, true, (400953/1000000)⟩, ⟨148, true, (333311/1000000)⟩, ⟨278, true, (67593/200000)⟩, ⟨259, true, (395821/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨169, true, (145607/1000000)⟩, ⟨146, true, (407943/1000000)⟩, ⟨234, true, (140079/1000000)⟩, ⟨469, true, (400953/1000000)⟩, ⟨148, true, (333311/1000000)⟩, ⟨278, true, (67593/200000)⟩, ⟨259, true, (395821/1000000)⟩, ⟨125, true, (453409/1000000)⟩, ⟨247, true, (35157/100000)⟩, ⟨247, false, (541451/1000000)⟩, ⟨24, true, (42909/125000)⟩, ⟨578, true, (144781/1000000)⟩, ⟨78, true, (45497/250000)⟩, ⟨127, true, (5997/25000)⟩, ⟨157, true, (120529/1000000)⟩, ⟨168, true, (6159/31250)⟩, ⟨279, true, (174817/1000000)⟩, ⟨137, true, (175811/1000000)⟩, ⟨467, true, (16557/100000)⟩, ⟨46, true, (74711/500000)⟩, ⟨149, true, (102823/1000000)⟩, ⟨129, true, (116851/1000000)⟩, ⟨479, true, (128679/1000000)⟩, ⟨248, true, (33023/250000)⟩, ⟨356, true, (174519/1000000)⟩, ⟨126, true, (2203/12500)⟩, ⟨189, true, (150689/500000)⟩, ⟨569, true, (81927/250000)⟩, ⟨389, true, (24033/62500)⟩, ⟨245, true, (16501/40000)⟩, ⟨14, true, (337673/1000000)⟩, ⟨13, true, (32707/100000)⟩, ⟨25, true, (169567/500000)⟩, ⟨289, true, (353277/500000)⟩, ⟨249, true, (353277/500000)⟩, ⟨124, true, (5951/8000)⟩, ⟨17, true, (151673/1000000)⟩, ⟨456, true, (9061/40000)⟩, ⟨378, true, (3102/15625)⟩, ⟨469, false, (15043/25000)⟩, ⟨146, false, (595289/1000000)⟩, ⟨145, false, (45083/125000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨389, false, (341000299019/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨134, false, (174318203571/200000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨259, false, (37237/50000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨239, false, (37237/50000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨38, false, (268923743873/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 31, 34, 35, 37, 42, 44, 46, 47, 49, 50, 51, 56, 57, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [56, 11, 12, 80, 79, 63, 26], ⟨179, true, (3613/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [55, 69, 26, 78, 6, 39, 62], ⟨678, true, (156491/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 70, 27, 79, 18, 69, 1], ⟨679, true, (53951/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [57, 71, 28, 80, 36, 31, 29], ⟨689, true, (381679/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [56, 41, 78, 79, 14, 36], ⟨26, true, (50729/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [57, 42, 79, 80, 40, 12], ⟨126, true, (178009/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [58, 43, 80, 81, 40, 12], ⟨269, true, (81949/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [58, 71, 20, 15, 58], ⟨127, false, (429761/1000000)⟩⟩]
def state26 : List Endpoint := [⟨127, false, (429761/1000000)⟩, ⟨269, true, (81949/500000)⟩, ⟨126, true, (178009/1000000)⟩, ⟨26, true, (50729/500000)⟩, ⟨689, true, (381679/1000000)⟩, ⟨679, true, (53951/500000)⟩, ⟨678, true, (156491/1000000)⟩, ⟨179, true, (3613/31250)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [59, 72, 21, 16, 10, 79], ⟨347, true, (135989/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [60, 73, 22, 17, 32, 13], ⟨478, true, (5923/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [19, 28, 82, 85, 93, 40, 46], ⟨16, true, (72551/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [20, 29, 83, 86, 59, 15, 72], ⟨168, false, (474379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [62, 15, 5, 87, 35, 45], ⟨268, true, (2493/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [63, 16, 6, 88, 89, 83, 41], ⟨368, true, (30987/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [64, 36, 30, 22, 90, 84, 42], ⟨378, true, (104997/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [62, 11, 8, 2, 44, 81, 80], ⟨456, true, (58053/250000)⟩⟩]
def state27 : List Endpoint := [⟨456, true, (58053/250000)⟩, ⟨378, true, (104997/500000)⟩, ⟨368, true, (30987/250000)⟩, ⟨268, true, (2493/25000)⟩, ⟨168, false, (474379/1000000)⟩, ⟨16, true, (72551/500000)⟩, ⟨478, true, (5923/40000)⟩, ⟨347, true, (135989/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [61, 38, 83, 7, 47, 46, 95], ⟨17, true, (157473/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [62, 39, 84, 8, 85, 18, 17], ⟨167, true, (146161/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [58, 0, 36, 82, 28, 101, 13], ⟨27, true, (15577/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [59, 1, 37, 83, 84, 82, 46], ⟨579, true, (129667/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [59, 17, 42, 38, 55, 14, 41], ⟨127, true, (242369/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [63, 82, 32, 35, 45, 89, 7], ⟨367, true, (13443/125000)⟩⟩, ⟨.polynomial 50, [48, 65], ⟨139, true, (190251/1000000)⟩⟩, ⟨.polynomial 51, [1, 85], ⟨35, true, (353697/500000)⟩⟩]
def state28 : List Endpoint := [⟨35, true, (353697/500000)⟩, ⟨139, true, (190251/1000000)⟩, ⟨367, true, (13443/125000)⟩, ⟨127, true, (242369/1000000)⟩, ⟨579, true, (129667/1000000)⟩, ⟨27, true, (15577/100000)⟩, ⟨167, true, (146161/1000000)⟩, ⟨17, true, (157473/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 52, [96, 6], ⟨124, true, (746011/1000000)⟩⟩, ⟨.polynomial 53, [97, 22], ⟨249, true, (88469/125000)⟩⟩, ⟨.polynomial 54, [98, 23], ⟨289, true, (88469/125000)⟩⟩, ⟨.polynomial 77, [22, 46, 102], ⟨24, true, (8597/25000)⟩⟩, ⟨.polynomial 55, [9, 108, 101], ⟨25, true, (34177/100000)⟩⟩, ⟨.polynomial 56, [111, 18, 97], ⟨13, true, (165551/500000)⟩⟩, ⟨.polynomial 58, [111, 13, 94], ⟨14, true, (343473/1000000)⟩⟩, ⟨.polynomial 81, [108, 25, 99], ⟨123, true, (364009/1000000)⟩⟩]
def state29 : List Endpoint := [⟨123, true, (364009/1000000)⟩, ⟨14, true, (343473/1000000)⟩, ⟨13, true, (165551/500000)⟩, ⟨25, true, (34177/100000)⟩, ⟨24, true, (8597/25000)⟩, ⟨289, true, (88469/125000)⟩, ⟨249, true, (88469/125000)⟩, ⟨124, true, (746011/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨123, true, (364009/1000000)⟩, ⟨14, true, (343473/1000000)⟩, ⟨13, true, (165551/500000)⟩, ⟨25, true, (34177/100000)⟩, ⟨24, true, (8597/25000)⟩, ⟨289, true, (88469/125000)⟩, ⟨249, true, (88469/125000)⟩, ⟨124, true, (746011/1000000)⟩, ⟨35, true, (353697/500000)⟩, ⟨139, true, (190251/1000000)⟩, ⟨367, true, (13443/125000)⟩, ⟨127, true, (242369/1000000)⟩, ⟨579, true, (129667/1000000)⟩, ⟨17, true, (157473/1000000)⟩, ⟨456, true, (58053/250000)⟩, ⟨378, true, (104997/500000)⟩, ⟨368, true, (30987/250000)⟩, ⟨268, true, (2493/25000)⟩, ⟨168, false, (474379/1000000)⟩, ⟨16, true, (72551/500000)⟩, ⟨478, true, (5923/40000)⟩, ⟨127, false, (429761/1000000)⟩, ⟨126, true, (178009/1000000)⟩, ⟨679, true, (53951/500000)⟩, ⟨678, true, (156491/1000000)⟩, ⟨179, true, (3613/31250)⟩, ⟨169, true, (145607/1000000)⟩, ⟨146, true, (407943/1000000)⟩, ⟨247, true, (35157/100000)⟩, ⟨157, true, (120529/1000000)⟩, ⟨168, true, (6159/31250)⟩, ⟨279, true, (174817/1000000)⟩, ⟨137, true, (175811/1000000)⟩, ⟨149, true, (102823/1000000)⟩, ⟨129, true, (116851/1000000)⟩, ⟨248, true, (33023/250000)⟩, ⟨469, false, (15043/25000)⟩, ⟨146, false, (595289/1000000)⟩, ⟨145, false, (45083/125000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨389, false, (341000299019/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨134, false, (174318203571/200000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨259, false, (37237/50000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨239, false, (37237/50000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨38, false, (268923743873/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 29, 30, 31, 32, 33, 40, 46, 47, 48, 49, 52, 53, 55, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 78, [74, 69, 10], ⟨237, true, (36693/125000)⟩⟩, ⟨.polynomial 1, [73, 72, 15], ⟨245, true, (104553/250000)⟩⟩, ⟨.polynomial 59, [72, 13, 31], ⟨125, true, (227949/500000)⟩⟩, ⟨.polynomial 60, [73, 34, 15], ⟨259, true, (99371/250000)⟩⟩, ⟨.polynomial 79, [26, 21, 34], ⟨128, true, (474817/1000000)⟩⟩, ⟨.polynomial 61, [74, 22, 29], ⟨278, true, (349211/1000000)⟩⟩, ⟨.polynomial 62, [21, 70, 63], ⟨389, true, (197997/500000)⟩⟩, ⟨.polynomial 63, [68, 27, 65], ⟨148, true, (13363/40000)⟩⟩]
def state30 : List Endpoint := [⟨148, true, (13363/40000)⟩, ⟨389, true, (197997/500000)⟩, ⟨278, true, (349211/1000000)⟩, ⟨128, true, (474817/1000000)⟩, ⟨259, true, (99371/250000)⟩, ⟨125, true, (227949/500000)⟩, ⟨245, true, (104553/250000)⟩, ⟨237, true, (36693/125000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 64, [67, 20, 31], ⟨569, true, (330569/1000000)⟩⟩, ⟨.polynomial 65, [67, 34, 66], ⟨189, true, (18851/62500)⟩⟩, ⟨.polynomial 66, [14, 81, 13, 82, 59], ⟨26, true, (5097/50000)⟩⟩, ⟨.polynomial 67, [15, 45, 91, 17, 59], ⟨29, true, (121239/1000000)⟩⟩, ⟨.polynomial 82, [12, 47, 85, 19, 57], ⟨234, true, (8801/62500)⟩⟩, ⟨.polynomial 4, [20, 84, 85, 10, 62], ⟨126, true, (178697/1000000)⟩⟩, ⟨.polynomial 5, [86, 10, 20, 85, 63], ⟨269, true, (41081/250000)⟩⟩, ⟨.polynomial 68, [87, 20, 50, 0, 62], ⟨268, true, (99911/1000000)⟩⟩]
def state31 : List Endpoint := [⟨268, true, (99911/1000000)⟩, ⟨269, true, (41081/250000)⟩, ⟨126, true, (178697/1000000)⟩, ⟨234, true, (8801/62500)⟩, ⟨29, true, (121239/1000000)⟩, ⟨26, true, (5097/50000)⟩, ⟨189, true, (18851/62500)⟩, ⟨569, true, (330569/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 8, [24, 81, 95, 82, 71], ⟨356, true, (174599/1000000)⟩⟩, ⟨.polynomial 11, [4, 9, 24, 84, 60], ⟨248, true, (66787/500000)⟩⟩, ⟨.polynomial 83, [16, 51, 25, 80, 65], ⟨145, true, (64141/500000)⟩⟩, ⟨.polynomial 16, [47, 77, 13, 80, 40], ⟨478, true, (4739/31250)⟩⟩, ⟨.polynomial 69, [48, 45, 51, 81, 41], ⟨479, true, (132411/1000000)⟩⟩, ⟨.polynomial 17, [9, 11, 97, 26, 73], ⟨129, true, (117593/1000000)⟩⟩, ⟨.polynomial 18, [28, 82, 0, 84, 68], ⟨149, true, (20613/200000)⟩⟩, ⟨.polynomial 22, [91, 98, 15, 102, 90, 42, 64], ⟨46, true, (37689/250000)⟩⟩]
def state32 : List Endpoint := [⟨46, true, (37689/250000)⟩, ⟨149, true, (20613/200000)⟩, ⟨129, true, (117593/1000000)⟩, ⟨479, true, (132411/1000000)⟩, ⟨478, true, (4739/31250)⟩, ⟨145, true, (64141/500000)⟩, ⟨248, true, (66787/500000)⟩, ⟨356, true, (174599/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 27, [96, 56, 93, 92, 52, 89, 75], ⟨467, true, (41621/250000)⟩⟩, ⟨.polynomial 30, [20, 89, 15, 24, 3, 40, 69], ⟨137, true, (179659/1000000)⟩⟩, ⟨.polynomial 70, [95, 3, 49, 33, 11, 87, 63], ⟨279, true, (35399/200000)⟩⟩, ⟨.polynomial 84, [94, 13, 9, 92, 100, 54, 45], ⟨234, true, (70597/500000)⟩⟩, ⟨.polynomial 71, [101, 54, 21, 14, 33, 93, 78], ⟨168, true, (10079/50000)⟩⟩, ⟨.polynomial 72, [27, 54, 91, 40, 25, 90, 76], ⟨157, true, (1539/12500)⟩⟩, ⟨.polynomial 73, [37, 53, 91, 15, 58, 56, 66], ⟨127, true, (30531/125000)⟩⟩, ⟨.polynomial 74, [35, 89, 32, 25, 111, 11, 79], ⟨78, true, (47473/250000)⟩⟩]
def state33 : List Endpoint := [⟨78, true, (47473/250000)⟩, ⟨127, true, (30531/125000)⟩, ⟨157, true, (1539/12500)⟩, ⟨168, true, (10079/50000)⟩, ⟨234, true, (70597/500000)⟩, ⟨279, true, (35399/200000)⟩, ⟨137, true, (179659/1000000)⟩, ⟨467, true, (41621/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 75, [30, 89, 94, 26, 28, 12, 79], ⟨578, true, (6011/40000)⟩⟩, ⟨.polynomial 35, [22, 9, 105], ⟨24, true, (10803/31250)⟩⟩, ⟨.polynomial 85, [32, 82, 72], ⟨125, false, (816783/1000000)⟩⟩, ⟨.polynomial 80, [83, 4, 96], ⟨247, false, (537083/1000000)⟩⟩, ⟨.polynomial 39, [108, 105, 11], ⟨247, true, (88121/250000)⟩⟩, ⟨.polynomial 76, [107, 6, 7], ⟨125, true, (28773/62500)⟩⟩, ⟨.polynomial 40, [108, 11, 50], ⟨259, true, (199831/500000)⟩⟩, ⟨.polynomial 41, [108, 23, 63], ⟨278, true, (174701/500000)⟩⟩]
def state34 : List Endpoint := [⟨278, true, (174701/500000)⟩, ⟨259, true, (199831/500000)⟩, ⟨125, true, (28773/62500)⟩, ⟨247, true, (88121/250000)⟩, ⟨247, false, (537083/1000000)⟩, ⟨125, false, (816783/1000000)⟩, ⟨24, true, (10803/31250)⟩, ⟨578, true, (6011/40000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨278, true, (174701/500000)⟩, ⟨259, true, (199831/500000)⟩, ⟨125, true, (28773/62500)⟩, ⟨247, true, (88121/250000)⟩, ⟨247, false, (537083/1000000)⟩, ⟨125, false, (816783/1000000)⟩, ⟨24, true, (10803/31250)⟩, ⟨578, true, (6011/40000)⟩, ⟨78, true, (47473/250000)⟩, ⟨127, true, (30531/125000)⟩, ⟨157, true, (1539/12500)⟩, ⟨168, true, (10079/50000)⟩, ⟨234, true, (70597/500000)⟩, ⟨279, true, (35399/200000)⟩, ⟨137, true, (179659/1000000)⟩, ⟨467, true, (41621/250000)⟩, ⟨46, true, (37689/250000)⟩, ⟨149, true, (20613/200000)⟩, ⟨129, true, (117593/1000000)⟩, ⟨479, true, (132411/1000000)⟩, ⟨478, true, (4739/31250)⟩, ⟨145, true, (64141/500000)⟩, ⟨248, true, (66787/500000)⟩, ⟨356, true, (174599/1000000)⟩, ⟨268, true, (99911/1000000)⟩, ⟨126, true, (178697/1000000)⟩, ⟨26, true, (5097/50000)⟩, ⟨189, true, (18851/62500)⟩, ⟨569, true, (330569/1000000)⟩, ⟨389, true, (197997/500000)⟩, ⟨245, true, (104553/250000)⟩, ⟨14, true, (343473/1000000)⟩, ⟨13, true, (165551/500000)⟩, ⟨25, true, (34177/100000)⟩, ⟨289, true, (88469/125000)⟩, ⟨249, true, (88469/125000)⟩, ⟨124, true, (746011/1000000)⟩, ⟨139, true, (190251/1000000)⟩, ⟨17, true, (157473/1000000)⟩, ⟨456, true, (58053/250000)⟩, ⟨378, true, (104997/500000)⟩, ⟨368, true, (30987/250000)⟩, ⟨679, true, (53951/500000)⟩, ⟨469, false, (15043/25000)⟩, ⟨145, false, (45083/125000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨389, false, (341000299019/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨134, false, (174318203571/200000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨239, false, (37237/50000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨38, false, (268923743873/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 29, 30, 31, 33, 38, 41, 42, 43, 45, 46, 47, 49, 53, 54, 55, 56, 63, 76, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 44, [66, 20, 63], ⟨148, true, (21103/62500)⟩⟩, ⟨.polynomial 45, [16, 20, 43], ⟨469, true, (406797/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 26, 82, 28, 33, 38, 1], ⟨146, true, (25761/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [62, 44, 83, 87, 84, 40, 30], ⟨169, true, (145887/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [62, 11, 12, 86, 85, 69, 31], ⟨179, true, (57821/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [61, 75, 30, 84, 5, 45, 68], ⟨678, true, (2526/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 76, 31, 85, 19, 75, 1], ⟨679, true, (13527/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [63, 77, 32, 86, 41, 36, 34], ⟨689, true, (192723/500000)⟩⟩]
def state35 : List Endpoint := [⟨689, true, (192723/500000)⟩, ⟨679, true, (13527/125000)⟩, ⟨678, true, (2526/15625)⟩, ⟨179, true, (57821/500000)⟩, ⟨169, true, (145887/1000000)⟩, ⟨146, true, (25761/62500)⟩, ⟨469, true, (406797/1000000)⟩, ⟨148, true, (21103/62500)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [62, 47, 84, 85, 14, 41], ⟨26, true, (10221/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [63, 48, 85, 86, 45, 11], ⟨126, true, (179361/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [64, 49, 86, 87, 45, 11], ⟨269, true, (164647/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [65, 50, 87, 88, 64, 32], ⟨146, false, (595271/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [65, 78, 21, 15, 65], ⟨127, false, (428847/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [66, 79, 22, 16, 25, 86], ⟨347, true, (54553/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [18, 29, 88, 91, 99, 45, 52], ⟨16, true, (29507/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [19, 30, 89, 92, 66, 14, 78], ⟨168, false, (235351/500000)⟩⟩]
def state36 : List Endpoint := [⟨168, false, (235351/500000)⟩, ⟨16, true, (29507/200000)⟩, ⟨347, true, (54553/200000)⟩, ⟨127, false, (428847/1000000)⟩, ⟨146, false, (595271/1000000)⟩, ⟨269, true, (164647/1000000)⟩, ⟨126, true, (179361/1000000)⟩, ⟨26, true, (10221/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [68, 14, 5, 93, 38, 50], ⟨268, true, (50119/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [69, 15, 6, 94, 95, 89, 46], ⟨368, true, (25033/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [70, 37, 31, 21, 96, 90, 47], ⟨378, true, (3358/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [69, 11, 8, 2, 49, 87, 86], ⟨456, true, (29511/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [68, 39, 89, 6, 52, 51, 101], ⟨17, true, (159847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [69, 40, 90, 7, 91, 18, 17], ⟨167, true, (4587/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [10, 0, 37, 88, 28, 107, 13], ⟨27, true, (156749/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [11, 1, 38, 89, 90, 88, 51], ⟨579, true, (26023/200000)⟩⟩]
def state37 : List Endpoint := [⟨579, true, (26023/200000)⟩, ⟨27, true, (156749/1000000)⟩, ⟨167, true, (4587/31250)⟩, ⟨17, true, (159847/1000000)⟩, ⟨456, true, (29511/125000)⟩, ⟨378, true, (3358/15625)⟩, ⟨368, true, (25033/200000)⟩, ⟨268, true, (50119/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨579, true, (26023/200000)⟩, ⟨27, true, (156749/1000000)⟩, ⟨167, true, (4587/31250)⟩, ⟨17, true, (159847/1000000)⟩, ⟨456, true, (29511/125000)⟩, ⟨378, true, (3358/15625)⟩, ⟨368, true, (25033/200000)⟩, ⟨268, true, (50119/500000)⟩, ⟨168, false, (235351/500000)⟩, ⟨16, true, (29507/200000)⟩, ⟨127, false, (428847/1000000)⟩, ⟨146, false, (595271/1000000)⟩, ⟨126, true, (179361/1000000)⟩, ⟨26, true, (10221/100000)⟩, ⟨679, true, (13527/125000)⟩, ⟨678, true, (2526/15625)⟩, ⟨179, true, (57821/500000)⟩, ⟨169, true, (145887/1000000)⟩, ⟨146, true, (25761/62500)⟩, ⟨148, true, (21103/62500)⟩, ⟨125, true, (28773/62500)⟩, ⟨247, true, (88121/250000)⟩, ⟨125, false, (816783/1000000)⟩, ⟨578, true, (6011/40000)⟩, ⟨127, true, (30531/125000)⟩, ⟨157, true, (1539/12500)⟩, ⟨168, true, (10079/50000)⟩, ⟨279, true, (35399/200000)⟩, ⟨137, true, (179659/1000000)⟩, ⟨46, true, (37689/250000)⟩, ⟨149, true, (20613/200000)⟩, ⟨129, true, (117593/1000000)⟩, ⟨248, true, (66787/500000)⟩, ⟨356, true, (174599/1000000)⟩, ⟨189, true, (18851/62500)⟩, ⟨469, false, (15043/25000)⟩, ⟨145, false, (45083/125000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨389, false, (341000299019/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨134, false, (174318203571/200000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨239, false, (37237/50000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨38, false, (268923743873/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 18, 19, 20, 21, 23, 26, 27, 29, 31, 33, 34, 35, 37, 38, 40, 41, 42, 46, 47, 51, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [37, 55, 23, 25, 33, 62, 6], ⟨367, true, (107849/1000000)⟩⟩, ⟨.polynomial 50, [35, 39], ⟨139, true, (190401/1000000)⟩⟩, ⟨.polynomial 51, [1, 58], ⟨35, true, (707699/1000000)⟩⟩, ⟨.polynomial 52, [69, 5], ⟨124, true, (373317/500000)⟩⟩, ⟨.polynomial 53, [70, 18], ⟨249, true, (354033/500000)⟩⟩, ⟨.polynomial 54, [71, 19], ⟨289, true, (354033/500000)⟩⟩, ⟨.polynomial 77, [19, 35, 75], ⟨24, true, (172983/500000)⟩⟩, ⟨.polynomial 55, [8, 81, 74], ⟨25, true, (342749/1000000)⟩⟩]
def state38 : List Endpoint := [⟨25, true, (342749/1000000)⟩, ⟨24, true, (172983/500000)⟩, ⟨289, true, (354033/500000)⟩, ⟨249, true, (354033/500000)⟩, ⟨124, true, (373317/500000)⟩, ⟨35, true, (707699/1000000)⟩, ⟨139, true, (190401/1000000)⟩, ⟨367, true, (107849/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 56, [84, 17, 70], ⟨13, true, (66707/200000)⟩⟩, ⟨.polynomial 58, [84, 12, 67], ⟨14, true, (345847/1000000)⟩⟩, ⟨.polynomial 81, [81, 22, 72], ⟨123, true, (365361/1000000)⟩⟩, ⟨.polynomial 78, [82, 77, 10], ⟨237, true, (293849/1000000)⟩⟩, ⟨.polynomial 1, [81, 80, 16], ⟨245, true, (52761/125000)⟩⟩, ⟨.polynomial 60, [80, 40, 13], ⟨259, true, (40011/100000)⟩⟩, ⟨.polynomial 79, [26, 21, 40], ⟨128, true, (481179/1000000)⟩⟩, ⟨.polynomial 61, [81, 22, 30], ⟨278, true, (177451/500000)⟩⟩]
def state39 : List Endpoint := [⟨278, true, (177451/500000)⟩, ⟨128, true, (481179/1000000)⟩, ⟨259, true, (40011/100000)⟩, ⟨245, true, (52761/125000)⟩, ⟨237, true, (293849/1000000)⟩, ⟨123, true, (365361/1000000)⟩, ⟨14, true, (345847/1000000)⟩, ⟨13, true, (66707/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 62, [21, 77, 70], ⟨389, true, (25057/62500)⟩⟩, ⟨.polynomial 64, [73, 17, 31], ⟨569, true, (331331/1000000)⟩⟩, ⟨.polynomial 65, [73, 34, 72], ⟨189, true, (150821/500000)⟩⟩, ⟨.polynomial 66, [12, 87, 11, 88, 65], ⟨26, true, (25599/250000)⟩⟩, ⟨.polynomial 67, [13, 51, 97, 15, 65], ⟨29, true, (24369/200000)⟩⟩, ⟨.polynomial 82, [10, 53, 91, 17, 64], ⟨234, true, (35437/250000)⟩⟩, ⟨.polynomial 4, [18, 90, 91, 42, 68], ⟨126, true, (89727/500000)⟩⟩, ⟨.polynomial 5, [92, 9, 18, 91, 69], ⟨269, true, (164761/1000000)⟩⟩]
def state40 : List Endpoint := [⟨269, true, (164761/1000000)⟩, ⟨126, true, (89727/500000)⟩, ⟨234, true, (35437/250000)⟩, ⟨29, true, (24369/200000)⟩, ⟨26, true, (25599/250000)⟩, ⟨189, true, (150821/500000)⟩, ⟨569, true, (331331/1000000)⟩, ⟨389, true, (25057/62500)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 68, [93, 18, 56, 0, 68], ⟨268, true, (100289/1000000)⟩⟩, ⟨.polynomial 8, [22, 87, 101, 88, 77], ⟨356, true, (87321/500000)⟩⟩, ⟨.polynomial 11, [4, 45, 22, 90, 67], ⟨248, true, (134579/1000000)⟩⟩, ⟨.polynomial 83, [14, 57, 23, 86, 71], ⟨145, true, (3223/25000)⟩⟩, ⟨.polynomial 86, [24, 85, 59, 0, 50], ⟨149, true, (103573/1000000)⟩⟩, ⟨.polynomial 16, [50, 84, 13, 87, 39], ⟨478, true, (38351/250000)⟩⟩, ⟨.polynomial 69, [51, 46, 57, 88, 40], ⟨479, true, (133433/1000000)⟩⟩, ⟨.polynomial 17, [10, 12, 104, 25, 80], ⟨129, true, (1473/12500)⟩⟩]
def state41 : List Endpoint := [⟨129, true, (1473/12500)⟩, ⟨479, true, (133433/1000000)⟩, ⟨478, true, (38351/250000)⟩, ⟨149, true, (103573/1000000)⟩, ⟨145, true, (3223/25000)⟩, ⟨248, true, (134579/1000000)⟩, ⟨356, true, (87321/500000)⟩, ⟨268, true, (100289/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 22, [97, 104, 51, 108, 96, 41, 71], ⟨46, true, (30313/200000)⟩⟩, ⟨.polynomial 27, [102, 61, 99, 98, 54, 95, 81], ⟨467, true, (167163/1000000)⟩⟩, ⟨.polynomial 30, [19, 95, 15, 22, 2, 39, 76], ⟨137, true, (181169/1000000)⟩⟩, ⟨.polynomial 70, [101, 6, 49, 31, 11, 93, 46], ⟨279, true, (88827/500000)⟩⟩, ⟨.polynomial 84, [100, 13, 9, 98, 106, 54, 44], ⟨234, true, (71741/500000)⟩⟩, ⟨.polynomial 71, [107, 54, 20, 14, 31, 99, 84], ⟨168, true, (101621/500000)⟩⟩, ⟨.polynomial 72, [25, 54, 97, 62, 24, 96, 82], ⟨157, true, (62061/500000)⟩⟩, ⟨.polynomial 73, [35, 53, 97, 15, 60, 56, 74], ⟨127, true, (122601/500000)⟩⟩]
def state42 : List Endpoint := [⟨127, true, (122601/500000)⟩, ⟨157, true, (62061/500000)⟩, ⟨168, true, (101621/500000)⟩, ⟨234, true, (71741/500000)⟩, ⟨279, true, (88827/500000)⟩, ⟨137, true, (181169/1000000)⟩, ⟨467, true, (167163/1000000)⟩, ⟨46, true, (30313/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨127, true, (122601/500000)⟩, ⟨157, true, (62061/500000)⟩, ⟨168, true, (101621/500000)⟩, ⟨234, true, (71741/500000)⟩, ⟨279, true, (88827/500000)⟩, ⟨137, true, (181169/1000000)⟩, ⟨467, true, (167163/1000000)⟩, ⟨46, true, (30313/200000)⟩, ⟨129, true, (1473/12500)⟩, ⟨479, true, (133433/1000000)⟩, ⟨478, true, (38351/250000)⟩, ⟨149, true, (103573/1000000)⟩, ⟨145, true, (3223/25000)⟩, ⟨248, true, (134579/1000000)⟩, ⟨356, true, (87321/500000)⟩, ⟨268, true, (100289/1000000)⟩, ⟨126, true, (89727/500000)⟩, ⟨26, true, (25599/250000)⟩, ⟨189, true, (150821/500000)⟩, ⟨569, true, (331331/1000000)⟩, ⟨389, true, (25057/62500)⟩, ⟨278, true, (177451/500000)⟩, ⟨259, true, (40011/100000)⟩, ⟨245, true, (52761/125000)⟩, ⟨14, true, (345847/1000000)⟩, ⟨13, true, (66707/200000)⟩, ⟨25, true, (342749/1000000)⟩, ⟨24, true, (172983/500000)⟩, ⟨289, true, (354033/500000)⟩, ⟨249, true, (354033/500000)⟩, ⟨124, true, (373317/500000)⟩, ⟨139, true, (190401/1000000)⟩, ⟨579, true, (26023/200000)⟩, ⟨17, true, (159847/1000000)⟩, ⟨456, true, (29511/125000)⟩, ⟨378, true, (3358/15625)⟩, ⟨368, true, (25033/200000)⟩, ⟨679, true, (13527/125000)⟩, ⟨678, true, (2526/15625)⟩, ⟨469, false, (15043/25000)⟩, ⟨145, false, (45083/125000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨389, false, (341000299019/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨239, false, (37237/50000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨58, false, (428432150169/500000000000)⟩, ⟨38, false, (268923743873/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 22, 23, 24, 26, 27, 30, 31, 32, 33, 34, 35, 36, 38, 40, 43, 44, 45, 46, 54, 55, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 74, [27, 58, 24, 21, 80, 10, 48], ⟨78, true, (387/2000)⟩⟩, ⟨.polynomial 75, [24, 58, 63, 22, 23, 11, 48], ⟨578, true, (38137/250000)⟩⟩, ⟨.polynomial 35, [19, 9, 74], ⟨24, true, (346961/1000000)⟩⟩, ⟨.polynomial 85, [26, 51, 43], ⟨125, false, (812907/1000000)⟩⟩, ⟨.polynomial 80, [52, 4, 65], ⟨247, false, (536129/1000000)⟩⟩, ⟨.polynomial 39, [77, 74, 11], ⟨247, true, (353163/1000000)⟩⟩, ⟨.polynomial 76, [76, 6, 7], ⟨125, true, (115581/250000)⟩⟩, ⟨.polynomial 40, [77, 11, 39], ⟨259, true, (400769/1000000)⟩⟩]
def state43 : List Endpoint := [⟨259, true, (400769/1000000)⟩, ⟨125, true, (115581/250000)⟩, ⟨247, true, (353163/1000000)⟩, ⟨247, false, (536129/1000000)⟩, ⟨125, false, (812907/1000000)⟩, ⟨24, true, (346961/1000000)⟩, ⟨578, true, (38137/250000)⟩, ⟨78, true, (387/2000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 41, [77, 23, 46], ⟨278, true, (354953/1000000)⟩⟩, ⟨.polynomial 44, [70, 19, 67], ⟨148, true, (84851/250000)⟩⟩, ⟨.polynomial 45, [16, 19, 47], ⟨469, true, (102203/250000)⟩⟩, ⟨.polynomial 49, [23], ⟨134, false, (21777/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [68, 27, 87, 29, 36, 42, 2], ⟨146, true, (103463/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [67, 49, 88, 92, 89, 44, 31], ⟨169, true, (72959/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [67, 12, 13, 91, 90, 74, 32], ⟨179, true, (23129/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [66, 80, 31, 89, 6, 50, 73], ⟨678, true, (163947/1000000)⟩⟩]
def state44 : List Endpoint := [⟨678, true, (163947/1000000)⟩, ⟨179, true, (23129/200000)⟩, ⟨169, true, (72959/500000)⟩, ⟨146, true, (103463/250000)⟩, ⟨134, false, (21777/25000)⟩, ⟨469, true, (102203/250000)⟩, ⟨148, true, (84851/250000)⟩, ⟨278, true, (354953/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 81, 32, 90, 20, 80, 1], ⟨679, true, (10831/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [68, 82, 33, 91, 45, 37, 35], ⟨689, true, (386969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [67, 52, 89, 90, 15, 44], ⟨26, true, (6409/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [68, 53, 90, 91, 49, 12], ⟨126, true, (35949/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [69, 54, 91, 92, 49, 12], ⟨269, true, (164859/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [70, 55, 92, 93, 69, 33], ⟨146, false, (74397/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [70, 83, 22, 16, 70], ⟨127, false, (53521/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [71, 84, 23, 17, 26, 91], ⟨347, true, (54701/200000)⟩⟩]
def state45 : List Endpoint := [⟨347, true, (54701/200000)⟩, ⟨127, false, (53521/125000)⟩, ⟨146, false, (74397/125000)⟩, ⟨269, true, (164859/1000000)⟩, ⟨126, true, (35949/200000)⟩, ⟨26, true, (6409/62500)⟩, ⟨689, true, (386969/1000000)⟩, ⟨679, true, (10831/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [19, 30, 93, 96, 104, 48, 57], ⟨16, true, (29691/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [20, 31, 94, 97, 71, 15, 83], ⟨168, false, (1879/4000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [73, 15, 5, 98, 39, 54], ⟨268, true, (100493/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [74, 16, 6, 99, 100, 94, 47], ⟨368, true, (125687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [75, 37, 32, 22, 101, 95, 48], ⟨378, true, (21713/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [74, 11, 8, 2, 52, 92, 91], ⟨456, true, (119183/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [74, 39, 94, 6, 55, 54, 106], ⟨17, true, (20101/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [75, 40, 95, 7, 96, 18, 17], ⟨167, true, (147033/1000000)⟩⟩]
def state46 : List Endpoint := [⟨167, true, (147033/1000000)⟩, ⟨17, true, (20101/125000)⟩, ⟨456, true, (119183/500000)⟩, ⟨378, true, (21713/100000)⟩, ⟨368, true, (125687/1000000)⟩, ⟨268, true, (100493/1000000)⟩, ⟨168, false, (1879/4000)⟩, ⟨16, true, (29691/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨167, true, (147033/1000000)⟩, ⟨17, true, (20101/125000)⟩, ⟨456, true, (119183/500000)⟩, ⟨378, true, (21713/100000)⟩, ⟨368, true, (125687/1000000)⟩, ⟨268, true, (100493/1000000)⟩, ⟨168, false, (1879/4000)⟩, ⟨16, true, (29691/200000)⟩, ⟨127, false, (53521/125000)⟩, ⟨146, false, (74397/125000)⟩, ⟨126, true, (35949/200000)⟩, ⟨26, true, (6409/62500)⟩, ⟨679, true, (10831/100000)⟩, ⟨678, true, (163947/1000000)⟩, ⟨179, true, (23129/200000)⟩, ⟨169, true, (72959/500000)⟩, ⟨146, true, (103463/250000)⟩, ⟨134, false, (21777/25000)⟩, ⟨148, true, (84851/250000)⟩, ⟨125, true, (115581/250000)⟩, ⟨247, true, (353163/1000000)⟩, ⟨125, false, (812907/1000000)⟩, ⟨24, true, (346961/1000000)⟩, ⟨578, true, (38137/250000)⟩, ⟨127, true, (122601/500000)⟩, ⟨157, true, (62061/500000)⟩, ⟨168, true, (101621/500000)⟩, ⟨234, true, (71741/500000)⟩, ⟨279, true, (88827/500000)⟩, ⟨137, true, (181169/1000000)⟩, ⟨467, true, (167163/1000000)⟩, ⟨46, true, (30313/200000)⟩, ⟨129, true, (1473/12500)⟩, ⟨149, true, (103573/1000000)⟩, ⟨248, true, (134579/1000000)⟩, ⟨356, true, (87321/500000)⟩, ⟨189, true, (150821/500000)⟩, ⟨569, true, (331331/1000000)⟩, ⟨469, false, (15043/25000)⟩, ⟨145, false, (45083/125000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨389, false, (341000299019/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨239, false, (37237/50000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨38, false, (268923743873/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 22, 25, 26, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 45, 46, 50, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [9, 0, 30, 59, 22, 78, 11], ⟨27, true, (15723/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [10, 1, 31, 60, 61, 59, 38], ⟨579, true, (407/3125)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [42, 58, 25, 27, 37, 65, 6], ⟨367, true, (107979/1000000)⟩⟩, ⟨.polynomial 50, [39, 44], ⟨139, true, (190417/1000000)⟩⟩, ⟨.polynomial 51, [1, 61], ⟨35, true, (707829/1000000)⟩⟩, ⟨.polynomial 52, [72, 5], ⟨124, true, (746883/1000000)⟩⟩, ⟨.polynomial 53, [73, 18], ⟨249, true, (2213/3125)⟩⟩, ⟨.polynomial 54, [74, 19], ⟨289, true, (2213/3125)⟩⟩]
def state47 : List Endpoint := [⟨289, true, (2213/3125)⟩, ⟨249, true, (2213/3125)⟩, ⟨124, true, (746883/1000000)⟩, ⟨35, true, (707829/1000000)⟩, ⟨139, true, (190417/1000000)⟩, ⟨367, true, (107979/1000000)⟩, ⟨579, true, (407/3125)⟩, ⟨27, true, (15723/100000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 77, [19, 39, 78], ⟨24, true, (347109/1000000)⟩⟩, ⟨.polynomial 55, [8, 84, 77], ⟨25, true, (34323/100000)⟩⟩, ⟨.polynomial 56, [87, 17, 73], ⟨13, true, (66891/200000)⟩⟩, ⟨.polynomial 58, [87, 12, 70], ⟨14, true, (43351/125000)⟩⟩, ⟨.polynomial 78, [84, 79, 9], ⟨237, true, (293979/1000000)⟩⟩, ⟨.polynomial 1, [83, 82, 15], ⟨245, true, (212183/500000)⟩⟩, ⟨.polynomial 60, [82, 42, 12], ⟨259, true, (200447/500000)⟩⟩, ⟨.polynomial 79, [25, 20, 41], ⟨128, true, (12087/25000)⟩⟩]
def state48 : List Endpoint := [⟨128, true, (12087/25000)⟩, ⟨259, true, (200447/500000)⟩, ⟨245, true, (212183/500000)⟩, ⟨237, true, (293979/1000000)⟩, ⟨14, true, (43351/125000)⟩, ⟨13, true, (66891/200000)⟩, ⟨25, true, (34323/100000)⟩, ⟨24, true, (347109/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 61, [83, 21, 29], ⟨278, true, (1117/3125)⟩⟩, ⟨.polynomial 62, [20, 79, 72], ⟨389, true, (40313/100000)⟩⟩, ⟨.polynomial 64, [75, 16, 30], ⟨569, true, (6631/20000)⟩⟩, ⟨.polynomial 65, [75, 33, 74], ⟨189, true, (60329/200000)⟩⟩, ⟨.polynomial 66, [11, 89, 10, 90, 68], ⟨26, true, (51319/500000)⟩⟩, ⟨.polynomial 67, [12, 53, 99, 14, 68], ⟨29, true, (122107/1000000)⟩⟩, ⟨.polynomial 4, [16, 91, 92, 41, 70], ⟨126, true, (89891/500000)⟩⟩, ⟨.polynomial 5, [93, 8, 16, 92, 71], ⟨269, true, (164891/1000000)⟩⟩]
def state49 : List Endpoint := [⟨269, true, (164891/1000000)⟩, ⟨126, true, (89891/500000)⟩, ⟨29, true, (122107/1000000)⟩, ⟨26, true, (51319/500000)⟩, ⟨189, true, (60329/200000)⟩, ⟨569, true, (6631/20000)⟩, ⟨389, true, (40313/100000)⟩, ⟨278, true, (1117/3125)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 68, [94, 16, 58, 0, 70], ⟨268, true, (25127/250000)⟩⟩, ⟨.polynomial 8, [20, 88, 102, 89, 78], ⟨356, true, (174661/1000000)⟩⟩, ⟨.polynomial 11, [53, 44, 20, 91, 43], ⟨248, true, (27129/200000)⟩⟩, ⟨.polynomial 83, [13, 60, 21, 87, 73], ⟨145, true, (6473/50000)⟩⟩, ⟨.polynomial 86, [22, 86, 60, 0, 49], ⟨149, true, (104213/1000000)⟩⟩, ⟨.polynomial 16, [49, 85, 12, 88, 37], ⟨478, true, (77173/500000)⟩⟩, ⟨.polynomial 69, [50, 44, 58, 89, 38], ⟨479, true, (133973/1000000)⟩⟩, ⟨.polynomial 17, [9, 11, 105, 23, 82], ⟨129, true, (117941/1000000)⟩⟩]
def state50 : List Endpoint := [⟨129, true, (117941/1000000)⟩, ⟨479, true, (133973/1000000)⟩, ⟨478, true, (77173/500000)⟩, ⟨149, true, (104213/1000000)⟩, ⟨145, true, (6473/50000)⟩, ⟨248, true, (27129/200000)⟩, ⟨356, true, (174661/1000000)⟩, ⟨268, true, (25127/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 22, [98, 105, 50, 109, 97, 39, 74], ⟨46, true, (75963/500000)⟩⟩, ⟨.polynomial 27, [103, 62, 100, 99, 53, 96, 83], ⟨467, true, (6699/40000)⟩⟩, ⟨.polynomial 30, [18, 96, 14, 21, 2, 37, 78], ⟨137, true, (90891/500000)⟩⟩, ⟨.polynomial 70, [102, 6, 47, 29, 11, 94, 44], ⟨279, true, (88983/500000)⟩⟩, ⟨.polynomial 84, [101, 13, 9, 99, 107, 52, 42], ⟨234, true, (7219/50000)⟩⟩, ⟨.polynomial 71, [108, 52, 19, 14, 29, 100, 86], ⟨168, true, (20397/100000)⟩⟩, ⟨.polynomial 72, [24, 52, 98, 62, 23, 97, 84], ⟨157, true, (124609/1000000)⟩⟩, ⟨.polynomial 73, [33, 51, 98, 15, 59, 54, 77], ⟨127, true, (245567/1000000)⟩⟩]
def state51 : List Endpoint := [⟨127, true, (245567/1000000)⟩, ⟨157, true, (124609/1000000)⟩, ⟨168, true, (20397/100000)⟩, ⟨234, true, (7219/50000)⟩, ⟨279, true, (88983/500000)⟩, ⟨137, true, (90891/500000)⟩, ⟨467, true, (6699/40000)⟩, ⟨46, true, (75963/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨127, true, (245567/1000000)⟩, ⟨157, true, (124609/1000000)⟩, ⟨168, true, (20397/100000)⟩, ⟨234, true, (7219/50000)⟩, ⟨279, true, (88983/500000)⟩, ⟨137, true, (90891/500000)⟩, ⟨467, true, (6699/40000)⟩, ⟨46, true, (75963/500000)⟩, ⟨129, true, (117941/1000000)⟩, ⟨479, true, (133973/1000000)⟩, ⟨478, true, (77173/500000)⟩, ⟨149, true, (104213/1000000)⟩, ⟨145, true, (6473/50000)⟩, ⟨248, true, (27129/200000)⟩, ⟨356, true, (174661/1000000)⟩, ⟨268, true, (25127/250000)⟩, ⟨126, true, (89891/500000)⟩, ⟨26, true, (51319/500000)⟩, ⟨189, true, (60329/200000)⟩, ⟨569, true, (6631/20000)⟩, ⟨389, true, (40313/100000)⟩, ⟨278, true, (1117/3125)⟩, ⟨259, true, (200447/500000)⟩, ⟨245, true, (212183/500000)⟩, ⟨14, true, (43351/125000)⟩, ⟨13, true, (66891/200000)⟩, ⟨25, true, (34323/100000)⟩, ⟨289, true, (2213/3125)⟩, ⟨249, true, (2213/3125)⟩, ⟨124, true, (746883/1000000)⟩, ⟨139, true, (190417/1000000)⟩, ⟨579, true, (407/3125)⟩, ⟨17, true, (20101/125000)⟩, ⟨456, true, (119183/500000)⟩, ⟨378, true, (21713/100000)⟩, ⟨368, true, (125687/1000000)⟩, ⟨679, true, (10831/100000)⟩, ⟨678, true, (163947/1000000)⟩, ⟨179, true, (23129/200000)⟩, ⟨469, false, (15043/25000)⟩, ⟨145, false, (45083/125000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨239, false, (37237/50000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨38, false, (268923743873/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 32, 33, 34, 36, 38, 41, 42, 43, 44, 52, 53, 54, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 75, [23, 55, 60, 21, 22, 10, 46], ⟨578, true, (153627/1000000)⟩⟩, ⟨.polynomial 35, [18, 8, 71], ⟨24, true, (86891/250000)⟩⟩, ⟨.polynomial 85, [25, 49, 42], ⟨125, false, (810629/1000000)⟩⟩, ⟨.polynomial 80, [50, 3, 62], ⟨247, false, (133941/250000)⟩⟩, ⟨.polynomial 39, [74, 71, 10], ⟨247, true, (14139/40000)⟩⟩, ⟨.polynomial 76, [73, 5, 6], ⟨125, true, (57897/125000)⟩⟩, ⟨.polynomial 40, [74, 10, 37], ⟨259, true, (200603/500000)⟩⟩, ⟨.polynomial 41, [74, 22, 44], ⟨278, true, (71491/200000)⟩⟩]
def state52 : List Endpoint := [⟨278, true, (71491/200000)⟩, ⟨259, true, (200603/500000)⟩, ⟨125, true, (57897/125000)⟩, ⟨247, true, (14139/40000)⟩, ⟨247, false, (133941/250000)⟩, ⟨125, false, (810629/1000000)⟩, ⟨24, true, (86891/250000)⟩, ⟨578, true, (153627/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 44, [67, 18, 64], ⟨148, true, (170173/500000)⟩⟩, ⟨.polynomial 45, [15, 18, 45], ⟨469, true, (204879/500000)⟩⟩, ⟨.polynomial 49, [22], ⟨134, false, (43527/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [65, 26, 84, 28, 35, 40, 2], ⟨146, true, (103669/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [64, 47, 85, 89, 86, 42, 30], ⟨169, true, (145921/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [63, 76, 29, 85, 5, 47, 69], ⟨678, true, (164977/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [64, 77, 30, 86, 18, 76, 52], ⟨679, true, (21671/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [65, 78, 31, 87, 42, 35, 33], ⟨689, true, (193823/500000)⟩⟩]
def state53 : List Endpoint := [⟨689, true, (193823/500000)⟩, ⟨679, true, (21671/200000)⟩, ⟨678, true, (164977/1000000)⟩, ⟨169, true, (145921/1000000)⟩, ⟨146, true, (103669/250000)⟩, ⟨134, false, (43527/50000)⟩, ⟨469, true, (204879/500000)⟩, ⟨148, true, (170173/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [64, 49, 85, 86, 14, 42], ⟨26, true, (20541/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [65, 50, 86, 87, 46, 11], ⟨126, true, (44977/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [66, 51, 87, 88, 46, 11], ⟨269, true, (82469/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [67, 52, 88, 89, 66, 31], ⟨146, false, (74387/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [67, 79, 20, 15, 67], ⟨127, false, (26741/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [68, 80, 21, 16, 24, 87], ⟨347, true, (68457/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [18, 28, 89, 92, 100, 46, 54], ⟨16, true, (148827/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [19, 29, 90, 93, 68, 14, 79], ⟨168, false, (234669/500000)⟩⟩]
def state54 : List Endpoint := [⟨168, false, (234669/500000)⟩, ⟨16, true, (148827/1000000)⟩, ⟨347, true, (68457/250000)⟩, ⟨127, false, (26741/62500)⟩, ⟨146, false, (74387/125000)⟩, ⟨269, true, (82469/500000)⟩, ⟨126, true, (44977/250000)⟩, ⟨26, true, (20541/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [70, 14, 5, 94, 37, 51], ⟨268, true, (25179/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [71, 15, 6, 95, 96, 90, 45], ⟨368, true, (125923/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 35, 30, 21, 97, 91, 46], ⟨378, true, (109067/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [71, 11, 8, 2, 50, 88, 87], ⟨456, true, (59907/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [71, 37, 90, 6, 53, 52, 102], ⟨17, true, (80613/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [72, 38, 91, 7, 92, 17, 16], ⟨167, true, (36787/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [10, 0, 36, 89, 28, 108, 13], ⟨27, true, (78731/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [11, 1, 37, 90, 91, 89, 50], ⟨579, true, (130279/1000000)⟩⟩]
def state55 : List Endpoint := [⟨579, true, (130279/1000000)⟩, ⟨27, true, (78731/500000)⟩, ⟨167, true, (36787/250000)⟩, ⟨17, true, (80613/500000)⟩, ⟨456, true, (59907/250000)⟩, ⟨378, true, (109067/500000)⟩, ⟨368, true, (125923/1000000)⟩, ⟨268, true, (25179/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨579, true, (130279/1000000)⟩, ⟨27, true, (78731/500000)⟩, ⟨167, true, (36787/250000)⟩, ⟨17, true, (80613/500000)⟩, ⟨456, true, (59907/250000)⟩, ⟨378, true, (109067/500000)⟩, ⟨368, true, (125923/1000000)⟩, ⟨268, true, (25179/250000)⟩, ⟨168, false, (234669/500000)⟩, ⟨16, true, (148827/1000000)⟩, ⟨127, false, (26741/62500)⟩, ⟨146, false, (74387/125000)⟩, ⟨126, true, (44977/250000)⟩, ⟨26, true, (20541/200000)⟩, ⟨679, true, (21671/200000)⟩, ⟨678, true, (164977/1000000)⟩, ⟨169, true, (145921/1000000)⟩, ⟨146, true, (103669/250000)⟩, ⟨134, false, (43527/50000)⟩, ⟨148, true, (170173/500000)⟩, ⟨125, true, (57897/125000)⟩, ⟨247, true, (14139/40000)⟩, ⟨125, false, (810629/1000000)⟩, ⟨578, true, (153627/1000000)⟩, ⟨127, true, (245567/1000000)⟩, ⟨157, true, (124609/1000000)⟩, ⟨168, true, (20397/100000)⟩, ⟨234, true, (7219/50000)⟩, ⟨279, true, (88983/500000)⟩, ⟨137, true, (90891/500000)⟩, ⟨46, true, (75963/500000)⟩, ⟨129, true, (117941/1000000)⟩, ⟨149, true, (104213/1000000)⟩, ⟨248, true, (27129/200000)⟩, ⟨356, true, (174661/1000000)⟩, ⟨189, true, (60329/200000)⟩, ⟨179, true, (23129/200000)⟩, ⟨469, false, (15043/25000)⟩, ⟨145, false, (45083/125000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨239, false, (37237/50000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 18, 19, 20, 21, 23, 26, 27, 29, 31, 32, 33, 34, 35, 36, 37, 39, 40, 43, 45, 46, 50, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [39, 53, 23, 25, 34, 60, 6], ⟨367, true, (108039/1000000)⟩⟩, ⟨.polynomial 51, [0, 55], ⟨35, true, (707889/1000000)⟩⟩, ⟨.polynomial 52, [66, 4], ⟨124, true, (373499/500000)⟩⟩, ⟨.polynomial 53, [67, 17], ⟨249, true, (141641/200000)⟩⟩, ⟨.polynomial 54, [68, 18], ⟨289, true, (141641/200000)⟩⟩, ⟨.polynomial 77, [18, 35, 72], ⟨24, true, (347631/1000000)⟩⟩, ⟨.polynomial 55, [7, 78, 71], ⟨25, true, (171731/500000)⟩⟩, ⟨.polynomial 56, [81, 16, 67], ⟨13, true, (334827/1000000)⟩⟩]
def state56 : List Endpoint := [⟨13, true, (334827/1000000)⟩, ⟨25, true, (171731/500000)⟩, ⟨24, true, (347631/1000000)⟩, ⟨289, true, (141641/200000)⟩, ⟨249, true, (141641/200000)⟩, ⟨124, true, (373499/500000)⟩, ⟨35, true, (707889/1000000)⟩, ⟨367, true, (108039/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 58, [81, 11, 64], ⟨14, true, (173613/500000)⟩⟩, ⟨.polynomial 78, [78, 73, 8], ⟨237, true, (294039/1000000)⟩⟩, ⟨.polynomial 1, [77, 76, 14], ⟨245, true, (106407/250000)⟩⟩, ⟨.polynomial 60, [76, 39, 11], ⟨259, true, (80249/200000)⟩⟩, ⟨.polynomial 79, [24, 19, 38], ⟨128, true, (242297/500000)⟩⟩, ⟨.polynomial 61, [77, 20, 28], ⟨278, true, (358693/1000000)⟩⟩, ⟨.polynomial 62, [19, 73, 66], ⟨389, true, (202067/500000)⟩⟩, ⟨.polynomial 64, [69, 15, 29], ⟨569, true, (165817/500000)⟩⟩]
def state57 : List Endpoint := [⟨569, true, (165817/500000)⟩, ⟨389, true, (202067/500000)⟩, ⟨278, true, (358693/1000000)⟩, ⟨128, true, (242297/500000)⟩, ⟨259, true, (80249/200000)⟩, ⟨245, true, (106407/250000)⟩, ⟨237, true, (294039/1000000)⟩, ⟨14, true, (173613/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 66, [10, 82, 9, 83, 62], ⟨26, true, (411/4000)⟩⟩, ⟨.polynomial 67, [11, 48, 92, 13, 62], ⟨29, true, (61111/500000)⟩⟩, ⟨.polynomial 4, [15, 84, 85, 38, 64], ⟨126, true, (7197/40000)⟩⟩, ⟨.polynomial 5, [86, 7, 15, 85, 65], ⟨269, true, (3299/20000)⟩⟩, ⟨.polynomial 68, [87, 15, 53, 0, 64], ⟨268, true, (100723/1000000)⟩⟩, ⟨.polynomial 8, [19, 81, 95, 82, 71], ⟨356, true, (174669/1000000)⟩⟩, ⟨.polynomial 11, [49, 41, 19, 84, 40], ⟨248, true, (17031/125000)⟩⟩, ⟨.polynomial 83, [12, 55, 20, 80, 67], ⟨145, true, (129933/1000000)⟩⟩]
def state58 : List Endpoint := [⟨145, true, (129933/1000000)⟩, ⟨248, true, (17031/125000)⟩, ⟨356, true, (174669/1000000)⟩, ⟨268, true, (100723/1000000)⟩, ⟨269, true, (3299/20000)⟩, ⟨126, true, (7197/40000)⟩, ⟨29, true, (61111/500000)⟩, ⟨26, true, (411/4000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 86, [21, 79, 55, 0, 46], ⟨149, true, (26151/250000)⟩⟩, ⟨.polynomial 16, [46, 78, 11, 81, 35], ⟨478, true, (77399/500000)⟩⟩, ⟨.polynomial 69, [47, 62, 54, 82, 36], ⟨479, true, (134223/1000000)⟩⟩, ⟨.polynomial 17, [9, 62, 98, 22, 76], ⟨129, true, (58993/500000)⟩⟩, ⟨.polynomial 22, [91, 98, 47, 102, 90, 37, 68], ⟨46, true, (152103/1000000)⟩⟩, ⟨.polynomial 27, [96, 58, 93, 92, 50, 89, 77], ⟨467, true, (167607/1000000)⟩⟩, ⟨.polynomial 30, [17, 89, 65, 20, 2, 35, 72], ⟨137, true, (45517/250000)⟩⟩, ⟨.polynomial 70, [95, 6, 45, 28, 11, 87, 42], ⟨279, true, (89069/500000)⟩⟩]
def state59 : List Endpoint := [⟨279, true, (89069/500000)⟩, ⟨137, true, (45517/250000)⟩, ⟨467, true, (167607/1000000)⟩, ⟨46, true, (152103/1000000)⟩, ⟨129, true, (58993/500000)⟩, ⟨479, true, (134223/1000000)⟩, ⟨478, true, (77399/500000)⟩, ⟨149, true, (26151/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 84, [94, 13, 9, 92, 100, 49, 40], ⟨234, true, (72409/500000)⟩⟩, ⟨.polynomial 71, [101, 49, 18, 14, 28, 93, 80], ⟨168, true, (25537/125000)⟩⟩, ⟨.polynomial 72, [23, 70, 91, 58, 22, 90, 78], ⟨157, true, (124851/1000000)⟩⟩, ⟨.polynomial 73, [32, 49, 91, 15, 56, 51, 72], ⟨127, true, (24573/100000)⟩⟩, ⟨.polynomial 75, [25, 88, 93, 22, 24, 10, 80], ⟨578, true, (154163/1000000)⟩⟩, ⟨.polynomial 35, [20, 8, 104], ⟨24, true, (347853/1000000)⟩⟩, ⟨.polynomial 85, [27, 83, 76], ⟨125, false, (809367/1000000)⟩⟩, ⟨.polynomial 80, [84, 3, 95], ⟨247, false, (535601/1000000)⟩⟩]
def state60 : List Endpoint := [⟨247, false, (535601/1000000)⟩, ⟨125, false, (809367/1000000)⟩, ⟨24, true, (347853/1000000)⟩, ⟨578, true, (154163/1000000)⟩, ⟨127, true, (24573/100000)⟩, ⟨157, true, (124851/1000000)⟩, ⟨168, true, (25537/125000)⟩, ⟨234, true, (72409/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨247, false, (535601/1000000)⟩, ⟨125, false, (809367/1000000)⟩, ⟨24, true, (347853/1000000)⟩, ⟨578, true, (154163/1000000)⟩, ⟨127, true, (24573/100000)⟩, ⟨157, true, (124851/1000000)⟩, ⟨168, true, (25537/125000)⟩, ⟨234, true, (72409/500000)⟩, ⟨279, true, (89069/500000)⟩, ⟨137, true, (45517/250000)⟩, ⟨467, true, (167607/1000000)⟩, ⟨46, true, (152103/1000000)⟩, ⟨129, true, (58993/500000)⟩, ⟨479, true, (134223/1000000)⟩, ⟨478, true, (77399/500000)⟩, ⟨149, true, (26151/250000)⟩, ⟨145, true, (129933/1000000)⟩, ⟨248, true, (17031/125000)⟩, ⟨356, true, (174669/1000000)⟩, ⟨268, true, (100723/1000000)⟩, ⟨126, true, (7197/40000)⟩, ⟨26, true, (411/4000)⟩, ⟨569, true, (165817/500000)⟩, ⟨389, true, (202067/500000)⟩, ⟨245, true, (106407/250000)⟩, ⟨14, true, (173613/500000)⟩, ⟨13, true, (334827/1000000)⟩, ⟨25, true, (171731/500000)⟩, ⟨289, true, (141641/200000)⟩, ⟨249, true, (141641/200000)⟩, ⟨124, true, (373499/500000)⟩, ⟨579, true, (130279/1000000)⟩, ⟨17, true, (80613/500000)⟩, ⟨456, true, (59907/250000)⟩, ⟨378, true, (109067/500000)⟩, ⟨679, true, (21671/200000)⟩, ⟨678, true, (164977/1000000)⟩, ⟨169, true, (145921/1000000)⟩, ⟨189, true, (60329/200000)⟩, ⟨179, true, (23129/200000)⟩, ⟨469, false, (15043/25000)⟩, ⟨145, false, (45083/125000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨239, false, (37237/50000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 29, 31, 32, 33, 35, 36, 37, 40, 43, 44, 45, 54, 55, 56, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 39, [70, 67, 10], ⟨247, true, (353607/1000000)⟩⟩, ⟨.polynomial 76, [69, 5, 6], ⟨125, true, (463581/1000000)⟩⟩, ⟨.polynomial 40, [70, 10, 33], ⟨259, true, (401417/1000000)⟩⟩, ⟨.polynomial 41, [70, 22, 39], ⟨278, true, (3587/10000)⟩⟩, ⟨.polynomial 44, [63, 18, 60], ⟨148, true, (170399/500000)⟩⟩, ⟨.polynomial 45, [15, 18, 40], ⟨469, true, (82037/200000)⟩⟩, ⟨.polynomial 49, [22], ⟨134, false, (870067/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [61, 26, 80, 28, 32, 37, 2], ⟨146, true, (51883/125000)⟩⟩]
def state61 : List Endpoint := [⟨146, true, (51883/125000)⟩, ⟨134, false, (870067/1000000)⟩, ⟨469, true, (82037/200000)⟩, ⟨148, true, (170399/500000)⟩, ⟨278, true, (3587/10000)⟩, ⟨259, true, (401417/1000000)⟩, ⟨125, true, (463581/1000000)⟩, ⟨247, true, (353607/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [59, 71, 28, 80, 4, 42, 64], ⟨678, true, (165459/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [60, 72, 29, 81, 17, 71, 48], ⟨679, true, (5419/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [61, 73, 30, 82, 38, 33, 48], ⟨689, true, (24247/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [60, 44, 80, 81, 13, 38], ⟨26, true, (102783/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [61, 45, 81, 82, 42, 10], ⟨126, true, (89993/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [62, 46, 82, 83, 42, 10], ⟨269, true, (10311/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [63, 47, 83, 84, 62, 30], ⟨146, false, (297513/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [63, 74, 19, 14, 63], ⟨127, false, (106931/250000)⟩⟩]
def state62 : List Endpoint := [⟨127, false, (106931/250000)⟩, ⟨146, false, (297513/500000)⟩, ⟨269, true, (10311/62500)⟩, ⟨126, true, (89993/500000)⟩, ⟨26, true, (102783/1000000)⟩, ⟨689, true, (24247/62500)⟩, ⟨679, true, (5419/50000)⟩, ⟨678, true, (165459/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [64, 75, 20, 15, 23, 82], ⟨347, true, (273971/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [17, 27, 84, 87, 95, 42, 49], ⟨16, true, (148989/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [18, 28, 85, 88, 64, 13, 74], ⟨168, false, (469149/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [66, 13, 5, 89, 36, 47], ⟨268, true, (2521/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [67, 14, 6, 90, 91, 85, 43], ⟨368, true, (126029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 34, 29, 20, 92, 86, 44], ⟨378, true, (109293/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [67, 11, 8, 2, 46, 83, 82], ⟨456, true, (240303/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [67, 36, 85, 6, 49, 48, 97], ⟨17, true, (2522/15625)⟩⟩]
def state63 : List Endpoint := [⟨17, true, (2522/15625)⟩, ⟨456, true, (240303/1000000)⟩, ⟨378, true, (109293/500000)⟩, ⟨368, true, (126029/1000000)⟩, ⟨268, true, (2521/25000)⟩, ⟨168, false, (469149/1000000)⟩, ⟨16, true, (148989/1000000)⟩, ⟨347, true, (273971/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 37, 86, 7, 87, 16, 61], ⟨167, true, (147201/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [10, 0, 35, 84, 27, 103, 13], ⟨27, true, (19697/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [11, 1, 36, 85, 86, 84, 48], ⟨579, true, (130297/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [69, 83, 30, 32, 45, 90, 6], ⟨367, true, (27017/250000)⟩⟩, ⟨.polynomial 51, [0, 85], ⟨35, true, (353959/500000)⟩⟩, ⟨.polynomial 52, [96, 4], ⟨124, true, (747051/1000000)⟩⟩, ⟨.polynomial 53, [97, 20], ⟨249, true, (70823/100000)⟩⟩, ⟨.polynomial 54, [98, 21], ⟨289, true, (70823/100000)⟩⟩]
def state64 : List Endpoint := [⟨289, true, (70823/100000)⟩, ⟨249, true, (70823/100000)⟩, ⟨124, true, (747051/1000000)⟩, ⟨35, true, (353959/500000)⟩, ⟨367, true, (27017/250000)⟩, ⟨579, true, (130297/1000000)⟩, ⟨27, true, (19697/125000)⟩, ⟨167, true, (147201/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨289, true, (70823/100000)⟩, ⟨249, true, (70823/100000)⟩, ⟨124, true, (747051/1000000)⟩, ⟨35, true, (353959/500000)⟩, ⟨367, true, (27017/250000)⟩, ⟨579, true, (130297/1000000)⟩, ⟨27, true, (19697/125000)⟩, ⟨17, true, (2522/15625)⟩, ⟨456, true, (240303/1000000)⟩, ⟨378, true, (109293/500000)⟩, ⟨268, true, (2521/25000)⟩, ⟨168, false, (469149/1000000)⟩, ⟨16, true, (148989/1000000)⟩, ⟨127, false, (106931/250000)⟩, ⟨146, false, (297513/500000)⟩, ⟨126, true, (89993/500000)⟩, ⟨26, true, (102783/1000000)⟩, ⟨679, true, (5419/50000)⟩, ⟨678, true, (165459/1000000)⟩, ⟨146, true, (51883/125000)⟩, ⟨134, false, (870067/1000000)⟩, ⟨148, true, (170399/500000)⟩, ⟨125, true, (463581/1000000)⟩, ⟨247, true, (353607/1000000)⟩, ⟨125, false, (809367/1000000)⟩, ⟨127, true, (24573/100000)⟩, ⟨168, true, (25537/125000)⟩, ⟨234, true, (72409/500000)⟩, ⟨279, true, (89069/500000)⟩, ⟨137, true, (45517/250000)⟩, ⟨46, true, (152103/1000000)⟩, ⟨129, true, (58993/500000)⟩, ⟨149, true, (26151/250000)⟩, ⟨248, true, (17031/125000)⟩, ⟨169, true, (145921/1000000)⟩, ⟨189, true, (60329/200000)⟩, ⟨179, true, (23129/200000)⟩, ⟨469, false, (15043/25000)⟩, ⟨145, false, (45083/125000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨239, false, (37237/50000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 19, 20, 22, 23, 24, 25, 27, 30, 31, 33, 36, 38, 39, 40, 41, 43, 44, 47, 49, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 77, [16, 30, 67], ⟨24, true, (173943/500000)⟩⟩, ⟨.polynomial 55, [7, 73, 66], ⟨25, true, (42947/125000)⟩⟩, ⟨.polynomial 56, [76, 14, 62], ⟨13, true, (334989/1000000)⟩⟩, ⟨.polynomial 58, [76, 10, 59], ⟨14, true, (21713/62500)⟩⟩, ⟨.polynomial 78, [73, 68, 8], ⟨237, true, (73517/250000)⟩⟩, ⟨.polynomial 1, [72, 71, 13], ⟨245, true, (426303/1000000)⟩⟩, ⟨.polynomial 60, [71, 34, 11], ⟨259, true, (80287/200000)⟩⟩, ⟨.polynomial 79, [22, 17, 33], ⟨128, true, (242561/500000)⟩⟩]
def state65 : List Endpoint := [⟨128, true, (242561/500000)⟩, ⟨259, true, (80287/200000)⟩, ⟨245, true, (426303/1000000)⟩, ⟨237, true, (73517/250000)⟩, ⟨14, true, (21713/62500)⟩, ⟨13, true, (334989/1000000)⟩, ⟨25, true, (42947/125000)⟩, ⟨24, true, (173943/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 61, [72, 18, 26], ⟨278, true, (359299/1000000)⟩⟩, ⟨.polynomial 62, [18, 68, 61], ⟨389, true, (202293/500000)⟩⟩, ⟨.polynomial 64, [64, 15, 27], ⟨569, true, (331677/1000000)⟩⟩, ⟨.polynomial 66, [10, 77, 9, 78, 57], ⟨26, true, (20561/200000)⟩⟩, ⟨.polynomial 67, [11, 43, 87, 13, 57], ⟨29, true, (122277/1000000)⟩⟩, ⟨.polynomial 4, [15, 79, 80, 35, 59], ⟨126, true, (89997/500000)⟩⟩, ⟨.polynomial 5, [81, 7, 15, 80, 60], ⟨269, true, (82491/500000)⟩⟩, ⟨.polynomial 68, [82, 15, 48, 0, 59], ⟨268, true, (25211/250000)⟩⟩]
def state66 : List Endpoint := [⟨268, true, (25211/250000)⟩, ⟨269, true, (82491/500000)⟩, ⟨126, true, (89997/500000)⟩, ⟨29, true, (122277/1000000)⟩, ⟨26, true, (20561/200000)⟩, ⟨569, true, (331677/1000000)⟩, ⟨389, true, (202293/500000)⟩, ⟨278, true, (359299/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 8, [19, 76, 90, 77, 66], ⟨356, true, (87337/500000)⟩⟩, ⟨.polynomial 11, [44, 38, 19, 79, 37], ⟨248, true, (5463/40000)⟩⟩, ⟨.polynomial 83, [12, 50, 20, 75, 62], ⟨145, true, (130209/1000000)⟩⟩, ⟨.polynomial 86, [21, 74, 50, 0, 43], ⟨149, true, (5241/50000)⟩⟩, ⟨.polynomial 16, [43, 73, 11, 76, 33], ⟨478, true, (155007/1000000)⟩⟩, ⟨.polynomial 69, [44, 57, 49, 77, 34], ⟨479, true, (67169/500000)⟩⟩, ⟨.polynomial 17, [9, 57, 93, 22, 71], ⟨129, true, (14751/125000)⟩⟩, ⟨.polynomial 22, [86, 93, 44, 97, 85, 35, 63], ⟨46, true, (76093/500000)⟩⟩]
def state67 : List Endpoint := [⟨46, true, (76093/500000)⟩, ⟨129, true, (14751/125000)⟩, ⟨479, true, (67169/500000)⟩, ⟨478, true, (155007/1000000)⟩, ⟨149, true, (5241/50000)⟩, ⟨145, true, (130209/1000000)⟩, ⟨248, true, (5463/40000)⟩, ⟨356, true, (87337/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 27, [91, 53, 88, 87, 47, 84, 72], ⟨467, true, (167667/1000000)⟩⟩, ⟨.polynomial 30, [17, 84, 60, 20, 2, 34, 67], ⟨137, true, (911/5000)⟩⟩, ⟨.polynomial 70, [90, 6, 43, 28, 11, 82, 40], ⟨279, true, (178239/1000000)⟩⟩, ⟨.polynomial 84, [89, 13, 9, 87, 95, 46, 38], ⟨234, true, (18129/125000)⟩⟩, ⟨.polynomial 71, [96, 62, 18, 14, 28, 88, 75], ⟨168, true, (40889/200000)⟩⟩, ⟨.polynomial 72, [23, 65, 86, 54, 22, 85, 73], ⟨157, true, (62489/500000)⟩⟩, ⟨.polynomial 73, [32, 47, 86, 15, 53, 64, 67], ⟨127, true, (245807/1000000)⟩⟩, ⟨.polynomial 75, [25, 83, 88, 22, 24, 10, 75], ⟨578, true, (38607/250000)⟩⟩]
def state68 : List Endpoint := [⟨578, true, (38607/250000)⟩, ⟨127, true, (245807/1000000)⟩, ⟨157, true, (62489/500000)⟩, ⟨168, true, (40889/200000)⟩, ⟨234, true, (18129/125000)⟩, ⟨279, true, (178239/1000000)⟩, ⟨137, true, (911/5000)⟩, ⟨467, true, (167667/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨578, true, (38607/250000)⟩, ⟨127, true, (245807/1000000)⟩, ⟨157, true, (62489/500000)⟩, ⟨168, true, (40889/200000)⟩, ⟨234, true, (18129/125000)⟩, ⟨279, true, (178239/1000000)⟩, ⟨137, true, (911/5000)⟩, ⟨467, true, (167667/1000000)⟩, ⟨46, true, (76093/500000)⟩, ⟨129, true, (14751/125000)⟩, ⟨479, true, (67169/500000)⟩, ⟨478, true, (155007/1000000)⟩, ⟨149, true, (5241/50000)⟩, ⟨145, true, (130209/1000000)⟩, ⟨248, true, (5463/40000)⟩, ⟨356, true, (87337/500000)⟩, ⟨268, true, (25211/250000)⟩, ⟨126, true, (89997/500000)⟩, ⟨26, true, (20561/200000)⟩, ⟨569, true, (331677/1000000)⟩, ⟨389, true, (202293/500000)⟩, ⟨245, true, (426303/1000000)⟩, ⟨14, true, (21713/62500)⟩, ⟨13, true, (334989/1000000)⟩, ⟨25, true, (42947/125000)⟩, ⟨289, true, (70823/100000)⟩, ⟨249, true, (70823/100000)⟩, ⟨124, true, (747051/1000000)⟩, ⟨579, true, (130297/1000000)⟩, ⟨17, true, (2522/15625)⟩, ⟨456, true, (240303/1000000)⟩, ⟨378, true, (109293/500000)⟩, ⟨679, true, (5419/50000)⟩, ⟨678, true, (165459/1000000)⟩, ⟨169, true, (145921/1000000)⟩, ⟨189, true, (60329/200000)⟩, ⟨179, true, (23129/200000)⟩, ⟨469, false, (15043/25000)⟩, ⟨145, false, (45083/125000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 26, 28, 29, 30, 32, 33, 34, 37, 39, 40, 41, 49, 50, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 35, [18, 8, 66], ⟨24, true, (347991/1000000)⟩⟩, ⟨.polynomial 85, [22, 46, 39], ⟨125, false, (202173/250000)⟩⟩, ⟨.polynomial 80, [47, 3, 57], ⟨247, false, (133881/250000)⟩⟩, ⟨.polynomial 39, [69, 66, 10], ⟨247, true, (353667/1000000)⟩⟩, ⟨.polynomial 76, [68, 5, 6], ⟨125, true, (92757/200000)⟩⟩, ⟨.polynomial 40, [69, 10, 33], ⟨259, true, (6274/15625)⟩⟩, ⟨.polynomial 41, [69, 22, 39], ⟨278, true, (359303/1000000)⟩⟩, ⟨.polynomial 44, [62, 18, 59], ⟨148, true, (341007/1000000)⟩⟩]
def state69 : List Endpoint := [⟨148, true, (341007/1000000)⟩, ⟨278, true, (359303/1000000)⟩, ⟨259, true, (6274/15625)⟩, ⟨125, true, (92757/200000)⟩, ⟨247, true, (353667/1000000)⟩, ⟨247, false, (133881/250000)⟩, ⟨125, false, (202173/250000)⟩, ⟨24, true, (347991/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 45, [15, 18, 40], ⟨469, true, (82077/200000)⟩⟩, ⟨.polynomial 49, [22], ⟨134, false, (869791/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [60, 26, 79, 28, 32, 37, 2], ⟨146, true, (415241/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [58, 70, 28, 79, 4, 42, 63], ⟨678, true, (165683/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [59, 71, 29, 80, 17, 70, 48], ⟨679, true, (54197/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [60, 72, 30, 81, 38, 33, 48], ⟨689, true, (97023/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [60, 44, 79, 80, 13, 38], ⟨26, true, (5141/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [61, 45, 80, 81, 42, 10], ⟨126, true, (22503/125000)⟩⟩]
def state70 : List Endpoint := [⟨126, true, (22503/125000)⟩, ⟨26, true, (5141/50000)⟩, ⟨689, true, (97023/250000)⟩, ⟨679, true, (54197/500000)⟩, ⟨678, true, (165683/1000000)⟩, ⟨146, true, (415241/1000000)⟩, ⟨134, false, (869791/1000000)⟩, ⟨469, true, (82077/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [62, 46, 81, 82, 42, 10], ⟨269, true, (164997/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [63, 47, 82, 83, 62, 30], ⟨146, false, (118997/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [63, 73, 19, 14, 63], ⟨127, false, (26729/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [64, 74, 20, 15, 23, 81], ⟨347, true, (137019/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [17, 27, 83, 86, 94, 42, 49], ⟨16, true, (7453/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [18, 28, 84, 87, 64, 13, 73], ⟨168, false, (23453/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [66, 13, 5, 88, 36, 47], ⟨268, true, (25227/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [67, 14, 6, 89, 90, 84, 43], ⟨368, true, (126077/1000000)⟩⟩]
def state71 : List Endpoint := [⟨368, true, (126077/1000000)⟩, ⟨268, true, (25227/250000)⟩, ⟨168, false, (23453/50000)⟩, ⟨16, true, (7453/50000)⟩, ⟨347, true, (137019/500000)⟩, ⟨127, false, (26729/62500)⟩, ⟨146, false, (118997/200000)⟩, ⟨269, true, (164997/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 34, 29, 20, 91, 85, 44], ⟨378, true, (21879/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [67, 11, 8, 2, 46, 82, 81], ⟨456, true, (48131/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [67, 36, 84, 6, 49, 48, 96], ⟨17, true, (161489/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 37, 85, 7, 86, 16, 61], ⟨167, true, (5889/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [10, 0, 35, 83, 27, 102, 13], ⟨27, true, (15763/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [11, 1, 36, 84, 85, 83, 48], ⟨579, true, (65153/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [69, 82, 30, 32, 45, 89, 6], ⟨367, true, (108081/1000000)⟩⟩, ⟨.polynomial 51, [0, 84], ⟨35, true, (707931/1000000)⟩⟩]
def state72 : List Endpoint := [⟨35, true, (707931/1000000)⟩, ⟨367, true, (108081/1000000)⟩, ⟨579, true, (65153/500000)⟩, ⟨27, true, (15763/100000)⟩, ⟨167, true, (5889/40000)⟩, ⟨17, true, (161489/1000000)⟩, ⟨456, true, (48131/200000)⟩, ⟨378, true, (21879/100000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨35, true, (707931/1000000)⟩, ⟨367, true, (108081/1000000)⟩, ⟨579, true, (65153/500000)⟩, ⟨27, true, (15763/100000)⟩, ⟨167, true, (5889/40000)⟩, ⟨17, true, (161489/1000000)⟩, ⟨456, true, (48131/200000)⟩, ⟨378, true, (21879/100000)⟩, ⟨268, true, (25227/250000)⟩, ⟨168, false, (23453/50000)⟩, ⟨16, true, (7453/50000)⟩, ⟨127, false, (26729/62500)⟩, ⟨146, false, (118997/200000)⟩, ⟨126, true, (22503/125000)⟩, ⟨26, true, (5141/50000)⟩, ⟨679, true, (54197/500000)⟩, ⟨678, true, (165683/1000000)⟩, ⟨146, true, (415241/1000000)⟩, ⟨134, false, (869791/1000000)⟩, ⟨148, true, (341007/1000000)⟩, ⟨125, true, (92757/200000)⟩, ⟨247, true, (353667/1000000)⟩, ⟨125, false, (202173/250000)⟩, ⟨127, true, (245807/1000000)⟩, ⟨168, true, (40889/200000)⟩, ⟨234, true, (18129/125000)⟩, ⟨279, true, (178239/1000000)⟩, ⟨137, true, (911/5000)⟩, ⟨46, true, (76093/500000)⟩, ⟨129, true, (14751/125000)⟩, ⟨149, true, (5241/50000)⟩, ⟨248, true, (5463/40000)⟩, ⟨169, true, (145921/1000000)⟩, ⟨189, true, (60329/200000)⟩, ⟨179, true, (23129/200000)⟩, ⟨469, false, (15043/25000)⟩, ⟨145, false, (45083/125000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨89, false, (435350043973/500000000000)⟩, ⟨13, false, (162936037323/250000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (516197968863/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 16, 17, 19, 20, 21, 22, 24, 27, 28, 30, 33, 35, 36, 37, 38, 40, 41, 44, 46, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 52, [61, 4], ⟨124, true, (29883/40000)⟩⟩, ⟨.polynomial 53, [62, 16], ⟨249, true, (177061/250000)⟩⟩, ⟨.polynomial 54, [63, 17], ⟨289, true, (177061/250000)⟩⟩, ⟨.polynomial 77, [17, 31, 67], ⟨24, true, (174003/500000)⟩⟩, ⟨.polynomial 55, [7, 73, 66], ⟨25, true, (34363/100000)⟩⟩, ⟨.polynomial 58, [75, 10, 58], ⟨14, true, (347489/1000000)⟩⟩, ⟨.polynomial 78, [72, 67, 7], ⟨237, true, (294081/1000000)⟩⟩, ⟨.polynomial 1, [71, 70, 13], ⟨245, true, (85331/200000)⟩⟩]
def state73 : List Endpoint := [⟨245, true, (85331/200000)⟩, ⟨237, true, (294081/1000000)⟩, ⟨14, true, (347489/1000000)⟩, ⟨25, true, (34363/100000)⟩, ⟨24, true, (174003/500000)⟩, ⟨289, true, (177061/250000)⟩, ⟨249, true, (177061/250000)⟩, ⟨124, true, (29883/40000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 60, [70, 34, 10], ⟨259, true, (80309/200000)⟩⟩, ⟨.polynomial 79, [22, 17, 33], ⟨128, true, (485377/1000000)⟩⟩, ⟨.polynomial 61, [71, 18, 26], ⟨278, true, (359591/1000000)⟩⟩, ⟨.polynomial 62, [18, 67, 60], ⟨389, true, (40479/100000)⟩⟩, ⟨.polynomial 64, [63, 14, 27], ⟨569, true, (3317/10000)⟩⟩, ⟨.polynomial 66, [9, 76, 8, 77, 57], ⟨26, true, (10283/100000)⟩⟩, ⟨.polynomial 67, [10, 43, 86, 12, 57], ⟨29, true, (1911/15625)⟩⟩, ⟨.polynomial 4, [14, 78, 79, 35, 59], ⟨126, true, (180027/1000000)⟩⟩]
def state74 : List Endpoint := [⟨126, true, (180027/1000000)⟩, ⟨29, true, (1911/15625)⟩, ⟨26, true, (10283/100000)⟩, ⟨569, true, (3317/10000)⟩, ⟨389, true, (40479/100000)⟩, ⟨278, true, (359591/1000000)⟩, ⟨128, true, (485377/1000000)⟩, ⟨259, true, (80309/200000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 5, [80, 7, 14, 79, 60], ⟨269, true, (33/200)⟩⟩, ⟨.polynomial 68, [81, 14, 48, 0, 59], ⟨268, true, (10091/100000)⟩⟩, ⟨.polynomial 8, [18, 75, 89, 76, 65], ⟨356, true, (6987/40000)⟩⟩, ⟨.polynomial 11, [44, 38, 18, 78, 37], ⟨248, true, (136739/1000000)⟩⟩, ⟨.polynomial 83, [12, 50, 19, 74, 62], ⟨145, true, (65179/500000)⟩⟩, ⟨.polynomial 86, [20, 73, 50, 0, 43], ⟨149, true, (13117/125000)⟩⟩, ⟨.polynomial 16, [43, 72, 11, 75, 33], ⟨478, true, (31021/200000)⟩⟩, ⟨.polynomial 69, [44, 57, 49, 76, 34], ⟨479, true, (26879/200000)⟩⟩]
def state75 : List Endpoint := [⟨479, true, (26879/200000)⟩, ⟨478, true, (31021/200000)⟩, ⟨149, true, (13117/125000)⟩, ⟨145, true, (65179/500000)⟩, ⟨248, true, (136739/1000000)⟩, ⟨356, true, (6987/40000)⟩, ⟨268, true, (10091/100000)⟩, ⟨269, true, (33/200)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 17, [9, 57, 92, 21, 70], ⟨129, true, (59009/500000)⟩⟩, ⟨.polynomial 22, [85, 92, 44, 96, 84, 35, 63], ⟨46, true, (152223/1000000)⟩⟩, ⟨.polynomial 27, [90, 53, 87, 86, 47, 83, 71], ⟨467, true, (33539/200000)⟩⟩, ⟨.polynomial 30, [17, 83, 60, 20, 2, 34, 67], ⟨137, true, (91131/500000)⟩⟩, ⟨.polynomial 70, [89, 6, 43, 27, 11, 81, 40], ⟨279, true, (89147/500000)⟩⟩, ⟨.polynomial 84, [88, 13, 9, 86, 94, 46, 38], ⟨234, true, (72567/500000)⟩⟩, ⟨.polynomial 72, [22, 64, 84, 53, 21, 83, 72], ⟨157, true, (31261/250000)⟩⟩, ⟨.polynomial 73, [30, 46, 84, 14, 52, 63, 66], ⟨127, true, (122923/500000)⟩⟩]
def state76 : List Endpoint := [⟨127, true, (122923/500000)⟩, ⟨157, true, (31261/250000)⟩, ⟨234, true, (72567/500000)⟩, ⟨279, true, (89147/500000)⟩, ⟨137, true, (91131/500000)⟩, ⟨467, true, (33539/200000)⟩, ⟨46, true, (152223/1000000)⟩, ⟨129, true, (59009/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨127, true, (122923/500000)⟩, ⟨157, true, (31261/250000)⟩, ⟨234, true, (72567/500000)⟩, ⟨279, true, (89147/500000)⟩, ⟨137, true, (91131/500000)⟩, ⟨467, true, (33539/200000)⟩, ⟨46, true, (152223/1000000)⟩, ⟨129, true, (59009/500000)⟩, ⟨479, true, (26879/200000)⟩, ⟨478, true, (31021/200000)⟩, ⟨149, true, (13117/125000)⟩, ⟨145, true, (65179/500000)⟩, ⟨248, true, (136739/1000000)⟩, ⟨356, true, (6987/40000)⟩, ⟨268, true, (10091/100000)⟩, ⟨126, true, (180027/1000000)⟩, ⟨26, true, (10283/100000)⟩, ⟨569, true, (3317/10000)⟩, ⟨389, true, (40479/100000)⟩, ⟨278, true, (359591/1000000)⟩, ⟨259, true, (80309/200000)⟩, ⟨245, true, (85331/200000)⟩, ⟨14, true, (347489/1000000)⟩, ⟨25, true, (34363/100000)⟩, ⟨289, true, (177061/250000)⟩, ⟨249, true, (177061/250000)⟩, ⟨124, true, (29883/40000)⟩, ⟨579, true, (65153/500000)⟩, ⟨17, true, (161489/1000000)⟩, ⟨456, true, (48131/200000)⟩, ⟨378, true, (21879/100000)⟩, ⟨679, true, (54197/500000)⟩, ⟨678, true, (165683/1000000)⟩, ⟨169, true, (145921/1000000)⟩, ⟨189, true, (60329/200000)⟩, ⟨179, true, (23129/200000)⟩, ⟨469, false, (15043/25000)⟩, ⟨145, false, (45083/125000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨349, false, (410050588403/500000000000)⟩, ⟨289, false, (438021/500000)⟩, ⟨128, false, (417074916033/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨28, false, (517383538773/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 23, 24, 26, 27, 29, 30, 31, 34, 37, 38, 39, 47, 48, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 75, [21, 47, 52, 19, 20, 9, 42], ⟨578, true, (154561/1000000)⟩⟩, ⟨.polynomial 35, [17, 7, 62], ⟨24, true, (348053/1000000)⟩⟩, ⟨.polynomial 85, [23, 45, 39], ⟨125, false, (40417/50000)⟩⟩, ⟨.polynomial 80, [46, 3, 54], ⟨247, false, (107097/200000)⟩⟩, ⟨.polynomial 39, [65, 62, 9], ⟨247, true, (70739/200000)⟩⟩, ⟨.polynomial 76, [64, 5, 6], ⟨125, true, (46389/100000)⟩⟩, ⟨.polynomial 40, [65, 9, 33], ⟨259, true, (251/625)⟩⟩, ⟨.polynomial 41, [65, 21, 39], ⟨278, true, (359593/1000000)⟩⟩]
def state77 : List Endpoint := [⟨278, true, (359593/1000000)⟩, ⟨259, true, (251/625)⟩, ⟨125, true, (46389/100000)⟩, ⟨247, true, (70739/200000)⟩, ⟨247, false, (107097/200000)⟩, ⟨125, false, (40417/50000)⟩, ⟨24, true, (348053/1000000)⟩, ⟨578, true, (154561/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 44, [59, 17, 56], ⟨148, true, (68221/200000)⟩⟩, ⟨.polynomial 45, [14, 17, 40], ⟨469, true, (102621/250000)⟩⟩, ⟨.polynomial 49, [21], ⟨134, false, (434821/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [57, 25, 75, 27, 33, 37, 2], ⟨146, true, (415323/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [57, 67, 27, 75, 4, 42, 60], ⟨678, true, (165787/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [58, 68, 28, 76, 16, 67, 48], ⟨679, true, (54201/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [59, 69, 29, 77, 38, 32, 48], ⟨689, true, (77631/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [59, 44, 75, 76, 13, 38], ⟨26, true, (102837/1000000)⟩⟩]
def state78 : List Endpoint := [⟨26, true, (102837/1000000)⟩, ⟨689, true, (77631/200000)⟩, ⟨679, true, (54201/500000)⟩, ⟨678, true, (165787/1000000)⟩, ⟨146, true, (415323/1000000)⟩, ⟨134, false, (434821/500000)⟩, ⟨469, true, (102621/250000)⟩, ⟨148, true, (68221/200000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [60, 45, 76, 77, 41, 9], ⟨269, true, (165009/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [61, 46, 77, 78, 60, 28], ⟨146, false, (297481/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [61, 69, 18, 13, 61], ⟨127, false, (106909/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [62, 70, 19, 14, 21, 76], ⟨347, true, (274069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [16, 25, 78, 81, 88, 42, 48], ⟨16, true, (37273/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [17, 26, 79, 82, 62, 12, 69], ⟨168, false, (469017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [64, 12, 5, 83, 34, 46], ⟨268, true, (50471/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [65, 13, 6, 84, 85, 79, 41], ⟨368, true, (126099/1000000)⟩⟩]
def state79 : List Endpoint := [⟨368, true, (126099/1000000)⟩, ⟨268, true, (50471/500000)⟩, ⟨168, false, (469017/1000000)⟩, ⟨16, true, (37273/250000)⟩, ⟨347, true, (274069/1000000)⟩, ⟨127, false, (106909/250000)⟩, ⟨146, false, (297481/500000)⟩, ⟨269, true, (165009/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [64, 9, 7, 1, 45, 77, 76], ⟨456, true, (48167/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [64, 33, 79, 5, 80, 13, 58], ⟨167, true, (147237/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [8, 0, 31, 77, 24, 94, 10], ⟨27, true, (19707/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 1, 32, 78, 79, 77, 44], ⟨579, true, (130311/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [66, 76, 27, 29, 41, 83, 4], ⟨367, true, (13511/125000)⟩⟩, ⟨.polynomial 51, [0, 78], ⟨35, true, (353969/500000)⟩⟩, ⟨.polynomial 52, [88, 4], ⟨124, true, (747087/1000000)⟩⟩, ⟨.polynomial 53, [89, 17], ⟨249, true, (177063/250000)⟩⟩]
def state80 : List Endpoint := [⟨249, true, (177063/250000)⟩, ⟨124, true, (747087/1000000)⟩, ⟨35, true, (353969/500000)⟩, ⟨367, true, (13511/125000)⟩, ⟨579, true, (130311/1000000)⟩, ⟨27, true, (19707/125000)⟩, ⟨167, true, (147237/1000000)⟩, ⟨456, true, (48167/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨249, true, (177063/250000)⟩, ⟨124, true, (747087/1000000)⟩, ⟨35, true, (353969/500000)⟩, ⟨579, true, (130311/1000000)⟩, ⟨27, true, (19707/125000)⟩, ⟨456, true, (48167/200000)⟩, ⟨368, true, (126099/1000000)⟩, ⟨268, true, (50471/500000)⟩, ⟨168, false, (469017/1000000)⟩, ⟨16, true, (37273/250000)⟩, ⟨127, false, (106909/250000)⟩, ⟨146, false, (297481/500000)⟩, ⟨26, true, (102837/1000000)⟩, ⟨679, true, (54201/500000)⟩, ⟨678, true, (165787/1000000)⟩, ⟨146, true, (415323/1000000)⟩, ⟨134, false, (434821/500000)⟩, ⟨148, true, (68221/200000)⟩, ⟨125, true, (46389/100000)⟩, ⟨247, true, (70739/200000)⟩, ⟨125, false, (40417/50000)⟩, ⟨127, true, (122923/500000)⟩, ⟨234, true, (72567/500000)⟩, ⟨279, true, (89147/500000)⟩, ⟨137, true, (91131/500000)⟩, ⟨46, true, (152223/1000000)⟩, ⟨129, true, (59009/500000)⟩, ⟨149, true, (13117/125000)⟩, ⟨248, true, (136739/1000000)⟩, ⟨169, true, (145921/1000000)⟩, ⟨179, true, (23129/200000)⟩, ⟨469, false, (15043/25000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨249, false, (438021/500000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨123, false, (32587104099/50000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 20, 21, 23, 26, 27, 29, 32, 34, 35, 36, 38, 39, 42, 44, 65, 67, 68, 70, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 54, [46, 13], ⟨289, true, (177063/250000)⟩⟩, ⟨.polynomial 77, [13, 26, 50], ⟨24, true, (17403/50000)⟩⟩, ⟨.polynomial 55, [6, 56, 49], ⟨25, true, (42957/125000)⟩⟩, ⟨.polynomial 56, [58, 12, 46], ⟨13, true, (83773/250000)⟩⟩, ⟨.polynomial 57, [59, 56, 10], ⟨38, true, (312099/1000000)⟩⟩, ⟨.polynomial 1, [54, 53, 10], ⟨245, true, (85367/200000)⟩⟩, ⟨.polynomial 60, [53, 29, 9], ⟨259, true, (80321/200000)⟩⟩, ⟨.polynomial 61, [53, 14, 21], ⟨278, true, (359729/1000000)⟩⟩]
def state81 : List Endpoint := [⟨278, true, (359729/1000000)⟩, ⟨259, true, (80321/200000)⟩, ⟨245, true, (85367/200000)⟩, ⟨38, true, (312099/1000000)⟩, ⟨13, true, (83773/250000)⟩, ⟨25, true, (42957/125000)⟩, ⟨24, true, (17403/50000)⟩, ⟨289, true, (177063/250000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 66, [6, 56, 5, 57, 43], ⟨26, true, (51421/500000)⟩⟩, ⟨.polynomial 4, [10, 57, 58, 27, 44], ⟨126, true, (36009/200000)⟩⟩, ⟨.polynomial 5, [59, 3, 10, 58, 45], ⟨269, true, (165011/1000000)⟩⟩, ⟨.polynomial 68, [60, 10, 39, 0, 44], ⟨268, true, (100943/1000000)⟩⟩, ⟨.polynomial 11, [34, 29, 13, 56, 28], ⟨248, true, (6841/50000)⟩⟩, ⟨.polynomial 83, [7, 40, 14, 55, 46], ⟨145, true, (65219/500000)⟩⟩, ⟨.polynomial 86, [15, 54, 40, 0, 34], ⟨149, true, (26249/250000)⟩⟩, ⟨.polynomial 16, [34, 53, 7, 56, 25], ⟨478, true, (155151/1000000)⟩⟩]
def state82 : List Endpoint := [⟨478, true, (155151/1000000)⟩, ⟨149, true, (26249/250000)⟩, ⟨145, true, (65219/500000)⟩, ⟨248, true, (6841/50000)⟩, ⟨268, true, (100943/1000000)⟩, ⟨269, true, (165011/1000000)⟩, ⟨126, true, (36009/200000)⟩, ⟨26, true, (51421/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 27, [65, 40, 62, 61, 35, 59, 52], ⟨467, true, (167707/1000000)⟩⟩, ⟨.polynomial 70, [63, 2, 30, 18, 6, 58, 28], ⟨279, true, (44581/250000)⟩⟩, ⟨.polynomial 84, [62, 8, 5, 61, 68, 33, 26], ⟨234, true, (145183/1000000)⟩⟩, ⟨.polynomial 72, [13, 49, 61, 40, 12, 60, 52], ⟨157, true, (62539/500000)⟩⟩, ⟨.polynomial 73, [21, 33, 61, 9, 39, 49, 51], ⟨127, true, (245867/1000000)⟩⟩, ⟨.polynomial 75, [15, 58, 63, 13, 14, 5, 54], ⟨578, true, (154627/1000000)⟩⟩, ⟨.polynomial 87, [13, 74, 10], ⟨28, true, (59357/200000)⟩⟩, ⟨.polynomial 88, [74, 13, 66], ⟨123, true, (73209/200000)⟩⟩]
def state83 : List Endpoint := [⟨123, true, (73209/200000)⟩, ⟨28, true, (59357/200000)⟩, ⟨578, true, (154627/1000000)⟩, ⟨127, true, (245867/1000000)⟩, ⟨157, true, (62539/500000)⟩, ⟨234, true, (145183/1000000)⟩, ⟨279, true, (44581/250000)⟩, ⟨467, true, (167707/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨123, true, (73209/200000)⟩, ⟨28, true, (59357/200000)⟩, ⟨578, true, (154627/1000000)⟩, ⟨127, true, (245867/1000000)⟩, ⟨157, true, (62539/500000)⟩, ⟨234, true, (145183/1000000)⟩, ⟨279, true, (44581/250000)⟩, ⟨467, true, (167707/1000000)⟩, ⟨478, true, (155151/1000000)⟩, ⟨245, true, (85367/200000)⟩, ⟨38, true, (312099/1000000)⟩, ⟨13, true, (83773/250000)⟩, ⟨289, true, (177063/250000)⟩, ⟨249, true, (177063/250000)⟩, ⟨124, true, (747087/1000000)⟩, ⟨35, true, (353969/500000)⟩, ⟨579, true, (130311/1000000)⟩, ⟨456, true, (48167/200000)⟩, ⟨158, false, (388864619757/500000000000)⟩, ⟨124, false, (437165037009/500000000000)⟩, ⟨245, false, (156378456517/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (255734442571/400000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 18, 19, 20, 23, 24, 25, 26, 27, 29, 56, 58, 59, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 39, [31, 28, 7], ⟨247, true, (353707/1000000)⟩⟩, ⟨.polynomial 40, [30, 7, 17], ⟨259, true, (80327/200000)⟩⟩, ⟨.polynomial 44, [26, 10, 23], ⟨148, true, (341151/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [23, 20, 33, 34, 16, 1], ⟨269, true, (33003/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [23, 28, 7, 3, 9, 31], ⟨347, true, (274083/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [23, 26, 7, 9, 20, 16, 15], ⟨37, true, (91001/250000)⟩⟩]
def state84 : List Endpoint := [⟨37, true, (91001/250000)⟩, ⟨347, true, (274083/1000000)⟩, ⟨269, true, (33003/200000)⟩, ⟨148, true, (341151/1000000)⟩, ⟨259, true, (80327/200000)⟩, ⟨247, true, (353707/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-312099/1000000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-353969/500000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-83773/250000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-73209/200000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-177063/250000),[])]
def factor5 : Polynomial := [((114633/200000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor6 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-177063/250000),[])]
def factor7 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-747087/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-80327/200000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-341151/1000000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-33003/200000),[])]
def factor15 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-274083/1000000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-44581/250000),[])]
def factor17 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-91001/250000),[])]
def factor21 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-353707/1000000),[])]
def factor22 : Polynomial := [(1,[5]),(-1,[3])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation29
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor30 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-59357/200000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (312099/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((312099/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (353969/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((353969/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (83773/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((83773/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (73209/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((73209/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (177063/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((177063/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (85367/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((85367/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (177063/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((177063/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (747087/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((747087/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (80327/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((80327/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (341151/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((341151/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (33003/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((33003/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (274083/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((274083/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (44581/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((44581/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (91001/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((91001/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (353707/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((353707/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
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
  · have he := p.lower_support_cost
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation29.terms (by simpa [CoordinateRelation29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (59357/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((59357/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((3003/20000),(469497/1000000)), ((8139/62500),(423013/1000000)), ((80833/125000),(211077/250000)), ((1293329/2000000),(815321/1000000)), ((80833/125000),(815321/1000000)), ((695283/1000000),(432151/500000)), ((302753/1000000),(595499/1000000)), ((154397/1000000),(384843/1000000)), ((308303/1000000),(300703/500000)), ((473851/1000000),(756949/1000000)), ((855629/1000000),1), ((3444/15625),(60439/125000)), ((8139/62500),(380139/1000000)), ((428963/500000),1)]

def box0 : Box := [((124873/1000000),(489387/1000000)), ((61979/500000),(225211/500000)), ((275659/500000),(434349/500000)), ((1293329/2000000),(434349/500000)), ((255687/500000),(818611/1000000)), ((630379/1000000),(875127/1000000)), ((67891/250000),(638481/1000000)), ((124873/1000000),(433089/1000000)), ((18121/62500),(687827/1000000)), ((110579/250000),(780337/1000000)), ((83221/100000),1), ((163701/1000000),(272277/500000)), ((61979/500000),(95857/250000)), ((202117/250000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(163701/1000000)⟩, ⟨1,2,true,(275659/500000)⟩, ⟨2,0,false,(489387/1000000)⟩, ⟨3,1,false,(225211/500000)⟩, ⟨4,10,true,(83221/100000)⟩, ⟨4,13,true,(202117/250000)⟩, ⟨5,4,false,(818611/1000000)⟩, ⟨6,12,false,(95857/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124873/1000000),(489387/1000000)), ((61979/500000),(225211/500000)), ((275659/500000),(173617/200000)), ((1293329/2000000),(434349/500000)), ((525593/1000000),(818611/1000000)), ((647417/1000000),(866121/1000000)), ((67891/250000),(635449/1000000)), ((62489/500000),(433089/1000000)), ((18121/62500),(687827/1000000)), ((110579/250000),(780337/1000000)), ((83221/100000),1), ((163701/1000000),(264313/500000)), ((61979/500000),(95857/250000)), ((814413/1000000),1)]
def cutGroup1 : List Cut := [⟨7,5,true,(647417/1000000)⟩, ⟨8,4,true,(525593/1000000)⟩, ⟨9,2,false,(173617/200000)⟩, ⟨10,11,false,(264313/500000)⟩, ⟨11,5,false,(866121/1000000)⟩, ⟨11,13,true,(814413/1000000)⟩, ⟨12,7,true,(62489/500000)⟩, ⟨13,6,false,(635449/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124873/1000000),(489387/1000000)), ((61979/500000),(225211/500000)), ((275659/500000),(173617/200000)), ((1293329/2000000),(434349/500000)), ((525593/1000000),(818611/1000000)), ((647417/1000000),(866121/1000000)), ((288973/1000000),(635449/1000000)), ((62489/500000),(210661/500000)), ((151141/500000),(156667/250000)), ((224169/500000),(774839/1000000)), ((83221/100000),1), ((163701/1000000),(264313/500000)), ((61979/500000),(95857/250000)), ((814413/1000000),1)]
def cutGroup2 : List Cut := [⟨14,6,true,(288973/1000000)⟩, ⟨15,8,false,(20971/31250)⟩, ⟨16,8,true,(151141/500000)⟩, ⟨17,8,false,(166587/250000)⟩, ⟨18,9,false,(774839/1000000)⟩, ⟨19,7,false,(210661/500000)⟩, ⟨20,9,true,(224169/500000)⟩, ⟨21,8,false,(156667/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((62489/500000),(489387/1000000)), ((125481/1000000),(225211/500000)), ((625783/1000000),(867601/1000000)), ((1293329/2000000),(818611/1000000)), ((80833/125000),(818611/1000000)), ((647417/1000000),(866121/1000000)), ((288973/1000000),(635449/1000000)), ((62489/500000),(210661/500000)), ((151141/500000),(156667/250000)), ((224169/500000),(774839/1000000)), ((83221/100000),1), ((163701/1000000),(264313/500000)), ((125481/1000000),(95857/250000)), ((814413/1000000),1)]
def cutGroup3 : List Cut := [⟨22,3,false,(866121/1000000)⟩, ⟨23,0,true,(62489/500000)⟩, ⟨24,2,false,(867601/1000000)⟩, ⟨25,12,true,(125481/1000000)⟩, ⟨26,1,true,(125481/1000000)⟩, ⟨27,2,true,(625783/1000000)⟩, ⟨28,3,false,(818611/1000000)⟩, ⟨28,4,true,(80833/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31329/250000),(479893/1000000)), ((125539/1000000),(27811/62500)), ((80833/125000),(867601/1000000)), ((1293329/2000000),(818611/1000000)), ((80833/125000),(818611/1000000)), ((647417/1000000),(866121/1000000)), ((288973/1000000),(635449/1000000)), ((62489/500000),(210661/500000)), ((151141/500000),(156667/250000)), ((224169/500000),(774839/1000000)), ((833791/1000000),1), ((215229/1000000),(264313/500000)), ((125539/1000000),(95857/250000)), ((814413/1000000),1)]
def cutGroup4 : List Cut := [⟨29,2,true,(80833/125000)⟩, ⟨30,0,true,(31329/250000)⟩, ⟨31,1,true,(125539/1000000)⟩, ⟨0,11,true,(215229/1000000)⟩, ⟨2,0,false,(479893/1000000)⟩, ⟨32,12,true,(125539/1000000)⟩, ⟨3,1,false,(27811/62500)⟩, ⟨4,10,true,(833791/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31329/250000),(479893/1000000)), ((125539/1000000),(8773/20000)), ((80833/125000),(845869/1000000)), ((1293329/2000000),(818611/1000000)), ((80833/125000),(817747/1000000)), ((172799/250000),(54103/62500)), ((288973/1000000),(635449/1000000)), ((62489/500000),(210661/500000)), ((151141/500000),(156667/250000)), ((224169/500000),(774839/1000000)), ((85317/100000),1), ((215229/1000000),(121109/250000)), ((125539/1000000),(76513/200000)), ((814413/1000000),1)]
def cutGroup5 : List Cut := [⟨5,1,false,(8773/20000)⟩, ⟨5,4,false,(817747/1000000)⟩, ⟨6,12,false,(76513/200000)⟩, ⟨7,5,true,(172799/250000)⟩, ⟨9,2,false,(845869/1000000)⟩, ⟨9,10,true,(85317/100000)⟩, ⟨10,11,false,(121109/250000)⟩, ⟨11,5,false,(54103/62500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31329/250000),(479893/1000000)), ((125539/1000000),(8773/20000)), ((80833/125000),(845869/1000000)), ((1293329/2000000),(818611/1000000)), ((80833/125000),(817747/1000000)), ((172799/250000),(54103/62500)), ((145277/500000),(306139/500000)), ((18069/125000),(15587/40000)), ((303863/1000000),(156667/250000)), ((224169/500000),(189589/250000)), ((85317/100000),1), ((215229/1000000),(121109/250000)), ((125539/1000000),(76513/200000)), ((85233/100000),1)]
def cutGroup6 : List Cut := [⟨11,13,true,(85233/100000)⟩, ⟨12,7,true,(129107/1000000)⟩, ⟨13,6,false,(306139/500000)⟩, ⟨14,6,true,(145277/500000)⟩, ⟨16,8,true,(303863/1000000)⟩, ⟨18,9,false,(189589/250000)⟩, ⟨33,7,true,(18069/125000)⟩, ⟨19,7,false,(15587/40000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((129107/1000000),(479893/1000000)), ((25253/200000),(8773/20000)), ((80833/125000),(845869/1000000)), ((1293329/2000000),(817747/1000000)), ((80833/125000),(817747/1000000)), ((172799/250000),(54103/62500)), ((73467/250000),(306139/500000)), ((18069/125000),(15587/40000)), ((303863/1000000),(120813/200000)), ((231403/500000),(189589/250000)), ((85317/100000),1), ((215229/1000000),(121109/250000)), ((25253/200000),(76513/200000)), ((85233/100000),1)]
def cutGroup7 : List Cut := [⟨34,6,true,(73467/250000)⟩, ⟨35,9,true,(90119/200000)⟩, ⟨20,9,true,(231403/500000)⟩, ⟨21,8,false,(120813/200000)⟩, ⟨23,0,true,(129107/1000000)⟩, ⟨25,12,true,(25253/200000)⟩, ⟨26,1,true,(25253/200000)⟩, ⟨28,3,false,(817747/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((3003/20000),(469497/1000000)), ((129979/1000000),(423013/1000000)), ((80833/125000),(845869/1000000)), ((1293329/2000000),(817747/1000000)), ((80833/125000),(815321/1000000)), ((172799/250000),(54103/62500)), ((73467/250000),(306139/500000)), ((18069/125000),(15587/40000)), ((303863/1000000),(120813/200000)), ((231403/500000),(189589/250000)), ((85317/100000),1), ((3444/15625),(121109/250000)), ((129979/1000000),(76513/200000)), ((85233/100000),1)]
def cutGroup8 : List Cut := [⟨30,0,true,(129237/1000000)⟩, ⟨36,0,true,(3003/20000)⟩, ⟨31,1,true,(129979/1000000)⟩, ⟨0,11,true,(3444/15625)⟩, ⟨2,0,false,(469497/1000000)⟩, ⟨32,12,true,(129979/1000000)⟩, ⟨3,1,false,(423013/1000000)⟩, ⟨5,4,false,(815321/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((3003/20000),(469497/1000000)), ((129979/1000000),(423013/1000000)), ((80833/125000),(211077/250000)), ((1293329/2000000),(817747/1000000)), ((80833/125000),(815321/1000000)), ((695283/1000000),(432151/500000)), ((73467/250000),(595499/1000000)), ((18069/125000),(15587/40000)), ((303863/1000000),(120813/200000)), ((231403/500000),(189589/250000)), ((855629/1000000),1), ((3444/15625),(60439/125000)), ((129979/1000000),(380139/1000000)), ((428963/500000),1)]
def cutGroup9 : List Cut := [⟨6,12,false,(380139/1000000)⟩, ⟨7,5,true,(695283/1000000)⟩, ⟨9,2,false,(211077/250000)⟩, ⟨9,10,true,(855629/1000000)⟩, ⟨10,11,false,(60439/125000)⟩, ⟨11,5,false,(432151/500000)⟩, ⟨11,13,true,(428963/500000)⟩, ⟨13,6,false,(595499/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((3003/20000),(469497/1000000)), ((129979/1000000),(423013/1000000)), ((80833/125000),(211077/250000)), ((1293329/2000000),(817747/1000000)), ((80833/125000),(815321/1000000)), ((695283/1000000),(432151/500000)), ((302753/1000000),(595499/1000000)), ((154397/1000000),(384843/1000000)), ((308303/1000000),(120813/200000)), ((473851/1000000),(756949/1000000)), ((855629/1000000),1), ((3444/15625),(60439/125000)), ((129979/1000000),(380139/1000000)), ((428963/500000),1)]
def cutGroup10 : List Cut := [⟨14,6,true,(147497/500000)⟩, ⟨16,8,true,(308303/1000000)⟩, ⟨18,9,false,(756949/1000000)⟩, ⟨33,7,true,(154397/1000000)⟩, ⟨19,7,false,(384843/1000000)⟩, ⟨34,6,true,(302753/1000000)⟩, ⟨35,9,true,(468723/1000000)⟩, ⟨20,9,true,(473851/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨21,8,false,(300703/500000)⟩, ⟨25,12,true,(8139/62500)⟩, ⟨26,1,true,(8139/62500)⟩, ⟨28,3,false,(815321/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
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
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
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
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  exact coordinate_bounds p hbox hs hstate84


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-147562908647/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-125065345001/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((587912053/125000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((12458500933/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-13989823977/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-101301050643/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-115911733471/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-562975463737/2000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-247748424823/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((11715244941/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-34582793373/250000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-74164366119/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((17161356873/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (1,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-9311861673/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb16 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,2) false) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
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
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((26790629281/50000000000))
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

def seeds : List Endpoint := [⟨189, false, (485232466513/1000000000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨148, false, (601976435951/1000000000000)⟩, ⟨145, false, (688713368077/2000000000000)⟩, ⟨389, false, (1884502929/3125000000)⟩, ⟨139, false, (521579185173/1000000000000)⟩, ⟨138, false, (7725735193/12500000000)⟩, ⟨359, false, (344607649519/500000000000)⟩, ⟨135, false, (824153831679/1000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨345, false, (44167/125000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨259, false, (685097/1000000)⟩, ⟨258, false, (147645383/195312500)⟩, ⟨125, false, (95260698627/125000000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨237, false, (135131292429/250000000000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨235, false, (178521/250000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨58, false, (50275719211/62500000000)⟩, ⟨45, false, (132192986843/250000000000)⟩, ⟨38, false, (24066498831/50000000000)⟩, ⟨13, false, (18842632713/31250000000)⟩, ⟨35, false, (16799112039/20000000000)⟩, ⟨34, false, (11898108903/15625000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨25, false, (151800107269/250000000000)⟩, ⟨24, false, (19243282741/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨568, true, (34582793373/250000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (293004358061/1000000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (154203086741/1000000000000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨345, true, (348873727723/2000000000000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (2746393319/25000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (12232398813/25000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (289254324179/2000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (110621756893/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (39040353523/125000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (117807013157/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (485232466513/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((485232466513/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (691886037307/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((691886037307/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (601976435951/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((601976435951/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (688713368077/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((688713368077/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (1884502929/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((1884502929/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (521579185173/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((521579185173/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (7725735193/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((7725735193/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (344607649519/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((344607649519/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (824153831679/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((824153831679/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (19360009431/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((19360009431/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (104078468827/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((104078468827/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (44167/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((44167/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (54361/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((54361/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (5091962519/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((5091962519/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (685097/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((685097/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (147645383/195312500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((147645383/195312500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (95260698627/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((95260698627/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (54361/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((54361/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (53620218641/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((53620218641/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (26790629281/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((26790629281/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (178521/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((178521/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (135131292429/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((135131292429/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (77148028671/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((77148028671/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (178521/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((178521/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (26271865013/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((26271865013/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (50275719211/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((50275719211/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (132192986843/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((132192986843/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (24066498831/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((24066498831/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (18842632713/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((18842632713/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (16799112039/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((16799112039/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (11898108903/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((11898108903/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (95085105439/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((95085105439/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (151800107269/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((151800107269/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (19243282741/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((19243282741/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (34582793373/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-34582793373/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (293004358061/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-293004358061/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (154203086741/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-154203086741/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (20921531173/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-20921531173/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (80833/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-80833/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (327117005751/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-327117005751/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (348873727723/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-348873727723/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (2746393319/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-2746393319/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (12232398813/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-12232398813/25000000000))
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
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (289254324179/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-289254324179/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (110621756893/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-110621756893/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (39040353523/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-39040353523/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (117807013157/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-117807013157/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [[(-1,[34, 68]), (-1,[36, 48]), (1,[38, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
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
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 1 3 4 7 9
def clause : Clause := [[(-1,[347, 19]), (-1,[479, 13]), (-1,[379, 14]), (1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(1,[378, 259]), (-1,[789, 235]), (-1,[389, 257]), (-1,[379, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (-1,[178, 245]), (1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 2 6 7 8
def clause : Clause := [[(-1,[267, 138]), (1,[678, 123]), (-1,[278, 136]), (-1,[268, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (1,[67, 359]), (-1,[57, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,4,1)
def clause : Clause := [[(1,[234]), (1,[124]), (-1,[123]), (-1,[134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (8,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (2,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (1,9,5,4,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨2,3,4,5,6⟩
def clause : Clause := [[(-1,[234, 256]), (-1,[235, 246]), (1,[236, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,2,3,8,9⟩
def clause : Clause := [[(-1,[123, 189]), (1,[128, 139]), (-1,[129, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(-1,[246, 689]), (1,[268, 469]), (-1,[269, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 4 3 7 8 9
def clause : Clause := [[(1,[378, 249]), (-1,[789, 234]), (-1,[389, 247]), (-1,[379, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 1 7 4 5 6 9
def clause : Clause := [[(-1,[456, 179]), (-1,[569, 147]), (1,[469, 157]), (-1,[459, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 7 8 4 5 6 9
def clause : Clause := [[(-1,[456, 789]), (-1,[569, 478]), (1,[469, 578]), (-1,[459, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(-1,[134]), (-1,[136]), (1,[346]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.supportPent (4,8,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C96

namespace C97
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 6 8 0 2 1 9
def clause : Clause := [[(-1,[12, 689]), (-1,[129, 68]), (-1,[19, 268]), (1,[29, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨9,2,3,1,8⟩
def clause : Clause := [[(-1,[239, 189]), (-1,[129, 389]), (1,[289, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 7 8 0 2 4 1
def clause : Clause := [[(-1,[24, 178]), (1,[124, 78]), (-1,[14, 278]), (-1,[12, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨2,3,4,6,7⟩
def clause : Clause := [[(-1,[234, 267]), (1,[236, 247]), (-1,[237, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (2,4,5,1)
def clause : Clause := [[(-1,[245]), (-1,[125]), (1,[124]), (1,[145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,2,1,6,9⟩
def clause : Clause := [[(-1,[127, 679]), (-1,[267, 179]), (1,[279, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,8) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,6,1) false (by decide +kernel) (by decide +kernel),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [29, 90, 83], ⟨356, false, (116989/250000)⟩⟩, ⟨.polynomial 1, [73, 69, 50], ⟨245, true, (340203/1000000)⟩⟩, ⟨.polynomial 1, [21, 74, 70], ⟨456, false, (349813/1000000)⟩⟩, ⟨.polynomial 2, [21, 75, 68], ⟨146, false, (167981/250000)⟩⟩, ⟨.polynomial 3, [72, 66, 44], ⟨258, true, (324331/1000000)⟩⟩, ⟨.polynomial 4, [98, 84, 95, 89, 32], ⟨46, true, (109017/1000000)⟩⟩, ⟨.polynomial 5, [101, 66, 100, 70, 19], ⟨29, true, (2921/25000)⟩⟩, ⟨.polynomial 6, [80, 75, 79, 76, 26], ⟨126, true, (102691/500000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (102691/500000)⟩, ⟨29, true, (2921/25000)⟩, ⟨46, true, (109017/1000000)⟩, ⟨258, true, (324331/1000000)⟩, ⟨146, false, (167981/250000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨245, true, (340203/1000000)⟩, ⟨356, false, (116989/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [80, 74, 78, 76, 27], ⟨269, true, (168881/1000000)⟩⟩, ⟨.polynomial 8, [101, 66, 98, 68, 39], ⟨358, true, (148671/1000000)⟩⟩, ⟨.polynomial 9, [103, 65, 100, 68, 38], ⟨346, true, (173589/1000000)⟩⟩, ⟨.polynomial 10, [102, 68, 100, 69, 41], ⟨138, true, (13689/50000)⟩⟩, ⟨.polynomial 11, [104, 67, 102, 68, 40], ⟨356, true, (206781/1000000)⟩⟩, ⟨.polynomial 12, [106, 61, 100, 70, 24], ⟨48, true, (24683/125000)⟩⟩, ⟨.polynomial 13, [92, 62, 12, 71, 25], ⟨248, true, (127609/1000000)⟩⟩, ⟨.polynomial 14, [93, 61, 86, 73, 33], ⟨347, true, (228437/1000000)⟩⟩]
def state1 : List Endpoint := [⟨347, true, (228437/1000000)⟩, ⟨248, true, (127609/1000000)⟩, ⟨48, true, (24683/125000)⟩, ⟨356, true, (206781/1000000)⟩, ⟨138, true, (13689/50000)⟩, ⟨346, true, (173589/1000000)⟩, ⟨358, true, (148671/1000000)⟩, ⟨269, true, (168881/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [1, 63, 86, 64, 35], ⟨489, true, (28521/200000)⟩⟩, ⟨.polynomial 16, [88, 61, 87, 63, 35], ⟨479, true, (52737/500000)⟩⟩, ⟨.polynomial 17, [109, 60, 98, 74, 23], ⟨15, true, (3301/20000)⟩⟩, ⟨.polynomial 18, [77, 56, 7, 65, 21], ⟨137, true, (143369/1000000)⟩⟩, ⟨.polynomial 19, [14, 88, 103, 92, 17], ⟨26, true, (25789/250000)⟩⟩, ⟨.polynomial 20, [111, 64, 104, 76, 20], ⟨16, true, (56839/500000)⟩⟩, ⟨.polynomial 21, [94, 9, 90, 11, 19], ⟨236, true, (101123/1000000)⟩⟩, ⟨.polynomial 22, [98, 6, 83, 80, 27], ⟨248, true, (129019/1000000)⟩⟩]
def state2 : List Endpoint := [⟨248, true, (129019/1000000)⟩, ⟨236, true, (101123/1000000)⟩, ⟨16, true, (56839/500000)⟩, ⟨26, true, (25789/250000)⟩, ⟨137, true, (143369/1000000)⟩, ⟨15, true, (3301/20000)⟩, ⟨479, true, (52737/500000)⟩, ⟨489, true, (28521/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [17, 60, 104, 84, 48], ⟨129, true, (115547/1000000)⟩⟩, ⟨.polynomial 24, [99, 59, 85, 77, 29], ⟨279, true, (75027/500000)⟩⟩, ⟨.polynomial 25, [10, 106, 8, 117, 78, 112, 35], ⟨17, true, (98939/1000000)⟩⟩, ⟨.polynomial 26, [85, 106, 72, 117, 84, 5, 33], ⟨46, true, (15753/100000)⟩⟩, ⟨.polynomial 27, [119, 96, 83, 124, 118, 97, 51], ⟨16, true, (34099/250000)⟩⟩, ⟨.polynomial 28, [63, 106, 80, 96, 81, 24, 43], ⟨378, true, (119773/1000000)⟩⟩, ⟨.polynomial 29, [76, 25, 67, 28, 75, 97, 46], ⟨478, true, (57571/500000)⟩⟩, ⟨.polynomial 30, [89, 22, 86, 101, 20, 6, 27], ⟨239, true, (290341/1000000)⟩⟩]
def state3 : List Endpoint := [⟨239, true, (290341/1000000)⟩, ⟨478, true, (57571/500000)⟩, ⟨378, true, (119773/1000000)⟩, ⟨16, true, (34099/250000)⟩, ⟨46, true, (15753/100000)⟩, ⟨17, true, (98939/1000000)⟩, ⟨279, true, (75027/500000)⟩, ⟨129, true, (115547/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [30, 87, 100, 90, 104, 88, 54], ⟨456, true, (30911/125000)⟩⟩, ⟨.polynomial 31, [31, 88, 101, 91, 105, 89, 30], ⟨123, true, (436297/1000000)⟩⟩, ⟨.polynomial 32, [106, 14, 97, 92, 105, 89, 56], ⟨467, true, (162227/1000000)⟩⟩, ⟨.polynomial 33, [103, 23, 97, 91, 30, 90, 57], ⟨568, true, (11723/62500)⟩⟩, ⟨.polynomial 34, [99, 24, 97, 91, 98, 16, 58], ⟨678, true, (52449/500000)⟩⟩, ⟨.polynomial 35, [73, 14, 97, 92, 12, 90, 50], ⟨369, true, (127039/1000000)⟩⟩, ⟨.polynomial 36, [134, 90, 105, 126, 120, 6, 45], ⟨27, true, (14871/125000)⟩⟩, ⟨.polynomial 37, [122, 91, 80, 127, 121, 1, 46], ⟨67, true, (24233/250000)⟩⟩]
def state4 : List Endpoint := [⟨67, true, (24233/250000)⟩, ⟨27, true, (14871/125000)⟩, ⟨369, true, (127039/1000000)⟩, ⟨678, true, (52449/500000)⟩, ⟨568, true, (11723/62500)⟩, ⟨467, true, (162227/1000000)⟩, ⟨123, true, (436297/1000000)⟩, ⟨456, true, (30911/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨67, true, (24233/250000)⟩, ⟨27, true, (14871/125000)⟩, ⟨369, true, (127039/1000000)⟩, ⟨678, true, (52449/500000)⟩, ⟨568, true, (11723/62500)⟩, ⟨467, true, (162227/1000000)⟩, ⟨123, true, (436297/1000000)⟩, ⟨456, true, (30911/125000)⟩, ⟨478, true, (57571/500000)⟩, ⟨378, true, (119773/1000000)⟩, ⟨16, true, (34099/250000)⟩, ⟨46, true, (15753/100000)⟩, ⟨17, true, (98939/1000000)⟩, ⟨279, true, (75027/500000)⟩, ⟨129, true, (115547/1000000)⟩, ⟨248, true, (129019/1000000)⟩, ⟨236, true, (101123/1000000)⟩, ⟨26, true, (25789/250000)⟩, ⟨15, true, (3301/20000)⟩, ⟨479, true, (52737/500000)⟩, ⟨48, true, (24683/125000)⟩, ⟨356, true, (206781/1000000)⟩, ⟨358, true, (148671/1000000)⟩, ⟨269, true, (168881/1000000)⟩, ⟨126, true, (102691/500000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨189, false, (485232466513/1000000000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨148, false, (601976435951/1000000000000)⟩, ⟨145, false, (688713368077/2000000000000)⟩, ⟨389, false, (1884502929/3125000000)⟩, ⟨138, false, (7725735193/12500000000)⟩, ⟨135, false, (824153831679/1000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨345, false, (44167/125000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨258, false, (147645383/195312500)⟩, ⟨125, false, (95260698627/125000000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨237, false, (135131292429/250000000000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨235, false, (178521/250000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨58, false, (50275719211/62500000000)⟩, ⟨45, false, (132192986843/250000000000)⟩, ⟨38, false, (24066498831/50000000000)⟩, ⟨13, false, (18842632713/31250000000)⟩, ⟨35, false, (16799112039/20000000000)⟩, ⟨34, false, (11898108903/15625000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨25, false, (151800107269/250000000000)⟩, ⟨24, false, (19243282741/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (12232398813/25000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (110621756893/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (117807013157/250000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 26, 27, 30, 31, 32, 37, 40, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 86, 87, 88, 90, 92, 94, 95, 96, 97, 98, 100, 102, 103, 107, 108, 109, 110, 112, 113, 115, 116, 117, 119, 120, 121, 122, 125, 129, 130, 132, 133, 135] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [86, 65, 78, 74, 85, 68, 41], ⟨357, true, (155593/1000000)⟩⟩, ⟨.polynomial 39, [18, 12, 83], ⟨24, true, (176843/500000)⟩⟩, ⟨.polynomial 40, [3, 92, 80], ⟨25, true, (38121/125000)⟩⟩, ⟨.polynomial 41, [96, 13, 74], ⟨13, true, (80599/250000)⟩⟩, ⟨.polynomial 42, [97, 4, 74], ⟨37, true, (70733/250000)⟩⟩, ⟨.polynomial 43, [96, 17, 70], ⟨14, true, (284939/1000000)⟩⟩, ⟨.polynomial 44, [96, 6, 69], ⟨56, true, (70733/250000)⟩⟩, ⟨.polynomial 45, [13, 48, 81], ⟨234, true, (232607/1000000)⟩⟩]
def state5 : List Endpoint := [⟨234, true, (232607/1000000)⟩, ⟨56, true, (70733/250000)⟩, ⟨14, true, (284939/1000000)⟩, ⟨37, true, (70733/250000)⟩, ⟨13, true, (80599/250000)⟩, ⟨25, true, (38121/125000)⟩, ⟨24, true, (176843/500000)⟩, ⟨357, true, (155593/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [24, 87, 29], ⟨235, true, (50113/125000)⟩⟩, ⟨.polynomial 47, [91, 88, 16], ⟨245, true, (54161/125000)⟩⟩, ⟨.polynomial 48, [92, 87, 15], ⟨247, true, (348227/1000000)⟩⟩, ⟨.polynomial 49, [90, 87, 15], ⟨258, true, (5837/15625)⟩⟩, ⟨.polynomial 50, [90, 25, 73], ⟨259, true, (168027/500000)⟩⟩, ⟨.polynomial 51, [90, 89, 16], ⟨278, true, (145449/500000)⟩⟩, ⟨.polynomial 52, [13, 83, 75], ⟨359, true, (341593/1000000)⟩⟩, ⟨.polynomial 53, [24, 84, 72], ⟨389, true, (305773/1000000)⟩⟩]
def state6 : List Endpoint := [⟨389, true, (305773/1000000)⟩, ⟨359, true, (341593/1000000)⟩, ⟨278, true, (145449/500000)⟩, ⟨259, true, (168027/500000)⟩, ⟨258, true, (5837/15625)⟩, ⟨247, true, (348227/1000000)⟩, ⟨245, true, (54161/125000)⟩, ⟨235, true, (50113/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [81, 24, 76], ⟨148, true, (150571/500000)⟩⟩, ⟨.polynomial 55, [22, 36, 75], ⟨469, true, (360701/1000000)⟩⟩, ⟨.polynomial 56, [4, 72], ⟨78, true, (155707/1000000)⟩⟩, ⟨.polynomial 57, [25, 63], ⟨127, true, (205769/1000000)⟩⟩, ⟨.polynomial 58, [5, 50], ⟨589, true, (140229/1000000)⟩⟩, ⟨.polynomial 59, [4, 47], ⟨489, true, (158303/1000000)⟩⟩, ⟨.polynomial 60, [81, 50], ⟨149, true, (14353/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [79, 105, 34, 40, 78, 72], ⟨56, false, (502359/1000000)⟩⟩]
def state7 : List Endpoint := [⟨56, false, (502359/1000000)⟩, ⟨149, true, (14353/125000)⟩, ⟨489, true, (158303/1000000)⟩, ⟨589, true, (140229/1000000)⟩, ⟨127, true, (205769/1000000)⟩, ⟨78, true, (155707/1000000)⟩, ⟨469, true, (360701/1000000)⟩, ⟨148, true, (150571/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [80, 106, 35, 41, 116, 108, 97], ⟨368, true, (12109/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,8, true⟩, [80, 103, 115, 26, 79, 63], ⟨278, false, (298599/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [81, 104, 116, 27, 120, 17], ⟨357, true, (167697/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [82, 105, 117, 28, 116, 15], ⟨578, true, (31247/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 104, 115, 45, 22, 111, 11], ⟨146, true, (46059/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [81, 2, 119, 24, 47, 101], ⟨157, true, (2091/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [81, 101, 40, 123, 50, 103, 13], ⟨468, true, (28243/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [7, 94, 31, 121, 123, 53, 6], ⟨378, true, (31129/200000)⟩⟩]
def state8 : List Endpoint := [⟨378, true, (31129/200000)⟩, ⟨468, true, (28243/200000)⟩, ⟨157, true, (2091/20000)⟩, ⟨146, true, (46059/125000)⟩, ⟨578, true, (31247/250000)⟩, ⟨357, true, (167697/1000000)⟩, ⟨278, false, (298599/500000)⟩, ⟨368, true, (12109/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨378, true, (31129/200000)⟩, ⟨468, true, (28243/200000)⟩, ⟨157, true, (2091/20000)⟩, ⟨146, true, (46059/125000)⟩, ⟨578, true, (31247/250000)⟩, ⟨278, false, (298599/500000)⟩, ⟨368, true, (12109/100000)⟩, ⟨149, true, (14353/125000)⟩, ⟨489, true, (158303/1000000)⟩, ⟨589, true, (140229/1000000)⟩, ⟨127, true, (205769/1000000)⟩, ⟨78, true, (155707/1000000)⟩, ⟨469, true, (360701/1000000)⟩, ⟨148, true, (150571/500000)⟩, ⟨389, true, (305773/1000000)⟩, ⟨278, true, (145449/500000)⟩, ⟨259, true, (168027/500000)⟩, ⟨247, true, (348227/1000000)⟩, ⟨245, true, (54161/125000)⟩, ⟨235, true, (50113/125000)⟩, ⟨234, true, (232607/1000000)⟩, ⟨56, true, (70733/250000)⟩, ⟨14, true, (284939/1000000)⟩, ⟨13, true, (80599/250000)⟩, ⟨25, true, (38121/125000)⟩, ⟨24, true, (176843/500000)⟩, ⟨369, true, (127039/1000000)⟩, ⟨467, true, (162227/1000000)⟩, ⟨123, true, (436297/1000000)⟩, ⟨456, true, (30911/125000)⟩, ⟨46, true, (15753/100000)⟩, ⟨279, true, (75027/500000)⟩, ⟨129, true, (115547/1000000)⟩, ⟨248, true, (129019/1000000)⟩, ⟨236, true, (101123/1000000)⟩, ⟨356, true, (206781/1000000)⟩, ⟨269, true, (168881/1000000)⟩, ⟨126, true, (102691/500000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨145, false, (688713368077/2000000000000)⟩, ⟨138, false, (7725735193/12500000000)⟩, ⟨135, false, (824153831679/1000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨345, false, (44167/125000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨125, false, (95260698627/125000000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨235, false, (178521/250000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨58, false, (50275719211/62500000000)⟩, ⟨38, false, (24066498831/50000000000)⟩, ⟨34, false, (11898108903/15625000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨24, false, (19243282741/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (12232398813/25000000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (117807013157/250000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 30, 34, 37, 38, 39, 43, 45, 46, 47, 48, 53, 55, 56, 57, 59, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 77, 78, 79, 80, 82, 85, 86, 88, 89, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 116, 119, 120, 122, 123, 125, 127, 128] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [56, 4, 11, 86, 85, 66, 62], ⟨179, true, (114503/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [54, 73, 38, 35, 16, 1, 64], ⟨678, true, (71833/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [55, 74, 39, 36, 33, 73, 1], ⟨679, true, (657/6250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [56, 75, 40, 37, 79, 17, 65], ⟨689, true, (350443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [56, 30, 40, 38, 94, 27, 89], ⟨16, true, (36813/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [56, 34, 84, 87, 30, 29], ⟨26, true, (114321/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [57, 35, 85, 88, 26, 25], ⟨236, true, (109957/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [58, 36, 86, 89, 88, 23], ⟨269, true, (5587/31250)⟩⟩]
def state9 : List Endpoint := [⟨269, true, (5587/31250)⟩, ⟨236, true, (109957/1000000)⟩, ⟨26, true, (114321/1000000)⟩, ⟨16, true, (36813/250000)⟩, ⟨689, true, (350443/1000000)⟩, ⟨679, true, (657/6250)⟩, ⟨678, true, (71833/500000)⟩, ⟨179, true, (114503/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [59, 37, 87, 90, 58, 78], ⟨146, false, (531057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [60, 38, 88, 91, 58, 77], ⟨469, false, (68963/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [61, 39, 89, 92, 58, 50], ⟨156, false, (139327/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 8,9, true⟩, [62, 40, 90, 93, 57, 19, 20], ⟨689, false, (51603/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [62, 79, 22, 29, 62], ⟨127, false, (416697/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [63, 80, 23, 30, 33, 88], ⟨347, true, (58153/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [64, 81, 24, 31, 95, 21], ⟨479, true, (30459/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [64, 27, 7, 97, 48, 91], ⟨268, true, (4029/40000)⟩⟩]
def state10 : List Endpoint := [⟨268, true, (4029/40000)⟩, ⟨479, true, (30459/250000)⟩, ⟨347, true, (58153/200000)⟩, ⟨127, false, (416697/1000000)⟩, ⟨689, false, (51603/100000)⟩, ⟨156, false, (139327/250000)⟩, ⟨469, false, (68963/125000)⟩, ⟨146, false, (531057/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [65, 1, 47, 33, 99, 90, 30], ⟨378, true, (89093/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,9, true⟩, [22, 15, 1, 94, 49, 16, 79], ⟨169, true, (14037/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [61, 3, 89, 4, 41, 40, 103], ⟨17, true, (152141/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [62, 4, 90, 5, 91, 22, 1], ⟨167, true, (35967/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [11, 0, 47, 87, 45, 110, 14], ⟨27, true, (33471/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [12, 1, 48, 88, 89, 87, 85], ⟨579, true, (31393/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [11, 2, 87, 24, 91, 35, 23], ⟨478, true, (68389/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [62, 86, 27, 25, 44, 18, 107], ⟨67, true, (12833/100000)⟩⟩]
def state11 : List Endpoint := [⟨67, true, (12833/100000)⟩, ⟨478, true, (68389/500000)⟩, ⟨579, true, (31393/250000)⟩, ⟨27, true, (33471/200000)⟩, ⟨167, true, (35967/250000)⟩, ⟨17, true, (152141/1000000)⟩, ⟨169, true, (14037/100000)⟩, ⟨378, true, (89093/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨67, true, (12833/100000)⟩, ⟨478, true, (68389/500000)⟩, ⟨579, true, (31393/250000)⟩, ⟨27, true, (33471/200000)⟩, ⟨167, true, (35967/250000)⟩, ⟨17, true, (152141/1000000)⟩, ⟨169, true, (14037/100000)⟩, ⟨378, true, (89093/500000)⟩, ⟨268, true, (4029/40000)⟩, ⟨127, false, (416697/1000000)⟩, ⟨689, false, (51603/100000)⟩, ⟨469, false, (68963/125000)⟩, ⟨146, false, (531057/1000000)⟩, ⟨269, true, (5587/31250)⟩, ⟨236, true, (109957/1000000)⟩, ⟨26, true, (114321/1000000)⟩, ⟨16, true, (36813/250000)⟩, ⟨689, true, (350443/1000000)⟩, ⟨679, true, (657/6250)⟩, ⟨678, true, (71833/500000)⟩, ⟨179, true, (114503/1000000)⟩, ⟨468, true, (28243/200000)⟩, ⟨157, true, (2091/20000)⟩, ⟨368, true, (12109/100000)⟩, ⟨247, true, (348227/1000000)⟩, ⟨245, true, (54161/125000)⟩, ⟨234, true, (232607/1000000)⟩, ⟨123, true, (436297/1000000)⟩, ⟨46, true, (15753/100000)⟩, ⟨129, true, (115547/1000000)⟩, ⟨356, true, (206781/1000000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨145, false, (688713368077/2000000000000)⟩, ⟨138, false, (7725735193/12500000000)⟩, ⟨135, false, (824153831679/1000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨345, false, (44167/125000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨125, false, (95260698627/125000000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨235, false, (178521/250000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨58, false, (50275719211/62500000000)⟩, ⟨38, false, (24066498831/50000000000)⟩, ⟨34, false, (11898108903/15625000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨24, false, (19243282741/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (12232398813/25000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (117807013157/250000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 30, 41, 42, 44, 52, 54, 56, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [10, 54, 18, 19, 13, 67], ⟨279, true, (86797/500000)⟩⟩, ⟨.polynomial 61, [69, 5], ⟨124, true, (371859/500000)⟩⟩, ⟨.polynomial 62, [70, 20], ⟨249, true, (70497/100000)⟩⟩, ⟨.polynomial 63, [71, 21], ⟨289, true, (70497/100000)⟩⟩, ⟨.polynomial 64, [19, 32, 76], ⟨24, true, (364851/1000000)⟩⟩, ⟨.polynomial 65, [8, 81, 74], ⟨25, true, (70671/200000)⟩⟩, ⟨.polynomial 66, [84, 22, 69], ⟨13, true, (83313/250000)⟩⟩, ⟨.polynomial 67, [85, 81, 30], ⟨38, true, (30709/100000)⟩⟩]
def state12 : List Endpoint := [⟨38, true, (30709/100000)⟩, ⟨13, true, (83313/250000)⟩, ⟨25, true, (70671/200000)⟩, ⟨24, true, (364851/1000000)⟩, ⟨289, true, (70497/100000)⟩, ⟨249, true, (70497/100000)⟩, ⟨124, true, (371859/500000)⟩, ⟨279, true, (86797/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [85, 13, 66], ⟨14, true, (338141/1000000)⟩⟩, ⟨.polynomial 69, [85, 9, 65], ⟨56, true, (31433/100000)⟩⟩, ⟨.polynomial 70, [24, 80, 40], ⟨235, true, (204869/500000)⟩⟩, ⟨.polynomial 71, [80, 10, 13], ⟨259, true, (196083/500000)⟩⟩, ⟨.polynomial 72, [80, 20, 31], ⟨278, true, (337391/1000000)⟩⟩, ⟨.polynomial 73, [20, 75, 67], ⟨389, true, (182093/500000)⟩⟩, ⟨.polynomial 74, [72, 15, 69], ⟨148, true, (161389/500000)⟩⟩, ⟨.polynomial 75, [37, 71, 19], ⟨156, true, (170709/500000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (170709/500000)⟩, ⟨148, true, (161389/500000)⟩, ⟨389, true, (182093/500000)⟩, ⟨278, true, (337391/1000000)⟩, ⟨259, true, (196083/500000)⟩, ⟨235, true, (204869/500000)⟩, ⟨56, true, (31433/100000)⟩, ⟨14, true, (338141/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 76, [72, 18, 34], ⟨569, true, (80923/250000)⟩⟩, ⟨.polynomial 77, [72, 37, 71], ⟨189, true, (300503/1000000)⟩⟩, ⟨.polynomial 78, [13, 47, 98, 15, 61], ⟨29, true, (62779/500000)⟩⟩, ⟨.polynomial 79, [45, 89, 8, 91, 63], ⟨236, true, (11149/100000)⟩⟩, ⟨.polynomial 6, [18, 90, 92, 91, 64], ⟨126, true, (214011/1000000)⟩⟩, ⟨.polynomial 7, [93, 9, 18, 91, 65], ⟨269, true, (190427/1000000)⟩⟩, ⟨.polynomial 10, [15, 87, 14, 88, 73], ⟨138, true, (15227/50000)⟩⟩, ⟨.polynomial 13, [49, 83, 48, 88, 61], ⟨248, true, (175267/1000000)⟩⟩]
def state14 : List Endpoint := [⟨248, true, (175267/1000000)⟩, ⟨138, true, (15227/50000)⟩, ⟨269, true, (190427/1000000)⟩, ⟨126, true, (214011/1000000)⟩, ⟨236, true, (11149/100000)⟩, ⟨29, true, (62779/500000)⟩, ⟨189, true, (300503/1000000)⟩, ⟨569, true, (80923/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [51, 6, 53, 1, 64], ⟨139, true, (204117/1000000)⟩⟩, ⟨.polynomial 81, [23, 82, 54, 86, 66], ⟨149, true, (23227/200000)⟩⟩, ⟨.polynomial 19, [54, 96, 16, 98, 57], ⟨26, true, (62723/500000)⟩⟩, ⟨.polynomial 82, [99, 44, 5, 48, 38], ⟨268, true, (21563/200000)⟩⟩, ⟨.polynomial 83, [52, 83, 15, 86, 37], ⟨478, true, (76509/500000)⟩⟩, ⟨.polynomial 84, [53, 49, 28, 87, 38], ⟨479, true, (134431/1000000)⟩⟩, ⟨.polynomial 23, [11, 12, 105, 26, 78], ⟨129, true, (24573/200000)⟩⟩, ⟨.polynomial 26, [97, 105, 16, 109, 96, 47, 65], ⟨46, true, (169169/1000000)⟩⟩]
def state15 : List Endpoint := [⟨46, true, (169169/1000000)⟩, ⟨129, true, (24573/200000)⟩, ⟨479, true, (134431/1000000)⟩, ⟨478, true, (76509/500000)⟩, ⟨268, true, (21563/200000)⟩, ⟨26, true, (62723/500000)⟩, ⟨149, true, (23227/200000)⟩, ⟨139, true, (204117/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [96, 104, 16, 58, 95, 57, 75], ⟨356, true, (52409/250000)⟩⟩, ⟨.polynomial 86, [53, 59, 95, 31, 8, 57, 75], ⟨137, true, (23983/125000)⟩⟩, ⟨.polynomial 87, [88, 60, 20, 58, 96, 10, 76], ⟨378, true, (94709/500000)⟩⟩, ⟨.polynomial 27, [28, 105, 98, 29, 113, 106, 82], ⟨16, true, (30629/200000)⟩⟩, ⟨.polynomial 88, [30, 2, 105, 29, 112, 63, 71], ⟨27, true, (169099/1000000)⟩⟩, ⟨.polynomial 31, [62, 100, 107, 103, 109, 101, 83], ⟨456, true, (130657/500000)⟩⟩, ⟨.polynomial 31, [63, 101, 108, 104, 110, 102, 69], ⟨123, true, (115261/250000)⟩⟩, ⟨.polynomial 32, [111, 5, 107, 105, 63, 102, 85], ⟨467, true, (89983/500000)⟩⟩]
def state16 : List Endpoint := [⟨467, true, (89983/500000)⟩, ⟨123, true, (115261/250000)⟩, ⟨456, true, (130657/500000)⟩, ⟨27, true, (169099/1000000)⟩, ⟨16, true, (30629/200000)⟩, ⟨378, true, (94709/500000)⟩, ⟨137, true, (23983/125000)⟩, ⟨356, true, (52409/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨467, true, (89983/500000)⟩, ⟨123, true, (115261/250000)⟩, ⟨456, true, (130657/500000)⟩, ⟨27, true, (169099/1000000)⟩, ⟨16, true, (30629/200000)⟩, ⟨378, true, (94709/500000)⟩, ⟨356, true, (52409/250000)⟩, ⟨46, true, (169169/1000000)⟩, ⟨129, true, (24573/200000)⟩, ⟨479, true, (134431/1000000)⟩, ⟨478, true, (76509/500000)⟩, ⟨268, true, (21563/200000)⟩, ⟨26, true, (62723/500000)⟩, ⟨149, true, (23227/200000)⟩, ⟨139, true, (204117/1000000)⟩, ⟨248, true, (175267/1000000)⟩, ⟨269, true, (190427/1000000)⟩, ⟨126, true, (214011/1000000)⟩, ⟨236, true, (11149/100000)⟩, ⟨189, true, (300503/1000000)⟩, ⟨569, true, (80923/250000)⟩, ⟨14, true, (338141/1000000)⟩, ⟨38, true, (30709/100000)⟩, ⟨13, true, (83313/250000)⟩, ⟨289, true, (70497/100000)⟩, ⟨249, true, (70497/100000)⟩, ⟨124, true, (371859/500000)⟩, ⟨579, true, (31393/250000)⟩, ⟨167, true, (35967/250000)⟩, ⟨169, true, (14037/100000)⟩, ⟨469, false, (68963/125000)⟩, ⟨146, false, (531057/1000000)⟩, ⟨679, true, (657/6250)⟩, ⟨678, true, (71833/500000)⟩, ⟨179, true, (114503/1000000)⟩, ⟨368, true, (12109/100000)⟩, ⟨247, true, (348227/1000000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨145, false, (688713368077/2000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨58, false, (50275719211/62500000000)⟩, ⟨38, false, (24066498831/50000000000)⟩, ⟨34, false, (11898108903/15625000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨24, false, (19243282741/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (117807013157/250000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 31, 32, 33, 36, 37, 38, 42, 44, 46, 51, 52, 58, 59, 60, 63, 64, 71, 72, 73, 76, 77, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 35, [19, 18, 24, 64, 8, 35, 43], ⟨369, true, (8741/62500)⟩⟩, ⟨.polynomial 89, [69, 14, 33, 27, 17, 60, 32], ⟨279, true, (200901/1000000)⟩⟩, ⟨.polynomial 90, [4, 36, 22, 61, 62, 30, 32], ⟨157, true, (2661/20000)⟩⟩, ⟨.polynomial 91, [29, 35, 62, 19, 39, 32, 33], ⟨127, true, (52481/200000)⟩⟩, ⟨.polynomial 92, [82, 60, 25, 9, 27, 14, 45], ⟨78, true, (95401/500000)⟩⟩, ⟨.polynomial 93, [7, 60, 25, 15, 65, 38, 35], ⟨578, true, (39511/250000)⟩⟩, ⟨.polynomial 39, [18, 13, 77], ⟨24, true, (77523/200000)⟩⟩, ⟨.polynomial 40, [10, 82, 76], ⟨25, true, (355099/1000000)⟩⟩]
def state17 : List Endpoint := [⟨25, true, (355099/1000000)⟩, ⟨24, true, (77523/200000)⟩, ⟨578, true, (39511/250000)⟩, ⟨78, true, (95401/500000)⟩, ⟨127, true, (52481/200000)⟩, ⟨157, true, (2661/20000)⟩, ⟨279, true, (200901/1000000)⟩, ⟨369, true, (8741/62500)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 41, [85, 12, 72], ⟨13, true, (67829/200000)⟩⟩, ⟨.polynomial 45, [10, 54, 76], ⟨234, true, (128677/500000)⟩⟩, ⟨.polynomial 46, [28, 80, 16], ⟨235, true, (207063/500000)⟩⟩, ⟨.polynomial 47, [82, 81, 13], ⟨245, true, (223657/500000)⟩⟩, ⟨.polynomial 48, [83, 80, 12], ⟨247, true, (182983/500000)⟩⟩, ⟨.polynomial 50, [82, 11, 40], ⟨259, true, (419473/1000000)⟩⟩, ⟨.polynomial 51, [82, 25, 47], ⟨278, true, (344481/1000000)⟩⟩, ⟨.polynomial 94, [82, 79, 46], ⟨346, true, (216177/1000000)⟩⟩]
def state18 : List Endpoint := [⟨346, true, (216177/1000000)⟩, ⟨278, true, (344481/1000000)⟩, ⟨259, true, (419473/1000000)⟩, ⟨247, true, (182983/500000)⟩, ⟨245, true, (223657/500000)⟩, ⟨235, true, (207063/500000)⟩, ⟨234, true, (128677/500000)⟩, ⟨13, true, (67829/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 53, [21, 79, 71], ⟨389, true, (187709/500000)⟩⟩, ⟨.polynomial 54, [76, 27, 73], ⟨148, true, (169509/500000)⟩⟩, ⟨.polynomial 55, [18, 27, 50], ⟨469, true, (419517/1000000)⟩⟩, ⟨.polynomial 95, [16, 13, 75], ⟨158, true, (192047/500000)⟩⟩, ⟨.polynomial 96, [2, 51], ⟨468, true, (163027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [75, 92, 28, 33, 43, 93, 87], ⟨368, true, (125333/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [75, 33, 95, 34, 43, 48, 4], ⟨146, true, (417709/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [74, 1, 96, 100, 97, 37, 42], ⟨169, true, (77281/500000)⟩⟩]
def state19 : List Endpoint := [⟨169, true, (77281/500000)⟩, ⟨146, true, (417709/1000000)⟩, ⟨368, true, (125333/1000000)⟩, ⟨468, true, (163027/1000000)⟩, ⟨158, true, (192047/500000)⟩, ⟨469, true, (419517/1000000)⟩, ⟨148, true, (169509/500000)⟩, ⟨389, true, (187709/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [74, 18, 19, 99, 98, 82, 43], ⟨179, true, (116989/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [73, 89, 42, 43, 10, 30, 81], ⟨678, true, (164327/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 90, 43, 44, 24, 89, 1], ⟨679, true, (14199/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [75, 91, 44, 45, 51, 10, 46], ⟨689, true, (193713/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [75, 27, 44, 46, 107, 19, 102], ⟨16, true, (1983/12500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [75, 31, 99, 100, 22, 21], ⟨26, true, (128911/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [76, 32, 100, 101, 20, 19], ⟨236, true, (116547/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [77, 33, 101, 102, 56, 17], ⟨269, true, (195167/1000000)⟩⟩]
def state20 : List Endpoint := [⟨269, true, (195167/1000000)⟩, ⟨236, true, (116547/1000000)⟩, ⟨26, true, (128911/1000000)⟩, ⟨16, true, (1983/12500)⟩, ⟨689, true, (193713/500000)⟩, ⟨679, true, (14199/125000)⟩, ⟨678, true, (164327/1000000)⟩, ⟨179, true, (116989/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨269, true, (195167/1000000)⟩, ⟨236, true, (116547/1000000)⟩, ⟨26, true, (128911/1000000)⟩, ⟨16, true, (1983/12500)⟩, ⟨689, true, (193713/500000)⟩, ⟨679, true, (14199/125000)⟩, ⟨678, true, (164327/1000000)⟩, ⟨179, true, (116989/1000000)⟩, ⟨169, true, (77281/500000)⟩, ⟨146, true, (417709/1000000)⟩, ⟨368, true, (125333/1000000)⟩, ⟨468, true, (163027/1000000)⟩, ⟨158, true, (192047/500000)⟩, ⟨469, true, (419517/1000000)⟩, ⟨148, true, (169509/500000)⟩, ⟨389, true, (187709/500000)⟩, ⟨346, true, (216177/1000000)⟩, ⟨247, true, (182983/500000)⟩, ⟨245, true, (223657/500000)⟩, ⟨234, true, (128677/500000)⟩, ⟨13, true, (67829/200000)⟩, ⟨24, true, (77523/200000)⟩, ⟨127, true, (52481/200000)⟩, ⟨157, true, (2661/20000)⟩, ⟨279, true, (200901/1000000)⟩, ⟨467, true, (89983/500000)⟩, ⟨123, true, (115261/250000)⟩, ⟨456, true, (130657/500000)⟩, ⟨356, true, (52409/250000)⟩, ⟨46, true, (169169/1000000)⟩, ⟨129, true, (24573/200000)⟩, ⟨479, true, (134431/1000000)⟩, ⟨248, true, (175267/1000000)⟩, ⟨126, true, (214011/1000000)⟩, ⟨569, true, (80923/250000)⟩, ⟨14, true, (338141/1000000)⟩, ⟨289, true, (70497/100000)⟩, ⟨124, true, (371859/500000)⟩, ⟨469, false, (68963/125000)⟩, ⟨146, false, (531057/1000000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨145, false, (688713368077/2000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨58, false, (50275719211/62500000000)⟩, ⟨34, false, (11898108903/15625000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 22, 23, 25, 28, 29, 30, 32, 33, 34, 38, 39, 40, 41, 47, 49, 52, 53, 56, 58, 62, 63, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 1,8, false⟩, [49, 27, 71, 72, 46, 14, 12], ⟨168, false, (101597/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [49, 61, 23, 18, 49], ⟨127, false, (199479/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [50, 62, 24, 19, 21, 70], ⟨347, true, (12279/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [51, 63, 25, 20, 35, 17], ⟨478, true, (81807/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [51, 17, 4, 76, 36, 40], ⟨268, true, (57353/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [52, 36, 29, 22, 78, 72, 20], ⟨378, true, (211829/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [49, 37, 70, 3, 26, 41, 81], ⟨17, true, (10323/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [50, 38, 71, 4, 72, 16, 15], ⟨167, true, (78199/500000)⟩⟩]
def state21 : List Endpoint := [⟨167, true, (78199/500000)⟩, ⟨17, true, (10323/62500)⟩, ⟨378, true, (211829/1000000)⟩, ⟨268, true, (57353/500000)⟩, ⟨478, true, (81807/500000)⟩, ⟨347, true, (12279/40000)⟩, ⟨127, false, (199479/500000)⟩, ⟨168, false, (101597/250000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [47, 0, 33, 68, 29, 87, 10], ⟨27, true, (186053/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [48, 1, 34, 69, 70, 68, 43], ⟨579, true, (133399/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [48, 15, 41, 35, 47, 43, 40], ⟨127, true, (272903/1000000)⟩⟩, ⟨.polynomial 61, [80, 3], ⟨124, true, (94531/125000)⟩⟩, ⟨.polynomial 62, [81, 17], ⟨249, true, (356721/500000)⟩⟩, ⟨.polynomial 63, [82, 18], ⟨289, true, (356721/500000)⟩⟩, ⟨.polynomial 64, [16, 43, 86], ⟨24, true, (9777/25000)⟩⟩, ⟨.polynomial 65, [6, 91, 85], ⟨25, true, (372053/1000000)⟩⟩]
def state22 : List Endpoint := [⟨25, true, (372053/1000000)⟩, ⟨24, true, (9777/25000)⟩, ⟨289, true, (356721/500000)⟩, ⟨249, true, (356721/500000)⟩, ⟨124, true, (94531/125000)⟩, ⟨127, true, (272903/1000000)⟩, ⟨579, true, (133399/1000000)⟩, ⟨27, true, (186053/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 97, [94, 45, 32], ⟨34, true, (239173/500000)⟩⟩, ⟨.polynomial 66, [95, 20, 82], ⟨13, true, (1077/3125)⟩⟩, ⟨.polynomial 67, [96, 92, 28], ⟨38, true, (311333/1000000)⟩⟩, ⟨.polynomial 68, [96, 12, 79], ⟨14, true, (5487/15625)⟩⟩, ⟨.polynomial 70, [21, 91, 48], ⟨235, true, (419183/1000000)⟩⟩, ⟨.polynomial 98, [91, 10, 44], ⟨125, true, (498953/1000000)⟩⟩, ⟨.polynomial 72, [91, 17, 28], ⟨278, true, (372033/1000000)⟩⟩, ⟨.polynomial 73, [17, 87, 79], ⟨389, true, (397829/1000000)⟩⟩]
def state23 : List Endpoint := [⟨389, true, (397829/1000000)⟩, ⟨278, true, (372033/1000000)⟩, ⟨125, true, (498953/1000000)⟩, ⟨235, true, (419183/1000000)⟩, ⟨14, true, (5487/15625)⟩, ⟨38, true, (311333/1000000)⟩, ⟨13, true, (1077/3125)⟩, ⟨34, true, (239173/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 74, [84, 20, 81], ⟨148, true, (174807/500000)⟩⟩, ⟨.polynomial 99, [50, 56, 30], ⟨469, true, (427989/1000000)⟩⟩, ⟨.polynomial 75, [49, 84, 18], ⟨156, true, (23903/62500)⟩⟩, ⟨.polynomial 76, [85, 17, 32], ⟨569, true, (339991/1000000)⟩⟩, ⟨.polynomial 77, [85, 35, 84], ⟨189, true, (302989/1000000)⟩⟩, ⟨.polynomial 100, [14, 100, 13, 101, 78], ⟨26, true, (26491/200000)⟩⟩, ⟨.polynomial 78, [15, 60, 109, 17, 78], ⟨29, true, (26669/200000)⟩⟩, ⟨.polynomial 79, [50, 102, 10, 103, 80], ⟨236, true, (4697/40000)⟩⟩]
def state24 : List Endpoint := [⟨236, true, (4697/40000)⟩, ⟨29, true, (26669/200000)⟩, ⟨26, true, (26491/200000)⟩, ⟨189, true, (302989/1000000)⟩, ⟨569, true, (339991/1000000)⟩, ⟨156, true, (23903/62500)⟩, ⟨469, true, (427989/1000000)⟩, ⟨148, true, (174807/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨236, true, (4697/40000)⟩, ⟨29, true, (26669/200000)⟩, ⟨26, true, (26491/200000)⟩, ⟨189, true, (302989/1000000)⟩, ⟨569, true, (339991/1000000)⟩, ⟨156, true, (23903/62500)⟩, ⟨469, true, (427989/1000000)⟩, ⟨148, true, (174807/500000)⟩, ⟨389, true, (397829/1000000)⟩, ⟨278, true, (372033/1000000)⟩, ⟨125, true, (498953/1000000)⟩, ⟨14, true, (5487/15625)⟩, ⟨38, true, (311333/1000000)⟩, ⟨13, true, (1077/3125)⟩, ⟨34, true, (239173/500000)⟩, ⟨25, true, (372053/1000000)⟩, ⟨289, true, (356721/500000)⟩, ⟨249, true, (356721/500000)⟩, ⟨124, true, (94531/125000)⟩, ⟨579, true, (133399/1000000)⟩, ⟨167, true, (78199/500000)⟩, ⟨127, false, (199479/500000)⟩, ⟨168, false, (101597/250000)⟩, ⟨16, true, (1983/12500)⟩, ⟨689, true, (193713/500000)⟩, ⟨679, true, (14199/125000)⟩, ⟨678, true, (164327/1000000)⟩, ⟨179, true, (116989/1000000)⟩, ⟨169, true, (77281/500000)⟩, ⟨468, true, (163027/1000000)⟩, ⟨247, true, (182983/500000)⟩, ⟨245, true, (223657/500000)⟩, ⟨234, true, (128677/500000)⟩, ⟨279, true, (200901/1000000)⟩, ⟨123, true, (115261/250000)⟩, ⟨129, true, (24573/200000)⟩, ⟨469, false, (68963/125000)⟩, ⟨146, false, (531057/1000000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨145, false, (688713368077/2000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨58, false, (50275719211/62500000000)⟩, ⟨34, false, (11898108903/15625000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 30, 31, 35, 36, 37, 38, 39, 40, 43, 49, 50, 51, 56, 58, 62, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 6, [18, 69, 70, 10, 47], ⟨126, true, (108931/500000)⟩⟩, ⟨.polynomial 10, [14, 66, 13, 67, 53], ⟨138, true, (38697/125000)⟩⟩, ⟨.polynomial 101, [34, 9, 20, 67, 44], ⟨248, true, (192529/1000000)⟩⟩, ⟨.polynomial 80, [37, 6, 38, 1, 47], ⟨139, true, (109073/500000)⟩⟩, ⟨.polynomial 102, [74, 8, 73, 10, 42], ⟨269, true, (51043/250000)⟩⟩, ⟨.polynomial 82, [75, 29, 0, 34, 41], ⟨268, true, (3141/25000)⟩⟩, ⟨.polynomial 83, [36, 61, 15, 64, 27], ⟨478, true, (2688/15625)⟩⟩, ⟨.polynomial 84, [37, 34, 40, 65, 28], ⟨479, true, (77073/500000)⟩⟩]
def state25 : List Endpoint := [⟨479, true, (77073/500000)⟩, ⟨478, true, (2688/15625)⟩, ⟨268, true, (3141/25000)⟩, ⟨269, true, (51043/250000)⟩, ⟨139, true, (109073/500000)⟩, ⟨248, true, (192529/1000000)⟩, ⟨138, true, (38697/125000)⟩, ⟨126, true, (108931/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 23, [9, 11, 81, 24, 58], ⟨129, true, (6349/50000)⟩⟩, ⟨.polynomial 103, [27, 81, 16, 11, 6, 32, 53], ⟨46, true, (90327/500000)⟩⟩, ⟨.polynomial 85, [74, 80, 15, 42, 73, 41, 56], ⟨356, true, (7291/31250)⟩⟩, ⟨.polynomial 104, [74, 28, 39, 43, 7, 81, 57], ⟨369, true, (147349/1000000)⟩⟩, ⟨.polynomial 86, [39, 44, 74, 30, 8, 42, 57], ⟨137, true, (207263/1000000)⟩⟩, ⟨.polynomial 87, [67, 45, 21, 43, 75, 10, 58], ⟨378, true, (215493/1000000)⟩⟩, ⟨.polynomial 31, [45, 77, 83, 80, 84, 78, 63], ⟨456, true, (65857/250000)⟩⟩, ⟨.polynomial 31, [46, 78, 84, 81, 85, 79, 53], ⟨123, true, (464773/1000000)⟩⟩]
def state26 : List Endpoint := [⟨123, true, (464773/1000000)⟩, ⟨456, true, (65857/250000)⟩, ⟨378, true, (215493/1000000)⟩, ⟨137, true, (207263/1000000)⟩, ⟨369, true, (147349/1000000)⟩, ⟨356, true, (7291/31250)⟩, ⟨46, true, (90327/500000)⟩, ⟨129, true, (6349/50000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 32, [86, 3, 83, 82, 46, 79, 65], ⟨467, true, (184959/1000000)⟩⟩, ⟨.polynomial 90, [2, 44, 21, 75, 76, 37, 53], ⟨157, true, (27907/200000)⟩⟩, ⟨.polynomial 105, [95, 42, 9, 90, 91, 12, 40], ⟨29, true, (146471/1000000)⟩⟩, ⟨.polynomial 91, [37, 44, 77, 14, 49, 47, 55], ⟨127, true, (292649/1000000)⟩⟩, ⟨.polynomial 92, [34, 75, 31, 6, 33, 13, 62], ⟨78, true, (215521/1000000)⟩⟩, ⟨.polynomial 93, [6, 75, 25, 14, 80, 47, 57], ⟨578, true, (178121/1000000)⟩⟩, ⟨.polynomial 106, [53, 47, 91, 14, 92, 41, 60], ⟨279, true, (110849/500000)⟩⟩, ⟨.polynomial 39, [25, 13, 93], ⟨24, true, (406109/1000000)⟩⟩]
def state27 : List Endpoint := [⟨24, true, (406109/1000000)⟩, ⟨279, true, (110849/500000)⟩, ⟨578, true, (178121/1000000)⟩, ⟨78, true, (215521/1000000)⟩, ⟨127, true, (292649/1000000)⟩, ⟨29, true, (146471/1000000)⟩, ⟨157, true, (27907/200000)⟩, ⟨467, true, (184959/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 45, [8, 70, 90], ⟨234, true, (261083/1000000)⟩⟩, ⟨.polynomial 46, [25, 94, 14], ⟨235, true, (443737/1000000)⟩⟩, ⟨.polynomial 47, [96, 95, 11], ⟨245, true, (112357/250000)⟩⟩, ⟨.polynomial 48, [97, 94, 10], ⟨247, true, (370959/1000000)⟩⟩, ⟨.polynomial 107, [0, 5, 20], ⟨249, true, (746803/1000000)⟩⟩, ⟨.polynomial 108, [97, 9, 11], ⟨125, true, (8206/15625)⟩⟩, ⟨.polynomial 50, [98, 7, 49], ⟨259, true, (448097/1000000)⟩⟩, ⟨.polynomial 51, [98, 25, 57], ⟨278, true, (382967/1000000)⟩⟩]
def state28 : List Endpoint := [⟨278, true, (382967/1000000)⟩, ⟨259, true, (448097/1000000)⟩, ⟨125, true, (8206/15625)⟩, ⟨249, true, (746803/1000000)⟩, ⟨247, true, (370959/1000000)⟩, ⟨245, true, (112357/250000)⟩, ⟨235, true, (443737/1000000)⟩, ⟨234, true, (261083/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 109, [26, 27, 56], ⟨289, true, (358619/500000)⟩⟩, ⟨.polynomial 53, [19, 95, 87], ⟨389, true, (401493/1000000)⟩⟩, ⟨.polynomial 110, [92, 17, 54], ⟨146, true, (434357/1000000)⟩⟩, ⟨.polynomial 54, [93, 28, 90], ⟨148, true, (22377/62500)⟩⟩, ⟨.polynomial 55, [19, 28, 61], ⟨469, true, (452697/1000000)⟩⟩, ⟨.polynomial 95, [19, 15, 92], ⟨158, true, (12833/31250)⟩⟩, ⟨.polynomial 96, [2, 75], ⟨468, true, (172171/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [92, 33, 111, 41, 112, 30, 42], ⟨169, true, (3163/20000)⟩⟩]
def state29 : List Endpoint := [⟨169, true, (3163/20000)⟩, ⟨468, true, (172171/1000000)⟩, ⟨158, true, (12833/31250)⟩, ⟨469, true, (452697/1000000)⟩, ⟨148, true, (22377/62500)⟩, ⟨146, true, (434357/1000000)⟩, ⟨389, true, (401493/1000000)⟩, ⟨289, true, (358619/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨169, true, (3163/20000)⟩, ⟨468, true, (172171/1000000)⟩, ⟨158, true, (12833/31250)⟩, ⟨469, true, (452697/1000000)⟩, ⟨148, true, (22377/62500)⟩, ⟨146, true, (434357/1000000)⟩, ⟨389, true, (401493/1000000)⟩, ⟨289, true, (358619/500000)⟩, ⟨278, true, (382967/1000000)⟩, ⟨259, true, (448097/1000000)⟩, ⟨125, true, (8206/15625)⟩, ⟨249, true, (746803/1000000)⟩, ⟨247, true, (370959/1000000)⟩, ⟨245, true, (112357/250000)⟩, ⟨235, true, (443737/1000000)⟩, ⟨234, true, (261083/1000000)⟩, ⟨24, true, (406109/1000000)⟩, ⟨279, true, (110849/500000)⟩, ⟨578, true, (178121/1000000)⟩, ⟨78, true, (215521/1000000)⟩, ⟨127, true, (292649/1000000)⟩, ⟨29, true, (146471/1000000)⟩, ⟨157, true, (27907/200000)⟩, ⟨467, true, (184959/1000000)⟩, ⟨456, true, (65857/250000)⟩, ⟨378, true, (215493/1000000)⟩, ⟨369, true, (147349/1000000)⟩, ⟨356, true, (7291/31250)⟩, ⟨46, true, (90327/500000)⟩, ⟨479, true, (77073/500000)⟩, ⟨268, true, (3141/25000)⟩, ⟨269, true, (51043/250000)⟩, ⟨248, true, (192529/1000000)⟩, ⟨126, true, (108931/500000)⟩, ⟨236, true, (4697/40000)⟩, ⟨189, true, (302989/1000000)⟩, ⟨569, true, (339991/1000000)⟩, ⟨14, true, (5487/15625)⟩, ⟨13, true, (1077/3125)⟩, ⟨25, true, (372053/1000000)⟩, ⟨469, false, (68963/125000)⟩, ⟨146, false, (531057/1000000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨145, false, (688713368077/2000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨58, false, (50275719211/62500000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 32, 34, 35, 37, 39, 40, 43, 44, 51, 53, 55, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [55, 18, 19, 77, 76, 60, 35], ⟨179, true, (117277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [54, 67, 34, 35, 9, 26, 59], ⟨678, true, (44983/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [55, 68, 35, 36, 19, 67, 1], ⟨679, true, (117011/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [56, 69, 36, 37, 10, 9, 38], ⟨689, true, (400181/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [56, 30, 35, 38, 84, 42, 80], ⟨16, true, (164949/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [56, 29, 77, 78, 21, 44], ⟨26, true, (16883/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [57, 30, 78, 79, 21, 20], ⟨236, true, (61167/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [58, 31, 79, 80, 18, 16], ⟨269, true, (51849/250000)⟩⟩]
def state30 : List Endpoint := [⟨269, true, (51849/250000)⟩, ⟨236, true, (61167/500000)⟩, ⟨26, true, (16883/125000)⟩, ⟨16, true, (164949/1000000)⟩, ⟨689, true, (400181/1000000)⟩, ⟨679, true, (117011/1000000)⟩, ⟨678, true, (44983/250000)⟩, ⟨179, true, (117277/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 1,8, false⟩, [59, 32, 80, 81, 56, 12, 10], ⟨168, false, (199239/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [59, 70, 29, 21, 59], ⟨127, false, (78793/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [60, 71, 30, 22, 25, 79], ⟨347, true, (311187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [61, 72, 31, 23, 43, 15], ⟨478, true, (549/3125)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [61, 41, 29, 24, 86, 80, 18], ⟨378, true, (56143/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [58, 42, 78, 2, 51, 50, 89], ⟨17, true, (174093/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 43, 79, 3, 80, 19, 14], ⟨167, true, (80087/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [56, 0, 38, 76, 77, 75, 51], ⟨579, true, (136253/1000000)⟩⟩]
def state31 : List Endpoint := [⟨579, true, (136253/1000000)⟩, ⟨167, true, (80087/500000)⟩, ⟨17, true, (174093/1000000)⟩, ⟨378, true, (56143/250000)⟩, ⟨478, true, (549/3125)⟩, ⟨347, true, (311187/1000000)⟩, ⟨127, false, (78793/200000)⟩, ⟨168, false, (199239/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [56, 13, 45, 39, 32, 10, 37], ⟨27, true, (98187/500000)⟩⟩, ⟨.polynomial 61, [87, 2], ⟨124, true, (95003/125000)⟩⟩, ⟨.polynomial 64, [12, 46, 91], ⟨24, true, (204359/500000)⟩⟩, ⟨.polynomial 65, [2, 96, 90], ⟨25, true, (191187/500000)⟩⟩, ⟨.polynomial 66, [99, 15, 86], ⟨13, true, (350949/1000000)⟩⟩, ⟨.polynomial 68, [99, 7, 82], ⟨14, true, (360093/1000000)⟩⟩, ⟨.polynomial 70, [15, 94, 49], ⟨235, true, (224323/500000)⟩⟩, ⟨.polynomial 111, [16, 15, 49], ⟨239, true, (477079/1000000)⟩⟩]
def state32 : List Endpoint := [⟨239, true, (477079/1000000)⟩, ⟨235, true, (224323/500000)⟩, ⟨14, true, (360093/1000000)⟩, ⟨13, true, (350949/1000000)⟩, ⟨25, true, (191187/500000)⟩, ⟨24, true, (204359/500000)⟩, ⟨124, true, (95003/125000)⟩, ⟨27, true, (98187/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨239, true, (477079/1000000)⟩, ⟨235, true, (224323/500000)⟩, ⟨14, true, (360093/1000000)⟩, ⟨13, true, (350949/1000000)⟩, ⟨25, true, (191187/500000)⟩, ⟨24, true, (204359/500000)⟩, ⟨124, true, (95003/125000)⟩, ⟨579, true, (136253/1000000)⟩, ⟨167, true, (80087/500000)⟩, ⟨378, true, (56143/250000)⟩, ⟨478, true, (549/3125)⟩, ⟨127, false, (78793/200000)⟩, ⟨168, false, (199239/500000)⟩, ⟨269, true, (51849/250000)⟩, ⟨16, true, (164949/1000000)⟩, ⟨689, true, (400181/1000000)⟩, ⟨679, true, (117011/1000000)⟩, ⟨678, true, (44983/250000)⟩, ⟨179, true, (117277/1000000)⟩, ⟨169, true, (3163/20000)⟩, ⟨468, true, (172171/1000000)⟩, ⟨469, true, (452697/1000000)⟩, ⟨125, true, (8206/15625)⟩, ⟨247, true, (370959/1000000)⟩, ⟨245, true, (112357/250000)⟩, ⟨234, true, (261083/1000000)⟩, ⟨279, true, (110849/500000)⟩, ⟨29, true, (146471/1000000)⟩, ⟨157, true, (27907/200000)⟩, ⟨467, true, (184959/1000000)⟩, ⟨479, true, (77073/500000)⟩, ⟨268, true, (3141/25000)⟩, ⟨469, false, (68963/125000)⟩, ⟨146, false, (531057/1000000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨145, false, (688713368077/2000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨58, false, (50275719211/62500000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 27, 34, 36, 37, 39, 41, 45, 46, 47, 53, 54, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 112, [65, 13, 21], ⟨249, true, (753093/1000000)⟩⟩, ⟨.polynomial 72, [63, 32, 18], ⟨278, true, (99643/250000)⟩⟩, ⟨.polynomial 113, [33, 15, 17], ⟨289, true, (733217/1000000)⟩⟩, ⟨.polynomial 73, [12, 60, 52], ⟨389, true, (102643/250000)⟩⟩, ⟨.polynomial 74, [57, 14, 54], ⟨148, true, (4521/12500)⟩⟩, ⟨.polynomial 99, [34, 35, 21], ⟨469, true, (114029/250000)⟩⟩, ⟨.polynomial 75, [34, 57, 14], ⟨156, true, (392709/1000000)⟩⟩, ⟨.polynomial 76, [58, 14, 23], ⟨569, true, (43283/125000)⟩⟩]
def state33 : List Endpoint := [⟨569, true, (43283/125000)⟩, ⟨156, true, (392709/1000000)⟩, ⟨469, true, (114029/250000)⟩, ⟨148, true, (4521/12500)⟩, ⟨389, true, (102643/250000)⟩, ⟨289, true, (733217/1000000)⟩, ⟨278, true, (99643/250000)⟩, ⟨249, true, (753093/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 77, [58, 26, 57], ⟨189, true, (303277/1000000)⟩⟩, ⟨.polynomial 100, [14, 73, 13, 74, 52], ⟨26, true, (34327/250000)⟩⟩, ⟨.polynomial 79, [35, 74, 11, 75, 53], ⟨236, true, (61593/500000)⟩⟩, ⟨.polynomial 6, [17, 75, 76, 33, 54], ⟨126, true, (223071/1000000)⟩⟩, ⟨.polynomial 101, [37, 7, 18, 72, 50], ⟨248, true, (1983/10000)⟩⟩, ⟨.polynomial 102, [78, 5, 77, 7, 47], ⟨269, true, (213317/1000000)⟩⟩, ⟨.polynomial 82, [79, 29, 0, 34, 46], ⟨268, true, (33507/250000)⟩⟩, ⟨.polynomial 83, [38, 65, 13, 68, 26], ⟨478, true, (22707/125000)⟩⟩]
def state34 : List Endpoint := [⟨478, true, (22707/125000)⟩, ⟨268, true, (33507/250000)⟩, ⟨269, true, (213317/1000000)⟩, ⟨248, true, (1983/10000)⟩, ⟨126, true, (223071/1000000)⟩, ⟨236, true, (61593/500000)⟩, ⟨26, true, (34327/250000)⟩, ⟨189, true, (303277/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 84, [39, 34, 42, 69, 27], ⟨479, true, (81381/500000)⟩⟩, ⟨.polynomial 23, [44, 8, 85, 14, 63], ⟨129, true, (33487/250000)⟩⟩, ⟨.polynomial 114, [18, 9, 0, 14, 57], ⟨139, true, (229579/1000000)⟩⟩, ⟨.polynomial 103, [25, 86, 14, 9, 6, 33, 59], ⟨46, true, (187861/1000000)⟩⟩, ⟨.polynomial 85, [79, 85, 13, 45, 78, 44, 62], ⟨356, true, (119163/500000)⟩⟩, ⟨.polynomial 104, [79, 20, 40, 46, 2, 86, 63], ⟨369, true, (154651/1000000)⟩⟩, ⟨.polynomial 86, [40, 47, 79, 28, 3, 45, 63], ⟨137, true, (214383/1000000)⟩⟩, ⟨.polynomial 31, [47, 81, 87, 84, 88, 82, 68], ⟨456, true, (131873/500000)⟩⟩]
def state35 : List Endpoint := [⟨456, true, (131873/500000)⟩, ⟨137, true, (214383/1000000)⟩, ⟨369, true, (154651/1000000)⟩, ⟨356, true, (119163/500000)⟩, ⟨46, true, (187861/1000000)⟩, ⟨139, true, (229579/1000000)⟩, ⟨129, true, (33487/250000)⟩, ⟨479, true, (81381/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 31, [48, 82, 88, 85, 89, 83, 58], ⟨123, true, (93067/200000)⟩⟩, ⟨.polynomial 32, [90, 2, 87, 86, 48, 83, 70], ⟨467, true, (5837/31250)⟩⟩, ⟨.polynomial 90, [2, 44, 18, 79, 80, 34, 58], ⟨157, true, (70717/500000)⟩⟩, ⟨.polynomial 105, [99, 42, 9, 94, 95, 12, 39], ⟨29, true, (155939/1000000)⟩⟩, ⟨.polynomial 91, [34, 44, 81, 14, 51, 47, 60], ⟨127, true, (30349/100000)⟩⟩, ⟨.polynomial 115, [34, 79, 31, 27, 101, 13, 71], ⟨78, true, (28911/125000)⟩⟩, ⟨.polynomial 93, [6, 79, 22, 14, 84, 47, 62], ⟨578, true, (94401/500000)⟩⟩, ⟨.polynomial 106, [55, 47, 95, 14, 96, 38, 65], ⟨279, true, (114913/500000)⟩⟩]
def state36 : List Endpoint := [⟨279, true, (114913/500000)⟩, ⟨578, true, (94401/500000)⟩, ⟨78, true, (28911/125000)⟩, ⟨127, true, (30349/100000)⟩, ⟨29, true, (155939/1000000)⟩, ⟨157, true, (70717/500000)⟩, ⟨467, true, (5837/31250)⟩, ⟨123, true, (93067/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨279, true, (114913/500000)⟩, ⟨578, true, (94401/500000)⟩, ⟨78, true, (28911/125000)⟩, ⟨127, true, (30349/100000)⟩, ⟨29, true, (155939/1000000)⟩, ⟨157, true, (70717/500000)⟩, ⟨467, true, (5837/31250)⟩, ⟨123, true, (93067/200000)⟩, ⟨456, true, (131873/500000)⟩, ⟨369, true, (154651/1000000)⟩, ⟨356, true, (119163/500000)⟩, ⟨46, true, (187861/1000000)⟩, ⟨129, true, (33487/250000)⟩, ⟨479, true, (81381/500000)⟩, ⟨478, true, (22707/125000)⟩, ⟨268, true, (33507/250000)⟩, ⟨269, true, (213317/1000000)⟩, ⟨126, true, (223071/1000000)⟩, ⟨236, true, (61593/500000)⟩, ⟨26, true, (34327/250000)⟩, ⟨189, true, (303277/1000000)⟩, ⟨569, true, (43283/125000)⟩, ⟨389, true, (102643/250000)⟩, ⟨14, true, (360093/1000000)⟩, ⟨13, true, (350949/1000000)⟩, ⟨25, true, (191187/500000)⟩, ⟨378, true, (56143/250000)⟩, ⟨689, true, (400181/1000000)⟩, ⟨679, true, (117011/1000000)⟩, ⟨678, true, (44983/250000)⟩, ⟨247, true, (370959/1000000)⟩, ⟨469, false, (68963/125000)⟩, ⟨146, false, (531057/1000000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨145, false, (688713368077/2000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨58, false, (50275719211/62500000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 28, 34, 35, 36, 41, 47, 48, 49, 55, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 39, [19, 11, 64], ⟨24, true, (418169/1000000)⟩⟩, ⟨.polynomial 45, [8, 42, 61], ⟨234, true, (52329/200000)⟩⟩, ⟨.polynomial 46, [20, 65, 12], ⟨235, true, (28407/62500)⟩⟩, ⟨.polynomial 47, [67, 66, 11], ⟨245, true, (224873/500000)⟩⟩, ⟨.polynomial 116, [34, 7, 56], ⟨124, true, (767449/1000000)⟩⟩, ⟨.polynomial 116, [46, 8, 57], ⟨247, false, (230717/500000)⟩⟩, ⟨.polynomial 48, [70, 67, 12], ⟨247, true, (23299/62500)⟩⟩, ⟨.polynomial 108, [69, 10, 12], ⟨125, true, (134481/250000)⟩⟩]
def state37 : List Endpoint := [⟨125, true, (134481/250000)⟩, ⟨247, true, (23299/62500)⟩, ⟨247, false, (230717/500000)⟩, ⟨124, true, (767449/1000000)⟩, ⟨245, true, (224873/500000)⟩, ⟨235, true, (28407/62500)⟩, ⟨234, true, (52329/200000)⟩, ⟨24, true, (418169/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 51, [69, 23, 37], ⟨278, true, (5087/12500)⟩⟩, ⟨.polynomial 109, [24, 25, 36], ⟨289, true, (373763/500000)⟩⟩, ⟨.polynomial 54, [62, 24, 59], ⟨148, true, (45957/125000)⟩⟩, ⟨.polynomial 55, [17, 24, 39], ⟨469, true, (466557/1000000)⟩⟩, ⟨.polynomial 96, [1, 44], ⟨468, true, (176799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [60, 28, 79, 32, 36, 8, 2], ⟨146, true, (441961/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [61, 29, 80, 33, 81, 26, 34], ⟨169, true, (8087/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [61, 16, 17, 83, 82, 66, 35], ⟨179, true, (11731/100000)⟩⟩]
def state38 : List Endpoint := [⟨179, true, (11731/100000)⟩, ⟨169, true, (8087/50000)⟩, ⟨146, true, (441961/1000000)⟩, ⟨468, true, (176799/1000000)⟩, ⟨469, true, (466557/1000000)⟩, ⟨148, true, (45957/125000)⟩, ⟨289, true, (373763/500000)⟩, ⟨278, true, (5087/12500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [60, 73, 33, 34, 7, 42, 65], ⟨678, true, (187863/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 74, 34, 35, 17, 73, 1], ⟨679, true, (118469/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [62, 75, 35, 36, 8, 40, 38], ⟨689, true, (204499/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [62, 28, 35, 37, 90, 43, 86], ⟨16, true, (21257/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [62, 28, 83, 84, 19, 45], ⟨26, true, (34737/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [63, 29, 84, 85, 19, 18], ⟨236, true, (62151/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [63, 74, 25, 15, 63], ⟨127, false, (19607/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [64, 75, 26, 16, 21, 83], ⟨347, true, (312639/1000000)⟩⟩]
def state39 : List Endpoint := [⟨347, true, (312639/1000000)⟩, ⟨127, false, (19607/50000)⟩, ⟨236, true, (62151/500000)⟩, ⟨26, true, (34737/250000)⟩, ⟨16, true, (21257/125000)⟩, ⟨689, true, (204499/500000)⟩, ⟨679, true, (118469/1000000)⟩, ⟨678, true, (187863/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [18, 30, 85, 88, 63, 13, 73], ⟨168, false, (393467/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [65, 38, 25, 18, 90, 84, 47], ⟨378, true, (22911/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [62, 39, 82, 2, 50, 49, 93], ⟨17, true, (179291/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [63, 40, 83, 3, 84, 13, 12], ⟨167, true, (162659/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [60, 0, 34, 80, 81, 79, 49], ⟨579, true, (17169/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [60, 11, 42, 35, 28, 8, 33], ⟨27, true, (102329/500000)⟩⟩, ⟨.polynomial 64, [9, 41, 94], ⟨24, true, (419809/1000000)⟩⟩, ⟨.polynomial 65, [1, 99, 93], ⟨25, true, (195329/500000)⟩⟩]
def state40 : List Endpoint := [⟨25, true, (195329/500000)⟩, ⟨24, true, (419809/1000000)⟩, ⟨27, true, (102329/500000)⟩, ⟨579, true, (17169/125000)⟩, ⟨167, true, (162659/1000000)⟩, ⟨17, true, (179291/1000000)⟩, ⟨378, true, (22911/100000)⟩, ⟨168, false, (393467/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 66, [102, 12, 89], ⟨13, true, (44507/125000)⟩⟩, ⟨.polynomial 68, [102, 6, 85], ⟨14, true, (365291/1000000)⟩⟩, ⟨.polynomial 70, [12, 97, 44], ⟨235, true, (113907/250000)⟩⟩, ⟨.polynomial 111, [13, 51, 44], ⟨239, true, (49227/100000)⟩⟩, ⟨.polynomial 117, [29, 39, 88], ⟨124, true, (384637/500000)⟩⟩, ⟨.polynomial 112, [101, 53, 25], ⟨249, true, (386437/500000)⟩⟩, ⟨.polynomial 71, [100, 38, 9], ⟨259, true, (230089/500000)⟩⟩, ⟨.polynomial 72, [100, 54, 22], ⟨278, true, (414891/1000000)⟩⟩]
def state41 : List Endpoint := [⟨278, true, (414891/1000000)⟩, ⟨259, true, (230089/500000)⟩, ⟨249, true, (386437/500000)⟩, ⟨124, true, (384637/500000)⟩, ⟨239, true, (49227/100000)⟩, ⟨235, true, (113907/250000)⟩, ⟨14, true, (365291/1000000)⟩, ⟨13, true, (44507/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨278, true, (414891/1000000)⟩, ⟨259, true, (230089/500000)⟩, ⟨249, true, (386437/500000)⟩, ⟨124, true, (384637/500000)⟩, ⟨239, true, (49227/100000)⟩, ⟨235, true, (113907/250000)⟩, ⟨14, true, (365291/1000000)⟩, ⟨13, true, (44507/125000)⟩, ⟨25, true, (195329/500000)⟩, ⟨24, true, (419809/1000000)⟩, ⟨579, true, (17169/125000)⟩, ⟨167, true, (162659/1000000)⟩, ⟨378, true, (22911/100000)⟩, ⟨168, false, (393467/1000000)⟩, ⟨127, false, (19607/50000)⟩, ⟨16, true, (21257/125000)⟩, ⟨689, true, (204499/500000)⟩, ⟨679, true, (118469/1000000)⟩, ⟨678, true, (187863/1000000)⟩, ⟨179, true, (11731/100000)⟩, ⟨169, true, (8087/50000)⟩, ⟨468, true, (176799/1000000)⟩, ⟨148, true, (45957/125000)⟩, ⟨125, true, (134481/250000)⟩, ⟨247, true, (23299/62500)⟩, ⟨245, true, (224873/500000)⟩, ⟨234, true, (52329/200000)⟩, ⟨279, true, (114913/500000)⟩, ⟨127, true, (30349/100000)⟩, ⟨29, true, (155939/1000000)⟩, ⟨157, true, (70717/500000)⟩, ⟨467, true, (5837/31250)⟩, ⟨479, true, (81381/500000)⟩, ⟨268, true, (33507/250000)⟩, ⟨269, true, (213317/1000000)⟩, ⟨469, false, (68963/125000)⟩, ⟨146, false, (531057/1000000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨145, false, (688713368077/2000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨58, false, (50275719211/62500000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 20, 21, 22, 23, 24, 25, 27, 29, 32, 33, 36, 38, 40, 43, 44, 45, 46, 53, 55, 56, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 113, [33, 34, 16], ⟨289, true, (756343/1000000)⟩⟩, ⟨.polynomial 73, [13, 61, 53], ⟨389, true, (41511/100000)⟩⟩, ⟨.polynomial 99, [33, 34, 19], ⟨469, true, (93603/200000)⟩⟩, ⟨.polynomial 75, [33, 57, 14], ⟨156, true, (397093/1000000)⟩⟩, ⟨.polynomial 76, [58, 14, 21], ⟨569, true, (348821/1000000)⟩⟩, ⟨.polynomial 77, [58, 24, 57], ⟨189, true, (30331/100000)⟩⟩, ⟨.polynomial 100, [15, 73, 14, 74, 52], ⟨26, true, (140671/1000000)⟩⟩, ⟨.polynomial 79, [33, 74, 12, 75, 53], ⟨236, true, (24899/200000)⟩⟩]
def state42 : List Endpoint := [⟨236, true, (24899/200000)⟩, ⟨26, true, (140671/1000000)⟩, ⟨189, true, (30331/100000)⟩, ⟨569, true, (348821/1000000)⟩, ⟨156, true, (397093/1000000)⟩, ⟨469, true, (93603/200000)⟩, ⟨389, true, (41511/100000)⟩, ⟨289, true, (756343/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 6, [11, 75, 76, 31, 54], ⟨126, true, (226887/1000000)⟩⟩, ⟨.polynomial 101, [35, 31, 12, 72, 50], ⟨248, true, (40291/200000)⟩⟩, ⟨.polynomial 102, [78, 5, 77, 7, 47], ⟨269, true, (217161/1000000)⟩⟩, ⟨.polynomial 82, [79, 27, 0, 32, 46], ⟨268, true, (27707/200000)⟩⟩, ⟨.polynomial 83, [36, 65, 12, 68, 26], ⟨478, true, (37361/200000)⟩⟩, ⟨.polynomial 84, [37, 32, 40, 69, 27], ⟨479, true, (6641/40000)⟩⟩, ⟨.polynomial 23, [43, 8, 85, 13, 63], ⟨129, true, (17491/125000)⟩⟩, ⟨.polynomial 114, [19, 9, 0, 13, 57], ⟨139, true, (238447/1000000)⟩⟩]
def state43 : List Endpoint := [⟨139, true, (238447/1000000)⟩, ⟨129, true, (17491/125000)⟩, ⟨479, true, (6641/40000)⟩, ⟨478, true, (37361/200000)⟩, ⟨268, true, (27707/200000)⟩, ⟨269, true, (217161/1000000)⟩, ⟨248, true, (40291/200000)⟩, ⟨126, true, (226887/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 103, [19, 86, 38, 9, 6, 31, 59], ⟨46, true, (193343/1000000)⟩⟩, ⟨.polynomial 85, [79, 85, 13, 43, 78, 42, 62], ⟨356, true, (47991/200000)⟩⟩, ⟨.polynomial 104, [79, 20, 38, 44, 2, 86, 63], ⟨369, true, (31791/200000)⟩⟩, ⟨.polynomial 86, [38, 45, 79, 22, 3, 43, 63], ⟨137, true, (10987/50000)⟩⟩, ⟨.polynomial 31, [45, 81, 87, 84, 88, 82, 68], ⟨456, true, (131897/500000)⟩⟩, ⟨.polynomial 31, [46, 82, 88, 85, 89, 83, 58], ⟨123, true, (465419/1000000)⟩⟩, ⟨.polynomial 32, [90, 2, 87, 86, 46, 83, 70], ⟨467, true, (93933/500000)⟩⟩, ⟨.polynomial 118, [48, 42, 80, 51, 24, 79, 67], ⟨157, true, (142313/1000000)⟩⟩]
def state44 : List Endpoint := [⟨157, true, (142313/1000000)⟩, ⟨467, true, (93933/500000)⟩, ⟨123, true, (465419/1000000)⟩, ⟨456, true, (131897/500000)⟩, ⟨137, true, (10987/50000)⟩, ⟨369, true, (31791/200000)⟩, ⟨356, true, (47991/200000)⟩, ⟨46, true, (193343/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 105, [99, 40, 9, 94, 95, 12, 37], ⟨29, true, (20311/125000)⟩⟩, ⟨.polynomial 91, [28, 42, 81, 14, 49, 45, 60], ⟨127, true, (311081/1000000)⟩⟩, ⟨.polynomial 115, [35, 79, 32, 26, 101, 13, 71], ⟨78, true, (60603/250000)⟩⟩, ⟨.polynomial 93, [6, 79, 22, 14, 84, 45, 62], ⟨578, true, (48561/250000)⟩⟩, ⟨.polynomial 106, [53, 45, 95, 14, 96, 38, 65], ⟨279, true, (232967/1000000)⟩⟩, ⟨.polynomial 39, [22, 12, 97], ⟨24, true, (213507/500000)⟩⟩, ⟨.polynomial 45, [8, 75, 94], ⟨234, true, (261729/1000000)⟩⟩, ⟨.polynomial 46, [23, 98, 13], ⟨235, true, (9149/20000)⟩⟩]
def state45 : List Endpoint := [⟨235, true, (9149/20000)⟩, ⟨234, true, (261729/1000000)⟩, ⟨24, true, (213507/500000)⟩, ⟨279, true, (232967/1000000)⟩, ⟨578, true, (48561/250000)⟩, ⟨78, true, (60603/250000)⟩, ⟨127, true, (311081/1000000)⟩, ⟨29, true, (20311/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨235, true, (9149/20000)⟩, ⟨234, true, (261729/1000000)⟩, ⟨24, true, (213507/500000)⟩, ⟨279, true, (232967/1000000)⟩, ⟨578, true, (48561/250000)⟩, ⟨78, true, (60603/250000)⟩, ⟨127, true, (311081/1000000)⟩, ⟨29, true, (20311/125000)⟩, ⟨157, true, (142313/1000000)⟩, ⟨467, true, (93933/500000)⟩, ⟨456, true, (131897/500000)⟩, ⟨369, true, (31791/200000)⟩, ⟨356, true, (47991/200000)⟩, ⟨46, true, (193343/1000000)⟩, ⟨129, true, (17491/125000)⟩, ⟨479, true, (6641/40000)⟩, ⟨478, true, (37361/200000)⟩, ⟨268, true, (27707/200000)⟩, ⟨269, true, (217161/1000000)⟩, ⟨126, true, (226887/1000000)⟩, ⟨236, true, (24899/200000)⟩, ⟨26, true, (140671/1000000)⟩, ⟨189, true, (30331/100000)⟩, ⟨569, true, (348821/1000000)⟩, ⟨469, true, (93603/200000)⟩, ⟨389, true, (41511/100000)⟩, ⟨14, true, (365291/1000000)⟩, ⟨13, true, (44507/125000)⟩, ⟨25, true, (195329/500000)⟩, ⟨378, true, (22911/100000)⟩, ⟨689, true, (204499/500000)⟩, ⟨679, true, (118469/1000000)⟩, ⟨678, true, (187863/1000000)⟩, ⟨247, true, (23299/62500)⟩, ⟨469, false, (68963/125000)⟩, ⟨146, false, (531057/1000000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨145, false, (688713368077/2000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨58, false, (50275719211/62500000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 38, 39, 40, 44, 48, 49, 50, 56, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 47, [67, 66, 10], ⟨245, true, (224897/500000)⟩⟩, ⟨.polynomial 116, [34, 7, 56], ⟨124, true, (155373/200000)⟩⟩, ⟨.polynomial 116, [46, 8, 57], ⟨247, false, (453843/1000000)⟩⟩, ⟨.polynomial 48, [70, 67, 12], ⟨247, true, (186933/500000)⟩⟩, ⟨.polynomial 119, [71, 22, 28], ⟨249, true, (12159/15625)⟩⟩, ⟨.polynomial 108, [70, 11, 13], ⟨125, true, (273197/500000)⟩⟩, ⟨.polynomial 51, [70, 23, 38], ⟨278, true, (209699/500000)⟩⟩, ⟨.polynomial 109, [24, 25, 37], ⟨289, true, (382347/500000)⟩⟩]
def state46 : List Endpoint := [⟨289, true, (382347/500000)⟩, ⟨278, true, (209699/500000)⟩, ⟨125, true, (273197/500000)⟩, ⟨249, true, (12159/15625)⟩, ⟨247, true, (186933/500000)⟩, ⟨247, false, (453843/1000000)⟩, ⟨124, true, (155373/200000)⟩, ⟨245, true, (224897/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 54, [63, 24, 60], ⟨148, true, (74561/200000)⟩⟩, ⟨.polynomial 55, [18, 24, 40], ⟨469, true, (11809/25000)⟩⟩, ⟨.polynomial 96, [1, 45], ⟨468, true, (7171/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [61, 28, 80, 32, 37, 9, 2], ⟨146, true, (56003/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [62, 29, 81, 33, 82, 26, 34], ⟨169, true, (164407/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [62, 17, 18, 84, 83, 67, 35], ⟨179, true, (58657/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [61, 74, 33, 34, 7, 43, 66], ⟨678, true, (192219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 75, 34, 35, 18, 74, 1], ⟨679, true, (23799/200000)⟩⟩]
def state47 : List Endpoint := [⟨679, true, (23799/200000)⟩, ⟨678, true, (192219/1000000)⟩, ⟨179, true, (58657/500000)⟩, ⟨169, true, (164407/1000000)⟩, ⟨146, true, (56003/125000)⟩, ⟨468, true, (7171/40000)⟩, ⟨469, true, (11809/25000)⟩, ⟨148, true, (74561/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [63, 76, 35, 36, 8, 41, 38], ⟨689, true, (103483/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [63, 28, 35, 37, 91, 44, 87], ⟨16, true, (86499/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [63, 28, 84, 85, 20, 46], ⟨26, true, (141921/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [64, 29, 85, 86, 20, 19], ⟨236, true, (62413/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [64, 75, 26, 16, 64], ⟨127, false, (195529/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [65, 76, 27, 17, 22, 84], ⟨347, true, (313473/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [19, 31, 86, 89, 64, 13, 74], ⟨168, false, (192683/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [66, 38, 26, 19, 91, 85, 48], ⟨378, true, (7233/31250)⟩⟩]
def state48 : List Endpoint := [⟨378, true, (7233/31250)⟩, ⟨168, false, (192683/500000)⟩, ⟨347, true, (313473/1000000)⟩, ⟨127, false, (195529/500000)⟩, ⟨236, true, (62413/500000)⟩, ⟨26, true, (141921/1000000)⟩, ⟨16, true, (86499/500000)⟩, ⟨689, true, (103483/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [63, 39, 83, 2, 51, 50, 94], ⟨17, true, (182097/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [64, 40, 84, 3, 85, 13, 12], ⟨167, true, (164541/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [61, 0, 35, 81, 82, 80, 49], ⟨579, true, (137799/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [61, 11, 42, 36, 29, 8, 34], ⟨27, true, (42083/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [62, 12, 43, 37, 23, 46], ⟨279, true, (29149/125000)⟩⟩, ⟨.polynomial 64, [10, 42, 96], ⟨24, true, (53533/125000)⟩⟩, ⟨.polynomial 65, [2, 101, 95], ⟨25, true, (79283/200000)⟩⟩, ⟨.polynomial 66, [104, 13, 91], ⟨13, true, (179499/500000)⟩⟩]
def state49 : List Endpoint := [⟨13, true, (179499/500000)⟩, ⟨25, true, (79283/200000)⟩, ⟨24, true, (53533/125000)⟩, ⟨279, true, (29149/125000)⟩, ⟨27, true, (42083/200000)⟩, ⟨579, true, (137799/1000000)⟩, ⟨167, true, (164541/1000000)⟩, ⟨17, true, (182097/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨13, true, (179499/500000)⟩, ⟨25, true, (79283/200000)⟩, ⟨24, true, (53533/125000)⟩, ⟨279, true, (29149/125000)⟩, ⟨579, true, (137799/1000000)⟩, ⟨167, true, (164541/1000000)⟩, ⟨17, true, (182097/1000000)⟩, ⟨378, true, (7233/31250)⟩, ⟨168, false, (192683/500000)⟩, ⟨127, false, (195529/500000)⟩, ⟨236, true, (62413/500000)⟩, ⟨16, true, (86499/500000)⟩, ⟨689, true, (103483/250000)⟩, ⟨679, true, (23799/200000)⟩, ⟨678, true, (192219/1000000)⟩, ⟨179, true, (58657/500000)⟩, ⟨169, true, (164407/1000000)⟩, ⟨468, true, (7171/40000)⟩, ⟨469, true, (11809/25000)⟩, ⟨148, true, (74561/200000)⟩, ⟨125, true, (273197/500000)⟩, ⟨247, true, (186933/500000)⟩, ⟨245, true, (224897/500000)⟩, ⟨234, true, (261729/1000000)⟩, ⟨127, true, (311081/1000000)⟩, ⟨29, true, (20311/125000)⟩, ⟨157, true, (142313/1000000)⟩, ⟨467, true, (93933/500000)⟩, ⟨369, true, (31791/200000)⟩, ⟨356, true, (47991/200000)⟩, ⟨479, true, (6641/40000)⟩, ⟨268, true, (27707/200000)⟩, ⟨269, true, (217161/1000000)⟩, ⟨469, false, (68963/125000)⟩, ⟨146, false, (531057/1000000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨145, false, (688713368077/2000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 26, 28, 31, 33, 38, 39, 40, 41, 43, 44, 47, 49, 50, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 68, [70, 6, 53], ⟨14, true, (368097/1000000)⟩⟩, ⟨.polynomial 70, [11, 65, 30], ⟨235, true, (457781/1000000)⟩⟩, ⟨.polynomial 111, [12, 34, 30], ⟨239, true, (250471/500000)⟩⟩, ⟨.polynomial 117, [24, 27, 56], ⟨124, true, (777947/1000000)⟩⟩, ⟨.polynomial 112, [69, 36, 22], ⟨249, true, (782521/1000000)⟩⟩, ⟨.polynomial 71, [68, 8, 9], ⟨259, true, (463991/1000000)⟩⟩, ⟨.polynomial 72, [68, 37, 20], ⟨278, true, (211877/500000)⟩⟩, ⟨.polynomial 113, [38, 39, 19], ⟨289, true, (192407/250000)⟩⟩]
def state50 : List Endpoint := [⟨289, true, (192407/250000)⟩, ⟨278, true, (211877/500000)⟩, ⟨259, true, (463991/1000000)⟩, ⟨249, true, (782521/1000000)⟩, ⟨124, true, (777947/1000000)⟩, ⟨239, true, (250471/500000)⟩, ⟨235, true, (457781/1000000)⟩, ⟨14, true, (368097/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 73, [15, 65, 57], ⟨389, true, (26091/62500)⟩⟩, ⟨.polynomial 99, [36, 39, 22], ⟨469, true, (236443/500000)⟩⟩, ⟨.polynomial 75, [36, 61, 15], ⟨156, true, (199927/500000)⟩⟩, ⟨.polynomial 76, [62, 15, 24], ⟨569, true, (174897/500000)⟩⟩, ⟨.polynomial 77, [62, 27, 61], ⟨189, true, (151657/500000)⟩⟩, ⟨.polynomial 100, [15, 77, 14, 78, 57], ⟨26, true, (71569/500000)⟩⟩, ⟨.polynomial 79, [37, 78, 12, 79, 58], ⟨236, true, (31221/250000)⟩⟩, ⟨.polynomial 6, [11, 79, 80, 35, 59], ⟨126, true, (229863/1000000)⟩⟩]
def state51 : List Endpoint := [⟨126, true, (229863/1000000)⟩, ⟨236, true, (31221/250000)⟩, ⟨26, true, (71569/500000)⟩, ⟨189, true, (151657/500000)⟩, ⟨569, true, (174897/500000)⟩, ⟨156, true, (199927/500000)⟩, ⟨469, true, (236443/500000)⟩, ⟨389, true, (26091/62500)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 101, [39, 35, 12, 76, 55], ⟨248, true, (2551/12500)⟩⟩, ⟨.polynomial 102, [82, 5, 81, 7, 52], ⟨269, true, (109357/500000)⟩⟩, ⟨.polynomial 82, [83, 30, 0, 35, 51], ⟨268, true, (70423/500000)⟩⟩, ⟨.polynomial 83, [40, 69, 12, 72, 28], ⟨478, true, (189687/1000000)⟩⟩, ⟨.polynomial 84, [41, 35, 23, 73, 29], ⟨479, true, (167613/1000000)⟩⟩, ⟨.polynomial 23, [46, 8, 89, 13, 68], ⟨129, true, (143761/1000000)⟩⟩, ⟨.polynomial 114, [19, 9, 0, 13, 62], ⟨139, true, (243691/1000000)⟩⟩, ⟨.polynomial 120, [18, 36, 5, 2, 56], ⟨279, true, (117613/500000)⟩⟩]
def state52 : List Endpoint := [⟨279, true, (117613/500000)⟩, ⟨139, true, (243691/1000000)⟩, ⟨129, true, (143761/1000000)⟩, ⟨479, true, (167613/1000000)⟩, ⟨478, true, (189687/1000000)⟩, ⟨268, true, (70423/500000)⟩, ⟨269, true, (109357/500000)⟩, ⟨248, true, (2551/12500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 103, [20, 91, 43, 10, 7, 35, 65], ⟨46, true, (49409/250000)⟩⟩, ⟨.polynomial 85, [84, 90, 14, 48, 83, 47, 68], ⟨356, true, (240841/1000000)⟩⟩, ⟨.polynomial 104, [84, 21, 42, 49, 3, 91, 69], ⟨369, true, (80699/500000)⟩⟩, ⟨.polynomial 86, [42, 50, 84, 23, 4, 48, 69], ⟨137, true, (223231/1000000)⟩⟩, ⟨.polynomial 31, [50, 86, 92, 89, 93, 87, 74], ⟨456, true, (263801/1000000)⟩⟩, ⟨.polynomial 31, [51, 87, 93, 90, 94, 88, 64], ⟨123, true, (58179/125000)⟩⟩, ⟨.polynomial 32, [95, 2, 92, 91, 51, 88, 76], ⟨467, true, (37711/200000)⟩⟩, ⟨.polynomial 118, [53, 46, 85, 55, 25, 84, 73], ⟨157, true, (143541/1000000)⟩⟩]
def state53 : List Endpoint := [⟨157, true, (143541/1000000)⟩, ⟨467, true, (37711/200000)⟩, ⟨123, true, (58179/125000)⟩, ⟨456, true, (263801/1000000)⟩, ⟨137, true, (223231/1000000)⟩, ⟨369, true, (80699/500000)⟩, ⟨356, true, (240841/1000000)⟩, ⟨46, true, (49409/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨157, true, (143541/1000000)⟩, ⟨467, true, (37711/200000)⟩, ⟨123, true, (58179/125000)⟩, ⟨456, true, (263801/1000000)⟩, ⟨369, true, (80699/500000)⟩, ⟨356, true, (240841/1000000)⟩, ⟨46, true, (49409/250000)⟩, ⟨279, true, (117613/500000)⟩, ⟨129, true, (143761/1000000)⟩, ⟨479, true, (167613/1000000)⟩, ⟨478, true, (189687/1000000)⟩, ⟨268, true, (70423/500000)⟩, ⟨269, true, (109357/500000)⟩, ⟨126, true, (229863/1000000)⟩, ⟨236, true, (31221/250000)⟩, ⟨26, true, (71569/500000)⟩, ⟨189, true, (151657/500000)⟩, ⟨569, true, (174897/500000)⟩, ⟨469, true, (236443/500000)⟩, ⟨389, true, (26091/62500)⟩, ⟨124, true, (777947/1000000)⟩, ⟨14, true, (368097/1000000)⟩, ⟨13, true, (179499/500000)⟩, ⟨25, true, (79283/200000)⟩, ⟨378, true, (7233/31250)⟩, ⟨168, false, (192683/500000)⟩, ⟨689, true, (103483/250000)⟩, ⟨679, true, (23799/200000)⟩, ⟨678, true, (192219/1000000)⟩, ⟨179, true, (58657/500000)⟩, ⟨169, true, (164407/1000000)⟩, ⟨247, true, (186933/500000)⟩, ⟨469, false, (68963/125000)⟩, ⟨146, false, (531057/1000000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨145, false, (688713368077/2000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 28, 31, 32, 33, 39, 40, 44, 45, 46, 47, 48, 53, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 105, [71, 26, 8, 66, 67, 11, 25], ⟨29, true, (168577/1000000)⟩⟩, ⟨.polynomial 91, [21, 28, 53, 13, 32, 31, 33], ⟨127, true, (39509/125000)⟩⟩, ⟨.polynomial 93, [5, 50, 19, 12, 55, 30, 34], ⟨578, true, (12321/62500)⟩⟩, ⟨.polynomial 39, [18, 9, 67], ⟨24, true, (216887/500000)⟩⟩, ⟨.polynomial 45, [6, 46, 64], ⟨234, true, (130871/500000)⟩⟩, ⟨.polynomial 46, [19, 68, 10], ⟨235, true, (18349/40000)⟩⟩, ⟨.polynomial 47, [70, 69, 9], ⟨245, true, (449801/1000000)⟩⟩, ⟨.polynomial 116, [38, 5, 59], ⟨124, true, (391469/500000)⟩⟩]
def state54 : List Endpoint := [⟨124, true, (391469/500000)⟩, ⟨245, true, (449801/1000000)⟩, ⟨235, true, (18349/40000)⟩, ⟨234, true, (130871/500000)⟩, ⟨24, true, (216887/500000)⟩, ⟨578, true, (12321/62500)⟩, ⟨127, true, (39509/125000)⟩, ⟨29, true, (168577/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 116, [50, 6, 60], ⟨247, false, (112213/250000)⟩⟩, ⟨.polynomial 48, [73, 70, 10], ⟨247, true, (74911/200000)⟩⟩, ⟨.polynomial 119, [74, 22, 28], ⟨249, true, (3923/5000)⟩⟩, ⟨.polynomial 108, [73, 9, 11], ⟨125, true, (552613/1000000)⟩⟩, ⟨.polynomial 51, [73, 23, 40], ⟨278, true, (85213/200000)⟩⟩, ⟨.polynomial 109, [24, 25, 39], ⟨289, true, (193373/250000)⟩⟩, ⟨.polynomial 54, [66, 24, 63], ⟨148, true, (375687/1000000)⟩⟩, ⟨.polynomial 55, [16, 24, 42], ⟨469, true, (475163/1000000)⟩⟩]
def state55 : List Endpoint := [⟨469, true, (475163/1000000)⟩, ⟨148, true, (375687/1000000)⟩, ⟨289, true, (193373/250000)⟩, ⟨278, true, (85213/200000)⟩, ⟨125, true, (552613/1000000)⟩, ⟨249, true, (3923/5000)⟩, ⟨247, true, (74911/200000)⟩, ⟨247, false, (112213/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 96, [1, 49], ⟨468, true, (180661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [64, 28, 83, 32, 38, 9, 2], ⟨146, true, (45153/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [65, 29, 84, 33, 85, 26, 34], ⟨169, true, (166249/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [64, 76, 32, 33, 6, 43, 68], ⟨678, true, (194753/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [65, 77, 33, 34, 27, 76, 49], ⟨679, true, (119351/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [66, 78, 34, 35, 7, 40, 37], ⟨689, true, (416673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [66, 26, 34, 36, 93, 44, 89], ⟨16, true, (174471/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [66, 26, 86, 87, 19, 46], ⟨26, true, (72047/500000)⟩⟩]
def state56 : List Endpoint := [⟨26, true, (72047/500000)⟩, ⟨16, true, (174471/1000000)⟩, ⟨689, true, (416673/1000000)⟩, ⟨679, true, (119351/1000000)⟩, ⟨678, true, (194753/1000000)⟩, ⟨169, true, (166249/1000000)⟩, ⟨146, true, (45153/100000)⟩, ⟨468, true, (180661/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,3, false⟩, [67, 27, 87, 88, 19, 18], ⟨236, true, (2501/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [67, 77, 23, 15, 67], ⟨127, false, (390369/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [68, 78, 24, 16, 21, 86], ⟨347, true, (157/500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [18, 28, 88, 91, 67, 12, 76], ⟨168, false, (75999/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [69, 12, 40, 92, 93, 87, 47], ⟨368, true, (31923/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [70, 38, 36, 19, 94, 88, 48], ⟨378, true, (232721/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [69, 8, 42, 41, 23, 84, 83], ⟨456, true, (32991/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [68, 40, 87, 4, 53, 52, 98], ⟨17, true, (18361/100000)⟩⟩]
def state57 : List Endpoint := [⟨17, true, (18361/100000)⟩, ⟨456, true, (32991/125000)⟩, ⟨378, true, (232721/1000000)⟩, ⟨368, true, (31923/250000)⟩, ⟨168, false, (75999/200000)⟩, ⟨347, true, (157/500)⟩, ⟨127, false, (390369/1000000)⟩, ⟨236, true, (2501/20000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [69, 41, 88, 5, 89, 14, 13], ⟨167, true, (165757/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [66, 0, 34, 85, 86, 84, 50], ⟨579, true, (13797/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [66, 13, 43, 35, 30, 10, 33], ⟨27, true, (26891/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [67, 14, 44, 36, 24, 47], ⟨279, true, (236181/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [71, 85, 33, 36, 41, 93, 7], ⟨367, true, (120069/1000000)⟩⟩, ⟨.polynomial 64, [13, 43, 101], ⟨24, true, (43473/100000)⟩⟩, ⟨.polynomial 65, [3, 106, 100], ⟨25, true, (50141/125000)⟩⟩, ⟨.polynomial 66, [109, 16, 96], ⟨13, true, (360471/1000000)⟩⟩]
def state58 : List Endpoint := [⟨13, true, (360471/1000000)⟩, ⟨25, true, (50141/125000)⟩, ⟨24, true, (43473/100000)⟩, ⟨367, true, (120069/1000000)⟩, ⟨279, true, (236181/1000000)⟩, ⟨27, true, (26891/125000)⟩, ⟨579, true, (13797/100000)⟩, ⟨167, true, (165757/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨13, true, (360471/1000000)⟩, ⟨25, true, (50141/125000)⟩, ⟨24, true, (43473/100000)⟩, ⟨367, true, (120069/1000000)⟩, ⟨279, true, (236181/1000000)⟩, ⟨579, true, (13797/100000)⟩, ⟨167, true, (165757/1000000)⟩, ⟨17, true, (18361/100000)⟩, ⟨456, true, (32991/125000)⟩, ⟨378, true, (232721/1000000)⟩, ⟨168, false, (75999/200000)⟩, ⟨127, false, (390369/1000000)⟩, ⟨236, true, (2501/20000)⟩, ⟨16, true, (174471/1000000)⟩, ⟨689, true, (416673/1000000)⟩, ⟨679, true, (119351/1000000)⟩, ⟨678, true, (194753/1000000)⟩, ⟨169, true, (166249/1000000)⟩, ⟨468, true, (180661/1000000)⟩, ⟨469, true, (475163/1000000)⟩, ⟨148, true, (375687/1000000)⟩, ⟨125, true, (552613/1000000)⟩, ⟨247, true, (74911/200000)⟩, ⟨234, true, (130871/500000)⟩, ⟨127, true, (39509/125000)⟩, ⟨29, true, (168577/1000000)⟩, ⟨157, true, (143541/1000000)⟩, ⟨467, true, (37711/200000)⟩, ⟨369, true, (80699/500000)⟩, ⟨356, true, (240841/1000000)⟩, ⟨479, true, (167613/1000000)⟩, ⟨268, true, (70423/500000)⟩, ⟨269, true, (109357/500000)⟩, ⟨189, true, (151657/500000)⟩, ⟨179, true, (58657/500000)⟩, ⟨469, false, (68963/125000)⟩, ⟨146, false, (531057/1000000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨145, false, (688713368077/2000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 28, 30, 35, 38, 39, 40, 41, 44, 45, 49, 51, 52, 56, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 68, [72, 7, 55], ⟨14, true, (36961/100000)⟩⟩, ⟨.polynomial 70, [13, 67, 30], ⟨235, true, (458891/1000000)⟩⟩, ⟨.polynomial 111, [14, 34, 30], ⟨239, true, (252581/500000)⟩⟩, ⟨.polynomial 1, [70, 69, 11], ⟨245, true, (56241/125000)⟩⟩, ⟨.polynomial 117, [26, 28, 59], ⟨124, true, (783627/1000000)⟩⟩, ⟨.polynomial 112, [72, 37, 24], ⟨249, true, (786877/1000000)⟩⟩, ⟨.polynomial 71, [71, 10, 11], ⟨259, true, (467151/1000000)⟩⟩, ⟨.polynomial 72, [71, 38, 23], ⟨278, true, (428599/1000000)⟩⟩]
def state59 : List Endpoint := [⟨278, true, (428599/1000000)⟩, ⟨259, true, (467151/1000000)⟩, ⟨249, true, (786877/1000000)⟩, ⟨124, true, (783627/1000000)⟩, ⟨245, true, (56241/125000)⟩, ⟨239, true, (252581/500000)⟩, ⟨235, true, (458891/1000000)⟩, ⟨14, true, (36961/100000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 113, [39, 40, 22], ⟨289, true, (776233/1000000)⟩⟩, ⟨.polynomial 73, [18, 68, 60], ⟨389, true, (418721/1000000)⟩⟩, ⟨.polynomial 99, [37, 40, 25], ⟨469, true, (475519/1000000)⟩⟩, ⟨.polynomial 75, [37, 64, 17], ⟨156, true, (201149/500000)⟩⟩, ⟨.polynomial 76, [65, 17, 27], ⟨569, true, (350321/1000000)⟩⟩, ⟨.polynomial 100, [15, 79, 14, 80, 59], ⟨26, true, (72539/500000)⟩⟩, ⟨.polynomial 79, [37, 80, 12, 81, 60], ⟨236, true, (62539/500000)⟩⟩, ⟨.polynomial 6, [10, 81, 82, 36, 61], ⟨126, true, (28991/125000)⟩⟩]
def state60 : List Endpoint := [⟨126, true, (28991/125000)⟩, ⟨236, true, (62539/500000)⟩, ⟨26, true, (72539/500000)⟩, ⟨569, true, (350321/1000000)⟩, ⟨156, true, (201149/500000)⟩, ⟨469, true, (475519/1000000)⟩, ⟨389, true, (418721/1000000)⟩, ⟨289, true, (776233/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 101, [39, 36, 11, 78, 57], ⟨248, true, (102813/500000)⟩⟩, ⟨.polynomial 102, [84, 4, 83, 6, 54], ⟨269, true, (109777/500000)⟩⟩, ⟨.polynomial 82, [85, 32, 0, 36, 53], ⟨268, true, (142133/1000000)⟩⟩, ⟨.polynomial 83, [41, 71, 11, 74, 30], ⟨478, true, (9567/50000)⟩⟩, ⟨.polynomial 84, [42, 54, 24, 75, 31], ⟨479, true, (42207/250000)⟩⟩, ⟨.polynomial 23, [46, 54, 91, 12, 70], ⟨129, true, (146689/1000000)⟩⟩, ⟨.polynomial 114, [19, 55, 0, 12, 64], ⟨139, true, (246781/1000000)⟩⟩, ⟨.polynomial 120, [17, 38, 5, 2, 58], ⟨279, true, (59353/250000)⟩⟩]
def state61 : List Endpoint := [⟨279, true, (59353/250000)⟩, ⟨139, true, (246781/1000000)⟩, ⟨129, true, (146689/1000000)⟩, ⟨479, true, (42207/250000)⟩, ⟨478, true, (9567/50000)⟩, ⟨268, true, (142133/1000000)⟩, ⟨269, true, (109777/500000)⟩, ⟨248, true, (102813/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 103, [19, 93, 44, 10, 7, 37, 67], ⟨46, true, (40077/200000)⟩⟩, ⟨.polynomial 85, [86, 92, 13, 48, 85, 21, 70], ⟨356, true, (30201/125000)⟩⟩, ⟨.polynomial 104, [86, 20, 43, 49, 3, 93, 71], ⟨369, true, (16277/100000)⟩⟩, ⟨.polynomial 86, [61, 50, 86, 22, 4, 49, 71], ⟨137, true, (56341/250000)⟩⟩, ⟨.polynomial 31, [24, 88, 94, 91, 95, 89, 65], ⟨123, true, (116367/250000)⟩⟩, ⟨.polynomial 32, [96, 1, 93, 92, 51, 89, 77], ⟨467, true, (188981/1000000)⟩⟩, ⟨.polynomial 118, [26, 64, 86, 54, 23, 85, 74], ⟨157, true, (14443/100000)⟩⟩, ⟨.polynomial 105, [105, 45, 9, 100, 101, 12, 41], ⟨29, true, (86331/500000)⟩⟩]
def state62 : List Endpoint := [⟨29, true, (86331/500000)⟩, ⟨157, true, (14443/100000)⟩, ⟨467, true, (188981/1000000)⟩, ⟨123, true, (116367/250000)⟩, ⟨137, true, (56341/250000)⟩, ⟨369, true, (16277/100000)⟩, ⟨356, true, (30201/125000)⟩, ⟨46, true, (40077/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨29, true, (86331/500000)⟩, ⟨157, true, (14443/100000)⟩, ⟨467, true, (188981/1000000)⟩, ⟨123, true, (116367/250000)⟩, ⟨369, true, (16277/100000)⟩, ⟨356, true, (30201/125000)⟩, ⟨46, true, (40077/200000)⟩, ⟨279, true, (59353/250000)⟩, ⟨129, true, (146689/1000000)⟩, ⟨479, true, (42207/250000)⟩, ⟨478, true, (9567/50000)⟩, ⟨268, true, (142133/1000000)⟩, ⟨269, true, (109777/500000)⟩, ⟨126, true, (28991/125000)⟩, ⟨236, true, (62539/500000)⟩, ⟨26, true, (72539/500000)⟩, ⟨569, true, (350321/1000000)⟩, ⟨469, true, (475519/1000000)⟩, ⟨389, true, (418721/1000000)⟩, ⟨124, true, (783627/1000000)⟩, ⟨245, true, (56241/125000)⟩, ⟨14, true, (36961/100000)⟩, ⟨13, true, (360471/1000000)⟩, ⟨25, true, (50141/125000)⟩, ⟨367, true, (120069/1000000)⟩, ⟨456, true, (32991/125000)⟩, ⟨378, true, (232721/1000000)⟩, ⟨689, true, (416673/1000000)⟩, ⟨679, true, (119351/1000000)⟩, ⟨678, true, (194753/1000000)⟩, ⟨169, true, (166249/1000000)⟩, ⟨247, true, (74911/200000)⟩, ⟨189, true, (151657/500000)⟩, ⟨179, true, (58657/500000)⟩, ⟨469, false, (68963/125000)⟩, ⟨146, false, (531057/1000000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨145, false, (688713368077/2000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 27, 28, 31, 32, 33, 35, 40, 41, 46, 47, 48, 49, 54, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 91, [19, 28, 54, 12, 31, 30, 34], ⟨127, true, (1597/5000)⟩⟩, ⟨.polynomial 93, [26, 51, 17, 11, 56, 30, 35], ⟨578, true, (6213/31250)⟩⟩, ⟨.polynomial 39, [17, 8, 68], ⟨24, true, (438463/1000000)⟩⟩, ⟨.polynomial 45, [6, 47, 65], ⟨234, true, (130889/500000)⟩⟩, ⟨.polynomial 121, [18, 67, 28], ⟨237, true, (338147/1000000)⟩⟩, ⟨.polynomial 116, [36, 4, 59], ⟨124, true, (157391/200000)⟩⟩, ⟨.polynomial 116, [50, 5, 60], ⟨247, false, (111381/250000)⟩⟩, ⟨.polynomial 48, [73, 70, 9], ⟨247, true, (374981/1000000)⟩⟩]
def state63 : List Endpoint := [⟨247, true, (374981/1000000)⟩, ⟨247, false, (111381/250000)⟩, ⟨124, true, (157391/200000)⟩, ⟨237, true, (338147/1000000)⟩, ⟨234, true, (130889/500000)⟩, ⟨24, true, (438463/1000000)⟩, ⟨578, true, (6213/31250)⟩, ⟨127, true, (1597/5000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 119, [74, 20, 25], ⟨249, true, (788073/1000000)⟩⟩, ⟨.polynomial 108, [73, 8, 10], ⟨125, true, (55683/100000)⟩⟩, ⟨.polynomial 51, [73, 21, 39], ⟨278, true, (214943/500000)⟩⟩, ⟨.polynomial 109, [22, 23, 38], ⟨289, true, (19459/25000)⟩⟩, ⟨.polynomial 54, [66, 22, 63], ⟨148, true, (18867/50000)⟩⟩, ⟨.polynomial 55, [15, 22, 41], ⟨469, true, (11929/25000)⟩⟩, ⟨.polynomial 96, [1, 49], ⟨468, true, (11341/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [64, 26, 83, 30, 36, 9, 2], ⟨146, true, (453607/1000000)⟩⟩]
def state64 : List Endpoint := [⟨146, true, (453607/1000000)⟩, ⟨468, true, (11341/62500)⟩, ⟨469, true, (11929/25000)⟩, ⟨148, true, (18867/50000)⟩, ⟨289, true, (19459/25000)⟩, ⟨278, true, (214943/500000)⟩, ⟨125, true, (55683/100000)⟩, ⟨249, true, (788073/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [65, 27, 84, 31, 85, 24, 48], ⟨169, true, (524/3125)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [64, 76, 30, 31, 6, 43, 68], ⟨678, true, (49067/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [65, 77, 31, 32, 25, 76, 51], ⟨679, true, (14961/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [66, 78, 32, 33, 7, 37, 51], ⟨689, true, (52283/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [66, 24, 32, 34, 93, 42, 89], ⟨16, true, (175237/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [66, 46, 86, 87, 18, 44], ⟨26, true, (72863/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [66, 76, 21, 14, 66], ⟨127, false, (389943/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [67, 77, 22, 15, 19, 85], ⟨347, true, (314329/1000000)⟩⟩]
def state65 : List Endpoint := [⟨347, true, (314329/1000000)⟩, ⟨127, false, (389943/1000000)⟩, ⟨26, true, (72863/500000)⟩, ⟨16, true, (175237/1000000)⟩, ⟨689, true, (52283/125000)⟩, ⟨679, true, (14961/125000)⟩, ⟨678, true, (49067/250000)⟩, ⟨169, true, (524/3125)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [17, 26, 87, 90, 20, 19], ⟨236, true, (12523/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [18, 27, 88, 91, 67, 12, 76], ⟨168, false, (376403/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [69, 12, 38, 92, 93, 87, 44], ⟨368, true, (127827/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [70, 36, 34, 19, 94, 88, 45], ⟨378, true, (116713/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [69, 8, 40, 39, 48, 84, 83], ⟨456, true, (132321/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [68, 38, 87, 5, 51, 50, 98], ⟨17, true, (18453/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [69, 39, 88, 6, 89, 14, 13], ⟨167, true, (83309/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [66, 0, 33, 85, 86, 84, 47], ⟨579, true, (69031/500000)⟩⟩]
def state66 : List Endpoint := [⟨579, true, (69031/500000)⟩, ⟨167, true, (83309/500000)⟩, ⟨17, true, (18453/100000)⟩, ⟨456, true, (132321/500000)⟩, ⟨378, true, (116713/500000)⟩, ⟨368, true, (127827/1000000)⟩, ⟨168, false, (376403/1000000)⟩, ⟨236, true, (12523/100000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [66, 13, 41, 34, 29, 10, 32], ⟨27, true, (218459/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [67, 14, 42, 35, 24, 45], ⟨279, true, (29769/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [71, 85, 32, 35, 39, 93, 7], ⟨367, true, (24049/200000)⟩⟩, ⟨.polynomial 64, [13, 41, 101], ⟨24, true, (439111/1000000)⟩⟩, ⟨.polynomial 65, [3, 106, 100], ⟨25, true, (404459/1000000)⟩⟩, ⟨.polynomial 66, [109, 16, 96], ⟨13, true, (361237/1000000)⟩⟩, ⟨.polynomial 68, [109, 8, 92], ⟨14, true, (37053/100000)⟩⟩, ⟨.polynomial 122, [14, 102, 4], ⟨237, true, (13539/40000)⟩⟩]
def state67 : List Endpoint := [⟨237, true, (13539/40000)⟩, ⟨14, true, (37053/100000)⟩, ⟨13, true, (361237/1000000)⟩, ⟨25, true, (404459/1000000)⟩, ⟨24, true, (439111/1000000)⟩, ⟨367, true, (24049/200000)⟩, ⟨279, true, (29769/125000)⟩, ⟨27, true, (218459/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨237, true, (13539/40000)⟩, ⟨14, true, (37053/100000)⟩, ⟨13, true, (361237/1000000)⟩, ⟨25, true, (404459/1000000)⟩, ⟨24, true, (439111/1000000)⟩, ⟨367, true, (24049/200000)⟩, ⟨279, true, (29769/125000)⟩, ⟨579, true, (69031/500000)⟩, ⟨167, true, (83309/500000)⟩, ⟨456, true, (132321/500000)⟩, ⟨378, true, (116713/500000)⟩, ⟨168, false, (376403/1000000)⟩, ⟨236, true, (12523/100000)⟩, ⟨127, false, (389943/1000000)⟩, ⟨16, true, (175237/1000000)⟩, ⟨689, true, (52283/125000)⟩, ⟨679, true, (14961/125000)⟩, ⟨678, true, (49067/250000)⟩, ⟨169, true, (524/3125)⟩, ⟨468, true, (11341/62500)⟩, ⟨469, true, (11929/25000)⟩, ⟨148, true, (18867/50000)⟩, ⟨125, true, (55683/100000)⟩, ⟨247, true, (374981/1000000)⟩, ⟨247, false, (111381/250000)⟩, ⟨234, true, (130889/500000)⟩, ⟨127, true, (1597/5000)⟩, ⟨29, true, (86331/500000)⟩, ⟨157, true, (14443/100000)⟩, ⟨467, true, (188981/1000000)⟩, ⟨369, true, (16277/100000)⟩, ⟨479, true, (42207/250000)⟩, ⟨268, true, (142133/1000000)⟩, ⟨269, true, (109777/500000)⟩, ⟨189, true, (151657/500000)⟩, ⟨179, true, (58657/500000)⟩, ⟨469, false, (68963/125000)⟩, ⟨146, false, (531057/1000000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨145, false, (688713368077/2000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14, 15, 17, 19, 20, 21, 22, 23, 25, 26, 27, 30, 32, 33, 36, 39, 40, 41, 42, 44, 49, 51, 52, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 111, [12, 33, 30], ⟨239, true, (253777/500000)⟩⟩, ⟨.polynomial 1, [69, 68, 10], ⟨245, true, (225321/500000)⟩⟩, ⟨.polynomial 117, [25, 28, 58], ⟨124, true, (787381/1000000)⟩⟩, ⟨.polynomial 112, [71, 36, 23], ⟨249, true, (394857/500000)⟩⟩, ⟨.polynomial 71, [70, 10, 11], ⟨259, true, (234607/500000)⟩⟩, ⟨.polynomial 72, [70, 37, 22], ⟨278, true, (431401/1000000)⟩⟩, ⟨.polynomial 113, [38, 39, 21], ⟨289, true, (779951/1000000)⟩⟩, ⟨.polynomial 73, [17, 67, 59], ⟨389, true, (209713/500000)⟩⟩]
def state68 : List Endpoint := [⟨389, true, (209713/500000)⟩, ⟨289, true, (779951/1000000)⟩, ⟨278, true, (431401/1000000)⟩, ⟨259, true, (234607/500000)⟩, ⟨249, true, (394857/500000)⟩, ⟨124, true, (787381/1000000)⟩, ⟨245, true, (225321/500000)⟩, ⟨239, true, (253777/500000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 99, [37, 39, 24], ⟨469, true, (477497/1000000)⟩⟩, ⟨.polynomial 75, [37, 63, 17], ⟨156, true, (25253/62500)⟩⟩, ⟨.polynomial 76, [64, 17, 26], ⟨569, true, (1403/4000)⟩⟩, ⟨.polynomial 100, [15, 78, 14, 79, 58], ⟨26, true, (9151/62500)⟩⟩, ⟨.polynomial 123, [37, 77, 12, 80, 36], ⟨236, true, (62649/500000)⟩⟩, ⟨.polynomial 6, [10, 80, 81, 35, 60], ⟨126, true, (7291/31250)⟩⟩, ⟨.polynomial 101, [39, 35, 11, 77, 56], ⟨248, true, (206581/1000000)⟩⟩, ⟨.polynomial 102, [83, 4, 82, 6, 53], ⟨269, true, (110097/500000)⟩⟩]
def state69 : List Endpoint := [⟨269, true, (110097/500000)⟩, ⟨248, true, (206581/1000000)⟩, ⟨126, true, (7291/31250)⟩, ⟨236, true, (62649/500000)⟩, ⟨26, true, (9151/62500)⟩, ⟨569, true, (1403/4000)⟩, ⟨156, true, (25253/62500)⟩, ⟨469, true, (477497/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 82, [84, 31, 0, 35, 52], ⟨268, true, (8933/62500)⟩⟩, ⟨.polynomial 83, [40, 70, 11, 73, 30], ⟨478, true, (192319/1000000)⟩⟩, ⟨.polynomial 84, [41, 53, 24, 74, 31], ⟨479, true, (169611/1000000)⟩⟩, ⟨.polynomial 23, [46, 53, 90, 12, 69], ⟨129, true, (74287/500000)⟩⟩, ⟨.polynomial 114, [19, 54, 0, 12, 63], ⟨139, true, (248643/1000000)⟩⟩, ⟨.polynomial 120, [17, 37, 5, 2, 57], ⟨279, true, (29877/125000)⟩⟩, ⟨.polynomial 103, [19, 92, 43, 10, 7, 36, 66], ⟨46, true, (101063/500000)⟩⟩, ⟨.polynomial 85, [85, 91, 13, 48, 84, 21, 69], ⟨356, true, (60559/250000)⟩⟩]
def state70 : List Endpoint := [⟨356, true, (60559/250000)⟩, ⟨46, true, (101063/500000)⟩, ⟨279, true, (29877/125000)⟩, ⟨139, true, (248643/1000000)⟩, ⟨129, true, (74287/500000)⟩, ⟨479, true, (169611/1000000)⟩, ⟨478, true, (192319/1000000)⟩, ⟨268, true, (8933/62500)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 104, [85, 20, 42, 49, 3, 92, 70], ⟨369, true, (163723/1000000)⟩⟩, ⟨.polynomial 86, [60, 50, 85, 22, 4, 48, 70], ⟨137, true, (113347/500000)⟩⟩, ⟨.polynomial 31, [24, 87, 93, 90, 94, 88, 64], ⟨123, true, (465657/1000000)⟩⟩, ⟨.polynomial 32, [95, 1, 92, 91, 50, 88, 76], ⟨467, true, (37849/200000)⟩⟩, ⟨.polynomial 118, [26, 63, 85, 54, 23, 84, 73], ⟨157, true, (145103/1000000)⟩⟩, ⟨.polynomial 105, [104, 44, 9, 99, 100, 12, 40], ⟨29, true, (35073/200000)⟩⟩, ⟨.polynomial 91, [27, 46, 86, 14, 53, 48, 66], ⟨127, true, (160951/500000)⟩⟩, ⟨.polynomial 93, [40, 83, 20, 13, 88, 48, 67], ⟨578, true, (199963/1000000)⟩⟩]
def state71 : List Endpoint := [⟨578, true, (199963/1000000)⟩, ⟨127, true, (160951/500000)⟩, ⟨29, true, (35073/200000)⟩, ⟨157, true, (145103/1000000)⟩, ⟨467, true, (37849/200000)⟩, ⟨123, true, (465657/1000000)⟩, ⟨137, true, (113347/500000)⟩, ⟨369, true, (163723/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨578, true, (199963/1000000)⟩, ⟨127, true, (160951/500000)⟩, ⟨29, true, (35073/200000)⟩, ⟨157, true, (145103/1000000)⟩, ⟨467, true, (37849/200000)⟩, ⟨123, true, (465657/1000000)⟩, ⟨369, true, (163723/1000000)⟩, ⟨356, true, (60559/250000)⟩, ⟨46, true, (101063/500000)⟩, ⟨279, true, (29877/125000)⟩, ⟨129, true, (74287/500000)⟩, ⟨479, true, (169611/1000000)⟩, ⟨478, true, (192319/1000000)⟩, ⟨268, true, (8933/62500)⟩, ⟨269, true, (110097/500000)⟩, ⟨126, true, (7291/31250)⟩, ⟨236, true, (62649/500000)⟩, ⟨26, true, (9151/62500)⟩, ⟨569, true, (1403/4000)⟩, ⟨469, true, (477497/1000000)⟩, ⟨389, true, (209713/500000)⟩, ⟨245, true, (225321/500000)⟩, ⟨14, true, (37053/100000)⟩, ⟨13, true, (361237/1000000)⟩, ⟨25, true, (404459/1000000)⟩, ⟨367, true, (24049/200000)⟩, ⟨456, true, (132321/500000)⟩, ⟨378, true, (116713/500000)⟩, ⟨689, true, (52283/125000)⟩, ⟨679, true, (14961/125000)⟩, ⟨678, true, (49067/250000)⟩, ⟨247, true, (374981/1000000)⟩, ⟨189, true, (151657/500000)⟩, ⟨179, true, (58657/500000)⟩, ⟨469, false, (68963/125000)⟩, ⟨146, false, (531057/1000000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨145, false, (688713368077/2000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 30, 33, 34, 35, 37, 41, 42, 47, 48, 49, 55, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 39, [17, 8, 66], ⟨24, true, (220771/500000)⟩⟩, ⟨.polynomial 45, [6, 45, 63], ⟨234, true, (261967/1000000)⟩⟩, ⟨.polynomial 121, [18, 65, 27], ⟨237, true, (338543/1000000)⟩⟩, ⟨.polynomial 124, [24, 47, 41], ⟨125, false, (751639/1000000)⟩⟩, ⟨.polynomial 116, [35, 5, 58], ⟨124, true, (789883/1000000)⟩⟩, ⟨.polynomial 116, [49, 6, 59], ⟨247, false, (221511/500000)⟩⟩, ⟨.polynomial 48, [72, 69, 10], ⟨247, true, (75049/200000)⟩⟩, ⟨.polynomial 119, [73, 21, 26], ⟨249, true, (790691/1000000)⟩⟩]
def state72 : List Endpoint := [⟨249, true, (790691/1000000)⟩, ⟨247, true, (75049/200000)⟩, ⟨247, false, (221511/500000)⟩, ⟨124, true, (789883/1000000)⟩, ⟨125, false, (751639/1000000)⟩, ⟨237, true, (338543/1000000)⟩, ⟨234, true, (261967/1000000)⟩, ⟨24, true, (220771/500000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 108, [72, 9, 11], ⟨125, true, (112001/200000)⟩⟩, ⟨.polynomial 51, [72, 22, 39], ⟨278, true, (108049/250000)⟩⟩, ⟨.polynomial 109, [23, 24, 38], ⟨289, true, (390693/500000)⟩⟩, ⟨.polynomial 54, [65, 23, 62], ⟨148, true, (378319/1000000)⟩⟩, ⟨.polynomial 55, [16, 23, 41], ⟨469, true, (29909/62500)⟩⟩, ⟨.polynomial 96, [1, 48], ⟨468, true, (181927/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 27, 82, 31, 36, 9, 2], ⟨146, true, (5687/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [64, 28, 83, 32, 84, 25, 47], ⟨169, true, (168641/1000000)⟩⟩]
def state73 : List Endpoint := [⟨169, true, (168641/1000000)⟩, ⟨146, true, (5687/12500)⟩, ⟨468, true, (181927/1000000)⟩, ⟨469, true, (29909/62500)⟩, ⟨148, true, (378319/1000000)⟩, ⟨289, true, (390693/500000)⟩, ⟨278, true, (108049/250000)⟩, ⟨125, true, (112001/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [63, 75, 31, 32, 6, 43, 67], ⟨678, true, (49299/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [64, 76, 32, 33, 26, 75, 50], ⟨679, true, (59969/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [65, 77, 33, 34, 7, 38, 50], ⟨689, true, (83849/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [65, 25, 33, 35, 92, 42, 88], ⟨16, true, (175713/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [65, 46, 85, 86, 19, 44], ⟨26, true, (73419/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [66, 47, 86, 87, 16, 12], ⟨126, true, (234297/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [66, 7, 0, 88, 66], ⟨146, false, (530627/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [67, 77, 24, 16, 67], ⟨127, false, (389679/1000000)⟩⟩]
def state74 : List Endpoint := [⟨127, false, (389679/1000000)⟩, ⟨146, false, (530627/1000000)⟩, ⟨126, true, (234297/1000000)⟩, ⟨26, true, (73419/500000)⟩, ⟨16, true, (175713/1000000)⟩, ⟨689, true, (83849/200000)⟩, ⟨679, true, (59969/500000)⟩, ⟨678, true, (49299/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [68, 78, 25, 17, 22, 86], ⟨347, true, (314551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [19, 29, 88, 91, 23, 22], ⟨236, true, (6303/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [20, 30, 89, 92, 68, 14, 77], ⟨168, false, (186861/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [70, 14, 41, 93, 94, 88, 47], ⟨368, true, (63951/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [71, 39, 37, 21, 95, 89, 48], ⟨378, true, (233829/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [70, 10, 43, 42, 50, 85, 84], ⟨456, true, (66347/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [69, 41, 88, 5, 53, 52, 99], ⟨17, true, (185079/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [70, 42, 89, 6, 90, 16, 15], ⟨167, true, (167193/1000000)⟩⟩]
def state75 : List Endpoint := [⟨167, true, (167193/1000000)⟩, ⟨17, true, (185079/1000000)⟩, ⟨456, true, (66347/250000)⟩, ⟨378, true, (233829/1000000)⟩, ⟨368, true, (63951/500000)⟩, ⟨168, false, (186861/500000)⟩, ⟨236, true, (6303/50000)⟩, ⟨347, true, (314551/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 0, 36, 86, 87, 85, 50], ⟨579, true, (69087/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [67, 15, 44, 37, 32, 12, 35], ⟨27, true, (22069/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [68, 16, 45, 38, 26, 48], ⟨279, true, (239587/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [72, 86, 35, 38, 42, 94, 7], ⟨367, true, (120379/1000000)⟩⟩, ⟨.polynomial 64, [15, 44, 102], ⟨24, true, (110491/250000)⟩⟩, ⟨.polynomial 65, [3, 107, 101], ⟨25, true, (40669/100000)⟩⟩, ⟨.polynomial 66, [110, 18, 97], ⟨13, true, (361713/1000000)⟩⟩, ⟨.polynomial 68, [110, 8, 93], ⟨14, true, (371079/1000000)⟩⟩]
def state76 : List Endpoint := [⟨14, true, (371079/1000000)⟩, ⟨13, true, (361713/1000000)⟩, ⟨25, true, (40669/100000)⟩, ⟨24, true, (110491/250000)⟩, ⟨367, true, (120379/1000000)⟩, ⟨279, true, (239587/1000000)⟩, ⟨27, true, (22069/100000)⟩, ⟨579, true, (69087/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨14, true, (371079/1000000)⟩, ⟨13, true, (361713/1000000)⟩, ⟨25, true, (40669/100000)⟩, ⟨24, true, (110491/250000)⟩, ⟨367, true, (120379/1000000)⟩, ⟨279, true, (239587/1000000)⟩, ⟨579, true, (69087/500000)⟩, ⟨167, true, (167193/1000000)⟩, ⟨456, true, (66347/250000)⟩, ⟨378, true, (233829/1000000)⟩, ⟨168, false, (186861/500000)⟩, ⟨236, true, (6303/50000)⟩, ⟨127, false, (389679/1000000)⟩, ⟨146, false, (530627/1000000)⟩, ⟨16, true, (175713/1000000)⟩, ⟨689, true, (83849/200000)⟩, ⟨679, true, (59969/500000)⟩, ⟨678, true, (49299/250000)⟩, ⟨169, true, (168641/1000000)⟩, ⟨468, true, (181927/1000000)⟩, ⟨469, true, (29909/62500)⟩, ⟨148, true, (378319/1000000)⟩, ⟨125, true, (112001/200000)⟩, ⟨247, true, (75049/200000)⟩, ⟨247, false, (221511/500000)⟩, ⟨125, false, (751639/1000000)⟩, ⟨234, true, (261967/1000000)⟩, ⟨127, true, (160951/500000)⟩, ⟨29, true, (35073/200000)⟩, ⟨157, true, (145103/1000000)⟩, ⟨467, true, (37849/200000)⟩, ⟨369, true, (163723/1000000)⟩, ⟨129, true, (74287/500000)⟩, ⟨479, true, (169611/1000000)⟩, ⟨268, true, (8933/62500)⟩, ⟨269, true, (110097/500000)⟩, ⟨189, true, (151657/500000)⟩, ⟨179, true, (58657/500000)⟩, ⟨469, false, (68963/125000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (20921531173/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 20, 21, 22, 23, 24, 26, 27, 28, 31, 33, 34, 36, 38, 41, 42, 43, 44, 46, 50, 51, 53, 54, 72, 73, 74, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 122, [11, 65, 4], ⟨237, true, (339439/1000000)⟩⟩, ⟨.polynomial 111, [12, 36, 32], ⟨239, true, (509977/1000000)⟩⟩, ⟨.polynomial 1, [70, 69, 10], ⟨245, true, (112847/250000)⟩⟩, ⟨.polynomial 117, [26, 30, 59], ⟨124, true, (790147/1000000)⟩⟩, ⟨.polynomial 112, [72, 39, 24], ⟨249, true, (395869/500000)⟩⟩, ⟨.polynomial 71, [71, 10, 11], ⟨259, true, (470761/1000000)⟩⟩, ⟨.polynomial 72, [71, 40, 23], ⟨278, true, (108281/250000)⟩⟩, ⟨.polynomial 113, [41, 42, 22], ⟨289, true, (782367/1000000)⟩⟩]
def state77 : List Endpoint := [⟨289, true, (782367/1000000)⟩, ⟨278, true, (108281/250000)⟩, ⟨259, true, (470761/1000000)⟩, ⟨249, true, (395869/500000)⟩, ⟨124, true, (790147/1000000)⟩, ⟨245, true, (112847/250000)⟩, ⟨239, true, (509977/1000000)⟩, ⟨237, true, (339439/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 73, [17, 68, 60], ⟨389, true, (419829/1000000)⟩⟩, ⟨.polynomial 99, [39, 42, 25], ⟨469, true, (239397/500000)⟩⟩, ⟨.polynomial 75, [39, 64, 17], ⟨156, true, (25331/62500)⟩⟩, ⟨.polynomial 76, [65, 17, 27], ⟨569, true, (43889/125000)⟩⟩, ⟨.polynomial 100, [15, 79, 14, 80, 59], ⟨26, true, (147299/1000000)⟩⟩, ⟨.polynomial 123, [39, 78, 12, 81, 37], ⟨236, true, (15781/125000)⟩⟩, ⟨.polynomial 6, [10, 81, 82, 36, 61], ⟨126, true, (234343/1000000)⟩⟩, ⟨.polynomial 101, [41, 36, 11, 78, 57], ⟨248, true, (51821/250000)⟩⟩]
def state78 : List Endpoint := [⟨248, true, (51821/250000)⟩, ⟨126, true, (234343/1000000)⟩, ⟨236, true, (15781/125000)⟩, ⟨26, true, (147299/1000000)⟩, ⟨569, true, (43889/125000)⟩, ⟨156, true, (25331/62500)⟩, ⟨469, true, (239397/500000)⟩, ⟨389, true, (419829/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 81, [12, 71, 48, 75, 41], ⟨149, true, (4089/31250)⟩⟩, ⟨.polynomial 102, [85, 5, 84, 7, 56], ⟨269, true, (44127/200000)⟩⟩, ⟨.polynomial 82, [86, 33, 0, 37, 56], ⟨268, true, (71713/500000)⟩⟩, ⟨.polynomial 83, [42, 72, 12, 75, 31], ⟨478, true, (192923/1000000)⟩⟩, ⟨.polynomial 84, [43, 57, 25, 76, 32], ⟨479, true, (170147/1000000)⟩⟩, ⟨.polynomial 23, [49, 57, 92, 13, 71], ⟨129, true, (18727/125000)⟩⟩, ⟨.polynomial 114, [20, 58, 0, 13, 65], ⟨139, true, (62539/250000)⟩⟩, ⟨.polynomial 103, [19, 93, 44, 10, 7, 37, 67], ⟨46, true, (203301/1000000)⟩⟩]
def state79 : List Endpoint := [⟨46, true, (203301/1000000)⟩, ⟨139, true, (62539/250000)⟩, ⟨129, true, (18727/125000)⟩, ⟨479, true, (170147/1000000)⟩, ⟨478, true, (192923/1000000)⟩, ⟨268, true, (71713/500000)⟩, ⟨269, true, (44127/200000)⟩, ⟨149, true, (4089/31250)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 85, [86, 92, 13, 50, 85, 21, 70], ⟨356, true, (242787/1000000)⟩⟩, ⟨.polynomial 104, [86, 20, 43, 51, 2, 93, 71], ⟨369, true, (164437/1000000)⟩⟩, ⟨.polynomial 86, [63, 52, 86, 22, 3, 49, 71], ⟨137, true, (227743/1000000)⟩⟩, ⟨.polynomial 31, [24, 88, 94, 91, 95, 89, 66], ⟨123, true, (7279/15625)⟩⟩, ⟨.polynomial 32, [96, 1, 93, 92, 51, 89, 77], ⟨467, true, (189443/1000000)⟩⟩, ⟨.polynomial 89, [94, 12, 45, 25, 11, 85, 42], ⟨279, true, (240199/1000000)⟩⟩, ⟨.polynomial 118, [27, 67, 87, 57, 24, 86, 75], ⟨157, true, (145637/1000000)⟩⟩, ⟨.polynomial 105, [106, 46, 9, 101, 102, 12, 41], ⟨29, true, (177301/1000000)⟩⟩]
def state80 : List Endpoint := [⟨29, true, (177301/1000000)⟩, ⟨157, true, (145637/1000000)⟩, ⟨279, true, (240199/1000000)⟩, ⟨467, true, (189443/1000000)⟩, ⟨123, true, (7279/15625)⟩, ⟨137, true, (227743/1000000)⟩, ⟨369, true, (164437/1000000)⟩, ⟨356, true, (242787/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨29, true, (177301/1000000)⟩, ⟨157, true, (145637/1000000)⟩, ⟨279, true, (240199/1000000)⟩, ⟨467, true, (189443/1000000)⟩, ⟨123, true, (7279/15625)⟩, ⟨369, true, (164437/1000000)⟩, ⟨356, true, (242787/1000000)⟩, ⟨46, true, (203301/1000000)⟩, ⟨129, true, (18727/125000)⟩, ⟨479, true, (170147/1000000)⟩, ⟨478, true, (192923/1000000)⟩, ⟨268, true, (71713/500000)⟩, ⟨269, true, (44127/200000)⟩, ⟨126, true, (234343/1000000)⟩, ⟨236, true, (15781/125000)⟩, ⟨26, true, (147299/1000000)⟩, ⟨569, true, (43889/125000)⟩, ⟨469, true, (239397/500000)⟩, ⟨389, true, (419829/1000000)⟩, ⟨124, true, (790147/1000000)⟩, ⟨245, true, (112847/250000)⟩, ⟨14, true, (371079/1000000)⟩, ⟨13, true, (361713/1000000)⟩, ⟨25, true, (40669/100000)⟩, ⟨367, true, (120379/1000000)⟩, ⟨456, true, (66347/250000)⟩, ⟨378, true, (233829/1000000)⟩, ⟨689, true, (83849/200000)⟩, ⟨679, true, (59969/500000)⟩, ⟨678, true, (49299/250000)⟩, ⟨169, true, (168641/1000000)⟩, ⟨247, true, (75049/200000)⟩, ⟨189, true, (151657/500000)⟩, ⟨179, true, (58657/500000)⟩, ⟨469, false, (68963/125000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨158, false, (691886037307/1000000000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨239, false, (178521/250000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨28, false, (95085105439/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 17, 18, 19, 20, 22, 23, 28, 29, 32, 33, 34, 36, 40, 41, 47, 48, 49, 50, 55, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 91, [19, 28, 52, 12, 31, 30, 34], ⟨127, true, (80917/250000)⟩⟩, ⟨.polynomial 93, [26, 49, 17, 11, 54, 30, 35], ⟨578, true, (50189/250000)⟩⟩, ⟨.polynomial 39, [17, 9, 65], ⟨24, true, (1109/2500)⟩⟩, ⟨.polynomial 45, [7, 45, 62], ⟨234, true, (131083/500000)⟩⟩, ⟨.polynomial 121, [18, 64, 28], ⟨237, true, (339627/1000000)⟩⟩, ⟨.polynomial 125, [47, 68, 18], ⟨146, false, (530581/1000000)⟩⟩, ⟨.polynomial 116, [37, 5, 58], ⟨124, true, (791913/1000000)⟩⟩, ⟨.polynomial 116, [49, 6, 59], ⟨247, false, (55157/125000)⟩⟩]
def state81 : List Endpoint := [⟨247, false, (55157/125000)⟩, ⟨124, true, (791913/1000000)⟩, ⟨146, false, (530581/1000000)⟩, ⟨237, true, (339627/1000000)⟩, ⟨234, true, (131083/500000)⟩, ⟨24, true, (1109/2500)⟩, ⟨578, true, (50189/250000)⟩, ⟨127, true, (80917/250000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 48, [71, 68, 11], ⟨247, true, (375443/1000000)⟩⟩, ⟨.polynomial 119, [72, 21, 26], ⟨249, true, (792429/1000000)⟩⟩, ⟨.polynomial 51, [70, 21, 39], ⟨278, true, (216811/500000)⟩⟩, ⟨.polynomial 109, [22, 23, 38], ⟨289, true, (391653/500000)⟩⟩, ⟨.polynomial 54, [64, 22, 61], ⟨148, true, (378923/1000000)⟩⟩, ⟨.polynomial 55, [16, 22, 41], ⟨469, true, (59941/125000)⟩⟩, ⟨.polynomial 96, [1, 8], ⟨468, true, (182393/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [62, 26, 80, 30, 36, 8, 2], ⟨146, true, (45583/100000)⟩⟩]
def state82 : List Endpoint := [⟨146, true, (45583/100000)⟩, ⟨468, true, (182393/1000000)⟩, ⟨469, true, (59941/125000)⟩, ⟨148, true, (378923/1000000)⟩, ⟨289, true, (391653/500000)⟩, ⟨278, true, (216811/500000)⟩, ⟨249, true, (792429/1000000)⟩, ⟨247, true, (375443/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [63, 27, 81, 31, 82, 24, 48], ⟨169, true, (84637/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [62, 73, 30, 31, 6, 43, 66], ⟨678, true, (98899/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [63, 74, 31, 32, 20, 73, 51], ⟨679, true, (60077/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [64, 75, 32, 33, 7, 37, 51], ⟨689, true, (419881/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [64, 25, 32, 34, 90, 42, 86], ⟨16, true, (7041/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [64, 46, 83, 84, 18, 44], ⟨26, true, (147583/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [64, 74, 21, 13, 64], ⟨127, false, (389481/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [65, 75, 22, 14, 19, 82], ⟨347, true, (314723/1000000)⟩⟩]
def state83 : List Endpoint := [⟨347, true, (314723/1000000)⟩, ⟨127, false, (389481/1000000)⟩, ⟨26, true, (147583/1000000)⟩, ⟨16, true, (7041/40000)⟩, ⟨689, true, (419881/1000000)⟩, ⟨679, true, (60077/500000)⟩, ⟨678, true, (98899/500000)⟩, ⟨169, true, (84637/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [66, 76, 23, 15, 66], ⟨147, false, (158813/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [17, 28, 85, 88, 21, 20], ⟨236, true, (25367/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [18, 29, 86, 89, 68, 1], ⟨146, false, (3311/6250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [19, 30, 87, 90, 4, 79], ⟨167, false, (41141/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [20, 31, 88, 91, 68, 15, 77], ⟨168, false, (37183/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [70, 15, 41, 92, 93, 87, 47], ⟨368, true, (25589/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [71, 39, 32, 21, 94, 88, 48], ⟨378, true, (234077/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [70, 11, 43, 42, 51, 85, 84], ⟨456, true, (26601/100000)⟩⟩]
def state84 : List Endpoint := [⟨456, true, (26601/100000)⟩, ⟨378, true, (234077/1000000)⟩, ⟨368, true, (25589/200000)⟩, ⟨168, false, (37183/100000)⟩, ⟨167, false, (41141/200000)⟩, ⟨146, false, (3311/6250)⟩, ⟨236, true, (25367/200000)⟩, ⟨147, false, (158813/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [69, 41, 87, 8, 54, 53, 98], ⟨17, true, (37087/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [70, 42, 88, 9, 89, 17, 16], ⟨167, true, (167571/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 0, 37, 86, 87, 85, 50], ⟨579, true, (138311/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [69, 16, 44, 38, 32, 13, 35], ⟨27, true, (13891/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [70, 17, 45, 39, 26, 48], ⟨279, true, (77/320)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [73, 86, 35, 38, 43, 93, 7], ⟨367, true, (120489/1000000)⟩⟩, ⟨.polynomial 64, [16, 45, 101], ⟨24, true, (110971/250000)⟩⟩, ⟨.polynomial 65, [3, 106, 100], ⟨25, true, (6379/15625)⟩⟩]
def state85 : List Endpoint := [⟨25, true, (6379/15625)⟩, ⟨24, true, (110971/250000)⟩, ⟨367, true, (120489/1000000)⟩, ⟨279, true, (77/320)⟩, ⟨27, true, (13891/62500)⟩, ⟨579, true, (138311/1000000)⟩, ⟨167, true, (167571/1000000)⟩, ⟨17, true, (37087/200000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨25, true, (6379/15625)⟩, ⟨24, true, (110971/250000)⟩, ⟨367, true, (120489/1000000)⟩, ⟨279, true, (77/320)⟩, ⟨579, true, (138311/1000000)⟩, ⟨167, true, (167571/1000000)⟩, ⟨17, true, (37087/200000)⟩, ⟨456, true, (26601/100000)⟩, ⟨378, true, (234077/1000000)⟩, ⟨368, true, (25589/200000)⟩, ⟨168, false, (37183/100000)⟩, ⟨167, false, (41141/200000)⟩, ⟨236, true, (25367/200000)⟩, ⟨127, false, (389481/1000000)⟩, ⟨16, true, (7041/40000)⟩, ⟨689, true, (419881/1000000)⟩, ⟨679, true, (60077/500000)⟩, ⟨678, true, (98899/500000)⟩, ⟨169, true, (84637/500000)⟩, ⟨468, true, (182393/1000000)⟩, ⟨469, true, (59941/125000)⟩, ⟨148, true, (378923/1000000)⟩, ⟨247, true, (375443/1000000)⟩, ⟨247, false, (55157/125000)⟩, ⟨234, true, (131083/500000)⟩, ⟨127, true, (80917/250000)⟩, ⟨29, true, (177301/1000000)⟩, ⟨157, true, (145637/1000000)⟩, ⟨467, true, (189443/1000000)⟩, ⟨369, true, (164437/1000000)⟩, ⟨479, true, (170147/1000000)⟩, ⟨268, true, (71713/500000)⟩, ⟨269, true, (44127/200000)⟩, ⟨189, true, (151657/500000)⟩, ⟨179, true, (58657/500000)⟩, ⟨469, false, (68963/125000)⟩, ⟨456, false, (349813/1000000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨134, false, (104078468827/125000000000)⟩, ⟨289, false, (54361/62500)⟩, ⟨128, false, (5091962519/6250000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨89, false, (26271865013/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (80833/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 19, 20, 21, 22, 23, 25, 26, 27, 31, 32, 36, 39, 40, 41, 43, 45, 49, 51, 52, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 85, 86, 88, 89, 90, 92, 95, 96, 97, 98, 99, 100, 102, 103, 105, 106, 108, 109, 110] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 66, [61, 14, 51], ⟨13, true, (14481/40000)⟩⟩, ⟨.polynomial 67, [62, 59, 10], ⟨38, true, (62789/200000)⟩⟩, ⟨.polynomial 68, [62, 8, 51], ⟨14, true, (74287/200000)⟩⟩, ⟨.polynomial 122, [15, 58, 5], ⟨237, true, (85081/250000)⟩⟩, ⟨.polynomial 111, [16, 36, 33], ⟨239, true, (511907/1000000)⟩⟩, ⟨.polynomial 1, [62, 61, 12], ⟨245, true, (45201/100000)⟩⟩, ⟨.polynomial 117, [28, 31, 55], ⟨124, true, (792111/1000000)⟩⟩, ⟨.polynomial 112, [64, 39, 27], ⟨249, true, (793163/1000000)⟩⟩]
def state86 : List Endpoint := [⟨249, true, (793163/1000000)⟩, ⟨124, true, (792111/1000000)⟩, ⟨245, true, (45201/100000)⟩, ⟨239, true, (511907/1000000)⟩, ⟨237, true, (85081/250000)⟩, ⟨14, true, (74287/200000)⟩, ⟨38, true, (62789/200000)⟩, ⟨13, true, (14481/40000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 72, [63, 39, 25], ⟨278, true, (27139/62500)⟩⟩, ⟨.polynomial 113, [40, 41, 24], ⟨289, true, (391971/500000)⟩⟩, ⟨.polynomial 73, [18, 60, 56], ⟨389, true, (420077/1000000)⟩⟩, ⟨.polynomial 99, [39, 41, 27], ⟨469, true, (7496/15625)⟩⟩, ⟨.polynomial 75, [39, 60, 17], ⟨156, true, (6347/15625)⟩⟩, ⟨.polynomial 76, [61, 17, 29], ⟨569, true, (70293/200000)⟩⟩, ⟨.polynomial 100, [15, 70, 14, 71, 57], ⟨26, true, (2311/15625)⟩⟩, ⟨.polynomial 123, [39, 70, 11, 72, 38], ⟨236, true, (63491/500000)⟩⟩]
def state87 : List Endpoint := [⟨236, true, (63491/500000)⟩, ⟨26, true, (2311/15625)⟩, ⟨569, true, (70293/200000)⟩, ⟨156, true, (6347/15625)⟩, ⟨469, true, (7496/15625)⟩, ⟨389, true, (420077/1000000)⟩, ⟨289, true, (391971/500000)⟩, ⟨278, true, (27139/62500)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 126, [9, 71, 73, 41, 39], ⟨126, true, (235163/1000000)⟩⟩, ⟨.polynomial 101, [41, 38, 10, 70, 55], ⟨248, true, (25973/125000)⟩⟩, ⟨.polynomial 102, [75, 4, 74, 6, 54], ⟨269, true, (110491/500000)⟩⟩, ⟨.polynomial 82, [76, 34, 0, 38, 54], ⟨268, true, (28767/200000)⟩⟩, ⟨.polynomial 83, [42, 67, 11, 69, 33], ⟨478, true, (193331/1000000)⟩⟩, ⟨.polynomial 84, [43, 55, 24, 70, 34], ⟨479, true, (170541/1000000)⟩⟩, ⟨.polynomial 127, [47, 38, 77, 56, 33], ⟨279, true, (48419/200000)⟩⟩, ⟨.polynomial 23, [49, 56, 82, 13, 68], ⟨129, true, (150689/1000000)⟩⟩]
def state88 : List Endpoint := [⟨129, true, (150689/1000000)⟩, ⟨279, true, (48419/200000)⟩, ⟨479, true, (170541/1000000)⟩, ⟨478, true, (193331/1000000)⟩, ⟨268, true, (28767/200000)⟩, ⟨269, true, (110491/500000)⟩, ⟨248, true, (25973/125000)⟩, ⟨126, true, (235163/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 114, [19, 57, 0, 13, 63], ⟨139, true, (125647/500000)⟩⟩, ⟨.polynomial 103, [18, 83, 46, 10, 7, 39, 65], ⟨46, true, (204103/1000000)⟩⟩, ⟨.polynomial 85, [78, 83, 13, 50, 77, 20, 68], ⟨356, true, (243227/1000000)⟩⟩, ⟨.polynomial 104, [78, 19, 45, 51, 2, 84, 69], ⟨369, true, (164947/1000000)⟩⟩, ⟨.polynomial 86, [62, 52, 78, 21, 3, 50, 69], ⟨137, true, (14283/62500)⟩⟩, ⟨.polynomial 31, [23, 80, 85, 83, 86, 81, 65], ⟨123, true, (466021/1000000)⟩⟩, ⟨.polynomial 32, [87, 1, 85, 84, 52, 81, 74], ⟨467, true, (189591/1000000)⟩⟩, ⟨.polynomial 105, [93, 46, 7, 89, 90, 11, 41], ⟨29, true, (89341/500000)⟩⟩]
def state89 : List Endpoint := [⟨29, true, (89341/500000)⟩, ⟨467, true, (189591/1000000)⟩, ⟨123, true, (466021/1000000)⟩, ⟨137, true, (14283/62500)⟩, ⟨369, true, (164947/1000000)⟩, ⟨356, true, (243227/1000000)⟩, ⟨46, true, (204103/1000000)⟩, ⟨139, true, (125647/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨29, true, (89341/500000)⟩, ⟨467, true, (189591/1000000)⟩, ⟨123, true, (466021/1000000)⟩, ⟨369, true, (164947/1000000)⟩, ⟨356, true, (243227/1000000)⟩, ⟨46, true, (204103/1000000)⟩, ⟨279, true, (48419/200000)⟩, ⟨479, true, (170541/1000000)⟩, ⟨478, true, (193331/1000000)⟩, ⟨268, true, (28767/200000)⟩, ⟨269, true, (110491/500000)⟩, ⟨126, true, (235163/1000000)⟩, ⟨236, true, (63491/500000)⟩, ⟨26, true, (2311/15625)⟩, ⟨469, true, (7496/15625)⟩, ⟨389, true, (420077/1000000)⟩, ⟨124, true, (792111/1000000)⟩, ⟨245, true, (45201/100000)⟩, ⟨14, true, (74287/200000)⟩, ⟨38, true, (62789/200000)⟩, ⟨13, true, (14481/40000)⟩, ⟨25, true, (6379/15625)⟩, ⟨367, true, (120489/1000000)⟩, ⟨456, true, (26601/100000)⟩, ⟨378, true, (234077/1000000)⟩, ⟨689, true, (419881/1000000)⟩, ⟨679, true, (60077/500000)⟩, ⟨678, true, (98899/500000)⟩, ⟨169, true, (84637/500000)⟩, ⟨247, true, (375443/1000000)⟩, ⟨189, true, (151657/500000)⟩, ⟨179, true, (58657/500000)⟩, ⟨469, false, (68963/125000)⟩, ⟨349, false, (19360009431/25000000000)⟩, ⟨249, false, (54361/62500)⟩, ⟨124, false, (53620218641/62500000000)⟩, ⟨245, false, (26790629281/50000000000)⟩, ⟨123, false, (77148028671/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (327117005751/500000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 4, 5, 6, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 25, 26, 29, 30, 31, 32, 34, 39, 40, 47, 48, 49, 50, 54, 65, 66, 67, 69, 73, 74, 75, 76, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 93, 94] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 91, [16, 26, 40, 10, 29, 28, 32], ⟨127, true, (64991/200000)⟩⟩, ⟨.polynomial 39, [14, 6, 48], ⟨24, true, (445007/1000000)⟩⟩, ⟨.polynomial 128, [15, 50, 11], ⟨28, true, (384739/1000000)⟩⟩, ⟨.polynomial 45, [5, 38, 47], ⟨234, true, (262331/1000000)⟩⟩, ⟨.polynomial 46, [16, 50, 8], ⟨235, true, (463209/1000000)⟩⟩, ⟨.polynomial 121, [17, 50, 27], ⟨237, true, (340471/1000000)⟩⟩, ⟨.polynomial 129, [18, 16, 9], ⟨239, true, (512911/1000000)⟩⟩, ⟨.polynomial 116, [36, 6, 47], ⟨124, true, (396699/500000)⟩⟩]
def state90 : List Endpoint := [⟨124, true, (396699/500000)⟩, ⟨239, true, (512911/1000000)⟩, ⟨237, true, (340471/1000000)⟩, ⟨235, true, (463209/1000000)⟩, ⟨234, true, (262331/1000000)⟩, ⟨28, true, (384739/1000000)⟩, ⟨24, true, (445007/1000000)⟩, ⟨127, true, (64991/200000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 116, [43, 7, 48], ⟨247, false, (439969/1000000)⟩⟩, ⟨.polynomial 48, [56, 54, 10], ⟨247, true, (375591/1000000)⟩⟩, ⟨.polynomial 119, [57, 20, 24], ⟨249, true, (396863/500000)⟩⟩, ⟨.polynomial 107, [1, 45, 18], ⟨279, false, (80911/250000)⟩⟩, ⟨.polynomial 51, [57, 21, 39], ⟨278, true, (434633/1000000)⟩⟩, ⟨.polynomial 109, [22, 23, 38], ⟨289, true, (392349/500000)⟩⟩, ⟨.polynomial 54, [54, 22, 52], ⟨148, true, (379331/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [52, 57, 26, 27, 2, 39, 53], ⟨678, true, (24779/125000)⟩⟩]
def state91 : List Endpoint := [⟨678, true, (24779/125000)⟩, ⟨148, true, (379331/1000000)⟩, ⟨289, true, (392349/500000)⟩, ⟨278, true, (434633/1000000)⟩, ⟨279, false, (80911/250000)⟩, ⟨249, true, (396863/500000)⟩, ⟨247, true, (375591/1000000)⟩, ⟨247, false, (439969/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 58, 27, 28, 22, 57, 47], ⟨679, true, (30117/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [53, 40, 63, 64, 15, 38], ⟨26, true, (148099/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [53, 58, 17, 8, 14, 62], ⟨347, true, (157427/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [54, 59, 18, 9, 54], ⟨147, false, (78689/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,3, false⟩, [11, 21, 65, 67, 16, 14], ⟨236, true, (127419/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [54, 28, 62, 2, 41, 39, 70], ⟨17, true, (185683/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [54, 5, 29, 23, 20, 4, 22], ⟨27, true, (2793/12500)⟩⟩]
def state92 : List Endpoint := [⟨27, true, (2793/12500)⟩, ⟨17, true, (185683/1000000)⟩, ⟨236, true, (127419/1000000)⟩, ⟨147, false, (78689/500000)⟩, ⟨347, true, (157427/500000)⟩, ⟨26, true, (148099/1000000)⟩, ⟨679, true, (30117/250000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-384739/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-62789/200000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-14481/40000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-463209/1000000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-512911/1000000),[])]
def factor7 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-466021/1000000),[])]
def factor8 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-392349/500000),[])]
def factor9 : Polynomial := [((54799/100000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor10 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-396863/500000),[])]
def factor11 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-396699/500000),[])]
def factor12 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-420077/1000000),[])]
def factor14 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-379331/1000000),[])]
def factor15 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-151657/500000),[])]
def factor16 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-148099/1000000),[])]
def factor17 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-127419/1000000),[])]
def factor18 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-110491/500000),[])]
def factor20 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-2793/12500),[])]
def factor21 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-340471/1000000),[])]
def factor22 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-185683/1000000),[])]
def factor23 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-157427/500000),[])]
def factor24 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-48419/200000),[])]
def factor25 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((80911/250000),[])]
def factor26 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-24779/125000),[])]
def factor27 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((78689/500000),[])]
def factor30 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-375591/1000000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation39
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (-1,[(0,6,7)]), (1,[(4,6,7)])]
end CoordinateRelation39
def factor39 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (1,[0, 6]), (-1,[0, 8]), (-1,[3, 6]), (-1,[9]), (1,[7]), (1,[3, 8])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state92, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (384739/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((384739/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨38, true, (62789/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((62789/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (14481/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((14481/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (463209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((463209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (512911/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((512911/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (466021/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((466021/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (392349/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((392349/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (45201/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((45201/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (396863/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((396863/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (396699/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((396699/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (420077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((420077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (379331/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((379331/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (151657/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((151657/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, true, (148099/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((148099/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (127419/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((127419/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (110491/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((110491/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (2793/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((2793/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (340471/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((340471/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (185683/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((185683/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (157427/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((157427/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (48419/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((48419/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, false, (80911/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,7,9)) ≤ (((80911/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (24779/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((24779/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, false, (78689/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,7)) ≤ (((78689/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (375591/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((375591/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation39.terms (by
      have hSpread := p.quad_spread (i := 5) (j := 0) (k := 1) (l := 4) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 5) (b := 0)
          (c := 2) (d := 4) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (5,2,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (5,2,7)) (sg := false) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := neg_le_abs (sarea (W 4) (W 6) (W 7)-sarea (W 0) (W 6) (W 7))
      norm_num [CoordinateRelation39.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((388497/1000000),(99253/250000)), ((26233/125000),(109231/500000)), ((408473/500000),(832951/1000000)), ((1293329/2000000),(755351/1000000)), ((80833/125000),(366371/500000)), ((411563/500000),(831641/1000000)), ((78091/200000),(477311/1000000)), ((258081/1000000),(63193/200000)), ((413223/1000000),(517269/1000000)), ((320729/500000),(349671/500000)), ((497281/500000),1), ((269387/1000000),(36751/100000)), ((26233/125000),(226923/1000000)), ((993117/1000000),1)]

def box0 : Box := [((78081/250000),(435519/1000000)), ((42121/250000),(381099/1000000)), ((163967/250000),(211077/250000)), ((1293329/2000000),(815321/1000000)), ((80833/125000),(815321/1000000)), ((741107/1000000),(432151/500000)), ((302753/1000000),(595499/1000000)), ((154397/1000000),(384843/1000000)), ((308303/1000000),(300703/500000)), ((473851/1000000),(756949/1000000)), ((855629/1000000),1), ((228951/1000000),(60439/125000)), ((42121/250000),(380139/1000000)), ((428963/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(78081/250000)⟩, ⟨1,1,true,(42121/250000)⟩, ⟨2,11,true,(228951/1000000)⟩, ⟨3,0,false,(435519/1000000)⟩, ⟨3,2,true,(163967/250000)⟩, ⟨3,5,true,(741107/1000000)⟩, ⟨4,12,true,(42121/250000)⟩, ⟨5,1,false,(381099/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((78081/250000),(435519/1000000)), ((42121/250000),(259131/1000000)), ((707671/1000000),(211077/250000)), ((1293329/2000000),(815321/1000000)), ((80833/125000),(815321/1000000)), ((741107/1000000),(432151/500000)), ((302753/1000000),(595499/1000000)), ((154397/1000000),(384843/1000000)), ((308303/1000000),(300703/500000)), ((473851/1000000),(756949/1000000)), ((476591/500000),1), ((228951/1000000),(60439/125000)), ((42121/250000),(186487/500000)), ((188739/200000),1)]
def cutGroup1 : List Cut := [⟨6,1,false,(331397/1000000)⟩, ⟨6,2,true,(136279/200000)⟩, ⟨7,1,false,(305121/1000000)⟩, ⟨7,2,true,(707671/1000000)⟩, ⟨8,1,false,(259131/1000000)⟩, ⟨8,10,true,(476591/500000)⟩, ⟨8,12,false,(186487/500000)⟩, ⟨8,13,true,(188739/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((78081/250000),(435519/1000000)), ((42121/250000),(259131/1000000)), ((707671/1000000),(83531/100000)), ((1293329/2000000),(793647/1000000)), ((80833/125000),(755351/1000000)), ((79331/100000),(432151/500000)), ((302753/1000000),(595499/1000000)), ((154397/1000000),(384843/1000000)), ((308303/1000000),(300703/500000)), ((473851/1000000),(756949/1000000)), ((476591/500000),1), ((236927/1000000),(475513/1000000)), ((42121/250000),(226923/1000000)), ((119319/125000),1)]
def cutGroup2 : List Cut := [⟨9,3,false,(793647/1000000)⟩, ⟨9,4,false,(755351/1000000)⟩, ⟨10,12,false,(226923/1000000)⟩, ⟨10,13,true,(119319/125000)⟩, ⟨11,5,true,(79331/100000)⟩, ⟨12,2,false,(83531/100000)⟩, ⟨12,11,false,(475513/1000000)⟩, ⟨13,11,true,(236927/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((78081/250000),(435519/1000000)), ((42121/250000),(259131/1000000)), ((707671/1000000),(83531/100000)), ((1293329/2000000),(793647/1000000)), ((80833/125000),(755351/1000000)), ((79331/100000),(831641/1000000)), ((44957/125000),(265779/500000)), ((95541/500000),(384843/1000000)), ((308303/1000000),(300703/500000)), ((473851/1000000),(756949/1000000)), ((476591/500000),1), ((236927/1000000),(36751/100000)), ((5427/31250),(226923/1000000)), ((970367/1000000),1)]
def cutGroup3 : List Cut := [⟨14,11,false,(52203/125000)⟩, ⟨15,5,false,(831641/1000000)⟩, ⟨15,11,false,(36751/100000)⟩, ⟨15,12,true,(5427/31250)⟩, ⟨15,13,true,(970367/1000000)⟩, ⟨16,6,true,(44957/125000)⟩, ⟨17,7,true,(95541/500000)⟩, ⟨18,6,false,(265779/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((78081/250000),(435519/1000000)), ((42121/250000),(259131/1000000)), ((707671/1000000),(83531/100000)), ((1293329/2000000),(793647/1000000)), ((80833/125000),(755351/1000000)), ((79331/100000),(831641/1000000)), ((78091/200000),(265779/500000)), ((95541/500000),(362229/1000000)), ((413223/1000000),(17991/31250)), ((63823/125000),(756949/1000000)), ((476591/500000),1), ((236927/1000000),(36751/100000)), ((5427/31250),(226923/1000000)), ((970367/1000000),1)]
def cutGroup4 : List Cut := [⟨18,7,false,(362229/1000000)⟩, ⟨19,6,true,(78091/200000)⟩, ⟨20,8,true,(160897/500000)⟩, ⟨21,9,true,(63823/125000)⟩, ⟨22,8,true,(22347/62500)⟩, ⟨23,8,false,(595667/1000000)⟩, ⟨24,8,true,(413223/1000000)⟩, ⟨25,8,false,(17991/31250)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((78081/250000),(435519/1000000)), ((42121/250000),(259131/1000000)), ((707671/1000000),(83531/100000)), ((1293329/2000000),(793647/1000000)), ((80833/125000),(755351/1000000)), ((79331/100000),(831641/1000000)), ((78091/200000),(477311/1000000)), ((240153/1000000),(63193/200000)), ((413223/1000000),(573141/1000000)), ((551883/1000000),(361471/500000)), ((476591/500000),1), ((236927/1000000),(36751/100000)), ((5427/31250),(226923/1000000)), ((970367/1000000),1)]
def cutGroup5 : List Cut := [⟨26,9,true,(518007/1000000)⟩, ⟨27,8,false,(573141/1000000)⟩, ⟨28,9,false,(361471/500000)⟩, ⟨29,9,true,(551883/1000000)⟩, ⟨30,7,true,(104571/500000)⟩, ⟨31,7,false,(63193/200000)⟩, ⟨32,6,false,(477311/1000000)⟩, ⟨32,7,true,(240153/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((78081/250000),(421811/1000000)), ((179081/1000000),(259131/1000000)), ((707671/1000000),(832951/1000000)), ((1293329/2000000),(755351/1000000)), ((80833/125000),(755351/1000000)), ((79331/100000),(831641/1000000)), ((78091/200000),(477311/1000000)), ((240153/1000000),(63193/200000)), ((413223/1000000),(517269/1000000)), ((320729/500000),(361471/500000)), ((476591/500000),1), ((236927/1000000),(36751/100000)), ((179081/1000000),(226923/1000000)), ((970367/1000000),1)]
def cutGroup6 : List Cut := [⟨33,9,true,(556329/1000000)⟩, ⟨34,8,false,(517269/1000000)⟩, ⟨34,9,true,(320729/500000)⟩, ⟨35,2,false,(832951/1000000)⟩, ⟨36,0,false,(421811/1000000)⟩, ⟨36,12,true,(179081/1000000)⟩, ⟨37,1,true,(179081/1000000)⟩, ⟨38,3,false,(755351/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((388497/1000000),(99253/250000)), ((26233/125000),(259131/1000000)), ((408473/500000),(832951/1000000)), ((1293329/2000000),(755351/1000000)), ((80833/125000),(755351/1000000)), ((411563/500000),(831641/1000000)), ((78091/200000),(477311/1000000)), ((258081/1000000),(63193/200000)), ((413223/1000000),(517269/1000000)), ((320729/500000),(349671/500000)), ((476591/500000),1), ((269387/1000000),(36751/100000)), ((179081/1000000),(226923/1000000)), ((970367/1000000),1)]
def cutGroup7 : List Cut := [⟨39,7,true,(258081/1000000)⟩, ⟨39,9,false,(349671/500000)⟩, ⟨0,0,true,(388497/1000000)⟩, ⟨1,1,true,(26233/125000)⟩, ⟨2,11,true,(269387/1000000)⟩, ⟨3,0,false,(99253/250000)⟩, ⟨3,2,true,(408473/500000)⟩, ⟨3,5,true,(411563/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨4,12,true,(26233/125000)⟩, ⟨8,1,false,(109231/500000)⟩, ⟨8,10,true,(497281/500000)⟩, ⟨8,13,true,(993117/1000000)⟩, ⟨9,4,false,(366371/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state92, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state92, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor10.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor10 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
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
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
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
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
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
  exact coordinate_false p hbox hs hstate92


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨3,(1293329/2000000),false⟩)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmmpmpppmpmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpppmpmph
