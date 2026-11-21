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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmpmpmpmm

/-! The scalar contradiction of the BC/FS route Rpmmpmpmpmpmmh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpmpmpmmh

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

def splitBox : Box := [((31/251),(111611/250000)), ((31/251),(209961/500000)), ((1844/3125),(220/251)), ((172584089/251000000),(220/251)), ((139669/250000),(220/251)), ((332329/500000),(220/251)), ((155361/500000),(110777/200000)), ((43301/200000),(110287/250000)), ((32331/100000),(83581/125000)), ((62307/125000),(156699/200000)), ((53461/62500),1), ((31/251),(84549/250000)), ((31/251),(435159/1000000)), ((163603/200000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-875155253/5000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-9735593154399/125500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-4967967337/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((3145454246961/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((8056257/196878125))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1955177046777/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-161908242221/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-16617065091/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-28944596835091/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-49543539899121/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((80416344409189/1968781250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-42245522841/250000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((16140689183/502000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((1454343781080283/63001000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb16 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,1) true) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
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
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((9092260260988209/15750250000000000))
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

def seeds : List Endpoint := [⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨149, false, (20948478481/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (1014789529/3937562500)⟩, ⟨139, false, (73186224783061/125500000000000)⟩, ⟨138, false, (27396999339/49023437500)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (161217461/196878125)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (274497/627500)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (54376281/125500000)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨125, false, (25833706541/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (35225091873459/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨25, false, (19570339500079/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (6375058555469/15687500000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (5429036991191/15687500000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (6858648227/63001000000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨349, true, (25482992879127099/63001000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (175527405679/500000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (12949881084351/31375000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (5195734364981/15687500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (15238865583/125000000000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (97281650358671/984390625000000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (8599205057/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((8599205057/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (25504648051/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25504648051/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (2669082459/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((2669082459/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (20948478481/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((20948478481/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (1014789529/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1014789529/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (73186224783061/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((73186224783061/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (27396999339/49023437500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((27396999339/49023437500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (161217461/196878125) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((161217461/196878125))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (274497/627500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((274497/627500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (54376281/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((54376281/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (12757875769/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((12757875769/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (12958485511/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((12958485511/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (25833706541/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((25833706541/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (9092260260988209/15750250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((9092260260988209/15750250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (6377238881503/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((6377238881503/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (35225091873459/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((35225091873459/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (12968445191/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((12968445191/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (19570339500079/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((19570339500079/31375000000000))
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
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (6375058555469/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-6375058555469/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,1,8) true (5429036991191/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 false
              [(1,[11]), (1,[5, 10]), (-1,[5]), (-1,[3, 10])] ((-5429036991191/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6858648227/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6858648227/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (353003/627500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-353003/627500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (25482992879127099/63001000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-25482992879127099/63001000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (265976605757/392187500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-265976605757/392187500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (175527405679/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-175527405679/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (12949881084351/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-12949881084351/31375000000000))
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
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (5195734364981/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-5195734364981/15687500000000))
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
    floor_seed hs (0,5,1) true (15238865583/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-15238865583/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (97281650358671/984390625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-97281650358671/984390625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [[(1,[124, 478]), (-1,[247, 148]), (-1,[248, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 1 4 7 8 9
def clause : Clause := [[(-1,[478, 19]), (-1,[789, 14]), (1,[489, 17]), (-1,[479, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (-1,[257, 89]), (-1,[57, 289]), (1,[27, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 8 9 2 4 1 7
def clause : Clause := [[(-1,[124, 789]), (-1,[147, 289]), (1,[127, 489]), (-1,[247, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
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
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,3,4,1)
def clause : Clause := [[(1,[234]), (1,[124]), (-1,[123]), (-1,[134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [[(-1,[245]), (-1,[259]), (1,[249]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (0,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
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
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨9,2,1,7,8⟩
def clause : Clause := [[(-1,[129, 789]), (1,[279, 189]), (-1,[289, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [[(1,[16, 258]), (-1,[168, 25]), (-1,[68, 125]), (-1,[18, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 1 7 4 5 6 9
def clause : Clause := [[(-1,[456, 179]), (-1,[569, 147]), (1,[469, 157]), (-1,[459, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (2,4,5,1)
def clause : Clause := [[(-1,[245]), (-1,[125]), (1,[124]), (1,[145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨1,2,3,7,9⟩
def clause : Clause := [[(-1,[123, 179]), (1,[127, 139]), (-1,[129, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(1,[178]), (-1,[189]), (1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (-1,[(0,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C112

namespace C113
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 7 8 0 5 1 9
def clause : Clause := [[(-1,[15, 789]), (-1,[159, 78]), (-1,[19, 578]), (1,[59, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.supportPent (6,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 1 8 0 5 6 7
def clause : Clause := [[(-1,[56, 178]), (-1,[567, 18]), (1,[67, 158]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.supportPent (4,8,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(-1,[246, 678]), (-1,[267, 468]), (1,[268, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause]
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
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C59.terms (by
      have h := p.upper_area.1
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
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
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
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
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C106.terms (by
      have h := p.upper_area.2
      norm_num [C106.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    signed_clause hs C112.terms (by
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
      norm_num [C112.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,6,1) false (by decide +kernel) (by decide +kernel),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [26, 42], ⟨678, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [74, 70, 53], ⟨245, true, (58973/200000)⟩⟩, ⟨.polynomial 1, [22, 75, 71], ⟨456, false, (195639/500000)⟩⟩, ⟨.polynomial 2, [96, 82, 94, 88, 29], ⟨36, true, (105093/1000000)⟩⟩, ⟨.polynomial 3, [78, 73, 77, 74, 24], ⟨126, true, (178297/1000000)⟩⟩, ⟨.polynomial 4, [78, 72, 76, 74, 25], ⟨269, true, (156751/1000000)⟩⟩, ⟨.polynomial 5, [99, 66, 97, 68, 40], ⟨358, true, (9321/100000)⟩⟩, ⟨.polynomial 6, [100, 64, 3, 65, 39], ⟨356, true, (18737/100000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (18737/100000)⟩, ⟨358, true, (9321/100000)⟩, ⟨269, true, (156751/1000000)⟩, ⟨126, true, (178297/1000000)⟩, ⟨36, true, (105093/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨245, true, (58973/200000)⟩, ⟨678, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [85, 68, 84, 69, 15], ⟨234, true, (159287/1000000)⟩⟩, ⟨.polynomial 7, [86, 69, 85, 70, 32], ⟨138, true, (67439/500000)⟩⟩, ⟨.polynomial 8, [86, 69, 85, 70, 33], ⟨389, true, (9631/100000)⟩⟩, ⟨.polynomial 9, [2, 59, 85, 71, 21], ⟨248, true, (136529/1000000)⟩⟩, ⟨.polynomial 10, [84, 60, 0, 61, 31], ⟨478, true, (62323/500000)⟩⟩, ⟨.polynomial 11, [85, 60, 84, 62, 32], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 12, [107, 56, 98, 6, 41], ⟨357, true, (80653/500000)⟩⟩, ⟨.polynomial 13, [100, 8, 98, 7, 48], ⟨568, true, (178027/1000000)⟩⟩]
def state1 : List Endpoint := [⟨568, true, (178027/1000000)⟩, ⟨357, true, (80653/500000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨478, true, (62323/500000)⟩, ⟨248, true, (136529/1000000)⟩, ⟨389, true, (9631/100000)⟩, ⟨138, true, (67439/500000)⟩, ⟨234, true, (159287/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [102, 56, 99, 59, 17], ⟨59, true, (30431/250000)⟩⟩, ⟨.polynomial 15, [101, 1, 100, 59, 44], ⟨578, true, (39899/250000)⟩⟩, ⟨.polynomial 16, [112, 65, 99, 92, 48], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 17, [111, 62, 100, 77, 25], ⟨15, true, (2097/15625)⟩⟩, ⟨.polynomial 17, [112, 63, 101, 78, 48], ⟨139, true, (14823/125000)⟩⟩, ⟨.polynomial 18, [103, 64, 102, 65, 49], ⟨189, true, (96577/1000000)⟩⟩, ⟨.polynomial 19, [113, 73, 105, 82, 51], ⟨358, true, (306/3125)⟩⟩, ⟨.polynomial 20, [94, 66, 4, 73, 38], ⟨149, true, (97719/1000000)⟩⟩]
def state2 : List Endpoint := [⟨149, true, (97719/1000000)⟩, ⟨358, true, (306/3125)⟩, ⟨189, true, (96577/1000000)⟩, ⟨139, true, (14823/125000)⟩, ⟨15, true, (2097/15625)⟩, ⟨129, true, (243/2500)⟩, ⟨578, true, (39899/250000)⟩, ⟨59, true, (30431/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 21, [81, 107, 79, 4, 14, 109, 57], ⟨168, true, (13081/100000)⟩⟩, ⟨.polynomial 22, [79, 8, 61, 118, 14, 109, 51], ⟨379, true, (9677/100000)⟩⟩, ⟨.polynomial 23, [13, 107, 62, 116, 12, 108, 28], ⟨17, true, (6117/62500)⟩⟩, ⟨.polynomial 24, [85, 106, 73, 118, 84, 110, 52], ⟨356, true, (191811/1000000)⟩⟩, ⟨.polynomial 25, [85, 99, 67, 19, 7, 101, 47], ⟨369, true, (103119/1000000)⟩⟩, ⟨.polynomial 26, [67, 20, 3, 103, 8, 101, 47], ⟨137, true, (131269/1000000)⟩⟩, ⟨.polynomial 27, [66, 104, 8, 102, 68, 18, 48], ⟨178, true, (7429/62500)⟩⟩, ⟨.polynomial 28, [123, 100, 88, 126, 27, 101, 53], ⟨16, true, (126523/1000000)⟩⟩]
def state3 : List Endpoint := [⟨16, true, (126523/1000000)⟩, ⟨178, true, (7429/62500)⟩, ⟨137, true, (131269/1000000)⟩, ⟨369, true, (103119/1000000)⟩, ⟨356, true, (191811/1000000)⟩, ⟨17, true, (6117/62500)⟩, ⟨379, true, (9677/100000)⟩, ⟨168, true, (13081/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [121, 22, 111, 93, 119, 89, 64], ⟨468, true, (38471/250000)⟩⟩, ⟨.polynomial 30, [118, 23, 112, 91, 116, 90, 65], ⟨568, true, (1463/6250)⟩⟩, ⟨.polynomial 31, [32, 91, 103, 95, 107, 92, 55], ⟨456, true, (3381/15625)⟩⟩, ⟨.polynomial 31, [33, 92, 104, 96, 108, 93, 32], ⟨123, true, (364987/1000000)⟩⟩, ⟨.polynomial 32, [109, 6, 102, 97, 108, 93, 57], ⟨467, true, (1227/8000)⟩⟩, ⟨.polynomial 33, [101, 13, 73, 111, 100, 86, 41], ⟨279, true, (165279/1000000)⟩⟩, ⟨.polynomial 34, [15, 118, 121, 94, 129, 80, 71], ⟨678, true, (5907/62500)⟩⟩, ⟨.polynomial 35, [113, 76, 15, 105, 20, 2, 57], ⟨167, true, (101013/1000000)⟩⟩]
def state4 : List Endpoint := [⟨167, true, (101013/1000000)⟩, ⟨678, true, (5907/62500)⟩, ⟨279, true, (165279/1000000)⟩, ⟨467, true, (1227/8000)⟩, ⟨123, true, (364987/1000000)⟩, ⟨456, true, (3381/15625)⟩, ⟨568, true, (1463/6250)⟩, ⟨468, true, (38471/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨167, true, (101013/1000000)⟩, ⟨678, true, (5907/62500)⟩, ⟨279, true, (165279/1000000)⟩, ⟨467, true, (1227/8000)⟩, ⟨123, true, (364987/1000000)⟩, ⟨456, true, (3381/15625)⟩, ⟨568, true, (1463/6250)⟩, ⟨468, true, (38471/250000)⟩, ⟨16, true, (126523/1000000)⟩, ⟨178, true, (7429/62500)⟩, ⟨369, true, (103119/1000000)⟩, ⟨356, true, (191811/1000000)⟩, ⟨17, true, (6117/62500)⟩, ⟨168, true, (13081/100000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (306/3125)⟩, ⟨189, true, (96577/1000000)⟩, ⟨139, true, (14823/125000)⟩, ⟨15, true, (2097/15625)⟩, ⟨129, true, (243/2500)⟩, ⟨578, true, (39899/250000)⟩, ⟨357, true, (80653/500000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨389, true, (9631/100000)⟩, ⟨138, true, (67439/500000)⟩, ⟨269, true, (156751/1000000)⟩, ⟨126, true, (178297/1000000)⟩, ⟨36, true, (105093/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨149, false, (20948478481/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (1014789529/3937562500)⟩, ⟨139, false, (73186224783061/125500000000000)⟩, ⟨138, false, (27396999339/49023437500)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (161217461/196878125)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (274497/627500)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (54376281/125500000)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨125, false, (25833706541/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (35225091873459/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨25, false, (19570339500079/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (5429036991191/15687500000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨289, true, (175527405679/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (5195734364981/15687500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (97281650358671/984390625000000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 29, 30, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 78, 81, 82, 83, 85, 88, 89, 90, 91, 93, 96, 97, 98, 100, 101, 103, 105, 106, 108, 109, 111, 112, 113, 114, 116, 118, 119, 121, 123, 124, 125, 128, 129, 131, 133, 134, 135, 136, 137] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 36, [14, 81, 19, 7, 85, 13, 48], ⟨689, true, (131007/1000000)⟩⟩, ⟨.polynomial 37, [80, 65, 25, 23, 79, 66, 35], ⟨379, true, (5687/50000)⟩⟩, ⟨.polynomial 38, [103, 66, 85, 92, 96, 82, 32], ⟨27, true, (130991/1000000)⟩⟩, ⟨.polynomial 39, [98, 67, 70, 93, 97, 2, 33], ⟨67, true, (20201/200000)⟩⟩, ⟨.polynomial 40, [92, 68, 75, 84, 90, 20, 36], ⟨127, true, (18313/100000)⟩⟩, ⟨.polynomial 41, [2, 99, 88], ⟨25, true, (316991/1000000)⟩⟩, ⟨.polynomial 42, [33, 2, 81], ⟨37, true, (149549/500000)⟩⟩, ⟨.polynomial 43, [103, 19, 78], ⟨14, true, (8871/31250)⟩⟩]
def state5 : List Endpoint := [⟨14, true, (8871/31250)⟩, ⟨37, true, (149549/500000)⟩, ⟨25, true, (316991/1000000)⟩, ⟨127, true, (18313/100000)⟩, ⟨67, true, (20201/200000)⟩, ⟨27, true, (130991/1000000)⟩, ⟨379, true, (5687/50000)⟩, ⟨689, true, (131007/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 44, [105, 99, 15], ⟨48, true, (84971/250000)⟩⟩, ⟨.polynomial 45, [103, 5, 76], ⟨56, true, (57401/200000)⟩⟩, ⟨.polynomial 46, [104, 65, 30], ⟨78, false, (623899/1000000)⟩⟩, ⟨.polynomial 47, [19, 102, 24], ⟨18, true, (350333/1000000)⟩⟩, ⟨.polynomial 48, [16, 60, 91], ⟨234, true, (4167/25000)⟩⟩, ⟨.polynomial 49, [100, 97, 18], ⟨245, true, (25149/62500)⟩⟩, ⟨.polynomial 50, [0, 61, 49], ⟨259, false, (731831/1000000)⟩⟩, ⟨.polynomial 51, [102, 97, 18], ⟨247, true, (543/1600)⟩⟩]
def state6 : List Endpoint := [⟨247, true, (543/1600)⟩, ⟨259, false, (731831/1000000)⟩, ⟨245, true, (25149/62500)⟩, ⟨234, true, (4167/25000)⟩, ⟨18, true, (350333/1000000)⟩, ⟨78, false, (623899/1000000)⟩, ⟨56, true, (57401/200000)⟩, ⟨48, true, (84971/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 52, [99, 18, 82], ⟨259, true, (351279/1000000)⟩⟩, ⟨.polynomial 53, [43, 98, 30], ⟨128, true, (402107/1000000)⟩⟩, ⟨.polynomial 54, [100, 99, 19], ⟨278, true, (4383/15625)⟩⟩, ⟨.polynomial 55, [100, 44, 18], ⟨289, true, (190379/500000)⟩⟩, ⟨.polynomial 56, [91, 23, 20], ⟨146, true, (86847/250000)⟩⟩, ⟨.polynomial 57, [41, 87, 85], ⟨589, true, (86399/250000)⟩⟩, ⟨.polynomial 58, [10, 11], ⟨17, true, (68337/500000)⟩⟩, ⟨.polynomial 59, [102], ⟨145, false, (321813/1000000)⟩⟩]
def state7 : List Endpoint := [⟨145, false, (321813/1000000)⟩, ⟨17, true, (68337/500000)⟩, ⟨589, true, (86399/250000)⟩, ⟨146, true, (86847/250000)⟩, ⟨289, true, (190379/500000)⟩, ⟨278, true, (4383/15625)⟩, ⟨128, true, (402107/1000000)⟩, ⟨259, true, (351279/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 35, 14, 51, 116, 41, 92], ⟨169, true, (101377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [86, 46, 119, 18, 117, 42, 93], ⟨179, true, (47857/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [86, 102, 34, 53, 17, 104, 96], ⟨468, true, (84043/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [85, 98, 4, 123, 125, 105, 51], ⟨378, true, (98891/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [84, 95, 24, 122, 19, 101, 1], ⟨478, true, (75963/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [85, 96, 25, 123, 122, 35], ⟨578, true, (33971/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [85, 36, 121, 20, 129, 128], ⟨36, true, (26499/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [86, 37, 122, 21, 49, 19], ⟨16, true, (25791/200000)⟩⟩]
def state8 : List Endpoint := [⟨16, true, (25791/200000)⟩, ⟨36, true, (26499/250000)⟩, ⟨578, true, (33971/200000)⟩, ⟨478, true, (75963/500000)⟩, ⟨378, true, (98891/1000000)⟩, ⟨468, true, (84043/500000)⟩, ⟨179, true, (47857/500000)⟩, ⟨169, true, (101377/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,4, true⟩, [87, 38, 123, 22, 94, 73, 110], ⟨346, false, (241183/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [88, 39, 124, 23, 94, 48], ⟨356, false, (232213/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [88, 47, 125, 2, 137, 38, 123], ⟨236, true, (1978/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [85, 111, 61, 0, 16, 7, 44], ⟨678, true, (64157/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [86, 112, 62, 1, 38, 34, 10], ⟨679, true, (55193/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [87, 113, 63, 2, 17, 60, 53], ⟨689, true, (136443/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [87, 43, 122, 125, 140, 32], ⟨26, true, (48007/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [88, 44, 123, 126, 124, 22], ⟨269, true, (33679/200000)⟩⟩]
def state9 : List Endpoint := [⟨269, true, (33679/200000)⟩, ⟨26, true, (48007/500000)⟩, ⟨689, true, (136443/1000000)⟩, ⟨679, true, (55193/500000)⟩, ⟨678, true, (64157/500000)⟩, ⟨236, true, (1978/15625)⟩, ⟨356, false, (232213/500000)⟩, ⟨346, false, (241183/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨269, true, (33679/200000)⟩, ⟨26, true, (48007/500000)⟩, ⟨689, true, (136443/1000000)⟩, ⟨679, true, (55193/500000)⟩, ⟨678, true, (64157/500000)⟩, ⟨236, true, (1978/15625)⟩, ⟨356, false, (232213/500000)⟩, ⟨346, false, (241183/500000)⟩, ⟨36, true, (26499/250000)⟩, ⟨578, true, (33971/200000)⟩, ⟨478, true, (75963/500000)⟩, ⟨468, true, (84043/500000)⟩, ⟨179, true, (47857/500000)⟩, ⟨169, true, (101377/1000000)⟩, ⟨145, false, (321813/1000000)⟩, ⟨589, true, (86399/250000)⟩, ⟨146, true, (86847/250000)⟩, ⟨128, true, (402107/1000000)⟩, ⟨247, true, (543/1600)⟩, ⟨259, false, (731831/1000000)⟩, ⟨245, true, (25149/62500)⟩, ⟨234, true, (4167/25000)⟩, ⟨18, true, (350333/1000000)⟩, ⟨56, true, (57401/200000)⟩, ⟨14, true, (8871/31250)⟩, ⟨25, true, (316991/1000000)⟩, ⟨127, true, (18313/100000)⟩, ⟨379, true, (5687/50000)⟩, ⟨279, true, (165279/1000000)⟩, ⟨467, true, (1227/8000)⟩, ⟨123, true, (364987/1000000)⟩, ⟨456, true, (3381/15625)⟩, ⟨178, true, (7429/62500)⟩, ⟨369, true, (103119/1000000)⟩, ⟨356, true, (191811/1000000)⟩, ⟨168, true, (13081/100000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (306/3125)⟩, ⟨139, true, (14823/125000)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (67439/500000)⟩, ⟨126, true, (178297/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨149, false, (20948478481/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (1014789529/3937562500)⟩, ⟨139, false, (73186224783061/125500000000000)⟩, ⟨138, false, (27396999339/49023437500)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (161217461/196878125)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (274497/627500)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (54376281/125500000)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨125, false, (25833706541/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (35225091873459/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨25, false, (19570339500079/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (97281650358671/984390625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 18, 19, 22, 24, 25, 26, 27, 28, 30, 32, 34, 35, 38, 42, 43, 44, 45, 49, 50, 51, 53, 54, 55, 57, 59, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 125, 127, 128, 129, 131, 132, 134, 136, 137, 138, 140, 143] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [63, 31, 93, 95, 62, 85], ⟨146, false, (574189/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [64, 32, 94, 96, 62, 84], ⟨469, false, (18097/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [65, 33, 95, 97, 62, 16], ⟨156, false, (60771/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 19, 44, 98, 100, 91, 43], ⟨368, true, (97443/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [66, 86, 30, 22, 65, 43], ⟨279, false, (101621/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [67, 87, 31, 23, 26, 94], ⟨347, true, (70069/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [68, 88, 32, 24, 36, 60], ⟨137, false, (405393/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [69, 89, 33, 25, 104, 95, 47], ⟨378, true, (54607/500000)⟩⟩]
def state10 : List Endpoint := [⟨378, true, (54607/500000)⟩, ⟨137, false, (405393/1000000)⟩, ⟨347, true, (70069/250000)⟩, ⟨279, false, (101621/250000)⟩, ⟨368, true, (97443/1000000)⟩, ⟨156, false, (60771/100000)⟩, ⟨469, false, (18097/31250)⟩, ⟨146, false, (574189/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [70, 90, 34, 26, 102, 44], ⟨479, true, (6967/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,9, false⟩, [71, 91, 35, 27, 66, 56], ⟨179, false, (244461/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [66, 12, 10, 100, 114, 32, 109], ⟨16, true, (142439/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [59, 43, 21, 93, 94, 91, 26], ⟨579, true, (124197/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [58, 90, 3, 22, 36, 34, 111], ⟨17, true, (32301/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [59, 91, 4, 23, 109, 30, 52], ⟨127, true, (229221/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [60, 92, 5, 24, 103, 54, 52], ⟨137, true, (4951/25000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [61, 93, 6, 25, 31, 50, 28], ⟨167, true, (139969/1000000)⟩⟩]
def state11 : List Endpoint := [⟨167, true, (139969/1000000)⟩, ⟨137, true, (4951/25000)⟩, ⟨127, true, (229221/1000000)⟩, ⟨17, true, (32301/200000)⟩, ⟨579, true, (124197/1000000)⟩, ⟨16, true, (142439/1000000)⟩, ⟨179, false, (244461/1000000)⟩, ⟨479, true, (6967/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [13, 0, 95, 97, 41, 120, 17], ⟨27, true, (145051/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [61, 95, 5, 26, 51, 13, 50], ⟨367, true, (22343/200000)⟩⟩, ⟨.polynomial 60, [0, 97], ⟨35, true, (142313/200000)⟩⟩, ⟨.polynomial 0, [98, 23], ⟨58, true, (182041/250000)⟩⟩, ⟨.polynomial 61, [111, 4], ⟨124, true, (739819/1000000)⟩⟩, ⟨.polynomial 62, [112, 24], ⟨249, true, (177559/250000)⟩⟩, ⟨.polynomial 63, [23, 124, 117], ⟨24, true, (141007/500000)⟩⟩, ⟨.polynomial 64, [6, 123, 115], ⟨25, true, (331051/1000000)⟩⟩]
def state12 : List Endpoint := [⟨25, true, (331051/1000000)⟩, ⟨24, true, (141007/500000)⟩, ⟨249, true, (177559/250000)⟩, ⟨124, true, (739819/1000000)⟩, ⟨58, true, (182041/250000)⟩, ⟨35, true, (142313/200000)⟩, ⟨367, true, (22343/200000)⟩, ⟨27, true, (145051/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [32, 13, 110], ⟨13, true, (68287/200000)⟩⟩, ⟨.polynomial 66, [126, 12, 107], ⟨14, true, (69501/200000)⟩⟩, ⟨.polynomial 67, [128, 124, 37], ⟨48, true, (177043/500000)⟩⟩, ⟨.polynomial 68, [16, 125, 62], ⟨18, true, (366249/1000000)⟩⟩, ⟨.polynomial 69, [33, 121, 62], ⟨235, true, (411403/1000000)⟩⟩, ⟨.polynomial 70, [34, 70, 115], ⟨123, true, (397889/1000000)⟩⟩, ⟨.polynomial 71, [35, 30, 63], ⟨239, true, (199053/500000)⟩⟩, ⟨.polynomial 72, [123, 17, 112], ⟨125, true, (415221/1000000)⟩⟩]
def state13 : List Endpoint := [⟨125, true, (415221/1000000)⟩, ⟨239, true, (199053/500000)⟩, ⟨123, true, (397889/1000000)⟩, ⟨235, true, (411403/1000000)⟩, ⟨18, true, (366249/1000000)⟩, ⟨48, true, (177043/500000)⟩, ⟨14, true, (69501/200000)⟩, ⟨13, true, (68287/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [124, 60, 20], ⟨259, true, (95619/250000)⟩⟩, ⟨.polynomial 74, [124, 123, 37], ⟨278, true, (157157/500000)⟩⟩, ⟨.polynomial 75, [124, 34, 36], ⟨289, true, (198919/500000)⟩⟩, ⟨.polynomial 76, [29, 62, 26], ⟨349, true, (31593/62500)⟩⟩, ⟨.polynomial 77, [118, 65, 20], ⟨146, true, (48293/125000)⟩⟩, ⟨.polynomial 78, [47, 28, 115], ⟨489, true, (178199/500000)⟩⟩, ⟨.polynomial 79, [119, 117, 22], ⟨156, true, (325969/1000000)⟩⟩, ⟨.polynomial 80, [118, 27, 42], ⟨569, true, (327583/1000000)⟩⟩]
def state14 : List Endpoint := [⟨569, true, (327583/1000000)⟩, ⟨156, true, (325969/1000000)⟩, ⟨489, true, (178199/500000)⟩, ⟨146, true, (48293/125000)⟩, ⟨349, true, (31593/62500)⟩, ⟨289, true, (198919/500000)⟩, ⟨278, true, (157157/500000)⟩, ⟨259, true, (95619/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨569, true, (327583/1000000)⟩, ⟨156, true, (325969/1000000)⟩, ⟨489, true, (178199/500000)⟩, ⟨146, true, (48293/125000)⟩, ⟨349, true, (31593/62500)⟩, ⟨289, true, (198919/500000)⟩, ⟨278, true, (157157/500000)⟩, ⟨259, true, (95619/250000)⟩, ⟨125, true, (415221/1000000)⟩, ⟨239, true, (199053/500000)⟩, ⟨123, true, (397889/1000000)⟩, ⟨235, true, (411403/1000000)⟩, ⟨18, true, (366249/1000000)⟩, ⟨48, true, (177043/500000)⟩, ⟨14, true, (69501/200000)⟩, ⟨13, true, (68287/200000)⟩, ⟨25, true, (331051/1000000)⟩, ⟨24, true, (141007/500000)⟩, ⟨249, true, (177559/250000)⟩, ⟨124, true, (739819/1000000)⟩, ⟨58, true, (182041/250000)⟩, ⟨35, true, (142313/200000)⟩, ⟨367, true, (22343/200000)⟩, ⟨167, true, (139969/1000000)⟩, ⟨137, true, (4951/25000)⟩, ⟨127, true, (229221/1000000)⟩, ⟨579, true, (124197/1000000)⟩, ⟨179, false, (244461/1000000)⟩, ⟨378, true, (54607/500000)⟩, ⟨137, false, (405393/1000000)⟩, ⟨279, false, (101621/250000)⟩, ⟨368, true, (97443/1000000)⟩, ⟨469, false, (18097/31250)⟩, ⟨146, false, (574189/1000000)⟩, ⟨679, true, (55193/500000)⟩, ⟨678, true, (64157/500000)⟩, ⟨236, true, (1978/15625)⟩, ⟨356, false, (232213/500000)⟩, ⟨346, false, (241183/500000)⟩, ⟨468, true, (84043/500000)⟩, ⟨179, true, (47857/500000)⟩, ⟨169, true, (101377/1000000)⟩, ⟨145, false, (321813/1000000)⟩, ⟨247, true, (543/1600)⟩, ⟨259, false, (731831/1000000)⟩, ⟨245, true, (25149/62500)⟩, ⟨56, true, (57401/200000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (306/3125)⟩, ⟨456, false, (195639/500000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨149, false, (20948478481/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (1014789529/3937562500)⟩, ⟨139, false, (73186224783061/125500000000000)⟩, ⟨138, false, (27396999339/49023437500)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (161217461/196878125)⟩, ⟨345, false, (274497/627500)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (54376281/125500000)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨125, false, (25833706541/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (35225091873459/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨25, false, (19570339500079/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (97281650358671/984390625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 30, 32, 33, 35, 36, 38, 39, 43, 44, 45, 46, 47, 51, 52, 53, 54, 58, 59, 60, 63, 76, 77, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133, 135, 137, 138, 139, 140, 142, 143, 144, 145] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 2, [21, 100, 104, 46, 75], ⟨36, true, (107859/1000000)⟩⟩, ⟨.polynomial 81, [18, 98, 17, 99, 70], ⟨26, true, (19753/200000)⟩⟩, ⟨.polynomial 3, [21, 99, 100, 10, 71], ⟨126, true, (93039/500000)⟩⟩, ⟨.polynomial 4, [101, 10, 21, 100, 72], ⟨269, true, (176037/1000000)⟩⟩, ⟨.polynomial 82, [110, 52, 25, 103, 75], ⟨38, true, (99977/1000000)⟩⟩, ⟨.polynomial 7, [15, 98, 104, 99, 63], ⟨234, true, (179071/1000000)⟩⟩, ⟨.polynomial 8, [105, 10, 15, 99, 78], ⟨389, true, (63663/500000)⟩⟩, ⟨.polynomial 83, [101, 38, 100, 98, 45], ⟨138, true, (154931/1000000)⟩⟩]
def state15 : List Endpoint := [⟨138, true, (154931/1000000)⟩, ⟨389, true, (63663/500000)⟩, ⟨234, true, (179071/1000000)⟩, ⟨38, true, (99977/1000000)⟩, ⟨269, true, (176037/1000000)⟩, ⟨126, true, (93039/500000)⟩, ⟨26, true, (19753/200000)⟩, ⟨36, true, (107859/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 84, [2, 10, 26, 101, 68], ⟨248, true, (158599/1000000)⟩⟩, ⟨.polynomial 11, [52, 56, 27, 96, 77], ⟨479, true, (22639/200000)⟩⟩, ⟨.polynomial 16, [115, 57, 111, 29, 88], ⟨129, true, (51721/500000)⟩⟩, ⟨.polynomial 17, [26, 97, 112, 103, 68], ⟨15, true, (28833/200000)⟩⟩, ⟨.polynomial 85, [31, 98, 1, 102, 78], ⟨149, true, (99473/1000000)⟩⟩, ⟨.polynomial 86, [107, 54, 104, 0, 46], ⟨139, true, (2717/20000)⟩⟩, ⟨.polynomial 87, [57, 98, 20, 4, 44], ⟨478, true, (82587/500000)⟩⟩, ⟨.polynomial 19, [10, 104, 35, 108, 92], ⟨358, true, (102281/1000000)⟩⟩]
def state16 : List Endpoint := [⟨358, true, (102281/1000000)⟩, ⟨478, true, (82587/500000)⟩, ⟨139, true, (2717/20000)⟩, ⟨149, true, (99473/1000000)⟩, ⟨15, true, (28833/200000)⟩, ⟨129, true, (51721/500000)⟩, ⟨479, true, (22639/200000)⟩, ⟨248, true, (158599/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 20, [34, 102, 5, 104, 60], ⟨149, true, (517/5000)⟩⟩, ⟨.polynomial 88, [6, 101, 22, 57, 47], ⟨189, true, (3667/31250)⟩⟩, ⟨.polynomial 21, [109, 38, 49, 6, 10, 64, 99], ⟨168, true, (7201/50000)⟩⟩, ⟨.polynomial 89, [113, 119, 22, 14, 110, 32, 93], ⟨346, true, (17879/100000)⟩⟩, ⟨.polynomial 24, [112, 120, 21, 15, 111, 40, 94], ⟨356, true, (101347/500000)⟩⟩, ⟨.polynomial 27, [105, 40, 3, 64, 61, 12, 88], ⟨178, true, (35313/250000)⟩⟩, ⟨.polynomial 90, [3, 38, 122, 30, 34, 119, 87], ⟨16, true, (146283/1000000)⟩⟩, ⟨.polynomial 91, [39, 47, 119, 38, 125, 33, 82], ⟨27, true, (30649/200000)⟩⟩]
def state17 : List Endpoint := [⟨27, true, (30649/200000)⟩, ⟨16, true, (146283/1000000)⟩, ⟨178, true, (35313/250000)⟩, ⟨356, true, (101347/500000)⟩, ⟨346, true, (17879/100000)⟩, ⟨168, true, (7201/50000)⟩, ⟨189, true, (3667/31250)⟩, ⟨149, true, (517/5000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 92, [70, 48, 109, 39, 126, 115, 83], ⟨67, true, (110943/1000000)⟩⟩, ⟨.polynomial 30, [71, 17, 125, 117, 45, 116, 105], ⟨568, true, (997/4000)⟩⟩, ⟨.polynomial 31, [71, 117, 123, 120, 124, 118, 96], ⟨456, true, (46307/200000)⟩⟩, ⟨.polynomial 32, [125, 51, 122, 121, 70, 118, 97], ⟨467, true, (42823/250000)⟩⟩, ⟨.polynomial 93, [11, 64, 17, 8, 46, 119, 96], ⟨369, true, (111393/1000000)⟩⟩, ⟨.polynomial 94, [124, 12, 63, 48, 25, 116, 62], ⟨279, true, (187487/1000000)⟩⟩, ⟨.polynomial 95, [3, 70, 30, 117, 118, 53, 62], ⟨157, true, (113353/1000000)⟩⟩, ⟨.polynomial 96, [137, 5, 42, 131, 47, 62, 112], ⟨268, true, (53451/500000)⟩⟩]
def state18 : List Endpoint := [⟨268, true, (53451/500000)⟩, ⟨157, true, (113353/1000000)⟩, ⟨279, true, (187487/1000000)⟩, ⟨369, true, (111393/1000000)⟩, ⟨467, true, (42823/250000)⟩, ⟨456, true, (46307/200000)⟩, ⟨568, true, (997/4000)⟩, ⟨67, true, (110943/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨268, true, (53451/500000)⟩, ⟨157, true, (113353/1000000)⟩, ⟨279, true, (187487/1000000)⟩, ⟨369, true, (111393/1000000)⟩, ⟨467, true, (42823/250000)⟩, ⟨456, true, (46307/200000)⟩, ⟨568, true, (997/4000)⟩, ⟨67, true, (110943/1000000)⟩, ⟨27, true, (30649/200000)⟩, ⟨16, true, (146283/1000000)⟩, ⟨178, true, (35313/250000)⟩, ⟨356, true, (101347/500000)⟩, ⟨168, true, (7201/50000)⟩, ⟨189, true, (3667/31250)⟩, ⟨149, true, (517/5000)⟩, ⟨358, true, (102281/1000000)⟩, ⟨478, true, (82587/500000)⟩, ⟨139, true, (2717/20000)⟩, ⟨129, true, (51721/500000)⟩, ⟨479, true, (22639/200000)⟩, ⟨248, true, (158599/1000000)⟩, ⟨138, true, (154931/1000000)⟩, ⟨389, true, (63663/500000)⟩, ⟨38, true, (99977/1000000)⟩, ⟨269, true, (176037/1000000)⟩, ⟨126, true, (93039/500000)⟩, ⟨26, true, (19753/200000)⟩, ⟨36, true, (107859/1000000)⟩, ⟨569, true, (327583/1000000)⟩, ⟨123, true, (397889/1000000)⟩, ⟨14, true, (69501/200000)⟩, ⟨249, true, (177559/250000)⟩, ⟨124, true, (739819/1000000)⟩, ⟨58, true, (182041/250000)⟩, ⟨35, true, (142313/200000)⟩, ⟨367, true, (22343/200000)⟩, ⟨167, true, (139969/1000000)⟩, ⟨127, true, (229221/1000000)⟩, ⟨579, true, (124197/1000000)⟩, ⟨179, false, (244461/1000000)⟩, ⟨378, true, (54607/500000)⟩, ⟨137, false, (405393/1000000)⟩, ⟨469, false, (18097/31250)⟩, ⟨146, false, (574189/1000000)⟩, ⟨678, true, (64157/500000)⟩, ⟨236, true, (1978/15625)⟩, ⟨356, false, (232213/500000)⟩, ⟨468, true, (84043/500000)⟩, ⟨179, true, (47857/500000)⟩, ⟨145, false, (321813/1000000)⟩, ⟨245, true, (25149/62500)⟩, ⟨456, false, (195639/500000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨149, false, (20948478481/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (1014789529/3937562500)⟩, ⟨349, false, (161217461/196878125)⟩, ⟨345, false, (274497/627500)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (54376281/125500000)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (35225091873459/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨25, false, (19570339500079/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 42, 46, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 64, 65, 67, 68, 69, 71, 72, 74, 77, 81, 82, 83, 84, 85, 86, 87, 88, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 137, 138] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 36, [14, 0, 18, 47, 31, 12, 66], ⟨689, true, (149149/1000000)⟩⟩, ⟨.polynomial 37, [92, 83, 22, 20, 91, 49, 58], ⟨379, true, (118873/1000000)⟩⟩, ⟨.polynomial 97, [28, 102, 97], ⟨24, true, (56953/200000)⟩⟩, ⟨.polynomial 41, [11, 102, 96], ⟨25, true, (67849/200000)⟩⟩, ⟨.polynomial 42, [31, 11, 39], ⟨37, true, (330517/1000000)⟩⟩, ⟨.polynomial 45, [104, 12, 88], ⟨56, true, (296943/1000000)⟩⟩, ⟨.polynomial 47, [15, 103, 18], ⟨18, true, (383303/1000000)⟩⟩, ⟨.polynomial 48, [36, 73, 98], ⟨234, true, (99791/500000)⟩⟩]
def state19 : List Endpoint := [⟨234, true, (99791/500000)⟩, ⟨18, true, (383303/1000000)⟩, ⟨56, true, (296943/1000000)⟩, ⟨37, true, (330517/1000000)⟩, ⟨25, true, (67849/200000)⟩, ⟨24, true, (56953/200000)⟩, ⟨379, true, (118873/1000000)⟩, ⟨689, true, (149149/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 98, [53, 102, 19], ⟨235, true, (211143/500000)⟩⟩, ⟨.polynomial 99, [54, 34, 97], ⟨123, true, (40567/100000)⟩⟩, ⟨.polynomial 100, [60, 76, 59], ⟨125, false, (198981/250000)⟩⟩, ⟨.polynomial 49, [106, 105, 16], ⟨245, true, (83507/200000)⟩⟩, ⟨.polynomial 50, [0, 77, 70], ⟨259, false, (17917/25000)⟩⟩, ⟨.polynomial 51, [108, 105, 17], ⟨247, true, (89323/250000)⟩⟩, ⟨.polynomial 101, [107, 51, 15], ⟨125, true, (217787/500000)⟩⟩, ⟨.polynomial 52, [108, 17, 53], ⟨259, true, (101171/250000)⟩⟩]
def state20 : List Endpoint := [⟨259, true, (101171/250000)⟩, ⟨125, true, (217787/500000)⟩, ⟨247, true, (89323/250000)⟩, ⟨259, false, (17917/25000)⟩, ⟨245, true, (83507/200000)⟩, ⟨125, false, (198981/250000)⟩, ⟨123, true, (40567/100000)⟩, ⟨235, true, (211143/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 53, [41, 16, 28], ⟨128, true, (437/1000)⟩⟩, ⟨.polynomial 54, [109, 17, 61], ⟨278, true, (41027/125000)⟩⟩, ⟨.polynomial 55, [18, 42, 17], ⟨289, true, (54011/125000)⟩⟩, ⟨.polynomial 102, [60, 17, 58], ⟨139, false, (530981/1000000)⟩⟩, ⟨.polynomial 56, [105, 24, 56], ⟨146, true, (404261/1000000)⟩⟩, ⟨.polynomial 103, [106, 37, 31], ⟨148, true, (199713/500000)⟩⟩, ⟨.polynomial 104, [52, 99], ⟨15, true, (9801/62500)⟩⟩, ⟨.polynomial 105, [28, 69], ⟨345, true, (126421/1000000)⟩⟩]
def state21 : List Endpoint := [⟨345, true, (126421/1000000)⟩, ⟨15, true, (9801/62500)⟩, ⟨148, true, (199713/500000)⟩, ⟨146, true, (404261/1000000)⟩, ⟨139, false, (530981/1000000)⟩, ⟨289, true, (54011/125000)⟩, ⟨278, true, (41027/125000)⟩, ⟨128, true, (437/1000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 106, [0], ⟨135, false, (873579/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [106, 118, 124, 33, 59, 16], ⟨357, true, (169053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [105, 37, 20, 53, 124, 43, 110], ⟨169, true, (26879/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [106, 1, 126, 22, 125, 44, 111], ⟨179, true, (48773/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [102, 111, 35, 127, 61, 34], ⟨578, true, (44721/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [102, 35, 126, 23, 63, 52], ⟨36, true, (10937/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [103, 36, 127, 24, 7, 23], ⟨16, true, (2289/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,4, true⟩, [104, 37, 128, 25, 111, 91, 121], ⟨346, false, (18879/40000)⟩⟩]
def state22 : List Endpoint := [⟨346, false, (18879/40000)⟩, ⟨16, true, (2289/15625)⟩, ⟨36, true, (10937/100000)⟩, ⟨578, true, (44721/250000)⟩, ⟨179, true, (48773/500000)⟩, ⟨169, true, (26879/250000)⟩, ⟨357, true, (169053/1000000)⟩, ⟨135, false, (873579/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [105, 38, 129, 26, 111, 47], ⟨356, false, (4519/10000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [105, 45, 130, 2, 135, 23, 129], ⟨236, true, (131617/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [102, 122, 59, 0, 16, 74, 44], ⟨678, true, (73231/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [103, 123, 60, 1, 37, 33, 7], ⟨679, true, (14529/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [104, 124, 61, 2, 17, 58, 49], ⟨689, true, (164509/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [104, 42, 131, 132, 34, 33], ⟨26, true, (6283/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [105, 43, 132, 133, 70, 23], ⟨126, true, (189357/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [106, 44, 133, 134, 70, 23], ⟨269, true, (89807/500000)⟩⟩]
def state23 : List Endpoint := [⟨269, true, (89807/500000)⟩, ⟨126, true, (189357/1000000)⟩, ⟨26, true, (6283/62500)⟩, ⟨689, true, (164509/1000000)⟩, ⟨679, true, (14529/125000)⟩, ⟨678, true, (73231/500000)⟩, ⟨236, true, (131617/1000000)⟩, ⟨356, false, (4519/10000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨269, true, (89807/500000)⟩, ⟨126, true, (189357/1000000)⟩, ⟨26, true, (6283/62500)⟩, ⟨689, true, (164509/1000000)⟩, ⟨679, true, (14529/125000)⟩, ⟨678, true, (73231/500000)⟩, ⟨236, true, (131617/1000000)⟩, ⟨356, false, (4519/10000)⟩, ⟨346, false, (18879/40000)⟩, ⟨36, true, (10937/100000)⟩, ⟨578, true, (44721/250000)⟩, ⟨179, true, (48773/500000)⟩, ⟨169, true, (26879/250000)⟩, ⟨135, false, (873579/1000000)⟩, ⟨148, true, (199713/500000)⟩, ⟨146, true, (404261/1000000)⟩, ⟨139, false, (530981/1000000)⟩, ⟨128, true, (437/1000)⟩, ⟨247, true, (89323/250000)⟩, ⟨259, false, (17917/25000)⟩, ⟨245, true, (83507/200000)⟩, ⟨125, false, (198981/250000)⟩, ⟨234, true, (99791/500000)⟩, ⟨18, true, (383303/1000000)⟩, ⟨56, true, (296943/1000000)⟩, ⟨25, true, (67849/200000)⟩, ⟨379, true, (118873/1000000)⟩, ⟨268, true, (53451/500000)⟩, ⟨157, true, (113353/1000000)⟩, ⟨279, true, (187487/1000000)⟩, ⟨369, true, (111393/1000000)⟩, ⟨467, true, (42823/250000)⟩, ⟨456, true, (46307/200000)⟩, ⟨356, true, (101347/500000)⟩, ⟨168, true, (7201/50000)⟩, ⟨149, true, (517/5000)⟩, ⟨358, true, (102281/1000000)⟩, ⟨139, true, (2717/20000)⟩, ⟨129, true, (51721/500000)⟩, ⟨248, true, (158599/1000000)⟩, ⟨138, true, (154931/1000000)⟩, ⟨38, true, (99977/1000000)⟩, ⟨569, true, (327583/1000000)⟩, ⟨249, true, (177559/250000)⟩, ⟨124, true, (739819/1000000)⟩, ⟨127, true, (229221/1000000)⟩, ⟨469, false, (18097/31250)⟩, ⟨146, false, (574189/1000000)⟩, ⟨145, false, (321813/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨149, false, (20948478481/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (161217461/196878125)⟩, ⟨345, false, (274497/627500)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (54376281/125500000)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (35225091873459/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨25, false, (19570339500079/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 18, 19, 20, 23, 26, 27, 28, 29, 32, 33, 34, 36, 38, 40, 41, 42, 43, 44, 45, 51, 52, 54, 55, 57, 58, 60, 61, 63, 68, 71, 72, 77, 82, 83, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 142] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [64, 32, 91, 92, 21, 48], ⟨156, false, (14783/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 16, 2, 93, 94, 88, 41], ⟨368, true, (99571/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [65, 84, 47, 20, 65], ⟨127, false, (426203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [66, 85, 48, 21, 65, 41], ⟨279, false, (96009/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [67, 86, 49, 22, 26, 92], ⟨347, true, (297631/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [68, 87, 50, 23, 98, 92, 45], ⟨378, true, (23649/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [69, 88, 51, 24, 45, 20], ⟨478, true, (179649/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [70, 89, 52, 25, 50, 42], ⟨479, true, (117509/1000000)⟩⟩]
def state24 : List Endpoint := [⟨479, true, (117509/1000000)⟩, ⟨478, true, (179649/1000000)⟩, ⟨378, true, (23649/200000)⟩, ⟨347, true, (297631/1000000)⟩, ⟨279, false, (96009/250000)⟩, ⟨127, false, (426203/1000000)⟩, ⟨368, true, (99571/1000000)⟩, ⟨156, false, (14783/25000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [71, 90, 53, 26, 25, 63], ⟨178, false, (319779/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,9, false⟩, [72, 91, 54, 27, 68, 63], ⟨179, false, (46061/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [68, 13, 10, 37, 107, 33, 105], ⟨16, true, (152489/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [67, 3, 37, 6, 96, 26, 23], ⟨167, true, (7173/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [59, 0, 43, 94, 95, 93, 54], ⟨579, true, (65497/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [59, 17, 5, 44, 57, 14, 51], ⟨127, true, (124301/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [67, 93, 6, 7, 102, 54, 51], ⟨137, true, (42713/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [68, 94, 7, 8, 30, 49, 27], ⟨167, true, (154557/1000000)⟩⟩]
def state25 : List Endpoint := [⟨167, true, (154557/1000000)⟩, ⟨137, true, (42713/200000)⟩, ⟨127, true, (124301/500000)⟩, ⟨579, true, (65497/500000)⟩, ⟨167, true, (7173/50000)⟩, ⟨16, true, (152489/1000000)⟩, ⟨179, false, (46061/200000)⟩, ⟨178, false, (319779/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [15, 0, 96, 44, 41, 113, 18], ⟨27, true, (31761/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [68, 96, 4, 27, 50, 15, 47], ⟨367, true, (58361/500000)⟩⟩, ⟨.polynomial 60, [0, 98], ⟨35, true, (179143/250000)⟩⟩, ⟨.polynomial 0, [99, 24], ⟨58, true, (93289/125000)⟩⟩, ⟨.polynomial 61, [109, 4], ⟨124, true, (754407/1000000)⟩⟩, ⟨.polynomial 62, [110, 25], ⟨249, true, (358041/500000)⟩⟩, ⟨.polynomial 64, [5, 118, 112], ⟨25, true, (68961/200000)⟩⟩, ⟨.polynomial 65, [32, 12, 108], ⟨13, true, (354859/1000000)⟩⟩]
def state26 : List Endpoint := [⟨13, true, (354859/1000000)⟩, ⟨25, true, (68961/200000)⟩, ⟨249, true, (358041/500000)⟩, ⟨124, true, (754407/1000000)⟩, ⟨58, true, (93289/125000)⟩, ⟨35, true, (179143/250000)⟩, ⟨367, true, (58361/500000)⟩, ⟨27, true, (31761/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 68, [13, 118, 58], ⟨18, true, (389509/1000000)⟩⟩, ⟨.polynomial 69, [31, 116, 58], ⟨235, true, (427311/1000000)⟩⟩, ⟨.polynomial 70, [32, 27, 111], ⟨123, true, (206987/500000)⟩⟩, ⟨.polynomial 71, [33, 27, 57], ⟨239, true, (13207/31250)⟩⟩, ⟨.polynomial 72, [118, 14, 56], ⟨125, true, (90991/200000)⟩⟩, ⟨.polynomial 73, [119, 58, 16], ⟨259, true, (411481/1000000)⟩⟩, ⟨.polynomial 74, [119, 57, 35], ⟨278, true, (86591/250000)⟩⟩, ⟨.polynomial 75, [58, 31, 34], ⟨289, true, (18041/40000)⟩⟩]
def state27 : List Endpoint := [⟨289, true, (18041/40000)⟩, ⟨278, true, (86591/250000)⟩, ⟨259, true, (411481/1000000)⟩, ⟨125, true, (90991/200000)⟩, ⟨239, true, (13207/31250)⟩, ⟨123, true, (206987/500000)⟩, ⟨235, true, (427311/1000000)⟩, ⟨18, true, (389509/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 76, [27, 58, 24], ⟨349, true, (534013/1000000)⟩⟩, ⟨.polynomial 78, [26, 25, 112], ⟨489, true, (195079/500000)⟩⟩, ⟨.polynomial 79, [62, 114, 18], ⟨156, true, (36091/100000)⟩⟩, ⟨.polynomial 80, [115, 22, 39], ⟨569, true, (170113/500000)⟩⟩, ⟨.polynomial 2, [17, 130, 77, 60, 106], ⟨36, true, (54951/500000)⟩⟩, ⟨.polynomial 3, [16, 128, 129, 8, 101], ⟨126, true, (194829/1000000)⟩⟩, ⟨.polynomial 4, [130, 8, 16, 129, 102], ⟨269, true, (181651/1000000)⟩⟩, ⟨.polynomial 82, [137, 75, 20, 132, 105], ⟨38, true, (50567/500000)⟩⟩]
def state28 : List Endpoint := [⟨38, true, (50567/500000)⟩, ⟨269, true, (181651/1000000)⟩, ⟨126, true, (194829/1000000)⟩, ⟨36, true, (54951/500000)⟩, ⟨569, true, (170113/500000)⟩, ⟨156, true, (36091/100000)⟩, ⟨489, true, (195079/500000)⟩, ⟨349, true, (534013/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨38, true, (50567/500000)⟩, ⟨269, true, (181651/1000000)⟩, ⟨126, true, (194829/1000000)⟩, ⟨36, true, (54951/500000)⟩, ⟨569, true, (170113/500000)⟩, ⟨156, true, (36091/100000)⟩, ⟨489, true, (195079/500000)⟩, ⟨349, true, (534013/1000000)⟩, ⟨289, true, (18041/40000)⟩, ⟨278, true, (86591/250000)⟩, ⟨125, true, (90991/200000)⟩, ⟨239, true, (13207/31250)⟩, ⟨123, true, (206987/500000)⟩, ⟨235, true, (427311/1000000)⟩, ⟨18, true, (389509/1000000)⟩, ⟨13, true, (354859/1000000)⟩, ⟨25, true, (68961/200000)⟩, ⟨249, true, (358041/500000)⟩, ⟨124, true, (754407/1000000)⟩, ⟨58, true, (93289/125000)⟩, ⟨35, true, (179143/250000)⟩, ⟨367, true, (58361/500000)⟩, ⟨167, true, (154557/1000000)⟩, ⟨137, true, (42713/200000)⟩, ⟨127, true, (124301/500000)⟩, ⟨579, true, (65497/500000)⟩, ⟨179, false, (46061/200000)⟩, ⟨178, false, (319779/1000000)⟩, ⟨378, true, (23649/200000)⟩, ⟨279, false, (96009/250000)⟩, ⟨127, false, (426203/1000000)⟩, ⟨368, true, (99571/1000000)⟩, ⟨689, true, (164509/1000000)⟩, ⟨679, true, (14529/125000)⟩, ⟨678, true, (73231/500000)⟩, ⟨236, true, (131617/1000000)⟩, ⟨356, false, (4519/10000)⟩, ⟨346, false, (18879/40000)⟩, ⟨179, true, (48773/500000)⟩, ⟨169, true, (26879/250000)⟩, ⟨135, false, (873579/1000000)⟩, ⟨139, false, (530981/1000000)⟩, ⟨247, true, (89323/250000)⟩, ⟨259, false, (17917/25000)⟩, ⟨245, true, (83507/200000)⟩, ⟨234, true, (99791/500000)⟩, ⟨56, true, (296943/1000000)⟩, ⟨279, true, (187487/1000000)⟩, ⟨149, true, (517/5000)⟩, ⟨469, false, (18097/31250)⟩, ⟨146, false, (574189/1000000)⟩, ⟨145, false, (321813/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨149, false, (20948478481/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (161217461/196878125)⟩, ⟨345, false, (274497/627500)⟩, ⟨129, false, (54376281/125500000)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (35225091873459/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨25, false, (19570339500079/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 30, 31, 34, 36, 37, 38, 43, 44, 45, 46, 47, 48, 51, 52, 53, 56, 58, 59, 60, 62, 64, 69, 75, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 8, [95, 7, 11, 89, 69], ⟨389, true, (337/2500)⟩⟩, ⟨.polynomial 83, [91, 32, 90, 88, 38], ⟨138, true, (807/5000)⟩⟩, ⟨.polynomial 84, [47, 8, 19, 91, 61], ⟨248, true, (176419/1000000)⟩⟩, ⟨.polynomial 107, [47, 51, 21, 88, 67], ⟨145, true, (64651/500000)⟩⟩, ⟨.polynomial 16, [103, 52, 101, 22, 79], ⟨129, true, (21189/200000)⟩⟩, ⟨.polynomial 17, [20, 88, 102, 93, 46], ⟨15, true, (80341/500000)⟩⟩, ⟨.polynomial 108, [18, 44, 1, 29, 36], ⟨139, true, (73917/500000)⟩⟩, ⟨.polynomial 109, [49, 45, 54, 91, 37], ⟨479, true, (30671/250000)⟩⟩]
def state29 : List Endpoint := [⟨479, true, (30671/250000)⟩, ⟨139, true, (73917/500000)⟩, ⟨15, true, (80341/500000)⟩, ⟨129, true, (21189/200000)⟩, ⟨145, true, (64651/500000)⟩, ⟨248, true, (176419/1000000)⟩, ⟨138, true, (807/5000)⟩, ⟨389, true, (337/2500)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 87, [50, 89, 17, 0, 37], ⟨478, true, (49293/250000)⟩⟩, ⟨.polynomial 19, [9, 95, 28, 98, 83], ⟨358, true, (52333/500000)⟩⟩, ⟨.polynomial 20, [27, 93, 5, 95, 53], ⟨149, true, (10667/100000)⟩⟩, ⟨.polynomial 88, [6, 92, 19, 49, 40], ⟨189, true, (140217/1000000)⟩⟩, ⟨.polynomial 21, [99, 31, 43, 6, 10, 58, 90], ⟨168, true, (3803/25000)⟩⟩, ⟨.polynomial 24, [101, 109, 18, 13, 100, 32, 84], ⟨356, true, (210129/1000000)⟩⟩, ⟨.polynomial 25, [101, 31, 53, 59, 7, 108, 79], ⟨369, true, (116147/1000000)⟩⟩, ⟨.polynomial 27, [96, 33, 3, 57, 53, 12, 79], ⟨178, true, (156837/1000000)⟩⟩]
def state30 : List Endpoint := [⟨178, true, (156837/1000000)⟩, ⟨369, true, (116147/1000000)⟩, ⟨356, true, (210129/1000000)⟩, ⟨168, true, (3803/25000)⟩, ⟨189, true, (140217/1000000)⟩, ⟨149, true, (10667/100000)⟩, ⟨358, true, (52333/500000)⟩, ⟨478, true, (49293/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 90, [3, 32, 112, 26, 30, 109, 79], ⟨16, true, (79603/500000)⟩⟩, ⟨.polynomial 91, [33, 40, 109, 32, 115, 29, 57], ⟨27, true, (166143/1000000)⟩⟩, ⟨.polynomial 92, [64, 41, 100, 33, 116, 105, 58], ⟨67, true, (7517/62500)⟩⟩, ⟨.polynomial 30, [65, 17, 115, 107, 38, 106, 96], ⟨568, true, (257051/1000000)⟩⟩, ⟨.polynomial 31, [64, 107, 113, 110, 114, 108, 87], ⟨456, true, (23367/100000)⟩⟩, ⟨.polynomial 32, [115, 44, 112, 111, 63, 108, 88], ⟨467, true, (44001/250000)⟩⟩, ⟨.polynomial 94, [113, 11, 55, 40, 23, 106, 72], ⟨279, true, (199411/1000000)⟩⟩, ⟨.polynomial 95, [2, 61, 27, 107, 108, 45, 72], ⟨157, true, (59409/500000)⟩⟩]
def state31 : List Endpoint := [⟨157, true, (59409/500000)⟩, ⟨279, true, (199411/1000000)⟩, ⟨467, true, (44001/250000)⟩, ⟨456, true, (23367/100000)⟩, ⟨568, true, (257051/1000000)⟩, ⟨67, true, (7517/62500)⟩, ⟨27, true, (166143/1000000)⟩, ⟨16, true, (79603/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 96, [124, 4, 37, 120, 40, 55, 102], ⟨268, true, (13973/125000)⟩⟩, ⟨.polynomial 37, [115, 106, 23, 17, 114, 63, 83], ⟨379, true, (61053/500000)⟩⟩, ⟨.polynomial 41, [8, 124, 118], ⟨25, true, (352143/1000000)⟩⟩, ⟨.polynomial 42, [30, 8, 48], ⟨37, true, (21681/62500)⟩⟩, ⟨.polynomial 45, [126, 9, 110], ⟨56, true, (9571/31250)⟩⟩, ⟨.polynomial 110, [0, 101, 125], ⟨568, false, (477223/1000000)⟩⟩, ⟨.polynomial 47, [13, 126, 17], ⟨18, true, (202163/500000)⟩⟩, ⟨.polynomial 48, [43, 96, 121], ⟨234, true, (215667/1000000)⟩⟩]
def state32 : List Endpoint := [⟨234, true, (215667/1000000)⟩, ⟨18, true, (202163/500000)⟩, ⟨568, false, (477223/1000000)⟩, ⟨56, true, (9571/31250)⟩, ⟨37, true, (21681/62500)⟩, ⟨25, true, (352143/1000000)⟩, ⟨379, true, (61053/500000)⟩, ⟨268, true, (13973/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨234, true, (215667/1000000)⟩, ⟨18, true, (202163/500000)⟩, ⟨568, false, (477223/1000000)⟩, ⟨56, true, (9571/31250)⟩, ⟨37, true, (21681/62500)⟩, ⟨25, true, (352143/1000000)⟩, ⟨379, true, (61053/500000)⟩, ⟨268, true, (13973/125000)⟩, ⟨157, true, (59409/500000)⟩, ⟨279, true, (199411/1000000)⟩, ⟨467, true, (44001/250000)⟩, ⟨456, true, (23367/100000)⟩, ⟨568, true, (257051/1000000)⟩, ⟨67, true, (7517/62500)⟩, ⟨27, true, (166143/1000000)⟩, ⟨16, true, (79603/500000)⟩, ⟨178, true, (156837/1000000)⟩, ⟨369, true, (116147/1000000)⟩, ⟨356, true, (210129/1000000)⟩, ⟨168, true, (3803/25000)⟩, ⟨189, true, (140217/1000000)⟩, ⟨149, true, (10667/100000)⟩, ⟨358, true, (52333/500000)⟩, ⟨478, true, (49293/250000)⟩, ⟨479, true, (30671/250000)⟩, ⟨139, true, (73917/500000)⟩, ⟨129, true, (21189/200000)⟩, ⟨145, true, (64651/500000)⟩, ⟨248, true, (176419/1000000)⟩, ⟨138, true, (807/5000)⟩, ⟨389, true, (337/2500)⟩, ⟨38, true, (50567/500000)⟩, ⟨269, true, (181651/1000000)⟩, ⟨126, true, (194829/1000000)⟩, ⟨36, true, (54951/500000)⟩, ⟨569, true, (170113/500000)⟩, ⟨249, true, (358041/500000)⟩, ⟨124, true, (754407/1000000)⟩, ⟨58, true, (93289/125000)⟩, ⟨35, true, (179143/250000)⟩, ⟨167, true, (154557/1000000)⟩, ⟨127, true, (124301/500000)⟩, ⟨579, true, (65497/500000)⟩, ⟨179, false, (46061/200000)⟩, ⟨178, false, (319779/1000000)⟩, ⟨378, true, (23649/200000)⟩, ⟨689, true, (164509/1000000)⟩, ⟨678, true, (73231/500000)⟩, ⟨236, true, (131617/1000000)⟩, ⟨356, false, (4519/10000)⟩, ⟨245, true, (83507/200000)⟩, ⟨469, false, (18097/31250)⟩, ⟨145, false, (321813/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨149, false, (20948478481/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (274497/627500)⟩, ⟨129, false, (54376281/125500000)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (35225091873459/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨25, false, (19570339500079/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 64, 66, 67, 68, 76, 81, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 98, [48, 92, 18], ⟨235, true, (217373/500000)⟩⟩, ⟨.polynomial 99, [49, 34, 87], ⟨123, true, (209723/500000)⟩⟩, ⟨.polynomial 100, [52, 67, 54], ⟨125, false, (780773/1000000)⟩⟩, ⟨.polynomial 49, [96, 95, 14], ⟨245, true, (41967/100000)⟩⟩, ⟨.polynomial 51, [97, 94, 14], ⟨247, true, (90501/250000)⟩⟩, ⟨.polynomial 101, [96, 46, 13], ⟨125, true, (23021/50000)⟩⟩, ⟨.polynomial 52, [97, 15, 48], ⟨259, true, (84681/200000)⟩⟩, ⟨.polynomial 53, [40, 14, 26], ⟨128, true, (458733/1000000)⟩⟩]
def state33 : List Endpoint := [⟨128, true, (458733/1000000)⟩, ⟨259, true, (84681/200000)⟩, ⟨125, true, (23021/50000)⟩, ⟨247, true, (90501/250000)⟩, ⟨245, true, (41967/100000)⟩, ⟨125, false, (780773/1000000)⟩, ⟨123, true, (209723/500000)⟩, ⟨235, true, (217373/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 54, [98, 15, 55], ⟨278, true, (175623/500000)⟩⟩, ⟨.polynomial 55, [16, 41, 55], ⟨289, true, (57243/125000)⟩⟩, ⟨.polynomial 56, [93, 20, 50], ⟨146, true, (423561/1000000)⟩⟩, ⟨.polynomial 103, [94, 34, 27], ⟨148, true, (447009/1000000)⟩⟩, ⟨.polynomial 111, [56, 55, 92], ⟨189, false, (114271/250000)⟩⟩, ⟨.polynomial 112, [88, 26, 23], ⟨24, true, (292919/1000000)⟩⟩, ⟨.polynomial 105, [25, 63], ⟨345, true, (8153/62500)⟩⟩, ⟨.polynomial 59, [42], ⟨134, false, (435349/500000)⟩⟩]
def state34 : List Endpoint := [⟨134, false, (435349/500000)⟩, ⟨345, true, (8153/62500)⟩, ⟨24, true, (292919/1000000)⟩, ⟨189, false, (114271/250000)⟩, ⟨148, true, (447009/1000000)⟩, ⟨146, true, (423561/1000000)⟩, ⟨289, true, (57243/125000)⟩, ⟨278, true, (175623/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 106, [1], ⟨135, false, (54347/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [96, 108, 114, 31, 56, 16], ⟨357, true, (171657/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [95, 36, 21, 52, 114, 43, 100], ⟨169, true, (701/6250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [96, 1, 116, 23, 115, 44, 101], ⟨179, true, (49409/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [92, 101, 33, 117, 58, 32], ⟨578, true, (183633/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [92, 33, 116, 24, 60, 52], ⟨36, true, (11137/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,4, true⟩, [93, 34, 117, 25, 100, 82, 110], ⟨346, false, (231111/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [94, 35, 118, 26, 100, 45], ⟨356, false, (440649/1000000)⟩⟩]
def state35 : List Endpoint := [⟨356, false, (440649/1000000)⟩, ⟨346, false, (231111/500000)⟩, ⟨36, true, (11137/100000)⟩, ⟨578, true, (183633/1000000)⟩, ⟨179, true, (49409/500000)⟩, ⟨169, true, (701/6250)⟩, ⟨357, true, (171657/1000000)⟩, ⟨135, false, (54347/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [94, 43, 119, 39, 123, 22, 118], ⟨236, true, (66659/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [92, 111, 58, 0, 16, 70, 41], ⟨678, true, (158873/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [93, 112, 59, 1, 35, 32, 6], ⟨679, true, (119867/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [94, 113, 60, 2, 17, 57, 47], ⟨689, true, (45357/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [94, 39, 120, 121, 14, 33], ⟨26, true, (1299/12500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [95, 40, 121, 122, 66, 23], ⟨126, true, (195709/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [96, 41, 122, 123, 66, 23], ⟨269, true, (45893/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [97, 42, 123, 124, 96, 58], ⟨146, false, (71657/125000)⟩⟩]
def state36 : List Endpoint := [⟨146, false, (71657/125000)⟩, ⟨269, true, (45893/250000)⟩, ⟨126, true, (195709/1000000)⟩, ⟨26, true, (1299/12500)⟩, ⟨689, true, (45357/250000)⟩, ⟨679, true, (119867/1000000)⟩, ⟨678, true, (158873/1000000)⟩, ⟨236, true, (66659/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨146, false, (71657/125000)⟩, ⟨269, true, (45893/250000)⟩, ⟨126, true, (195709/1000000)⟩, ⟨26, true, (1299/12500)⟩, ⟨689, true, (45357/250000)⟩, ⟨679, true, (119867/1000000)⟩, ⟨678, true, (158873/1000000)⟩, ⟨236, true, (66659/500000)⟩, ⟨356, false, (440649/1000000)⟩, ⟨346, false, (231111/500000)⟩, ⟨36, true, (11137/100000)⟩, ⟨578, true, (183633/1000000)⟩, ⟨179, true, (49409/500000)⟩, ⟨169, true, (701/6250)⟩, ⟨135, false, (54347/62500)⟩, ⟨134, false, (435349/500000)⟩, ⟨189, false, (114271/250000)⟩, ⟨148, true, (447009/1000000)⟩, ⟨146, true, (423561/1000000)⟩, ⟨128, true, (458733/1000000)⟩, ⟨247, true, (90501/250000)⟩, ⟨245, true, (41967/100000)⟩, ⟨125, false, (780773/1000000)⟩, ⟨234, true, (215667/1000000)⟩, ⟨18, true, (202163/500000)⟩, ⟨568, false, (477223/1000000)⟩, ⟨56, true, (9571/31250)⟩, ⟨25, true, (352143/1000000)⟩, ⟨379, true, (61053/500000)⟩, ⟨268, true, (13973/125000)⟩, ⟨157, true, (59409/500000)⟩, ⟨279, true, (199411/1000000)⟩, ⟨467, true, (44001/250000)⟩, ⟨456, true, (23367/100000)⟩, ⟨16, true, (79603/500000)⟩, ⟨178, true, (156837/1000000)⟩, ⟨369, true, (116147/1000000)⟩, ⟨356, true, (210129/1000000)⟩, ⟨168, true, (3803/25000)⟩, ⟨149, true, (10667/100000)⟩, ⟨358, true, (52333/500000)⟩, ⟨479, true, (30671/250000)⟩, ⟨139, true, (73917/500000)⟩, ⟨129, true, (21189/200000)⟩, ⟨248, true, (176419/1000000)⟩, ⟨138, true, (807/5000)⟩, ⟨38, true, (50567/500000)⟩, ⟨569, true, (170113/500000)⟩, ⟨124, true, (754407/1000000)⟩, ⟨167, true, (154557/1000000)⟩, ⟨127, true, (124301/500000)⟩, ⟨469, false, (18097/31250)⟩, ⟨145, false, (321813/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨149, false, (20948478481/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (274497/627500)⟩, ⟨129, false, (54376281/125500000)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨25, false, (19570339500079/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 21, 24, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 47, 48, 49, 50, 51, 53, 54, 56, 57, 58, 60, 61, 63, 67, 69, 72, 73, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [66, 33, 91, 92, 22, 52], ⟨156, false, (581051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 19, 3, 93, 94, 88, 46], ⟨368, true, (100257/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [67, 84, 52, 22, 67], ⟨127, false, (421491/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [68, 85, 53, 23, 67, 46], ⟨279, false, (188867/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [69, 86, 54, 24, 27, 92], ⟨347, true, (302983/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [70, 87, 55, 25, 98, 92, 50], ⟨378, true, (97/800)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [71, 88, 56, 26, 50, 23], ⟨478, true, (203339/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [72, 89, 57, 27, 26, 66], ⟨178, false, (12537/40000)⟩⟩]
def state37 : List Endpoint := [⟨178, false, (12537/40000)⟩, ⟨478, true, (203339/1000000)⟩, ⟨378, true, (97/800)⟩, ⟨347, true, (302983/1000000)⟩, ⟨279, false, (188867/500000)⟩, ⟨127, false, (421491/1000000)⟩, ⟨368, true, (100257/1000000)⟩, ⟨156, false, (581051/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 1,9, false⟩, [73, 90, 58, 28, 69, 66], ⟨179, false, (56437/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 58, 41, 91, 92, 90, 56], ⟨579, true, (133107/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [61, 15, 51, 42, 58, 12, 53], ⟨127, true, (16199/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [68, 90, 52, 4, 99, 56, 53], ⟨137, true, (55763/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [69, 91, 53, 5, 30, 50, 25], ⟨167, true, (32423/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [12, 0, 93, 43, 40, 110, 16], ⟨27, true, (83767/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [69, 93, 4, 25, 51, 12, 50], ⟨367, true, (7469/62500)⟩⟩, ⟨.polynomial 60, [0, 95], ⟨35, true, (359677/500000)⟩⟩]
def state38 : List Endpoint := [⟨35, true, (359677/500000)⟩, ⟨367, true, (7469/62500)⟩, ⟨27, true, (83767/500000)⟩, ⟨167, true, (32423/200000)⟩, ⟨137, true, (55763/250000)⟩, ⟨127, true, (16199/62500)⟩, ⟨579, true, (133107/1000000)⟩, ⟨179, false, (56437/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 0, [96, 22], ⟨58, true, (758723/1000000)⟩⟩, ⟨.polynomial 61, [106, 4], ⟨124, true, (152393/200000)⟩⟩, ⟨.polynomial 62, [107, 23], ⟨249, true, (719717/1000000)⟩⟩, ⟨.polynomial 64, [5, 115, 109], ⟨25, true, (176767/500000)⟩⟩, ⟨.polynomial 65, [30, 54, 105], ⟨13, true, (45447/125000)⟩⟩, ⟨.polynomial 69, [28, 112, 58], ⟨235, true, (436447/1000000)⟩⟩, ⟨.polynomial 70, [29, 24, 107], ⟨123, true, (422027/1000000)⟩⟩, ⟨.polynomial 72, [113, 12, 53], ⟨125, true, (235501/500000)⟩⟩]
def state39 : List Endpoint := [⟨125, true, (235501/500000)⟩, ⟨123, true, (422027/1000000)⟩, ⟨235, true, (436447/1000000)⟩, ⟨13, true, (45447/125000)⟩, ⟨25, true, (176767/500000)⟩, ⟨249, true, (719717/1000000)⟩, ⟨124, true, (152393/200000)⟩, ⟨58, true, (758723/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 73, [114, 55, 14], ⟨259, true, (212759/500000)⟩⟩, ⟨.polynomial 74, [114, 54, 31], ⟨278, true, (363657/1000000)⟩⟩, ⟨.polynomial 75, [55, 27, 30], ⟨289, true, (29799/62500)⟩⟩, ⟨.polynomial 76, [22, 55, 68], ⟨349, true, (547773/1000000)⟩⟩, ⟨.polynomial 113, [110, 21, 63], ⟨148, true, (56647/125000)⟩⟩, ⟨.polynomial 79, [59, 109, 16], ⟨156, true, (373933/1000000)⟩⟩, ⟨.polynomial 114, [60, 41, 65], ⟨158, true, (57411/125000)⟩⟩, ⟨.polynomial 80, [111, 21, 36], ⟨569, true, (172987/500000)⟩⟩]
def state40 : List Endpoint := [⟨569, true, (172987/500000)⟩, ⟨158, true, (57411/125000)⟩, ⟨156, true, (373933/1000000)⟩, ⟨148, true, (56647/125000)⟩, ⟨349, true, (547773/1000000)⟩, ⟨289, true, (29799/62500)⟩, ⟨278, true, (363657/1000000)⟩, ⟨259, true, (212759/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 2, [16, 126, 78, 58, 103], ⟨36, true, (22333/200000)⟩⟩, ⟨.polynomial 3, [15, 124, 125, 9, 99], ⟨126, true, (24829/125000)⟩⟩, ⟨.polynomial 4, [126, 9, 15, 125, 100], ⟨269, true, (92249/500000)⟩⟩, ⟨.polynomial 82, [133, 75, 19, 128, 103], ⟨38, true, (101773/1000000)⟩⟩, ⟨.polynomial 83, [124, 34, 123, 121, 45], ⟨138, true, (41453/250000)⟩⟩, ⟨.polynomial 115, [124, 73, 9, 35, 46], ⟨389, true, (71091/500000)⟩⟩, ⟨.polynomial 9, [61, 9, 20, 125, 53], ⟨248, true, (38727/200000)⟩⟩, ⟨.polynomial 107, [60, 78, 21, 122, 103], ⟨145, true, (65961/500000)⟩⟩]
def state41 : List Endpoint := [⟨145, true, (65961/500000)⟩, ⟨248, true, (38727/200000)⟩, ⟨389, true, (71091/500000)⟩, ⟨138, true, (41453/250000)⟩, ⟨38, true, (101773/1000000)⟩, ⟨269, true, (92249/500000)⟩, ⟨126, true, (24829/125000)⟩, ⟨36, true, (22333/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨145, true, (65961/500000)⟩, ⟨248, true, (38727/200000)⟩, ⟨389, true, (71091/500000)⟩, ⟨138, true, (41453/250000)⟩, ⟨38, true, (101773/1000000)⟩, ⟨269, true, (92249/500000)⟩, ⟨126, true, (24829/125000)⟩, ⟨36, true, (22333/200000)⟩, ⟨569, true, (172987/500000)⟩, ⟨158, true, (57411/125000)⟩, ⟨156, true, (373933/1000000)⟩, ⟨289, true, (29799/62500)⟩, ⟨278, true, (363657/1000000)⟩, ⟨123, true, (422027/1000000)⟩, ⟨235, true, (436447/1000000)⟩, ⟨13, true, (45447/125000)⟩, ⟨25, true, (176767/500000)⟩, ⟨249, true, (719717/1000000)⟩, ⟨124, true, (152393/200000)⟩, ⟨58, true, (758723/1000000)⟩, ⟨35, true, (359677/500000)⟩, ⟨367, true, (7469/62500)⟩, ⟨167, true, (32423/200000)⟩, ⟨137, true, (55763/250000)⟩, ⟨127, true, (16199/62500)⟩, ⟨579, true, (133107/1000000)⟩, ⟨179, false, (56437/250000)⟩, ⟨178, false, (12537/40000)⟩, ⟨378, true, (97/800)⟩, ⟨279, false, (188867/500000)⟩, ⟨127, false, (421491/1000000)⟩, ⟨368, true, (100257/1000000)⟩, ⟨146, false, (71657/125000)⟩, ⟨689, true, (45357/250000)⟩, ⟨679, true, (119867/1000000)⟩, ⟨678, true, (158873/1000000)⟩, ⟨236, true, (66659/500000)⟩, ⟨356, false, (440649/1000000)⟩, ⟨179, true, (49409/500000)⟩, ⟨169, true, (701/6250)⟩, ⟨135, false, (54347/62500)⟩, ⟨189, false, (114271/250000)⟩, ⟨247, true, (90501/250000)⟩, ⟨245, true, (41967/100000)⟩, ⟨125, false, (780773/1000000)⟩, ⟨234, true, (215667/1000000)⟩, ⟨18, true, (202163/500000)⟩, ⟨568, false, (477223/1000000)⟩, ⟨56, true, (9571/31250)⟩, ⟨279, true, (199411/1000000)⟩, ⟨178, true, (156837/1000000)⟩, ⟨168, true, (3803/25000)⟩, ⟨149, true, (10667/100000)⟩, ⟨469, false, (18097/31250)⟩, ⟨145, false, (321813/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (274497/627500)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨25, false, (19570339500079/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 34, 36, 37, 38, 40, 44, 45, 46, 47, 48, 52, 53, 54, 56, 60, 61, 62, 63, 64, 65, 66, 71, 75, 78, 79, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 16, [96, 52, 94, 18, 73], ⟨129, true, (107283/1000000)⟩⟩, ⟨.polynomial 18, [47, 81, 95, 10, 42], ⟨15, true, (87857/500000)⟩⟩, ⟨.polynomial 108, [15, 40, 1, 25, 32], ⟨139, true, (155717/1000000)⟩⟩, ⟨.polynomial 85, [21, 83, 2, 3, 47], ⟨149, true, (54443/500000)⟩⟩, ⟨.polynomial 116, [52, 55, 97, 14, 51], ⟨16, true, (85249/500000)⟩⟩, ⟨.polynomial 117, [47, 55, 17, 86, 35], ⟨478, true, (214941/1000000)⟩⟩, ⟨.polynomial 109, [48, 44, 55, 87, 36], ⟨479, true, (12887/100000)⟩⟩, ⟨.polynomial 19, [11, 90, 26, 93, 79], ⟨358, true, (53139/500000)⟩⟩]
def state42 : List Endpoint := [⟨358, true, (53139/500000)⟩, ⟨479, true, (12887/100000)⟩, ⟨478, true, (214941/1000000)⟩, ⟨16, true, (85249/500000)⟩, ⟨149, true, (54443/500000)⟩, ⟨139, true, (155717/1000000)⟩, ⟨15, true, (87857/500000)⟩, ⟨129, true, (107283/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 88, [7, 86, 19, 46, 37], ⟨189, true, (151143/1000000)⟩⟩, ⟨.polynomial 21, [93, 28, 40, 7, 12, 57, 84], ⟨168, true, (79271/500000)⟩⟩, ⟨.polynomial 24, [95, 103, 20, 14, 94, 29, 79], ⟨356, true, (6679/31250)⟩⟩, ⟨.polynomial 25, [95, 28, 50, 56, 8, 102, 76], ⟨369, true, (24097/200000)⟩⟩, ⟨.polynomial 27, [90, 30, 3, 54, 50, 13, 76], ⟨178, true, (82551/500000)⟩⟩, ⟨.polynomial 91, [29, 36, 102, 28, 108, 26, 53], ⟨27, true, (174707/1000000)⟩⟩, ⟨.polynomial 92, [62, 37, 93, 29, 109, 98, 54], ⟨67, true, (63697/500000)⟩⟩, ⟨.polynomial 30, [63, 18, 108, 100, 34, 99, 89], ⟨568, true, (263129/1000000)⟩⟩]
def state43 : List Endpoint := [⟨568, true, (263129/1000000)⟩, ⟨67, true, (63697/500000)⟩, ⟨27, true, (174707/1000000)⟩, ⟨178, true, (82551/500000)⟩, ⟨369, true, (24097/200000)⟩, ⟨356, true, (6679/31250)⟩, ⟨168, true, (79271/500000)⟩, ⟨189, true, (151143/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 31, [59, 100, 106, 103, 107, 101, 83], ⟨456, true, (23397/100000)⟩⟩, ⟨.polynomial 32, [108, 40, 105, 104, 59, 101, 84], ⟨467, true, (35601/200000)⟩⟩, ⟨.polynomial 94, [106, 14, 52, 36, 23, 99, 50], ⟨279, true, (206921/1000000)⟩⟩, ⟨.polynomial 95, [2, 57, 27, 100, 101, 41, 72], ⟨157, true, (1519/12500)⟩⟩, ⟨.polynomial 96, [117, 4, 34, 113, 36, 51, 95], ⟨268, true, (57333/500000)⟩⟩, ⟨.polynomial 37, [108, 99, 24, 14, 107, 59, 81], ⟨379, true, (15543/125000)⟩⟩, ⟨.polynomial 41, [8, 117, 111], ⟨25, true, (360707/1000000)⟩⟩, ⟨.polynomial 42, [30, 8, 44], ⟨37, true, (358563/1000000)⟩⟩]
def state44 : List Endpoint := [⟨37, true, (358563/1000000)⟩, ⟨25, true, (360707/1000000)⟩, ⟨379, true, (15543/125000)⟩, ⟨268, true, (57333/500000)⟩, ⟨157, true, (1519/12500)⟩, ⟨279, true, (206921/1000000)⟩, ⟨467, true, (35601/200000)⟩, ⟨456, true, (23397/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 45, [119, 9, 103], ⟨56, true, (156697/500000)⟩⟩, ⟨.polynomial 110, [0, 95, 118], ⟨568, false, (470101/1000000)⟩⟩, ⟨.polynomial 47, [21, 119, 16], ⟨18, true, (10551/25000)⟩⟩, ⟨.polynomial 118, [12, 120, 62], ⟨78, true, (379267/1000000)⟩⟩, ⟨.polynomial 48, [41, 93, 115], ⟨234, true, (5593/25000)⟩⟩, ⟨.polynomial 98, [65, 119, 18], ⟨235, true, (220023/500000)⟩⟩, ⟨.polynomial 99, [66, 36, 114], ⟨123, true, (8499/20000)⟩⟩, ⟨.polynomial 100, [74, 96, 85], ⟨125, false, (389319/500000)⟩⟩]
def state45 : List Endpoint := [⟨125, false, (389319/500000)⟩, ⟨123, true, (8499/20000)⟩, ⟨235, true, (220023/500000)⟩, ⟨234, true, (5593/25000)⟩, ⟨78, true, (379267/1000000)⟩, ⟨18, true, (10551/25000)⟩, ⟨568, false, (470101/1000000)⟩, ⟨56, true, (156697/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨125, false, (389319/500000)⟩, ⟨123, true, (8499/20000)⟩, ⟨235, true, (220023/500000)⟩, ⟨234, true, (5593/25000)⟩, ⟨78, true, (379267/1000000)⟩, ⟨18, true, (10551/25000)⟩, ⟨568, false, (470101/1000000)⟩, ⟨56, true, (156697/500000)⟩, ⟨37, true, (358563/1000000)⟩, ⟨25, true, (360707/1000000)⟩, ⟨379, true, (15543/125000)⟩, ⟨268, true, (57333/500000)⟩, ⟨157, true, (1519/12500)⟩, ⟨279, true, (206921/1000000)⟩, ⟨467, true, (35601/200000)⟩, ⟨456, true, (23397/100000)⟩, ⟨568, true, (263129/1000000)⟩, ⟨67, true, (63697/500000)⟩, ⟨27, true, (174707/1000000)⟩, ⟨178, true, (82551/500000)⟩, ⟨369, true, (24097/200000)⟩, ⟨356, true, (6679/31250)⟩, ⟨168, true, (79271/500000)⟩, ⟨189, true, (151143/1000000)⟩, ⟨358, true, (53139/500000)⟩, ⟨479, true, (12887/100000)⟩, ⟨478, true, (214941/1000000)⟩, ⟨16, true, (85249/500000)⟩, ⟨149, true, (54443/500000)⟩, ⟨139, true, (155717/1000000)⟩, ⟨129, true, (107283/1000000)⟩, ⟨145, true, (65961/500000)⟩, ⟨248, true, (38727/200000)⟩, ⟨389, true, (71091/500000)⟩, ⟨138, true, (41453/250000)⟩, ⟨38, true, (101773/1000000)⟩, ⟨269, true, (92249/500000)⟩, ⟨126, true, (24829/125000)⟩, ⟨36, true, (22333/200000)⟩, ⟨569, true, (172987/500000)⟩, ⟨249, true, (719717/1000000)⟩, ⟨124, true, (152393/200000)⟩, ⟨58, true, (758723/1000000)⟩, ⟨35, true, (359677/500000)⟩, ⟨167, true, (32423/200000)⟩, ⟨127, true, (16199/62500)⟩, ⟨579, true, (133107/1000000)⟩, ⟨179, false, (56437/250000)⟩, ⟨178, false, (12537/40000)⟩, ⟨378, true, (97/800)⟩, ⟨127, false, (421491/1000000)⟩, ⟨689, true, (45357/250000)⟩, ⟨356, false, (440649/1000000)⟩, ⟨469, false, (18097/31250)⟩, ⟨145, false, (321813/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (274497/627500)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨25, false, (19570339500079/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 65, 69, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 49, [91, 90, 15], ⟨245, true, (41997/100000)⟩⟩, ⟨.polynomial 51, [92, 89, 15], ⟨247, true, (72801/200000)⟩⟩, ⟨.polynomial 101, [91, 47, 14], ⟨125, true, (59213/125000)⟩⟩, ⟨.polynomial 52, [92, 16, 49], ⟨259, true, (108257/250000)⟩⟩, ⟨.polynomial 53, [41, 15, 26], ⟨128, true, (2949/6250)⟩⟩, ⟨.polynomial 55, [16, 41, 56], ⟨289, true, (30037/62500)⟩⟩, ⟨.polynomial 56, [87, 20, 50], ⟨146, true, (2707/6250)⟩⟩, ⟨.polynomial 103, [88, 33, 26], ⟨148, true, (473043/1000000)⟩⟩]
def state46 : List Endpoint := [⟨148, true, (473043/1000000)⟩, ⟨146, true, (2707/6250)⟩, ⟨289, true, (30037/62500)⟩, ⟨128, true, (2949/6250)⟩, ⟨259, true, (108257/250000)⟩, ⟨125, true, (59213/125000)⟩, ⟨247, true, (72801/200000)⟩, ⟨245, true, (41997/100000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 111, [56, 55, 86], ⟨189, false, (446173/1000000)⟩⟩, ⟨.polynomial 105, [24, 61], ⟨345, true, (133189/1000000)⟩⟩, ⟨.polynomial 59, [41], ⟨134, false, (434039/500000)⟩⟩, ⟨.polynomial 106, [1], ⟨135, false, (866811/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [89, 101, 107, 30, 55, 14], ⟨357, true, (86431/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 34, 20, 51, 107, 42, 93], ⟨169, true, (3607/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [89, 1, 109, 22, 108, 43, 94], ⟨179, true, (49827/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [89, 99, 42, 53, 19, 64, 34], ⟨678, true, (82513/500000)⟩⟩]
def state47 : List Endpoint := [⟨678, true, (82513/500000)⟩, ⟨179, true, (49827/500000)⟩, ⟨169, true, (3607/31250)⟩, ⟨357, true, (86431/500000)⟩, ⟨135, false, (866811/1000000)⟩, ⟨134, false, (434039/500000)⟩, ⟨345, true, (133189/1000000)⟩, ⟨189, false, (446173/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [87, 95, 33, 111, 58, 32], ⟨578, true, (187017/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [87, 33, 110, 24, 60, 52], ⟨36, true, (28179/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,4, true⟩, [88, 34, 111, 25, 94, 79, 104], ⟨346, false, (56847/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [89, 35, 112, 26, 94, 43], ⟨356, false, (4321/10000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [89, 42, 113, 47, 117, 21, 112], ⟨236, true, (66999/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [88, 105, 58, 0, 34, 31, 6], ⟨679, true, (122199/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [89, 106, 59, 1, 16, 55, 45], ⟨689, true, (191687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [89, 38, 113, 114, 64, 20], ⟨126, true, (199067/1000000)⟩⟩]
def state48 : List Endpoint := [⟨126, true, (199067/1000000)⟩, ⟨689, true, (191687/1000000)⟩, ⟨679, true, (122199/1000000)⟩, ⟨236, true, (66999/500000)⟩, ⟨356, false, (4321/10000)⟩, ⟨346, false, (56847/125000)⟩, ⟨36, true, (28179/250000)⟩, ⟨578, true, (187017/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [90, 39, 114, 115, 64, 20], ⟨269, true, (46427/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [91, 40, 115, 116, 90, 56], ⟨146, false, (572833/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 1,7, false⟩, [92, 41, 116, 117, 76, 107, 38], ⟨167, false, (251127/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [92, 20, 3, 118, 119, 113, 61], ⟨368, true, (4029/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [93, 109, 73, 26, 93], ⟨127, false, (41949/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [94, 110, 74, 27, 93, 59], ⟨279, false, (74987/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [95, 111, 75, 28, 33, 117], ⟨347, true, (152693/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [96, 112, 76, 29, 123, 117, 65], ⟨378, true, (61619/500000)⟩⟩]
def state49 : List Endpoint := [⟨378, true, (61619/500000)⟩, ⟨347, true, (152693/500000)⟩, ⟨279, false, (74987/200000)⟩, ⟨127, false, (41949/100000)⟩, ⟨368, true, (4029/40000)⟩, ⟨167, false, (251127/1000000)⟩, ⟨146, false, (572833/1000000)⟩, ⟨269, true, (46427/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [97, 113, 77, 30, 64, 24], ⟨478, true, (108499/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [98, 114, 78, 31, 28, 93], ⟨178, false, (62063/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 78, 48, 115, 116, 114, 73], ⟨579, true, (13407/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [94, 113, 60, 2, 76, 30, 65], ⟨127, true, (66603/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [95, 114, 61, 3, 123, 70, 65], ⟨137, true, (114659/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [96, 115, 62, 4, 30, 59, 23], ⟨167, true, (20901/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [95, 116, 3, 21, 59, 10, 58], ⟨367, true, (60769/500000)⟩⟩, ⟨.polynomial 60, [0, 118], ⟨35, true, (180347/250000)⟩⟩]
def state50 : List Endpoint := [⟨35, true, (180347/250000)⟩, ⟨367, true, (60769/500000)⟩, ⟨167, true, (20901/125000)⟩, ⟨137, true, (114659/500000)⟩, ⟨127, true, (66603/250000)⟩, ⟨579, true, (13407/100000)⟩, ⟨178, false, (62063/200000)⟩, ⟨478, true, (108499/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨35, true, (180347/250000)⟩, ⟨367, true, (60769/500000)⟩, ⟨167, true, (20901/125000)⟩, ⟨137, true, (114659/500000)⟩, ⟨127, true, (66603/250000)⟩, ⟨579, true, (13407/100000)⟩, ⟨178, false, (62063/200000)⟩, ⟨478, true, (108499/500000)⟩, ⟨378, true, (61619/500000)⟩, ⟨347, true, (152693/500000)⟩, ⟨279, false, (74987/200000)⟩, ⟨127, false, (41949/100000)⟩, ⟨368, true, (4029/40000)⟩, ⟨167, false, (251127/1000000)⟩, ⟨146, false, (572833/1000000)⟩, ⟨269, true, (46427/250000)⟩, ⟨126, true, (199067/1000000)⟩, ⟨689, true, (191687/1000000)⟩, ⟨679, true, (122199/1000000)⟩, ⟨236, true, (66999/500000)⟩, ⟨356, false, (4321/10000)⟩, ⟨346, false, (56847/125000)⟩, ⟨36, true, (28179/250000)⟩, ⟨578, true, (187017/1000000)⟩, ⟨678, true, (82513/500000)⟩, ⟨179, true, (49827/500000)⟩, ⟨169, true, (3607/31250)⟩, ⟨135, false, (866811/1000000)⟩, ⟨134, false, (434039/500000)⟩, ⟨189, false, (446173/1000000)⟩, ⟨247, true, (72801/200000)⟩, ⟨245, true, (41997/100000)⟩, ⟨125, false, (389319/500000)⟩, ⟨234, true, (5593/25000)⟩, ⟨18, true, (10551/25000)⟩, ⟨568, false, (470101/1000000)⟩, ⟨56, true, (156697/500000)⟩, ⟨25, true, (360707/1000000)⟩, ⟨379, true, (15543/125000)⟩, ⟨268, true, (57333/500000)⟩, ⟨157, true, (1519/12500)⟩, ⟨279, true, (206921/1000000)⟩, ⟨568, true, (263129/1000000)⟩, ⟨67, true, (63697/500000)⟩, ⟨178, true, (82551/500000)⟩, ⟨369, true, (24097/200000)⟩, ⟨356, true, (6679/31250)⟩, ⟨168, true, (79271/500000)⟩, ⟨358, true, (53139/500000)⟩, ⟨479, true, (12887/100000)⟩, ⟨16, true, (85249/500000)⟩, ⟨149, true, (54443/500000)⟩, ⟨38, true, (101773/1000000)⟩, ⟨469, false, (18097/31250)⟩, ⟨145, false, (321813/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (274497/627500)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨25, false, (19570339500079/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 38, 39, 40, 43, 45, 46, 47, 49, 50, 51, 52, 53, 56, 57, 59, 60, 61, 62, 64, 65, 67, 68, 75, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 0, [79, 24], ⟨58, true, (191219/250000)⟩⟩, ⟨.polynomial 61, [89, 3], ⟨124, true, (383529/500000)⟩⟩, ⟨.polynomial 62, [90, 20], ⟨249, true, (722049/1000000)⟩⟩, ⟨.polynomial 65, [25, 53, 87], ⟨13, true, (188107/500000)⟩⟩, ⟨.polynomial 119, [47, 97, 28], ⟨78, true, (19271/50000)⟩⟩, ⟨.polynomial 69, [24, 95, 51], ⟨235, true, (220363/500000)⟩⟩, ⟨.polynomial 70, [25, 22, 90], ⟨123, true, (85213/200000)⟩⟩, ⟨.polynomial 72, [96, 11, 47], ⟨125, true, (120233/250000)⟩⟩]
def state51 : List Endpoint := [⟨125, true, (120233/250000)⟩, ⟨123, true, (85213/200000)⟩, ⟨235, true, (220363/500000)⟩, ⟨78, true, (19271/50000)⟩, ⟨13, true, (188107/500000)⟩, ⟨249, true, (722049/1000000)⟩, ⟨124, true, (383529/500000)⟩, ⟨58, true, (191219/250000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 73, [97, 49, 13], ⟨259, true, (433991/1000000)⟩⟩, ⟨.polynomial 74, [97, 48, 33], ⟨278, true, (93173/250000)⟩⟩, ⟨.polynomial 75, [49, 25, 27], ⟨289, true, (492061/1000000)⟩⟩, ⟨.polynomial 76, [20, 49, 60], ⟨349, true, (2793/5000)⟩⟩, ⟨.polynomial 113, [93, 19, 56], ⟨148, true, (4751/10000)⟩⟩, ⟨.polynomial 79, [53, 92, 15], ⟨156, true, (11929/31250)⟩⟩, ⟨.polynomial 114, [54, 37, 58], ⟨158, true, (473639/1000000)⟩⟩, ⟨.polynomial 80, [94, 20, 33], ⟨569, true, (349269/1000000)⟩⟩]
def state52 : List Endpoint := [⟨569, true, (349269/1000000)⟩, ⟨158, true, (473639/1000000)⟩, ⟨156, true, (11929/31250)⟩, ⟨148, true, (4751/10000)⟩, ⟨349, true, (2793/5000)⟩, ⟨289, true, (492061/1000000)⟩, ⟨278, true, (93173/250000)⟩, ⟨259, true, (433991/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 120, [113, 15, 53, 68, 91], ⟨28, true, (123039/1000000)⟩⟩, ⟨.polynomial 2, [17, 110, 69, 53, 87], ⟨36, true, (112931/1000000)⟩⟩, ⟨.polynomial 3, [16, 108, 109, 10, 84], ⟨126, true, (50263/250000)⟩⟩, ⟨.polynomial 4, [110, 10, 16, 109, 85], ⟨269, true, (186239/1000000)⟩⟩, ⟨.polynomial 83, [107, 32, 106, 104, 41], ⟨138, true, (21153/125000)⟩⟩, ⟨.polynomial 115, [107, 66, 9, 33, 42], ⟨389, true, (74179/500000)⟩⟩, ⟨.polynomial 9, [55, 9, 20, 108, 50], ⟨248, true, (204619/1000000)⟩⟩, ⟨.polynomial 107, [54, 74, 21, 105, 87], ⟨145, true, (3339/25000)⟩⟩]
def state53 : List Endpoint := [⟨145, true, (3339/25000)⟩, ⟨248, true, (204619/1000000)⟩, ⟨389, true, (74179/500000)⟩, ⟨138, true, (21153/125000)⟩, ⟨269, true, (186239/1000000)⟩, ⟨126, true, (50263/250000)⟩, ⟨36, true, (112931/1000000)⟩, ⟨28, true, (123039/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 15, [119, 66, 23, 103, 95], ⟨578, true, (188143/1000000)⟩⟩, ⟨.polynomial 16, [121, 76, 119, 23, 98], ⟨129, true, (54093/500000)⟩⟩, ⟨.polynomial 18, [60, 106, 120, 11, 55], ⟨15, true, (93347/500000)⟩⟩, ⟨.polynomial 108, [20, 52, 1, 30, 38], ⟨139, true, (40089/250000)⟩⟩, ⟨.polynomial 85, [26, 108, 2, 4, 60], ⟨149, true, (55087/500000)⟩⟩, ⟨.polynomial 116, [65, 76, 122, 15, 64], ⟨16, true, (181209/1000000)⟩⟩, ⟨.polynomial 117, [60, 74, 20, 111, 41], ⟨478, true, (225889/1000000)⟩⟩, ⟨.polynomial 109, [61, 56, 72, 112, 42], ⟨479, true, (66173/500000)⟩⟩]
def state54 : List Endpoint := [⟨479, true, (66173/500000)⟩, ⟨478, true, (225889/1000000)⟩, ⟨16, true, (181209/1000000)⟩, ⟨149, true, (55087/500000)⟩, ⟨139, true, (40089/250000)⟩, ⟨15, true, (93347/500000)⟩, ⟨129, true, (54093/500000)⟩, ⟨578, true, (188143/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨479, true, (66173/500000)⟩, ⟨478, true, (225889/1000000)⟩, ⟨16, true, (181209/1000000)⟩, ⟨149, true, (55087/500000)⟩, ⟨139, true, (40089/250000)⟩, ⟨15, true, (93347/500000)⟩, ⟨129, true, (54093/500000)⟩, ⟨578, true, (188143/1000000)⟩, ⟨145, true, (3339/25000)⟩, ⟨248, true, (204619/1000000)⟩, ⟨389, true, (74179/500000)⟩, ⟨138, true, (21153/125000)⟩, ⟨269, true, (186239/1000000)⟩, ⟨126, true, (50263/250000)⟩, ⟨36, true, (112931/1000000)⟩, ⟨28, true, (123039/1000000)⟩, ⟨569, true, (349269/1000000)⟩, ⟨156, true, (11929/31250)⟩, ⟨289, true, (492061/1000000)⟩, ⟨123, true, (85213/200000)⟩, ⟨235, true, (220363/500000)⟩, ⟨78, true, (19271/50000)⟩, ⟨13, true, (188107/500000)⟩, ⟨249, true, (722049/1000000)⟩, ⟨124, true, (383529/500000)⟩, ⟨58, true, (191219/250000)⟩, ⟨35, true, (180347/250000)⟩, ⟨367, true, (60769/500000)⟩, ⟨167, true, (20901/125000)⟩, ⟨137, true, (114659/500000)⟩, ⟨127, true, (66603/250000)⟩, ⟨579, true, (13407/100000)⟩, ⟨178, false, (62063/200000)⟩, ⟨378, true, (61619/500000)⟩, ⟨279, false, (74987/200000)⟩, ⟨127, false, (41949/100000)⟩, ⟨368, true, (4029/40000)⟩, ⟨167, false, (251127/1000000)⟩, ⟨146, false, (572833/1000000)⟩, ⟨689, true, (191687/1000000)⟩, ⟨679, true, (122199/1000000)⟩, ⟨236, true, (66999/500000)⟩, ⟨356, false, (4321/10000)⟩, ⟨678, true, (82513/500000)⟩, ⟨179, true, (49827/500000)⟩, ⟨169, true, (3607/31250)⟩, ⟨135, false, (866811/1000000)⟩, ⟨247, true, (72801/200000)⟩, ⟨245, true, (41997/100000)⟩, ⟨234, true, (5593/25000)⟩, ⟨56, true, (156697/500000)⟩, ⟨25, true, (360707/1000000)⟩, ⟨358, true, (53139/500000)⟩, ⟨469, false, (18097/31250)⟩, ⟨145, false, (321813/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (274497/627500)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨25, false, (19570339500079/31375000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 42, 43, 44, 45, 46, 49, 50, 51, 52, 56, 57, 58, 59, 62, 63, 65, 68, 69, 80, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 121, [15, 52, 25, 92, 63], ⟨38, true, (102351/1000000)⟩⟩, ⟨.polynomial 19, [0, 84, 26, 87, 73], ⟨358, true, (107109/1000000)⟩⟩, ⟨.polynomial 88, [8, 80, 20, 46, 36], ⟨189, true, (157619/1000000)⟩⟩, ⟨.polynomial 21, [87, 28, 39, 8, 14, 53, 78], ⟨168, true, (81559/500000)⟩⟩, ⟨.polynomial 24, [89, 97, 21, 3, 88, 29, 73], ⟨356, true, (43167/200000)⟩⟩, ⟨.polynomial 25, [89, 28, 50, 54, 9, 96, 70], ⟨369, true, (7693/62500)⟩⟩, ⟨.polynomial 27, [84, 30, 3, 53, 50, 15, 70], ⟨178, true, (170111/1000000)⟩⟩, ⟨.polynomial 91, [58, 36, 96, 29, 102, 26, 53], ⟨27, true, (90751/500000)⟩⟩]
def state55 : List Endpoint := [⟨27, true, (90751/500000)⟩, ⟨178, true, (170111/1000000)⟩, ⟨369, true, (7693/62500)⟩, ⟨356, true, (43167/200000)⟩, ⟨168, true, (81559/500000)⟩, ⟨189, true, (157619/1000000)⟩, ⟨358, true, (107109/1000000)⟩, ⟨38, true, (102351/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 92, [58, 37, 87, 30, 103, 92, 54], ⟨67, true, (133251/1000000)⟩⟩, ⟨.polynomial 30, [59, 20, 102, 94, 34, 93, 83], ⟨568, true, (53481/200000)⟩⟩, ⟨.polynomial 31, [58, 94, 100, 97, 101, 95, 77], ⟨456, true, (234013/1000000)⟩⟩, ⟨.polynomial 32, [102, 40, 99, 98, 58, 95, 78], ⟨467, true, (17917/100000)⟩⟩, ⟨.polynomial 94, [100, 15, 52, 36, 24, 93, 50], ⟨279, true, (105877/500000)⟩⟩, ⟨.polynomial 95, [2, 57, 29, 94, 95, 41, 66], ⟨157, true, (30803/250000)⟩⟩, ⟨.polynomial 96, [111, 4, 34, 107, 65, 50, 89], ⟨268, true, (116587/1000000)⟩⟩, ⟨.polynomial 122, [20, 93, 95, 36, 109, 22, 47], ⟨59, true, (45569/200000)⟩⟩]
def state56 : List Endpoint := [⟨59, true, (45569/200000)⟩, ⟨268, true, (116587/1000000)⟩, ⟨157, true, (30803/250000)⟩, ⟨279, true, (105877/500000)⟩, ⟨467, true, (17917/100000)⟩, ⟨456, true, (234013/1000000)⟩, ⟨568, true, (53481/200000)⟩, ⟨67, true, (133251/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 37, [103, 94, 27, 16, 102, 60, 76], ⟨379, true, (31453/250000)⟩⟩, ⟨.polynomial 41, [9, 112, 106], ⟨25, true, (183751/500000)⟩⟩, ⟨.polynomial 42, [32, 9, 45], ⟨37, true, (9193/25000)⟩⟩, ⟨.polynomial 45, [114, 10, 98], ⟨56, true, (319251/1000000)⟩⟩, ⟨.polynomial 110, [0, 90, 113], ⟨568, false, (116061/250000)⟩⟩, ⟨.polynomial 47, [23, 114, 17], ⟨18, true, (437327/1000000)⟩⟩, ⟨.polynomial 118, [13, 115, 65], ⟨78, true, (391277/1000000)⟩⟩, ⟨.polynomial 48, [42, 88, 110], ⟨234, true, (113879/500000)⟩⟩]
def state57 : List Endpoint := [⟨234, true, (113879/500000)⟩, ⟨78, true, (391277/1000000)⟩, ⟨18, true, (437327/1000000)⟩, ⟨568, false, (116061/250000)⟩, ⟨56, true, (319251/1000000)⟩, ⟨37, true, (9193/25000)⟩, ⟨25, true, (183751/500000)⟩, ⟨379, true, (31453/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 98, [65, 114, 19], ⟨235, true, (442833/1000000)⟩⟩, ⟨.polynomial 99, [66, 38, 109], ⟨123, true, (8561/20000)⟩⟩, ⟨.polynomial 100, [74, 91, 80], ⟨125, false, (389169/500000)⟩⟩, ⟨.polynomial 49, [118, 117, 16], ⟨245, true, (420013/1000000)⟩⟩, ⟨.polynomial 51, [119, 116, 16], ⟨247, true, (36517/100000)⟩⟩, ⟨.polynomial 101, [118, 59, 15], ⟨125, true, (7541/15625)⟩⟩, ⟨.polynomial 52, [119, 17, 61], ⟨259, true, (54853/125000)⟩⟩, ⟨.polynomial 53, [44, 16, 27], ⟨128, true, (480757/1000000)⟩⟩]
def state58 : List Endpoint := [⟨128, true, (480757/1000000)⟩, ⟨259, true, (54853/125000)⟩, ⟨125, true, (7541/15625)⟩, ⟨247, true, (36517/100000)⟩, ⟨245, true, (420013/1000000)⟩, ⟨125, false, (389169/500000)⟩, ⟨123, true, (8561/20000)⟩, ⟨235, true, (442833/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 55, [17, 44, 71], ⟨289, true, (494513/1000000)⟩⟩, ⟨.polynomial 56, [114, 21, 61], ⟨146, true, (219689/500000)⟩⟩, ⟨.polynomial 103, [115, 35, 27], ⟨148, true, (489/1000)⟩⟩, ⟨.polynomial 105, [24, 77], ⟨345, true, (135169/1000000)⟩⟩, ⟨.polynomial 123, [73, 92], ⟨168, false, (344211/1000000)⟩⟩, ⟨.polynomial 59, [45], ⟨134, false, (21661/25000)⟩⟩, ⟨.polynomial 106, [2], ⟨135, false, (864831/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [116, 128, 134, 31, 65, 14], ⟨357, true, (173581/1000000)⟩⟩]
def state59 : List Endpoint := [⟨357, true, (173581/1000000)⟩, ⟨135, false, (864831/1000000)⟩, ⟨134, false, (21661/25000)⟩, ⟨168, false, (344211/1000000)⟩, ⟨345, true, (135169/1000000)⟩, ⟨148, true, (489/1000)⟩, ⟨146, true, (219689/500000)⟩, ⟨289, true, (494513/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨357, true, (173581/1000000)⟩, ⟨135, false, (864831/1000000)⟩, ⟨134, false, (21661/25000)⟩, ⟨168, false, (344211/1000000)⟩, ⟨148, true, (489/1000)⟩, ⟨146, true, (219689/500000)⟩, ⟨289, true, (494513/1000000)⟩, ⟨128, true, (480757/1000000)⟩, ⟨259, true, (54853/125000)⟩, ⟨125, true, (7541/15625)⟩, ⟨247, true, (36517/100000)⟩, ⟨245, true, (420013/1000000)⟩, ⟨125, false, (389169/500000)⟩, ⟨123, true, (8561/20000)⟩, ⟨234, true, (113879/500000)⟩, ⟨78, true, (391277/1000000)⟩, ⟨18, true, (437327/1000000)⟩, ⟨568, false, (116061/250000)⟩, ⟨56, true, (319251/1000000)⟩, ⟨37, true, (9193/25000)⟩, ⟨25, true, (183751/500000)⟩, ⟨379, true, (31453/250000)⟩, ⟨59, true, (45569/200000)⟩, ⟨268, true, (116587/1000000)⟩, ⟨157, true, (30803/250000)⟩, ⟨279, true, (105877/500000)⟩, ⟨467, true, (17917/100000)⟩, ⟨456, true, (234013/1000000)⟩, ⟨568, true, (53481/200000)⟩, ⟨67, true, (133251/1000000)⟩, ⟨178, true, (170111/1000000)⟩, ⟨369, true, (7693/62500)⟩, ⟨356, true, (43167/200000)⟩, ⟨168, true, (81559/500000)⟩, ⟨189, true, (157619/1000000)⟩, ⟨358, true, (107109/1000000)⟩, ⟨38, true, (102351/1000000)⟩, ⟨479, true, (66173/500000)⟩, ⟨478, true, (225889/1000000)⟩, ⟨16, true, (181209/1000000)⟩, ⟨149, true, (55087/500000)⟩, ⟨139, true, (40089/250000)⟩, ⟨129, true, (54093/500000)⟩, ⟨145, true, (3339/25000)⟩, ⟨389, true, (74179/500000)⟩, ⟨138, true, (21153/125000)⟩, ⟨126, true, (50263/250000)⟩, ⟨36, true, (112931/1000000)⟩, ⟨569, true, (349269/1000000)⟩, ⟨249, true, (722049/1000000)⟩, ⟨124, true, (383529/500000)⟩, ⟨58, true, (191219/250000)⟩, ⟨35, true, (180347/250000)⟩, ⟨167, true, (20901/125000)⟩, ⟨127, true, (66603/250000)⟩, ⟨378, true, (61619/500000)⟩, ⟨127, false, (41949/100000)⟩, ⟨469, false, (18097/31250)⟩, ⟨145, false, (321813/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (274497/627500)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 48, 50, 51, 53, 54, 56, 63, 64, 65, 66, 68, 70, 73, 75, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 32, 18, 47, 97, 41, 83], ⟨169, true, (117533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [80, 1, 99, 20, 98, 42, 84], ⟨179, true, (50073/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 89, 41, 49, 17, 57, 32], ⟨678, true, (42257/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [78, 85, 32, 101, 54, 31], ⟨578, true, (94463/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [78, 32, 100, 22, 56, 40], ⟨36, true, (56911/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,4, true⟩, [79, 33, 101, 23, 85, 70, 94], ⟨346, false, (112163/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [80, 34, 102, 24, 85, 41], ⟨356, false, (425231/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [80, 40, 103, 46, 107, 20, 102], ⟨236, true, (134381/1000000)⟩⟩]
def state60 : List Endpoint := [⟨236, true, (134381/1000000)⟩, ⟨356, false, (425231/1000000)⟩, ⟨346, false, (112163/250000)⟩, ⟨36, true, (56911/500000)⟩, ⟨578, true, (94463/500000)⟩, ⟨678, true, (42257/250000)⟩, ⟨179, true, (50073/500000)⟩, ⟨169, true, (117533/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 95, 54, 0, 33, 29, 6], ⟨679, true, (123691/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [80, 96, 55, 1, 15, 53, 43], ⟨689, true, (9951/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [80, 37, 103, 104, 60, 19], ⟨126, true, (8053/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [81, 38, 104, 105, 60, 19], ⟨269, true, (187017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [82, 39, 105, 106, 81, 55], ⟨146, false, (57257/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 1,7, false⟩, [83, 40, 106, 107, 69, 97, 37], ⟨167, false, (124749/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [83, 19, 3, 108, 109, 103, 59], ⟨368, true, (101087/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [84, 99, 69, 25, 84], ⟨127, false, (16733/40000)⟩⟩]
def state61 : List Endpoint := [⟨127, false, (16733/40000)⟩, ⟨368, true, (101087/1000000)⟩, ⟨167, false, (124749/500000)⟩, ⟨146, false, (57257/100000)⟩, ⟨269, true, (187017/1000000)⟩, ⟨126, true, (8053/40000)⟩, ⟨689, true, (9951/50000)⟩, ⟨679, true, (123691/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [85, 100, 70, 26, 84, 58], ⟨279, false, (373251/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [86, 101, 71, 27, 31, 107], ⟨347, true, (76679/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [87, 102, 72, 28, 113, 107, 63], ⟨378, true, (31189/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [88, 103, 73, 29, 26, 83], ⟨178, false, (19273/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 73, 46, 104, 105, 103, 68], ⟨579, true, (4207/31250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [84, 102, 58, 59, 71, 28, 63], ⟨127, true, (67831/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [85, 103, 59, 60, 112, 67, 63], ⟨137, true, (58283/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [86, 104, 60, 61, 28, 56, 22], ⟨167, true, (170589/1000000)⟩⟩]
def state62 : List Endpoint := [⟨167, true, (170589/1000000)⟩, ⟨137, true, (58283/250000)⟩, ⟨127, true, (67831/250000)⟩, ⟨579, true, (4207/31250)⟩, ⟨178, false, (19273/62500)⟩, ⟨378, true, (31189/250000)⟩, ⟨347, true, (76679/250000)⟩, ⟨279, false, (373251/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [85, 105, 3, 20, 56, 9, 55], ⟨367, true, (61407/500000)⟩⟩, ⟨.polynomial 60, [0, 107], ⟨35, true, (90333/125000)⟩⟩, ⟨.polynomial 0, [108, 23], ⟨58, true, (384439/500000)⟩⟩, ⟨.polynomial 61, [118, 3], ⟨124, true, (770439/1000000)⟩⟩, ⟨.polynomial 62, [119, 19], ⟨249, true, (723541/1000000)⟩⟩, ⟨.polynomial 65, [24, 68, 116], ⟨13, true, (388031/1000000)⟩⟩, ⟨.polynomial 119, [59, 126, 27], ⟨78, true, (395279/1000000)⟩⟩, ⟨.polynomial 69, [23, 124, 63], ⟨235, true, (27701/62500)⟩⟩]
def state63 : List Endpoint := [⟨235, true, (27701/62500)⟩, ⟨78, true, (395279/1000000)⟩, ⟨13, true, (388031/1000000)⟩, ⟨249, true, (723541/1000000)⟩, ⟨124, true, (770439/1000000)⟩, ⟨58, true, (384439/500000)⟩, ⟨35, true, (90333/125000)⟩, ⟨367, true, (61407/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨235, true, (27701/62500)⟩, ⟨78, true, (395279/1000000)⟩, ⟨13, true, (388031/1000000)⟩, ⟨249, true, (723541/1000000)⟩, ⟨124, true, (770439/1000000)⟩, ⟨58, true, (384439/500000)⟩, ⟨35, true, (90333/125000)⟩, ⟨367, true, (61407/500000)⟩, ⟨167, true, (170589/1000000)⟩, ⟨137, true, (58283/250000)⟩, ⟨127, true, (67831/250000)⟩, ⟨579, true, (4207/31250)⟩, ⟨178, false, (19273/62500)⟩, ⟨378, true, (31189/250000)⟩, ⟨347, true, (76679/250000)⟩, ⟨279, false, (373251/1000000)⟩, ⟨127, false, (16733/40000)⟩, ⟨368, true, (101087/1000000)⟩, ⟨167, false, (124749/500000)⟩, ⟨146, false, (57257/100000)⟩, ⟨269, true, (187017/1000000)⟩, ⟨126, true, (8053/40000)⟩, ⟨689, true, (9951/50000)⟩, ⟨679, true, (123691/1000000)⟩, ⟨236, true, (134381/1000000)⟩, ⟨356, false, (425231/1000000)⟩, ⟨346, false, (112163/250000)⟩, ⟨678, true, (42257/250000)⟩, ⟨179, true, (50073/500000)⟩, ⟨169, true, (117533/1000000)⟩, ⟨135, false, (864831/1000000)⟩, ⟨134, false, (21661/25000)⟩, ⟨168, false, (344211/1000000)⟩, ⟨148, true, (489/1000)⟩, ⟨247, true, (36517/100000)⟩, ⟨245, true, (420013/1000000)⟩, ⟨125, false, (389169/500000)⟩, ⟨234, true, (113879/500000)⟩, ⟨18, true, (437327/1000000)⟩, ⟨568, false, (116061/250000)⟩, ⟨56, true, (319251/1000000)⟩, ⟨25, true, (183751/500000)⟩, ⟨379, true, (31453/250000)⟩, ⟨59, true, (45569/200000)⟩, ⟨268, true, (116587/1000000)⟩, ⟨157, true, (30803/250000)⟩, ⟨279, true, (105877/500000)⟩, ⟨467, true, (17917/100000)⟩, ⟨568, true, (53481/200000)⟩, ⟨178, true, (170111/1000000)⟩, ⟨369, true, (7693/62500)⟩, ⟨168, true, (81559/500000)⟩, ⟨358, true, (107109/1000000)⟩, ⟨38, true, (102351/1000000)⟩, ⟨479, true, (66173/500000)⟩, ⟨149, true, (55087/500000)⟩, ⟨469, false, (18097/31250)⟩, ⟨145, false, (321813/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (274497/627500)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 33, 34, 35, 36, 42, 43, 44, 46, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 60, 62, 63, 65, 67, 68, 69, 72, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 70, [24, 21, 86], ⟨123, true, (214353/500000)⟩⟩, ⟨.polynomial 72, [92, 11, 46], ⟨125, true, (30471/62500)⟩⟩, ⟨.polynomial 73, [93, 48, 13], ⟨259, true, (219689/500000)⟩⟩, ⟨.polynomial 74, [93, 47, 30], ⟨278, true, (75723/200000)⟩⟩, ⟨.polynomial 75, [48, 24, 26], ⟨289, true, (15707/31250)⟩⟩, ⟨.polynomial 76, [19, 47, 59], ⟨349, true, (282437/500000)⟩⟩, ⟨.polynomial 77, [89, 53, 14], ⟨146, true, (442759/1000000)⟩⟩, ⟨.polynomial 79, [52, 88, 15], ⟨156, true, (386801/1000000)⟩⟩]
def state64 : List Endpoint := [⟨156, true, (386801/1000000)⟩, ⟨146, true, (442759/1000000)⟩, ⟨349, true, (282437/500000)⟩, ⟨289, true, (15707/31250)⟩, ⟨278, true, (75723/200000)⟩, ⟨259, true, (219689/500000)⟩, ⟨125, true, (30471/62500)⟩, ⟨123, true, (214353/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 80, [89, 19, 31], ⟨569, true, (70263/200000)⟩⟩, ⟨.polynomial 120, [108, 14, 50, 62, 87], ⟨28, true, (24899/200000)⟩⟩, ⟨.polynomial 2, [16, 105, 63, 50, 83], ⟨36, true, (113957/1000000)⟩⟩, ⟨.polynomial 124, [16, 107, 54, 49, 82], ⟨15, true, (3051/15625)⟩⟩, ⟨.polynomial 3, [16, 104, 105, 10, 81], ⟨126, true, (202661/1000000)⟩⟩, ⟨.polynomial 4, [106, 10, 16, 105, 82], ⟨269, true, (187347/1000000)⟩⟩, ⟨.polynomial 83, [103, 31, 102, 100, 40], ⟨138, true, (172081/1000000)⟩⟩, ⟨.polynomial 115, [103, 65, 9, 32, 41], ⟨389, true, (152787/1000000)⟩⟩]
def state65 : List Endpoint := [⟨389, true, (152787/1000000)⟩, ⟨138, true, (172081/1000000)⟩, ⟨269, true, (187347/1000000)⟩, ⟨126, true, (202661/1000000)⟩, ⟨15, true, (3051/15625)⟩, ⟨36, true, (113957/1000000)⟩, ⟨28, true, (24899/200000)⟩, ⟨569, true, (70263/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 9, [53, 49, 20, 104, 47], ⟨248, true, (211237/1000000)⟩⟩, ⟨.polynomial 107, [52, 72, 21, 101, 84], ⟨145, true, (67271/500000)⟩⟩, ⟨.polynomial 15, [115, 66, 23, 99, 92], ⟨578, true, (94829/500000)⟩⟩, ⟨.polynomial 16, [117, 74, 115, 23, 95], ⟨129, true, (54381/500000)⟩⟩, ⟨.polynomial 108, [19, 48, 0, 29, 36], ⟨139, true, (40811/250000)⟩⟩, ⟨.polynomial 85, [25, 103, 1, 3, 57], ⟨149, true, (13857/125000)⟩⟩, ⟨.polynomial 116, [62, 73, 117, 14, 61], ⟨16, true, (189659/1000000)⟩⟩, ⟨.polynomial 117, [57, 72, 19, 106, 39], ⟨478, true, (232667/1000000)⟩⟩]
def state66 : List Endpoint := [⟨478, true, (232667/1000000)⟩, ⟨16, true, (189659/1000000)⟩, ⟨149, true, (13857/125000)⟩, ⟨139, true, (40811/250000)⟩, ⟨129, true, (54381/500000)⟩, ⟨578, true, (94829/500000)⟩, ⟨145, true, (67271/500000)⟩, ⟨248, true, (211237/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 109, [58, 52, 70, 107, 40], ⟨479, true, (4203/31250)⟩⟩, ⟨.polynomial 121, [15, 77, 30, 119, 91], ⟨38, true, (51559/500000)⟩⟩, ⟨.polynomial 19, [0, 111, 31, 114, 101], ⟨358, true, (53849/500000)⟩⟩, ⟨.polynomial 88, [7, 107, 22, 55, 42], ⟨189, true, (161957/1000000)⟩⟩, ⟨.polynomial 21, [114, 33, 45, 16, 13, 68, 106], ⟨168, true, (166779/1000000)⟩⟩, ⟨.polynomial 24, [116, 124, 21, 3, 115, 34, 101], ⟨356, true, (54353/250000)⟩⟩, ⟨.polynomial 25, [116, 33, 59, 67, 9, 123, 98], ⟨369, true, (124633/1000000)⟩⟩, ⟨.polynomial 27, [111, 35, 3, 65, 59, 14, 98], ⟨178, true, (173357/1000000)⟩⟩]
def state67 : List Endpoint := [⟨178, true, (173357/1000000)⟩, ⟨369, true, (124633/1000000)⟩, ⟨356, true, (54353/250000)⟩, ⟨168, true, (166779/1000000)⟩, ⟨189, true, (161957/1000000)⟩, ⟨358, true, (53849/500000)⟩, ⟨38, true, (51559/500000)⟩, ⟨479, true, (4203/31250)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨178, true, (173357/1000000)⟩, ⟨369, true, (124633/1000000)⟩, ⟨356, true, (54353/250000)⟩, ⟨168, true, (166779/1000000)⟩, ⟨189, true, (161957/1000000)⟩, ⟨358, true, (53849/500000)⟩, ⟨38, true, (51559/500000)⟩, ⟨479, true, (4203/31250)⟩, ⟨478, true, (232667/1000000)⟩, ⟨16, true, (189659/1000000)⟩, ⟨149, true, (13857/125000)⟩, ⟨139, true, (40811/250000)⟩, ⟨129, true, (54381/500000)⟩, ⟨578, true, (94829/500000)⟩, ⟨145, true, (67271/500000)⟩, ⟨248, true, (211237/1000000)⟩, ⟨389, true, (152787/1000000)⟩, ⟨138, true, (172081/1000000)⟩, ⟨269, true, (187347/1000000)⟩, ⟨126, true, (202661/1000000)⟩, ⟨15, true, (3051/15625)⟩, ⟨36, true, (113957/1000000)⟩, ⟨569, true, (70263/200000)⟩, ⟨146, true, (442759/1000000)⟩, ⟨123, true, (214353/500000)⟩, ⟨235, true, (27701/62500)⟩, ⟨78, true, (395279/1000000)⟩, ⟨13, true, (388031/1000000)⟩, ⟨249, true, (723541/1000000)⟩, ⟨124, true, (770439/1000000)⟩, ⟨58, true, (384439/500000)⟩, ⟨35, true, (90333/125000)⟩, ⟨367, true, (61407/500000)⟩, ⟨167, true, (170589/1000000)⟩, ⟨137, true, (58283/250000)⟩, ⟨127, true, (67831/250000)⟩, ⟨579, true, (4207/31250)⟩, ⟨178, false, (19273/62500)⟩, ⟨378, true, (31189/250000)⟩, ⟨127, false, (16733/40000)⟩, ⟨368, true, (101087/1000000)⟩, ⟨167, false, (124749/500000)⟩, ⟨146, false, (57257/100000)⟩, ⟨689, true, (9951/50000)⟩, ⟨679, true, (123691/1000000)⟩, ⟨236, true, (134381/1000000)⟩, ⟨356, false, (425231/1000000)⟩, ⟨678, true, (42257/250000)⟩, ⟨179, true, (50073/500000)⟩, ⟨135, false, (864831/1000000)⟩, ⟨168, false, (344211/1000000)⟩, ⟨247, true, (36517/100000)⟩, ⟨245, true, (420013/1000000)⟩, ⟨56, true, (319251/1000000)⟩, ⟨25, true, (183751/500000)⟩, ⟨469, false, (18097/31250)⟩, ⟨145, false, (321813/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (274497/627500)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 48, 49, 50, 51, 54, 55, 56, 57, 59, 60, 62, 64, 66, 67, 72, 73, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 91, [54, 34, 90, 27, 96, 24, 49], ⟨27, true, (37379/200000)⟩⟩, ⟨.polynomial 92, [54, 35, 81, 28, 97, 86, 50], ⟨67, true, (34447/250000)⟩⟩, ⟨.polynomial 30, [55, 19, 96, 88, 32, 87, 78], ⟨568, true, (270853/1000000)⟩⟩, ⟨.polynomial 31, [55, 88, 94, 91, 95, 89, 72], ⟨456, true, (234019/1000000)⟩⟩, ⟨.polynomial 32, [96, 38, 93, 92, 55, 89, 73], ⟨467, true, (179871/1000000)⟩⟩, ⟨.polynomial 94, [94, 15, 49, 34, 23, 87, 47], ⟨279, true, (214871/1000000)⟩⟩, ⟨.polynomial 125, [8, 88, 86, 94, 38, 20, 48], ⟨357, true, (87163/500000)⟩⟩, ⟨.polynomial 126, [94, 26, 22, 92, 100, 30, 57], ⟨234, true, (115727/500000)⟩⟩]
def state68 : List Endpoint := [⟨234, true, (115727/500000)⟩, ⟨357, true, (87163/500000)⟩, ⟨279, true, (214871/1000000)⟩, ⟨467, true, (179871/1000000)⟩, ⟨456, true, (234019/1000000)⟩, ⟨568, true, (270853/1000000)⟩, ⟨67, true, (34447/250000)⟩, ⟨27, true, (37379/200000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 95, [4, 56, 30, 90, 91, 41, 63], ⟨157, true, (124283/1000000)⟩⟩, ⟨.polynomial 96, [107, 6, 34, 103, 63, 49, 86], ⟨268, true, (2363/20000)⟩⟩, ⟨.polynomial 122, [30, 89, 91, 36, 105, 23, 47], ⟨59, true, (235299/1000000)⟩⟩, ⟨.polynomial 37, [99, 90, 28, 18, 98, 59, 73], ⟨379, true, (63433/500000)⟩⟩, ⟨.polynomial 41, [11, 108, 102], ⟨25, true, (74579/200000)⟩⟩, ⟨.polynomial 42, [34, 11, 45], ⟨37, true, (374559/1000000)⟩⟩, ⟨.polynomial 45, [110, 12, 94], ⟨56, true, (80947/250000)⟩⟩, ⟨.polynomial 110, [0, 87, 109], ⟨568, false, (459707/1000000)⟩⟩]
def state69 : List Endpoint := [⟨568, false, (459707/1000000)⟩, ⟨56, true, (80947/250000)⟩, ⟨37, true, (374559/1000000)⟩, ⟨25, true, (74579/200000)⟩, ⟨379, true, (63433/500000)⟩, ⟨59, true, (235299/1000000)⟩, ⟨268, true, (2363/20000)⟩, ⟨157, true, (124283/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 47, [25, 110, 19], ⟨18, true, (224719/500000)⟩⟩, ⟨.polynomial 118, [15, 111, 64], ⟨78, true, (49977/125000)⟩⟩, ⟨.polynomial 99, [63, 37, 103], ⟨123, true, (215021/500000)⟩⟩, ⟨.polynomial 100, [71, 86, 75], ⟨125, false, (155659/200000)⟩⟩, ⟨.polynomial 49, [112, 111, 16], ⟨245, true, (420019/1000000)⟩⟩, ⟨.polynomial 51, [113, 110, 16], ⟨247, true, (365871/1000000)⟩⟩, ⟨.polynomial 101, [112, 57, 13], ⟨125, true, (488607/1000000)⟩⟩, ⟨.polynomial 52, [113, 17, 59], ⟨259, true, (88499/200000)⟩⟩]
def state70 : List Endpoint := [⟨259, true, (88499/200000)⟩, ⟨125, true, (488607/1000000)⟩, ⟨247, true, (365871/1000000)⟩, ⟨245, true, (420019/1000000)⟩, ⟨125, false, (155659/200000)⟩, ⟨123, true, (215021/500000)⟩, ⟨78, true, (49977/125000)⟩, ⟨18, true, (224719/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 53, [43, 14, 27], ⟨128, true, (48759/100000)⟩⟩, ⟨.polynomial 55, [15, 43, 68], ⟨289, true, (504517/1000000)⟩⟩, ⟨.polynomial 56, [108, 21, 59], ⟨146, true, (22173/50000)⟩⟩, ⟨.polynomial 103, [109, 35, 27], ⟨148, true, (31189/62500)⟩⟩, ⟨.polynomial 105, [24, 74], ⟨345, true, (17093/125000)⟩⟩, ⟨.polynomial 123, [70, 87], ⟨168, false, (170989/500000)⟩⟩, ⟨.polynomial 59, [44], ⟨134, false, (432729/500000)⟩⟩, ⟨.polynomial 106, [2], ⟨135, false, (107907/125000)⟩⟩]
def state71 : List Endpoint := [⟨135, false, (107907/125000)⟩, ⟨134, false, (432729/500000)⟩, ⟨168, false, (170989/500000)⟩, ⟨345, true, (17093/125000)⟩, ⟨148, true, (31189/62500)⟩, ⟨146, true, (22173/50000)⟩, ⟨289, true, (504517/1000000)⟩, ⟨128, true, (48759/100000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [109, 34, 17, 53, 127, 43, 113], ⟨169, true, (118949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [110, 26, 129, 19, 128, 44, 114], ⟨179, true, (100453/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [110, 119, 43, 55, 16, 72, 34], ⟨678, true, (85953/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [108, 115, 33, 131, 65, 32], ⟨578, true, (190289/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [109, 116, 34, 132, 130, 20], ⟨678, false, (274417/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [109, 34, 131, 22, 68, 43], ⟨36, true, (114771/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,4, true⟩, [110, 35, 132, 23, 116, 101, 125], ⟨346, false, (443909/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [110, 42, 133, 48, 137, 20, 132], ⟨236, true, (134627/1000000)⟩⟩]
def state72 : List Endpoint := [⟨236, true, (134627/1000000)⟩, ⟨346, false, (443909/1000000)⟩, ⟨36, true, (114771/1000000)⟩, ⟨678, false, (274417/1000000)⟩, ⟨578, true, (190289/1000000)⟩, ⟨678, true, (85953/500000)⟩, ⟨179, true, (100453/1000000)⟩, ⟨169, true, (118949/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨236, true, (134627/1000000)⟩, ⟨346, false, (443909/1000000)⟩, ⟨36, true, (114771/1000000)⟩, ⟨678, false, (274417/1000000)⟩, ⟨578, true, (190289/1000000)⟩, ⟨678, true, (85953/500000)⟩, ⟨179, true, (100453/1000000)⟩, ⟨169, true, (118949/1000000)⟩, ⟨135, false, (107907/125000)⟩, ⟨134, false, (432729/500000)⟩, ⟨168, false, (170989/500000)⟩, ⟨148, true, (31189/62500)⟩, ⟨146, true, (22173/50000)⟩, ⟨289, true, (504517/1000000)⟩, ⟨128, true, (48759/100000)⟩, ⟨259, true, (88499/200000)⟩, ⟨125, true, (488607/1000000)⟩, ⟨247, true, (365871/1000000)⟩, ⟨245, true, (420019/1000000)⟩, ⟨125, false, (155659/200000)⟩, ⟨18, true, (224719/500000)⟩, ⟨568, false, (459707/1000000)⟩, ⟨56, true, (80947/250000)⟩, ⟨25, true, (74579/200000)⟩, ⟨379, true, (63433/500000)⟩, ⟨59, true, (235299/1000000)⟩, ⟨268, true, (2363/20000)⟩, ⟨157, true, (124283/1000000)⟩, ⟨234, true, (115727/500000)⟩, ⟨279, true, (214871/1000000)⟩, ⟨467, true, (179871/1000000)⟩, ⟨456, true, (234019/1000000)⟩, ⟨568, true, (270853/1000000)⟩, ⟨67, true, (34447/250000)⟩, ⟨178, true, (173357/1000000)⟩, ⟨369, true, (124633/1000000)⟩, ⟨356, true, (54353/250000)⟩, ⟨168, true, (166779/1000000)⟩, ⟨189, true, (161957/1000000)⟩, ⟨358, true, (53849/500000)⟩, ⟨38, true, (51559/500000)⟩, ⟨479, true, (4203/31250)⟩, ⟨478, true, (232667/1000000)⟩, ⟨16, true, (189659/1000000)⟩, ⟨149, true, (13857/125000)⟩, ⟨139, true, (40811/250000)⟩, ⟨129, true, (54381/500000)⟩, ⟨145, true, (67271/500000)⟩, ⟨389, true, (152787/1000000)⟩, ⟨138, true, (172081/1000000)⟩, ⟨126, true, (202661/1000000)⟩, ⟨569, true, (70263/200000)⟩, ⟨249, true, (723541/1000000)⟩, ⟨124, true, (770439/1000000)⟩, ⟨167, true, (170589/1000000)⟩, ⟨127, true, (67831/250000)⟩, ⟨127, false, (16733/40000)⟩, ⟨469, false, (18097/31250)⟩, ⟨145, false, (321813/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (274497/627500)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 59, 62, 68, 69, 73, 75, 79, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 86, 50, 0, 29, 24, 6], ⟨679, true, (62343/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [71, 87, 51, 1, 14, 49, 39], ⟨689, true, (10211/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [71, 33, 94, 95, 55, 18], ⟨126, true, (202833/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [72, 34, 95, 96, 55, 18], ⟨269, true, (187849/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [73, 35, 96, 97, 72, 51], ⟨146, false, (572411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 1,7, false⟩, [74, 36, 97, 98, 61, 88, 32], ⟨167, false, (31067/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 18, 3, 99, 100, 94, 55], ⟨368, true, (10139/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [75, 90, 62, 24, 75], ⟨127, false, (52203/125000)⟩⟩]
def state73 : List Endpoint := [⟨127, false, (52203/125000)⟩, ⟨368, true, (10139/100000)⟩, ⟨167, false, (31067/125000)⟩, ⟨146, false, (572411/1000000)⟩, ⟨269, true, (187849/1000000)⟩, ⟨126, true, (202833/1000000)⟩, ⟨689, true, (10211/50000)⟩, ⟨679, true, (62343/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [76, 91, 63, 25, 75, 54], ⟨279, false, (372223/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [77, 92, 64, 26, 37, 98], ⟨347, true, (307651/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [78, 93, 65, 27, 104, 98, 59], ⟨378, true, (12601/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [79, 94, 66, 28, 25, 74], ⟨178, false, (307041/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 66, 42, 95, 96, 94, 63], ⟨579, true, (16871/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [75, 93, 54, 55, 66, 27, 59], ⟨127, true, (68677/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [76, 94, 55, 56, 103, 63, 59], ⟨137, true, (117823/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [77, 95, 56, 57, 27, 52, 22], ⟨167, true, (172961/1000000)⟩⟩]
def state74 : List Endpoint := [⟨167, true, (172961/1000000)⟩, ⟨137, true, (117823/500000)⟩, ⟨127, true, (68677/250000)⟩, ⟨579, true, (16871/125000)⟩, ⟨178, false, (307041/1000000)⟩, ⟨378, true, (12601/100000)⟩, ⟨347, true, (307651/1000000)⟩, ⟨279, false, (372223/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [76, 96, 3, 20, 52, 9, 51], ⟨367, true, (123681/1000000)⟩⟩, ⟨.polynomial 0, [98, 22], ⟨58, true, (192939/250000)⟩⟩, ⟨.polynomial 61, [108, 2], ⟨124, true, (772811/1000000)⟩⟩, ⟨.polynomial 62, [109, 18], ⟨249, true, (90567/125000)⟩⟩, ⟨.polynomial 65, [22, 63, 106], ⟨13, true, (39743/100000)⟩⟩, ⟨.polynomial 119, [54, 116, 26], ⟨78, true, (201347/500000)⟩⟩, ⟨.polynomial 69, [22, 114, 58], ⟨235, true, (445039/1000000)⟩⟩, ⟨.polynomial 70, [23, 20, 109], ⟨123, true, (21523/50000)⟩⟩]
def state75 : List Endpoint := [⟨123, true, (21523/50000)⟩, ⟨235, true, (445039/1000000)⟩, ⟨78, true, (201347/500000)⟩, ⟨13, true, (39743/100000)⟩, ⟨249, true, (90567/125000)⟩, ⟨124, true, (772811/1000000)⟩, ⟨58, true, (192939/250000)⟩, ⟨367, true, (123681/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 72, [115, 10, 51], ⟨125, true, (491991/1000000)⟩⟩, ⟨.polynomial 74, [115, 51, 30], ⟨278, true, (23941/62500)⟩⟩, ⟨.polynomial 75, [52, 22, 24], ⟨289, true, (510219/1000000)⟩⟩, ⟨.polynomial 76, [17, 51, 68], ⟨349, true, (569013/1000000)⟩⟩, ⟨.polynomial 77, [111, 58, 12], ⟨146, true, (55729/125000)⟩⟩, ⟨.polynomial 127, [59, 70, 28], ⟨469, true, (439053/1000000)⟩⟩, ⟨.polynomial 79, [57, 111, 14], ⟨156, true, (97561/250000)⟩⟩, ⟨.polynomial 80, [112, 18, 30], ⟨569, true, (176327/500000)⟩⟩]
def state76 : List Endpoint := [⟨569, true, (176327/500000)⟩, ⟨156, true, (97561/250000)⟩, ⟨469, true, (439053/1000000)⟩, ⟨146, true, (55729/125000)⟩, ⟨349, true, (569013/1000000)⟩, ⟨289, true, (510219/1000000)⟩, ⟨278, true, (23941/62500)⟩, ⟨125, true, (491991/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨569, true, (176327/500000)⟩, ⟨156, true, (97561/250000)⟩, ⟨469, true, (439053/1000000)⟩, ⟨146, true, (55729/125000)⟩, ⟨349, true, (569013/1000000)⟩, ⟨289, true, (510219/1000000)⟩, ⟨278, true, (23941/62500)⟩, ⟨125, true, (491991/1000000)⟩, ⟨123, true, (21523/50000)⟩, ⟨235, true, (445039/1000000)⟩, ⟨78, true, (201347/500000)⟩, ⟨13, true, (39743/100000)⟩, ⟨249, true, (90567/125000)⟩, ⟨124, true, (772811/1000000)⟩, ⟨58, true, (192939/250000)⟩, ⟨367, true, (123681/1000000)⟩, ⟨167, true, (172961/1000000)⟩, ⟨137, true, (117823/500000)⟩, ⟨127, true, (68677/250000)⟩, ⟨579, true, (16871/125000)⟩, ⟨178, false, (307041/1000000)⟩, ⟨378, true, (12601/100000)⟩, ⟨279, false, (372223/1000000)⟩, ⟨127, false, (52203/125000)⟩, ⟨368, true, (10139/100000)⟩, ⟨167, false, (31067/125000)⟩, ⟨146, false, (572411/1000000)⟩, ⟨689, true, (10211/50000)⟩, ⟨679, true, (62343/500000)⟩, ⟨236, true, (134627/1000000)⟩, ⟨346, false, (443909/1000000)⟩, ⟨678, false, (274417/1000000)⟩, ⟨678, true, (85953/500000)⟩, ⟨179, true, (100453/1000000)⟩, ⟨169, true, (118949/1000000)⟩, ⟨135, false, (107907/125000)⟩, ⟨134, false, (432729/500000)⟩, ⟨168, false, (170989/500000)⟩, ⟨148, true, (31189/62500)⟩, ⟨247, true, (365871/1000000)⟩, ⟨245, true, (420019/1000000)⟩, ⟨125, false, (155659/200000)⟩, ⟨18, true, (224719/500000)⟩, ⟨568, false, (459707/1000000)⟩, ⟨56, true, (80947/250000)⟩, ⟨25, true, (74579/200000)⟩, ⟨59, true, (235299/1000000)⟩, ⟨234, true, (115727/500000)⟩, ⟨279, true, (214871/1000000)⟩, ⟨568, true, (270853/1000000)⟩, ⟨178, true, (173357/1000000)⟩, ⟨369, true, (124633/1000000)⟩, ⟨356, true, (54353/250000)⟩, ⟨168, true, (166779/1000000)⟩, ⟨358, true, (53849/500000)⟩, ⟨38, true, (51559/500000)⟩, ⟨149, true, (13857/125000)⟩, ⟨469, false, (18097/31250)⟩, ⟨145, false, (321813/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (274497/627500)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 30, 31, 32, 33, 35, 37, 38, 39, 40, 41, 42, 43, 49, 50, 51, 52, 53, 54, 55, 57, 60, 61, 64, 66, 67, 68, 69, 71, 72, 76, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 120, [99, 14, 45, 55, 78], ⟨28, true, (125757/1000000)⟩⟩, ⟨.polynomial 124, [15, 97, 47, 43, 72], ⟨15, true, (10127/50000)⟩⟩, ⟨.polynomial 3, [15, 94, 95, 9, 71], ⟨126, true, (203761/1000000)⟩⟩, ⟨.polynomial 83, [92, 27, 91, 89, 33], ⟨138, true, (174383/1000000)⟩⟩, ⟨.polynomial 115, [92, 55, 8, 28, 34], ⟨389, true, (78037/500000)⟩⟩, ⟨.polynomial 9, [52, 43, 18, 93, 41], ⟨248, true, (216501/1000000)⟩⟩, ⟨.polynomial 107, [46, 62, 19, 90, 73], ⟨145, true, (135121/1000000)⟩⟩, ⟨.polynomial 15, [104, 56, 21, 88, 81], ⟨578, true, (5963/31250)⟩⟩]
def state77 : List Endpoint := [⟨578, true, (5963/31250)⟩, ⟨145, true, (135121/1000000)⟩, ⟨248, true, (216501/1000000)⟩, ⟨389, true, (78037/500000)⟩, ⟨138, true, (174383/1000000)⟩, ⟨126, true, (203761/1000000)⟩, ⟨15, true, (10127/50000)⟩, ⟨28, true, (125757/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 16, [106, 64, 104, 21, 84], ⟨129, true, (109139/1000000)⟩⟩, ⟨.polynomial 108, [17, 42, 0, 26, 32], ⟨139, true, (82561/500000)⟩⟩, ⟨.polynomial 85, [23, 92, 1, 3, 51], ⟨149, true, (27823/250000)⟩⟩, ⟨.polynomial 128, [55, 35, 106, 63, 54], ⟨36, true, (23079/200000)⟩⟩, ⟨.polynomial 116, [56, 65, 107, 13, 55], ⟨16, true, (39283/200000)⟩⟩, ⟨.polynomial 129, [106, 13, 105, 15, 72], ⟨269, true, (7527/40000)⟩⟩, ⟨.polynomial 117, [53, 64, 20, 97, 37], ⟨478, true, (29647/125000)⟩⟩, ⟨.polynomial 109, [54, 48, 63, 98, 38], ⟨479, true, (135853/1000000)⟩⟩]
def state78 : List Endpoint := [⟨479, true, (135853/1000000)⟩, ⟨478, true, (29647/125000)⟩, ⟨269, true, (7527/40000)⟩, ⟨16, true, (39283/200000)⟩, ⟨36, true, (23079/200000)⟩, ⟨149, true, (27823/250000)⟩, ⟨139, true, (82561/500000)⟩, ⟨129, true, (109139/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 121, [15, 70, 30, 110, 82], ⟨38, true, (103697/1000000)⟩⟩, ⟨.polynomial 19, [0, 102, 31, 105, 92], ⟨358, true, (173/1600)⟩⟩, ⟨.polynomial 88, [9, 98, 23, 51, 40], ⟨189, true, (82481/500000)⟩⟩, ⟨.polynomial 21, [105, 33, 43, 17, 15, 63, 97], ⟨168, true, (33947/200000)⟩⟩, ⟨.polynomial 24, [107, 115, 21, 3, 106, 34, 92], ⟨356, true, (10927/50000)⟩⟩, ⟨.polynomial 25, [107, 33, 55, 68, 11, 114, 89], ⟨369, true, (125807/1000000)⟩⟩, ⟨.polynomial 27, [102, 35, 3, 61, 55, 16, 89], ⟨178, true, (17567/100000)⟩⟩, ⟨.polynomial 91, [68, 40, 114, 34, 120, 31, 58], ⟨27, true, (9549/50000)⟩⟩]
def state79 : List Endpoint := [⟨27, true, (9549/50000)⟩, ⟨178, true, (17567/100000)⟩, ⟨369, true, (125807/1000000)⟩, ⟨356, true, (10927/50000)⟩, ⟨168, true, (33947/200000)⟩, ⟨189, true, (82481/500000)⟩, ⟨358, true, (173/1600)⟩, ⟨38, true, (103697/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 30, [68, 20, 119, 111, 38, 110, 101], ⟨568, true, (273571/1000000)⟩⟩, ⟨.polynomial 31, [65, 111, 117, 114, 118, 112, 95], ⟨456, true, (11701/50000)⟩⟩, ⟨.polynomial 32, [119, 43, 116, 115, 65, 112, 96], ⟨467, true, (45081/250000)⟩⟩, ⟨.polynomial 94, [117, 16, 55, 40, 13, 110, 53], ⟨279, true, (6781/31250)⟩⟩, ⟨.polynomial 125, [7, 111, 109, 117, 43, 21, 54], ⟨357, true, (174887/1000000)⟩⟩, ⟨.polynomial 126, [117, 26, 23, 115, 123, 32, 66], ⟨234, true, (235531/1000000)⟩⟩, ⟨.polynomial 95, [4, 63, 30, 113, 114, 46, 87], ⟨157, true, (125003/1000000)⟩⟩, ⟨.polynomial 130, [75, 8, 112, 73, 128, 11, 92], ⟨67, true, (141371/1000000)⟩⟩]
def state80 : List Endpoint := [⟨67, true, (141371/1000000)⟩, ⟨157, true, (125003/1000000)⟩, ⟨234, true, (235531/1000000)⟩, ⟨357, true, (174887/1000000)⟩, ⟨279, true, (6781/31250)⟩, ⟨467, true, (45081/250000)⟩, ⟨456, true, (11701/50000)⟩, ⟨568, true, (273571/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨67, true, (141371/1000000)⟩, ⟨157, true, (125003/1000000)⟩, ⟨234, true, (235531/1000000)⟩, ⟨357, true, (174887/1000000)⟩, ⟨279, true, (6781/31250)⟩, ⟨467, true, (45081/250000)⟩, ⟨456, true, (11701/50000)⟩, ⟨568, true, (273571/1000000)⟩, ⟨27, true, (9549/50000)⟩, ⟨178, true, (17567/100000)⟩, ⟨369, true, (125807/1000000)⟩, ⟨356, true, (10927/50000)⟩, ⟨168, true, (33947/200000)⟩, ⟨189, true, (82481/500000)⟩, ⟨358, true, (173/1600)⟩, ⟨38, true, (103697/1000000)⟩, ⟨479, true, (135853/1000000)⟩, ⟨478, true, (29647/125000)⟩, ⟨269, true, (7527/40000)⟩, ⟨16, true, (39283/200000)⟩, ⟨36, true, (23079/200000)⟩, ⟨149, true, (27823/250000)⟩, ⟨139, true, (82561/500000)⟩, ⟨129, true, (109139/1000000)⟩, ⟨578, true, (5963/31250)⟩, ⟨145, true, (135121/1000000)⟩, ⟨389, true, (78037/500000)⟩, ⟨138, true, (174383/1000000)⟩, ⟨126, true, (203761/1000000)⟩, ⟨15, true, (10127/50000)⟩, ⟨569, true, (176327/500000)⟩, ⟨235, true, (445039/1000000)⟩, ⟨78, true, (201347/500000)⟩, ⟨249, true, (90567/125000)⟩, ⟨124, true, (772811/1000000)⟩, ⟨58, true, (192939/250000)⟩, ⟨367, true, (123681/1000000)⟩, ⟨167, true, (172961/1000000)⟩, ⟨127, true, (68677/250000)⟩, ⟨579, true, (16871/125000)⟩, ⟨178, false, (307041/1000000)⟩, ⟨378, true, (12601/100000)⟩, ⟨368, true, (10139/100000)⟩, ⟨167, false, (31067/125000)⟩, ⟨146, false, (572411/1000000)⟩, ⟨689, true, (10211/50000)⟩, ⟨236, true, (134627/1000000)⟩, ⟨678, false, (274417/1000000)⟩, ⟨678, true, (85953/500000)⟩, ⟨179, true, (100453/1000000)⟩, ⟨245, true, (420019/1000000)⟩, ⟨25, true, (74579/200000)⟩, ⟨469, false, (18097/31250)⟩, ⟨145, false, (321813/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (274497/627500)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 32, 41, 42, 44, 45, 46, 47, 48, 50, 51, 52, 53, 56, 57, 58, 59, 61, 63, 64, 65, 72, 77, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 96, [94, 7, 31, 90, 51, 42, 73], ⟨268, true, (119383/1000000)⟩⟩, ⟨.polynomial 122, [30, 76, 78, 33, 92, 25, 41], ⟨59, true, (60279/250000)⟩⟩, ⟨.polynomial 37, [86, 77, 29, 18, 85, 51, 60], ⟨379, true, (12763/100000)⟩⟩, ⟨.polynomial 41, [11, 95, 89], ⟨25, true, (18849/50000)⟩⟩, ⟨.polynomial 42, [24, 4, 40], ⟨37, true, (380447/1000000)⟩⟩, ⟨.polynomial 45, [97, 5, 81], ⟨56, true, (327371/1000000)⟩⟩, ⟨.polynomial 110, [0, 74, 96], ⟨568, false, (114031/250000)⟩⟩, ⟨.polynomial 47, [26, 97, 19], ⟨18, true, (9183/20000)⟩⟩]
def state81 : List Endpoint := [⟨18, true, (9183/20000)⟩, ⟨568, false, (114031/250000)⟩, ⟨56, true, (327371/1000000)⟩, ⟨37, true, (380447/1000000)⟩, ⟨25, true, (18849/50000)⟩, ⟨379, true, (12763/100000)⟩, ⟨59, true, (60279/250000)⟩, ⟨268, true, (119383/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 118, [8, 98, 56], ⟨78, true, (406277/1000000)⟩⟩, ⟨.polynomial 99, [55, 37, 90], ⟨123, true, (107847/250000)⟩⟩, ⟨.polynomial 100, [60, 73, 63], ⟨125, false, (778289/1000000)⟩⟩, ⟨.polynomial 49, [99, 98, 17], ⟨245, true, (21001/50000)⟩⟩, ⟨.polynomial 51, [100, 97, 17], ⟨247, true, (91581/250000)⟩⟩, ⟨.polynomial 101, [99, 51, 14], ⟨125, true, (492711/1000000)⟩⟩, ⟨.polynomial 52, [100, 18, 53], ⟨259, true, (2781/6250)⟩⟩, ⟨.polynomial 53, [43, 14, 27], ⟨128, true, (492879/1000000)⟩⟩]
def state82 : List Endpoint := [⟨128, true, (492879/1000000)⟩, ⟨259, true, (2781/6250)⟩, ⟨125, true, (492711/1000000)⟩, ⟨247, true, (91581/250000)⟩, ⟨245, true, (21001/50000)⟩, ⟨125, false, (778289/1000000)⟩, ⟨123, true, (107847/250000)⟩, ⟨78, true, (406277/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 55, [15, 34, 61], ⟨289, true, (255889/500000)⟩⟩, ⟨.polynomial 56, [95, 22, 54], ⟨146, true, (89257/200000)⟩⟩, ⟨.polynomial 103, [96, 35, 27], ⟨148, true, (252923/500000)⟩⟩, ⟨.polynomial 131, [0, 63], ⟨468, true, (55701/250000)⟩⟩, ⟨.polynomial 123, [63, 67], ⟨168, false, (67929/200000)⟩⟩, ⟨.polynomial 59, [46], ⟨134, false, (864879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [95, 33, 16, 42, 113, 44, 99], ⟨169, true, (119937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [96, 26, 115, 18, 114, 45, 100], ⟨179, true, (25163/250000)⟩⟩]
def state83 : List Endpoint := [⟨179, true, (25163/250000)⟩, ⟨169, true, (119937/1000000)⟩, ⟨134, false, (864879/1000000)⟩, ⟨168, false, (67929/200000)⟩, ⟨468, true, (55701/250000)⟩, ⟨148, true, (252923/500000)⟩, ⟨146, true, (89257/200000)⟩, ⟨289, true, (255889/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [96, 105, 43, 44, 15, 65, 33], ⟨678, true, (34837/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [94, 101, 25, 117, 60, 32], ⟨578, true, (191313/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,4, true⟩, [94, 33, 116, 20, 100, 85, 109], ⟨346, false, (440163/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [95, 1, 18, 119, 95], ⟨578, false, (188609/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [95, 40, 118, 47, 122, 18, 117], ⟨236, true, (134793/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [94, 110, 57, 0, 33, 26, 5], ⟨679, true, (62687/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [95, 111, 58, 1, 13, 56, 43], ⟨689, true, (208011/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [95, 37, 118, 119, 65, 17], ⟨126, true, (203877/1000000)⟩⟩]
def state84 : List Endpoint := [⟨126, true, (203877/1000000)⟩, ⟨689, true, (208011/1000000)⟩, ⟨679, true, (62687/500000)⟩, ⟨236, true, (134793/1000000)⟩, ⟨578, false, (188609/500000)⟩, ⟨346, false, (440163/1000000)⟩, ⟨578, true, (191313/1000000)⟩, ⟨678, true, (34837/200000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨126, true, (203877/1000000)⟩, ⟨689, true, (208011/1000000)⟩, ⟨679, true, (62687/500000)⟩, ⟨236, true, (134793/1000000)⟩, ⟨578, false, (188609/500000)⟩, ⟨346, false, (440163/1000000)⟩, ⟨578, true, (191313/1000000)⟩, ⟨678, true, (34837/200000)⟩, ⟨179, true, (25163/250000)⟩, ⟨169, true, (119937/1000000)⟩, ⟨134, false, (864879/1000000)⟩, ⟨168, false, (67929/200000)⟩, ⟨468, true, (55701/250000)⟩, ⟨148, true, (252923/500000)⟩, ⟨146, true, (89257/200000)⟩, ⟨128, true, (492879/1000000)⟩, ⟨259, true, (2781/6250)⟩, ⟨247, true, (91581/250000)⟩, ⟨245, true, (21001/50000)⟩, ⟨125, false, (778289/1000000)⟩, ⟨18, true, (9183/20000)⟩, ⟨568, false, (114031/250000)⟩, ⟨56, true, (327371/1000000)⟩, ⟨25, true, (18849/50000)⟩, ⟨379, true, (12763/100000)⟩, ⟨59, true, (60279/250000)⟩, ⟨268, true, (119383/1000000)⟩, ⟨67, true, (141371/1000000)⟩, ⟨157, true, (125003/1000000)⟩, ⟨234, true, (235531/1000000)⟩, ⟨279, true, (6781/31250)⟩, ⟨467, true, (45081/250000)⟩, ⟨456, true, (11701/50000)⟩, ⟨568, true, (273571/1000000)⟩, ⟨178, true, (17567/100000)⟩, ⟨369, true, (125807/1000000)⟩, ⟨356, true, (10927/50000)⟩, ⟨168, true, (33947/200000)⟩, ⟨358, true, (173/1600)⟩, ⟨38, true, (103697/1000000)⟩, ⟨479, true, (135853/1000000)⟩, ⟨478, true, (29647/125000)⟩, ⟨149, true, (27823/250000)⟩, ⟨139, true, (82561/500000)⟩, ⟨129, true, (109139/1000000)⟩, ⟨145, true, (135121/1000000)⟩, ⟨138, true, (174383/1000000)⟩, ⟨569, true, (176327/500000)⟩, ⟨249, true, (90567/125000)⟩, ⟨124, true, (772811/1000000)⟩, ⟨167, true, (172961/1000000)⟩, ⟨127, true, (68677/250000)⟩, ⟨469, false, (18097/31250)⟩, ⟨145, false, (321813/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (274497/627500)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 41, 42, 43, 44, 46, 47, 48, 49, 53, 54, 55, 57, 59, 62, 65, 66, 69, 70, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [64, 32, 87, 88, 48, 16], ⟨269, true, (188407/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [65, 33, 88, 89, 64, 46], ⟨146, false, (286159/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 16, 2, 90, 91, 85, 48], ⟨368, true, (20327/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [66, 81, 54, 20, 66], ⟨127, false, (417171/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [67, 82, 55, 21, 66, 48], ⟨279, false, (371557/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [68, 83, 56, 22, 34, 89], ⟨347, true, (154217/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [69, 84, 57, 23, 95, 89, 52], ⟨378, true, (127013/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [70, 85, 58, 24, 22, 65], ⟨178, false, (306091/1000000)⟩⟩]
def state85 : List Endpoint := [⟨178, false, (306091/1000000)⟩, ⟨378, true, (127013/1000000)⟩, ⟨347, true, (154217/500000)⟩, ⟨279, false, (371557/1000000)⟩, ⟨127, false, (417171/1000000)⟩, ⟨368, true, (20327/200000)⟩, ⟨146, false, (286159/500000)⟩, ⟨269, true, (188407/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 58, 39, 86, 87, 85, 55], ⟨579, true, (135193/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [66, 84, 49, 50, 58, 24, 53], ⟨127, true, (277101/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [67, 85, 50, 51, 94, 56, 53], ⟨137, true, (237369/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [68, 86, 51, 52, 25, 48, 20], ⟨167, true, (174691/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [67, 87, 3, 18, 48, 9, 47], ⟨367, true, (124341/1000000)⟩⟩, ⟨.polynomial 60, [0, 89], ⟨35, true, (724191/1000000)⟩⟩, ⟨.polynomial 0, [90, 21], ⟨58, true, (154807/200000)⟩⟩, ⟨.polynomial 61, [100, 3], ⟨124, true, (774541/1000000)⟩⟩]
def state86 : List Endpoint := [⟨124, true, (774541/1000000)⟩, ⟨58, true, (154807/200000)⟩, ⟨35, true, (724191/1000000)⟩, ⟨367, true, (124341/1000000)⟩, ⟨167, true, (174691/1000000)⟩, ⟨137, true, (237369/1000000)⟩, ⟨127, true, (277101/1000000)⟩, ⟨579, true, (135193/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 62, [101, 18], ⟨249, true, (90653/125000)⟩⟩, ⟨.polynomial 119, [44, 107, 24], ⟨78, true, (102139/250000)⟩⟩, ⟨.polynomial 70, [21, 18, 99], ⟨123, true, (43167/100000)⟩⟩, ⟨.polynomial 72, [105, 9, 47], ⟨125, true, (7736/15625)⟩⟩, ⟨.polynomial 74, [105, 46, 27], ⟨278, true, (48321/125000)⟩⟩, ⟨.polynomial 75, [47, 20, 22], ⟨289, true, (515801/1000000)⟩⟩, ⟨.polynomial 76, [16, 46, 62], ⟨349, true, (571917/1000000)⟩⟩, ⟨.polynomial 77, [101, 54, 11], ⟨146, true, (89603/200000)⟩⟩]
def state87 : List Endpoint := [⟨146, true, (89603/200000)⟩, ⟨349, true, (571917/1000000)⟩, ⟨289, true, (515801/1000000)⟩, ⟨278, true, (48321/125000)⟩, ⟨125, true, (7736/15625)⟩, ⟨123, true, (43167/100000)⟩, ⟨78, true, (102139/250000)⟩, ⟨249, true, (90653/125000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 77, [22, 102, 12], ⟨467, false, (304627/1000000)⟩⟩, ⟨.polynomial 127, [56, 65, 27], ⟨469, true, (441551/1000000)⟩⟩, ⟨.polynomial 79, [54, 102, 14], ⟨156, true, (196347/500000)⟩⟩, ⟨.polynomial 80, [103, 18, 29], ⟨569, true, (353567/1000000)⟩⟩, ⟨.polynomial 120, [122, 13, 51, 67, 101], ⟨28, true, (15841/125000)⟩⟩, ⟨.polynomial 124, [14, 120, 54, 49, 95], ⟨15, true, (52109/250000)⟩⟩, ⟨.polynomial 3, [14, 117, 118, 10, 94], ⟨126, true, (204541/1000000)⟩⟩, ⟨.polynomial 83, [115, 28, 114, 112, 36], ⟨138, true, (35249/200000)⟩⟩]
def state88 : List Endpoint := [⟨138, true, (35249/200000)⟩, ⟨126, true, (204541/1000000)⟩, ⟨15, true, (52109/250000)⟩, ⟨28, true, (15841/125000)⟩, ⟨569, true, (353567/1000000)⟩, ⟨156, true, (196347/500000)⟩, ⟨469, true, (441551/1000000)⟩, ⟨467, false, (304627/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 115, [115, 67, 9, 29, 37], ⟨389, true, (79319/500000)⟩⟩, ⟨.polynomial 9, [62, 46, 17, 116, 43], ⟨248, true, (110521/500000)⟩⟩, ⟨.polynomial 107, [52, 76, 18, 113, 96], ⟨145, true, (135513/1000000)⟩⟩, ⟨.polynomial 15, [127, 68, 20, 111, 104], ⟨578, true, (19173/100000)⟩⟩, ⟨.polynomial 16, [129, 78, 127, 20, 107], ⟨129, true, (109407/1000000)⟩⟩, ⟨.polynomial 108, [18, 45, 0, 26, 33], ⟨139, true, (83201/500000)⟩⟩, ⟨.polynomial 85, [22, 115, 1, 3, 57], ⟨149, true, (111601/1000000)⟩⟩, ⟨.polynomial 128, [61, 36, 129, 75, 60], ⟨36, true, (1836/15625)⟩⟩]
def state89 : List Endpoint := [⟨36, true, (1836/15625)⟩, ⟨149, true, (111601/1000000)⟩, ⟨139, true, (83201/500000)⟩, ⟨129, true, (109407/1000000)⟩, ⟨578, true, (19173/100000)⟩, ⟨145, true, (135513/1000000)⟩, ⟨248, true, (110521/500000)⟩, ⟨389, true, (79319/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨36, true, (1836/15625)⟩, ⟨149, true, (111601/1000000)⟩, ⟨139, true, (83201/500000)⟩, ⟨129, true, (109407/1000000)⟩, ⟨578, true, (19173/100000)⟩, ⟨145, true, (135513/1000000)⟩, ⟨248, true, (110521/500000)⟩, ⟨389, true, (79319/500000)⟩, ⟨138, true, (35249/200000)⟩, ⟨126, true, (204541/1000000)⟩, ⟨15, true, (52109/250000)⟩, ⟨28, true, (15841/125000)⟩, ⟨569, true, (353567/1000000)⟩, ⟨156, true, (196347/500000)⟩, ⟨469, true, (441551/1000000)⟩, ⟨467, false, (304627/1000000)⟩, ⟨146, true, (89603/200000)⟩, ⟨289, true, (515801/1000000)⟩, ⟨278, true, (48321/125000)⟩, ⟨78, true, (102139/250000)⟩, ⟨249, true, (90653/125000)⟩, ⟨124, true, (774541/1000000)⟩, ⟨58, true, (154807/200000)⟩, ⟨35, true, (724191/1000000)⟩, ⟨167, true, (174691/1000000)⟩, ⟨137, true, (237369/1000000)⟩, ⟨127, true, (277101/1000000)⟩, ⟨178, false, (306091/1000000)⟩, ⟨378, true, (127013/1000000)⟩, ⟨279, false, (371557/1000000)⟩, ⟨127, false, (417171/1000000)⟩, ⟨368, true, (20327/200000)⟩, ⟨146, false, (286159/500000)⟩, ⟨689, true, (208011/1000000)⟩, ⟨679, true, (62687/500000)⟩, ⟨236, true, (134793/1000000)⟩, ⟨578, false, (188609/500000)⟩, ⟨678, true, (34837/200000)⟩, ⟨179, true, (25163/250000)⟩, ⟨169, true, (119937/1000000)⟩, ⟨168, false, (67929/200000)⟩, ⟨468, true, (55701/250000)⟩, ⟨148, true, (252923/500000)⟩, ⟨247, true, (91581/250000)⟩, ⟨245, true, (21001/50000)⟩, ⟨18, true, (9183/20000)⟩, ⟨568, false, (114031/250000)⟩, ⟨56, true, (327371/1000000)⟩, ⟨59, true, (60279/250000)⟩, ⟨234, true, (235531/1000000)⟩, ⟨279, true, (6781/31250)⟩, ⟨456, true, (11701/50000)⟩, ⟨178, true, (17567/100000)⟩, ⟨168, true, (33947/200000)⟩, ⟨358, true, (173/1600)⟩, ⟨469, false, (18097/31250)⟩, ⟨145, false, (321813/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (274497/627500)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24, 25, 26, 28, 29, 30, 32, 33, 35, 36, 37, 38, 41, 42, 43, 44, 47, 48, 49, 51, 52, 53, 57, 58, 60, 61, 62, 65, 69, 70, 72, 74, 77, 78, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 116, [47, 53, 91, 13, 46], ⟨16, true, (201889/1000000)⟩⟩, ⟨.polynomial 132, [48, 34, 92, 13, 47], ⟨69, true, (221383/1000000)⟩⟩, ⟨.polynomial 129, [91, 14, 90, 16, 59], ⟨269, true, (37797/200000)⟩⟩, ⟨.polynomial 133, [92, 40, 89, 44, 18], ⟨268, true, (121197/1000000)⟩⟩, ⟨.polynomial 134, [97, 22, 23, 91, 40], ⟨27, true, (196031/1000000)⟩⟩, ⟨.polynomial 117, [48, 57, 23, 84, 35], ⟨478, true, (60109/250000)⟩⟩, ⟨.polynomial 109, [49, 44, 56, 85, 36], ⟨479, true, (68379/500000)⟩⟩, ⟨.polynomial 121, [18, 61, 29, 97, 70], ⟨38, true, (26037/250000)⟩⟩]
def state90 : List Endpoint := [⟨38, true, (26037/250000)⟩, ⟨479, true, (68379/500000)⟩, ⟨478, true, (60109/250000)⟩, ⟨27, true, (196031/1000000)⟩, ⟨268, true, (121197/1000000)⟩, ⟨269, true, (37797/200000)⟩, ⟨69, true, (221383/1000000)⟩, ⟨16, true, (201889/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 19, [0, 89, 30, 92, 79], ⟨358, true, (54231/500000)⟩⟩, ⟨.polynomial 88, [12, 85, 26, 47, 38], ⟨189, true, (16711/100000)⟩⟩, ⟨.polynomial 21, [92, 32, 41, 20, 18, 57, 84], ⟨168, true, (1377/8000)⟩⟩, ⟨.polynomial 22, [39, 59, 87, 34, 18, 104, 81], ⟨379, true, (32153/250000)⟩⟩, ⟨.polynomial 24, [95, 103, 25, 4, 94, 34, 81], ⟨356, true, (109697/500000)⟩⟩, ⟨.polynomial 25, [95, 33, 52, 62, 15, 102, 78], ⟨369, true, (63417/500000)⟩⟩, ⟨.polynomial 27, [90, 35, 4, 57, 52, 20, 78], ⟨178, true, (177407/1000000)⟩⟩, ⟨.polynomial 30, [62, 23, 106, 98, 37, 97, 88], ⟨568, true, (137881/500000)⟩⟩]
def state91 : List Endpoint := [⟨568, true, (137881/500000)⟩, ⟨178, true, (177407/1000000)⟩, ⟨369, true, (63417/500000)⟩, ⟨356, true, (109697/500000)⟩, ⟨379, true, (32153/250000)⟩, ⟨168, true, (1377/8000)⟩, ⟨189, true, (16711/100000)⟩, ⟨358, true, (54231/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 32, [105, 41, 102, 101, 59, 98, 83], ⟨467, true, (180631/1000000)⟩⟩, ⟨.polynomial 135, [38, 48, 59, 52, 23, 99, 79], ⟨346, true, (10337/50000)⟩⟩, ⟨.polynomial 94, [104, 19, 52, 39, 15, 97, 50], ⟨279, true, (109259/500000)⟩⟩, ⟨.polynomial 126, [103, 28, 25, 101, 109, 35, 59], ⟨234, true, (59801/250000)⟩⟩, ⟨.polynomial 95, [71, 58, 32, 99, 100, 44, 75], ⟨157, true, (31377/250000)⟩⟩, ⟨.polynomial 130, [68, 6, 98, 66, 114, 10, 79], ⟨67, true, (144241/1000000)⟩⟩, ⟨.polynomial 122, [32, 98, 100, 41, 114, 26, 49], ⟨59, true, (122857/500000)⟩⟩, ⟨.polynomial 41, [18, 116, 110], ⟨25, true, (382031/1000000)⟩⟩]
def state92 : List Endpoint := [⟨25, true, (382031/1000000)⟩, ⟨59, true, (122857/500000)⟩, ⟨67, true, (144241/1000000)⟩, ⟨157, true, (31377/250000)⟩, ⟨234, true, (59801/250000)⟩, ⟨279, true, (109259/500000)⟩, ⟨346, true, (10337/50000)⟩, ⟨467, true, (180631/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨25, true, (382031/1000000)⟩, ⟨59, true, (122857/500000)⟩, ⟨67, true, (144241/1000000)⟩, ⟨157, true, (31377/250000)⟩, ⟨234, true, (59801/250000)⟩, ⟨279, true, (109259/500000)⟩, ⟨346, true, (10337/50000)⟩, ⟨467, true, (180631/1000000)⟩, ⟨568, true, (137881/500000)⟩, ⟨178, true, (177407/1000000)⟩, ⟨369, true, (63417/500000)⟩, ⟨356, true, (109697/500000)⟩, ⟨379, true, (32153/250000)⟩, ⟨168, true, (1377/8000)⟩, ⟨189, true, (16711/100000)⟩, ⟨358, true, (54231/500000)⟩, ⟨38, true, (26037/250000)⟩, ⟨479, true, (68379/500000)⟩, ⟨478, true, (60109/250000)⟩, ⟨268, true, (121197/1000000)⟩, ⟨269, true, (37797/200000)⟩, ⟨69, true, (221383/1000000)⟩, ⟨16, true, (201889/1000000)⟩, ⟨36, true, (1836/15625)⟩, ⟨149, true, (111601/1000000)⟩, ⟨139, true, (83201/500000)⟩, ⟨129, true, (109407/1000000)⟩, ⟨578, true, (19173/100000)⟩, ⟨145, true, (135513/1000000)⟩, ⟨389, true, (79319/500000)⟩, ⟨138, true, (35249/200000)⟩, ⟨126, true, (204541/1000000)⟩, ⟨569, true, (353567/1000000)⟩, ⟨124, true, (774541/1000000)⟩, ⟨58, true, (154807/200000)⟩, ⟨167, true, (174691/1000000)⟩, ⟨127, true, (277101/1000000)⟩, ⟨378, true, (127013/1000000)⟩, ⟨146, false, (286159/500000)⟩, ⟨689, true, (208011/1000000)⟩, ⟨236, true, (134793/1000000)⟩, ⟨678, true, (34837/200000)⟩, ⟨245, true, (21001/50000)⟩, ⟨456, true, (11701/50000)⟩, ⟨469, false, (18097/31250)⟩, ⟨145, false, (321813/1000000)⟩, ⟨456, false, (195639/500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (274497/627500)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 36, 45, 46, 48, 50, 52, 56, 57, 59, 61, 68, 75, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 45, [79, 2, 64], ⟨56, true, (330241/1000000)⟩⟩, ⟨.polynomial 110, [59, 78, 9], ⟨56, false, (507733/1000000)⟩⟩, ⟨.polynomial 110, [1, 60, 79], ⟨568, false, (226627/500000)⟩⟩, ⟨.polynomial 47, [25, 80, 16], ⟨18, true, (233507/500000)⟩⟩, ⟨.polynomial 118, [6, 81, 45], ⟨78, true, (205713/500000)⟩⟩, ⟨.polynomial 136, [82, 26, 44], ⟨89, true, (261197/500000)⟩⟩, ⟨.polynomial 99, [46, 37, 74], ⟨123, true, (216167/500000)⟩⟩, ⟨.polynomial 100, [49, 60, 52], ⟨125, false, (48643/62500)⟩⟩]
def state93 : List Endpoint := [⟨125, false, (48643/62500)⟩, ⟨123, true, (216167/500000)⟩, ⟨89, true, (261197/500000)⟩, ⟨78, true, (205713/500000)⟩, ⟨18, true, (233507/500000)⟩, ⟨568, false, (226627/500000)⟩, ⟨56, false, (507733/1000000)⟩, ⟨56, true, (330241/1000000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 51, [83, 80, 15], ⟨247, true, (366631/1000000)⟩⟩, ⟨.polynomial 101, [82, 45, 12], ⟨125, true, (495609/1000000)⟩⟩, ⟨.polynomial 53, [41, 29, 23], ⟨128, true, (497863/1000000)⟩⟩, ⟨.polynomial 56, [77, 18, 46], ⟨146, true, (224161/500000)⟩⟩, ⟨.polynomial 103, [78, 30, 21], ⟨148, true, (510843/1000000)⟩⟩, ⟨.polynomial 137, [16, 40, 22], ⟨158, true, (98929/200000)⟩⟩, ⟨.polynomial 131, [1, 52], ⟨468, true, (225051/1000000)⟩⟩, ⟨.polynomial 59, [43], ⟨134, false, (864487/1000000)⟩⟩]
def state94 : List Endpoint := [⟨134, false, (864487/1000000)⟩, ⟨468, true, (225051/1000000)⟩, ⟨158, true, (98929/200000)⟩, ⟨148, true, (510843/1000000)⟩, ⟨146, true, (224161/500000)⟩, ⟨128, true, (497863/1000000)⟩, ⟨125, true, (495609/1000000)⟩, ⟨247, true, (366631/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [76, 84, 38, 39, 11, 53, 25], ⟨678, true, (88031/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [77, 85, 39, 40, 11, 46, 31], ⟨689, true, (211403/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [16, 82, 20, 97, 52, 26], ⟨578, true, (6009/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,4, true⟩, [77, 27, 96, 18, 81, 68, 89], ⟨346, false, (218581/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [78, 28, 97, 19, 77, 6], ⟨168, false, (168451/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [79, 29, 98, 20, 99, 86, 35], ⟨169, true, (60461/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [80, 3, 17, 101, 100, 87, 36], ⟨179, true, (100863/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [80, 36, 100, 45, 104, 16, 99], ⟨236, true, (13491/100000)⟩⟩]
def state95 : List Endpoint := [⟨236, true, (13491/100000)⟩, ⟨179, true, (100863/1000000)⟩, ⟨169, true, (60461/500000)⟩, ⟨168, false, (168451/500000)⟩, ⟨346, false, (218581/500000)⟩, ⟨578, true, (6009/31250)⟩, ⟨689, true, (211403/1000000)⟩, ⟨678, true, (88031/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 92, 55, 0, 29, 36, 1], ⟨679, true, (126041/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [79, 68, 99, 100, 58, 15], ⟨126, true, (102311/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [80, 69, 100, 101, 79, 54], ⟨146, false, (114451/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [80, 15, 1, 102, 80], ⟨126, false, (335173/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [81, 16, 2, 103, 104, 98, 58], ⟨368, true, (12729/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [82, 95, 65, 20, 82], ⟨127, false, (13027/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [83, 96, 66, 21, 82, 56], ⟨279, false, (371099/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [84, 97, 67, 22, 35, 102], ⟨347, true, (309061/1000000)⟩⟩]
def state96 : List Endpoint := [⟨347, true, (309061/1000000)⟩, ⟨279, false, (371099/1000000)⟩, ⟨127, false, (13027/31250)⟩, ⟨368, true, (12729/125000)⟩, ⟨126, false, (335173/1000000)⟩, ⟨146, false, (114451/200000)⟩, ⟨126, true, (102311/500000)⟩, ⟨679, true, (126041/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [85, 98, 68, 23, 108, 102, 62], ⟨378, true, (6391/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [86, 99, 69, 24, 22, 81], ⟨178, false, (152649/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 69, 41, 100, 101, 99, 66], ⟨579, true, (67673/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [82, 98, 52, 53, 68, 24, 61], ⟨127, true, (139517/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [83, 99, 53, 54, 107, 66, 61], ⟨137, true, (238603/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [84, 100, 54, 55, 43, 8, 47], ⟨367, true, (125093/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [85, 101, 55, 56, 26, 51, 16], ⟨167, true, (176171/1000000)⟩⟩, ⟨.polynomial 60, [1, 103], ⟨35, true, (724943/1000000)⟩⟩]
def state97 : List Endpoint := [⟨35, true, (724943/1000000)⟩, ⟨167, true, (176171/1000000)⟩, ⟨367, true, (125093/1000000)⟩, ⟨137, true, (238603/1000000)⟩, ⟨127, true, (139517/500000)⟩, ⟨579, true, (67673/500000)⟩, ⟨178, false, (152649/500000)⟩, ⟨378, true, (6391/50000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨35, true, (724943/1000000)⟩, ⟨167, true, (176171/1000000)⟩, ⟨137, true, (238603/1000000)⟩, ⟨127, true, (139517/500000)⟩, ⟨579, true, (67673/500000)⟩, ⟨178, false, (152649/500000)⟩, ⟨378, true, (6391/50000)⟩, ⟨347, true, (309061/1000000)⟩, ⟨279, false, (371099/1000000)⟩, ⟨127, false, (13027/31250)⟩, ⟨368, true, (12729/125000)⟩, ⟨126, false, (335173/1000000)⟩, ⟨146, false, (114451/200000)⟩, ⟨126, true, (102311/500000)⟩, ⟨679, true, (126041/1000000)⟩, ⟨236, true, (13491/100000)⟩, ⟨179, true, (100863/1000000)⟩, ⟨169, true, (60461/500000)⟩, ⟨168, false, (168451/500000)⟩, ⟨346, false, (218581/500000)⟩, ⟨689, true, (211403/1000000)⟩, ⟨678, true, (88031/500000)⟩, ⟨134, false, (864487/1000000)⟩, ⟨468, true, (225051/1000000)⟩, ⟨148, true, (510843/1000000)⟩, ⟨247, true, (366631/1000000)⟩, ⟨125, false, (48643/62500)⟩, ⟨18, true, (233507/500000)⟩, ⟨568, false, (226627/500000)⟩, ⟨56, false, (507733/1000000)⟩, ⟨56, true, (330241/1000000)⟩, ⟨25, true, (382031/1000000)⟩, ⟨59, true, (122857/500000)⟩, ⟨67, true, (144241/1000000)⟩, ⟨157, true, (31377/250000)⟩, ⟨234, true, (59801/250000)⟩, ⟨279, true, (109259/500000)⟩, ⟨467, true, (180631/1000000)⟩, ⟨568, true, (137881/500000)⟩, ⟨178, true, (177407/1000000)⟩, ⟨369, true, (63417/500000)⟩, ⟨356, true, (109697/500000)⟩, ⟨379, true, (32153/250000)⟩, ⟨168, true, (1377/8000)⟩, ⟨358, true, (54231/500000)⟩, ⟨38, true, (26037/250000)⟩, ⟨479, true, (68379/500000)⟩, ⟨268, true, (121197/1000000)⟩, ⟨269, true, (37797/200000)⟩, ⟨149, true, (111601/1000000)⟩, ⟨245, true, (21001/50000)⟩, ⟨469, false, (18097/31250)⟩, ⟨456, false, (195639/500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨345, false, (274497/627500)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 31, 32, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 59, 60, 64, 82, 84, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.polynomial 0, [69, 21], ⟨58, true, (96989/125000)⟩⟩, ⟨.polynomial 61, [78, 2], ⟨124, true, (776021/1000000)⟩⟩, ⟨.polynomial 62, [79, 16], ⟨249, true, (725891/1000000)⟩⟩, ⟨.polynomial 119, [36, 85, 24], ⟨78, true, (413303/1000000)⟩⟩, ⟨.polynomial 70, [19, 17, 77], ⟨123, true, (108133/250000)⟩⟩, ⟨.polynomial 72, [83, 8, 39], ⟨125, true, (248771/500000)⟩⟩, ⟨.polynomial 74, [83, 53, 27], ⟨278, true, (390259/1000000)⟩⟩, ⟨.polynomial 75, [54, 55, 27], ⟨289, true, (104317/200000)⟩⟩]
def state98 : List Endpoint := [⟨289, true, (104317/200000)⟩, ⟨278, true, (390259/1000000)⟩, ⟨125, true, (248771/500000)⟩, ⟨123, true, (108133/250000)⟩, ⟨78, true, (413303/1000000)⟩, ⟨249, true, (725891/1000000)⟩, ⟨124, true, (776021/1000000)⟩, ⟨58, true, (96989/125000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 76, [15, 50, 54], ⟨349, true, (574431/1000000)⟩⟩, ⟨.polynomial 77, [80, 46, 10], ⟨146, true, (224901/500000)⟩⟩, ⟨.polynomial 77, [22, 81, 11], ⟨467, false, (75771/250000)⟩⟩, ⟨.polynomial 127, [48, 57, 25], ⟨469, true, (44343/100000)⟩⟩, ⟨.polynomial 79, [46, 81, 13], ⟨156, true, (394679/1000000)⟩⟩, ⟨.polynomial 80, [82, 17, 27], ⟨569, true, (354387/1000000)⟩⟩, ⟨.polynomial 120, [100, 13, 45, 59, 80], ⟨28, true, (63861/500000)⟩⟩, ⟨.polynomial 124, [14, 98, 47, 42, 76], ⟨15, true, (213249/1000000)⟩⟩]
def state99 : List Endpoint := [⟨15, true, (213249/1000000)⟩, ⟨28, true, (63861/500000)⟩, ⟨569, true, (354387/1000000)⟩, ⟨156, true, (394679/1000000)⟩, ⟨469, true, (44343/100000)⟩, ⟨467, false, (75771/250000)⟩, ⟨146, true, (224901/500000)⟩, ⟨349, true, (574431/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 3, [14, 95, 96, 10, 75], ⟨126, true, (51293/250000)⟩⟩, ⟨.polynomial 83, [93, 27, 92, 90, 36], ⟨138, true, (1111/6250)⟩⟩, ⟨.polynomial 115, [93, 58, 9, 28, 37], ⟨389, true, (160789/1000000)⟩⟩, ⟨.polynomial 9, [54, 43, 17, 94, 41], ⟨248, true, (224833/1000000)⟩⟩, ⟨.polynomial 107, [70, 69, 18, 92, 77], ⟨145, true, (135819/1000000)⟩⟩, ⟨.polynomial 15, [105, 59, 20, 90, 50], ⟨578, true, (24079/125000)⟩⟩, ⟨.polynomial 16, [107, 71, 105, 20, 86], ⟨129, true, (27407/250000)⟩⟩, ⟨.polynomial 108, [18, 39, 0, 25, 32], ⟨139, true, (83701/500000)⟩⟩]
def state100 : List Endpoint := [⟨139, true, (83701/500000)⟩, ⟨129, true, (27407/250000)⟩, ⟨578, true, (24079/125000)⟩, ⟨145, true, (135819/1000000)⟩, ⟨248, true, (224833/1000000)⟩, ⟨389, true, (160789/1000000)⟩, ⟨138, true, (1111/6250)⟩, ⟨126, true, (51293/250000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 85, [22, 94, 1, 3, 50], ⟨149, true, (5593/50000)⟩⟩, ⟨.polynomial 128, [55, 35, 107, 66, 53], ⟨36, true, (11921/100000)⟩⟩, ⟨.polynomial 116, [56, 69, 108, 13, 54], ⟨16, true, (206391/1000000)⟩⟩, ⟨.polynomial 138, [57, 48, 109, 96, 55], ⟨67, true, (921/6250)⟩⟩, ⟨.polynomial 132, [58, 48, 110, 14, 56], ⟨69, true, (113371/500000)⟩⟩, ⟨.polynomial 139, [109, 16, 108, 19, 40], ⟨456, true, (234317/1000000)⟩⟩, ⟨.polynomial 129, [110, 16, 109, 18, 82], ⟨269, true, (189627/1000000)⟩⟩, ⟨.polynomial 133, [111, 52, 108, 54, 20], ⟨268, true, (123079/1000000)⟩⟩]
def state101 : List Endpoint := [⟨268, true, (123079/1000000)⟩, ⟨269, true, (189627/1000000)⟩, ⟨456, true, (234317/1000000)⟩, ⟨69, true, (113371/500000)⟩, ⟨67, true, (921/6250)⟩, ⟨16, true, (206391/1000000)⟩, ⟨36, true, (11921/100000)⟩, ⟨149, true, (5593/50000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 117, [57, 71, 25, 103, 41], ⟨478, true, (243093/1000000)⟩⟩, ⟨.polynomial 109, [58, 49, 69, 104, 42], ⟨479, true, (68729/500000)⟩⟩, ⟨.polynomial 121, [19, 78, 33, 115, 90], ⟨38, true, (104543/1000000)⟩⟩, ⟨.polynomial 88, [12, 103, 27, 51, 43], ⟨189, true, (169237/1000000)⟩⟩, ⟨.polynomial 21, [109, 35, 46, 20, 18, 66, 102], ⟨168, true, (87039/500000)⟩⟩, ⟨.polynomial 22, [43, 69, 105, 37, 18, 121, 100], ⟨379, true, (32453/250000)⟩⟩, ⟨.polynomial 24, [112, 120, 25, 3, 111, 37, 100], ⟨356, true, (220107/1000000)⟩⟩, ⟨.polynomial 25, [112, 36, 56, 74, 15, 119, 97], ⟨369, true, (127783/1000000)⟩⟩]
def state102 : List Endpoint := [⟨369, true, (127783/1000000)⟩, ⟨356, true, (220107/1000000)⟩, ⟨379, true, (32453/250000)⟩, ⟨168, true, (87039/500000)⟩, ⟨189, true, (169237/1000000)⟩, ⟨38, true, (104543/1000000)⟩, ⟨479, true, (68729/500000)⟩, ⟨478, true, (243093/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def kept103 : List Endpoint := [⟨369, true, (127783/1000000)⟩, ⟨356, true, (220107/1000000)⟩, ⟨379, true, (32453/250000)⟩, ⟨168, true, (87039/500000)⟩, ⟨189, true, (169237/1000000)⟩, ⟨479, true, (68729/500000)⟩, ⟨478, true, (243093/1000000)⟩, ⟨268, true, (123079/1000000)⟩, ⟨269, true, (189627/1000000)⟩, ⟨456, true, (234317/1000000)⟩, ⟨69, true, (113371/500000)⟩, ⟨67, true, (921/6250)⟩, ⟨16, true, (206391/1000000)⟩, ⟨36, true, (11921/100000)⟩, ⟨149, true, (5593/50000)⟩, ⟨139, true, (83701/500000)⟩, ⟨129, true, (27407/250000)⟩, ⟨578, true, (24079/125000)⟩, ⟨145, true, (135819/1000000)⟩, ⟨248, true, (224833/1000000)⟩, ⟨389, true, (160789/1000000)⟩, ⟨138, true, (1111/6250)⟩, ⟨126, true, (51293/250000)⟩, ⟨15, true, (213249/1000000)⟩, ⟨569, true, (354387/1000000)⟩, ⟨146, true, (224901/500000)⟩, ⟨78, true, (413303/1000000)⟩, ⟨124, true, (776021/1000000)⟩, ⟨58, true, (96989/125000)⟩, ⟨167, true, (176171/1000000)⟩, ⟨137, true, (238603/1000000)⟩, ⟨127, true, (139517/500000)⟩, ⟨178, false, (152649/500000)⟩, ⟨378, true, (6391/50000)⟩, ⟨368, true, (12729/125000)⟩, ⟨146, false, (114451/200000)⟩, ⟨679, true, (126041/1000000)⟩, ⟨236, true, (13491/100000)⟩, ⟨179, true, (100863/1000000)⟩, ⟨168, false, (168451/500000)⟩, ⟨689, true, (211403/1000000)⟩, ⟨678, true, (88031/500000)⟩, ⟨148, true, (510843/1000000)⟩, ⟨247, true, (366631/1000000)⟩, ⟨125, false, (48643/62500)⟩, ⟨56, true, (330241/1000000)⟩, ⟨469, false, (18097/31250)⟩, ⟨456, false, (195639/500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨345, false, (274497/627500)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (12968445191/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked103 : references state102 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 30, 36, 38, 39, 41, 42, 43, 45, 46, 50, 52, 54, 55, 56, 58, 60, 61, 64, 65, 66, 70, 91, 92, 93, 94, 95, 97, 98, 99, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept103 := by decide +kernel

def steps103 : List Step := [⟨.polynomial 27, [60, 27, 4, 43, 38, 19, 51], ⟨178, true, (89501/500000)⟩⟩, ⟨.polynomial 30, [46, 22, 75, 67, 29, 66, 59], ⟨568, true, (277551/1000000)⟩⟩, ⟨.polynomial 32, [74, 32, 71, 70, 45, 67, 56], ⟨467, true, (11303/62500)⟩⟩, ⟨.polynomial 135, [30, 37, 45, 40, 22, 68, 53], ⟨346, true, (41691/200000)⟩⟩, ⟨.polynomial 94, [73, 18, 40, 31, 12, 67, 39], ⟨279, true, (219917/1000000)⟩⟩, ⟨.polynomial 126, [72, 27, 24, 70, 78, 30, 44], ⟨234, true, (121433/500000)⟩⟩, ⟨.polynomial 95, [15, 44, 30, 69, 70, 35, 52], ⟨157, true, (25203/200000)⟩⟩, ⟨.polynomial 122, [30, 67, 69, 33, 82, 24, 39], ⟨59, true, (12477/50000)⟩⟩]
def state103 : List Endpoint := [⟨59, true, (12477/50000)⟩, ⟨157, true, (25203/200000)⟩, ⟨234, true, (121433/500000)⟩, ⟨279, true, (219917/1000000)⟩, ⟨346, true, (41691/200000)⟩, ⟨467, true, (11303/62500)⟩, ⟨568, true, (277551/1000000)⟩, ⟨178, true, (89501/500000)⟩] ++ kept103
theorem checked103 : replayWithCorners facts clauses kept103 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 45, [84, 19, 69], ⟨56, true, (4167/12500)⟩⟩, ⟨.polynomial 110, [65, 83, 7], ⟨56, false, (63243/125000)⟩⟩, ⟨.polynomial 110, [1, 66, 84], ⟨568, false, (90027/200000)⟩⟩, ⟨.polynomial 118, [22, 85, 52], ⟨78, true, (208211/500000)⟩⟩, ⟨.polynomial 136, [86, 22, 52], ⟨89, true, (106229/200000)⟩⟩, ⟨.polynomial 99, [50, 35, 78], ⟨123, true, (216541/500000)⟩⟩, ⟨.polynomial 49, [86, 85, 23], ⟨245, true, (420317/1000000)⟩⟩, ⟨.polynomial 51, [87, 84, 12], ⟨247, true, (5732/15625)⟩⟩]
def state104 : List Endpoint := [⟨247, true, (5732/15625)⟩, ⟨245, true, (420317/1000000)⟩, ⟨123, true, (216541/500000)⟩, ⟨89, true, (106229/200000)⟩, ⟨78, true, (208211/500000)⟩, ⟨568, false, (90027/200000)⟩, ⟨56, false, (63243/125000)⟩, ⟨56, true, (4167/12500)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 101, [86, 47, 9], ⟨125, true, (498049/1000000)⟩⟩, ⟨.polynomial 53, [39, 24, 20], ⟨128, true, (502329/1000000)⟩⟩, ⟨.polynomial 56, [81, 15, 47], ⟨146, true, (450019/1000000)⟩⟩, ⟨.polynomial 103, [82, 25, 18], ⟨148, true, (103019/200000)⟩⟩, ⟨.polynomial 137, [13, 37, 19], ⟨158, true, (497649/1000000)⟩⟩, ⟨.polynomial 59, [39], ⟨134, false, (864181/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 87, 34, 35, 10, 55, 21], ⟨678, true, (177731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [81, 88, 35, 36, 10, 43, 27], ⟨689, true, (107251/500000)⟩⟩]
def state105 : List Endpoint := [⟨689, true, (107251/500000)⟩, ⟨678, true, (177731/1000000)⟩, ⟨134, false, (864181/1000000)⟩, ⟨158, true, (497649/1000000)⟩, ⟨148, true, (103019/200000)⟩, ⟨146, true, (450019/1000000)⟩, ⟨128, true, (502329/1000000)⟩, ⟨125, true, (498049/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [14, 85, 35, 100, 52, 22], ⟨578, true, (96821/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,4, true⟩, [81, 23, 99, 16, 84, 74, 92], ⟨346, false, (433901/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [82, 24, 100, 17, 81, 5], ⟨168, false, (20869/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [83, 25, 101, 18, 102, 89, 31], ⟨169, true, (24399/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [84, 3, 16, 104, 84], ⟨578, false, (367073/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [85, 4, 17, 105, 104, 91, 33], ⟨179, true, (101089/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [85, 33, 104, 42, 108, 16, 103], ⟨236, true, (67501/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [85, 96, 53, 0, 26, 33, 1], ⟨679, true, (63381/500000)⟩⟩]
def state106 : List Endpoint := [⟨679, true, (63381/500000)⟩, ⟨236, true, (67501/500000)⟩, ⟨179, true, (101089/1000000)⟩, ⟨578, false, (367073/1000000)⟩, ⟨169, true, (24399/200000)⟩, ⟨168, false, (20869/62500)⟩, ⟨346, false, (433901/1000000)⟩, ⟨578, true, (96821/500000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def kept107 : List Endpoint := [⟨679, true, (63381/500000)⟩, ⟨236, true, (67501/500000)⟩, ⟨179, true, (101089/1000000)⟩, ⟨578, false, (367073/1000000)⟩, ⟨169, true, (24399/200000)⟩, ⟨168, false, (20869/62500)⟩, ⟨346, false, (433901/1000000)⟩, ⟨689, true, (107251/500000)⟩, ⟨678, true, (177731/1000000)⟩, ⟨134, false, (864181/1000000)⟩, ⟨148, true, (103019/200000)⟩, ⟨146, true, (450019/1000000)⟩, ⟨128, true, (502329/1000000)⟩, ⟨125, true, (498049/1000000)⟩, ⟨247, true, (5732/15625)⟩, ⟨245, true, (420317/1000000)⟩, ⟨568, false, (90027/200000)⟩, ⟨56, true, (4167/12500)⟩, ⟨59, true, (12477/50000)⟩, ⟨157, true, (25203/200000)⟩, ⟨234, true, (121433/500000)⟩, ⟨279, true, (219917/1000000)⟩, ⟨346, true, (41691/200000)⟩, ⟨467, true, (11303/62500)⟩, ⟨178, true, (89501/500000)⟩, ⟨369, true, (127783/1000000)⟩, ⟨356, true, (220107/1000000)⟩, ⟨379, true, (32453/250000)⟩, ⟨168, true, (87039/500000)⟩, ⟨479, true, (68729/500000)⟩, ⟨478, true, (243093/1000000)⟩, ⟨268, true, (123079/1000000)⟩, ⟨269, true, (189627/1000000)⟩, ⟨456, true, (234317/1000000)⟩, ⟨67, true, (921/6250)⟩, ⟨149, true, (5593/50000)⟩, ⟨139, true, (83701/500000)⟩, ⟨129, true, (27407/250000)⟩, ⟨145, true, (135819/1000000)⟩, ⟨138, true, (1111/6250)⟩, ⟨569, true, (354387/1000000)⟩, ⟨124, true, (776021/1000000)⟩, ⟨167, true, (176171/1000000)⟩, ⟨127, true, (139517/500000)⟩, ⟨125, false, (48643/62500)⟩, ⟨456, false, (195639/500000)⟩, ⟨489, false, (2669082459/3937562500)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9092260260988209/15750250000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked107 : references state106 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 43, 46, 47, 48, 50, 53, 56, 59, 61, 63, 76, 79, 80, 83, 84, 85, 86, 88, 89, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept107 := by decide +kernel

def steps107 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [49, 33, 63, 64, 41, 13], ⟨126, true, (102627/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [50, 34, 64, 65, 49, 39], ⟨146, false, (286103/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [50, 13, 1, 66, 50], ⟨126, false, (83369/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 14, 2, 67, 68, 62, 42], ⟨368, true, (101993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [52, 60, 47, 18, 52], ⟨127, false, (416647/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [53, 61, 48, 19, 52, 42], ⟨279, false, (370763/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [54, 62, 49, 20, 26, 66], ⟨347, true, (309617/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [55, 63, 50, 21, 72, 66, 46], ⟨378, true, (5139/40000)⟩⟩]
def state107 : List Endpoint := [⟨378, true, (5139/40000)⟩, ⟨347, true, (309617/1000000)⟩, ⟨279, false, (370763/1000000)⟩, ⟨127, false, (416647/1000000)⟩, ⟨368, true, (101993/1000000)⟩, ⟨126, false, (83369/250000)⟩, ⟨146, false, (286103/500000)⟩, ⟨126, true, (102627/500000)⟩] ++ kept107
theorem checked107 : replayWithCorners facts clauses kept107 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 50, 31, 64, 65, 63, 48], ⟨579, true, (67741/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [55, 62, 38, 39, 50, 21, 46], ⟨127, true, (280689/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [56, 63, 39, 40, 70, 49, 46], ⟨137, true, (239581/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [57, 64, 40, 41, 33, 7, 36], ⟨367, true, (15731/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [58, 65, 41, 42, 23, 40, 16], ⟨167, true, (4439/25000)⟩⟩, ⟨.polynomial 60, [1, 67], ⟨35, true, (362849/500000)⟩⟩, ⟨.polynomial 0, [68, 22], ⟨58, true, (777581/1000000)⟩⟩, ⟨.polynomial 61, [76, 2], ⟨124, true, (77741/100000)⟩⟩]
def state108 : List Endpoint := [⟨124, true, (77741/100000)⟩, ⟨58, true, (777581/1000000)⟩, ⟨35, true, (362849/500000)⟩, ⟨167, true, (4439/25000)⟩, ⟨367, true, (15731/125000)⟩, ⟨137, true, (239581/1000000)⟩, ⟨127, true, (280689/1000000)⟩, ⟨579, true, (67741/500000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 119, [50, 82, 24], ⟨78, true, (418091/1000000)⟩⟩, ⟨.polynomial 72, [79, 7, 36], ⟨125, true, (62463/125000)⟩⟩, ⟨.polynomial 74, [79, 49, 26], ⟨278, true, (39381/100000)⟩⟩, ⟨.polynomial 75, [50, 51, 26], ⟨289, true, (65901/125000)⟩⟩, ⟨.polynomial 76, [13, 47, 49], ⟨349, true, (576887/1000000)⟩⟩, ⟨.polynomial 77, [77, 44, 8], ⟨146, true, (28213/62500)⟩⟩, ⟨.polynomial 127, [45, 51, 22], ⟨469, true, (111267/250000)⟩⟩, ⟨.polynomial 79, [42, 77, 10], ⟨156, true, (15863/40000)⟩⟩]
def state109 : List Endpoint := [⟨156, true, (15863/40000)⟩, ⟨469, true, (111267/250000)⟩, ⟨146, true, (28213/62500)⟩, ⟨349, true, (576887/1000000)⟩, ⟨289, true, (65901/125000)⟩, ⟨278, true, (39381/100000)⟩, ⟨125, true, (62463/125000)⟩, ⟨78, true, (418091/1000000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 80, [78, 15, 24], ⟨569, true, (88811/250000)⟩⟩, ⟨.polynomial 3, [9, 88, 89, 7, 74], ⟨126, true, (12859/62500)⟩⟩, ⟨.polynomial 115, [85, 51, 5, 22, 32], ⟨389, true, (162991/1000000)⟩⟩, ⟨.polynomial 9, [47, 37, 11, 86, 36], ⟨248, true, (114211/500000)⟩⟩, ⟨.polynomial 107, [43, 63, 12, 85, 75], ⟨145, true, (2127/15625)⟩⟩, ⟨.polynomial 16, [98, 64, 96, 13, 81], ⟨129, true, (109831/1000000)⟩⟩, ⟨.polynomial 85, [14, 85, 0, 1, 74], ⟨149, true, (22421/200000)⟩⟩, ⟨.polynomial 128, [48, 27, 97, 57, 47], ⟨36, true, (7563/62500)⟩⟩]
def state110 : List Endpoint := [⟨36, true, (7563/62500)⟩, ⟨149, true, (22421/200000)⟩, ⟨129, true, (109831/1000000)⟩, ⟨145, true, (2127/15625)⟩, ⟨248, true, (114211/500000)⟩, ⟨389, true, (162991/1000000)⟩, ⟨126, true, (12859/62500)⟩, ⟨569, true, (88811/250000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def kept111 : List Endpoint := [⟨36, true, (7563/62500)⟩, ⟨149, true, (22421/200000)⟩, ⟨129, true, (109831/1000000)⟩, ⟨248, true, (114211/500000)⟩, ⟨389, true, (162991/1000000)⟩, ⟨126, true, (12859/62500)⟩, ⟨569, true, (88811/250000)⟩, ⟨156, true, (15863/40000)⟩, ⟨469, true, (111267/250000)⟩, ⟨146, true, (28213/62500)⟩, ⟨289, true, (65901/125000)⟩, ⟨278, true, (39381/100000)⟩, ⟨78, true, (418091/1000000)⟩, ⟨124, true, (77741/100000)⟩, ⟨58, true, (777581/1000000)⟩, ⟨35, true, (362849/500000)⟩, ⟨137, true, (239581/1000000)⟩, ⟨127, true, (280689/1000000)⟩, ⟨579, true, (67741/500000)⟩, ⟨378, true, (5139/40000)⟩, ⟨279, false, (370763/1000000)⟩, ⟨127, false, (416647/1000000)⟩, ⟨126, false, (83369/250000)⟩, ⟨146, false, (286103/500000)⟩, ⟨679, true, (63381/500000)⟩, ⟨236, true, (67501/500000)⟩, ⟨179, true, (101089/1000000)⟩, ⟨578, false, (367073/1000000)⟩, ⟨168, false, (20869/62500)⟩, ⟨678, true, (177731/1000000)⟩, ⟨247, true, (5732/15625)⟩, ⟨568, false, (90027/200000)⟩, ⟨56, true, (4167/12500)⟩, ⟨59, true, (12477/50000)⟩, ⟨279, true, (219917/1000000)⟩, ⟨178, true, (89501/500000)⟩, ⟨168, true, (87039/500000)⟩, ⟨456, false, (195639/500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked111 : references state110 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 21, 22, 23, 24, 26, 27, 29, 30, 32, 33, 34, 35, 37, 40, 46, 48, 49, 50, 53, 56, 60, 77, 79, 80, 82, 83, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102] = some kept111 := by decide +kernel

def steps111 : List Step := [⟨.polynomial 116, [32, 36, 54, 7, 31], ⟨16, true, (52713/250000)⟩⟩, ⟨.polynomial 139, [53, 8, 52, 10, 23], ⟨456, true, (118243/500000)⟩⟩, ⟨.polynomial 129, [54, 8, 53, 10, 39], ⟨269, true, (9511/50000)⟩⟩, ⟨.polynomial 134, [59, 14, 15, 53, 30], ⟨27, true, (205699/1000000)⟩⟩, ⟨.polynomial 140, [60, 33, 16, 47, 31], ⟨67, true, (75477/500000)⟩⟩, ⟨.polynomial 117, [35, 40, 16, 50, 26], ⟨478, true, (245509/1000000)⟩⟩, ⟨.polynomial 109, [36, 32, 40, 51, 27], ⟨479, true, (69047/500000)⟩⟩, ⟨.polynomial 88, [9, 49, 17, 33, 27], ⟨189, true, (171293/1000000)⟩⟩]
def state111 : List Endpoint := [⟨189, true, (171293/1000000)⟩, ⟨479, true, (69047/500000)⟩, ⟨478, true, (245509/1000000)⟩, ⟨67, true, (75477/500000)⟩, ⟨27, true, (205699/1000000)⟩, ⟨269, true, (9511/50000)⟩, ⟨456, true, (118243/500000)⟩, ⟨16, true, (52713/250000)⟩] ++ kept111
theorem checked111 : replayWithCorners facts clauses kept111 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 22, [27, 41, 50, 23, 12, 64, 49], ⟨379, true, (130871/1000000)⟩⟩, ⟨.polynomial 27, [51, 22, 1, 39, 35, 12, 47], ⟨178, true, (45131/250000)⟩⟩, ⟨.polynomial 32, [62, 26, 59, 58, 40, 56, 50], ⟨467, true, (22627/125000)⟩⟩, ⟨.polynomial 94, [60, 12, 35, 24, 8, 56, 34], ⟨279, true, (221357/1000000)⟩⟩, ⟨.polynomial 126, [59, 17, 15, 58, 65, 21, 40], ⟨234, true, (61663/250000)⟩⟩, ⟨.polynomial 41, [9, 69, 63], ⟨25, true, (391699/1000000)⟩⟩, ⟨.polynomial 141, [14, 13, 60], ⟨13, true, (21243/50000)⟩⟩, ⟨.polynomial 45, [71, 10, 58], ⟨56, true, (168477/500000)⟩⟩]
def state112 : List Endpoint := [⟨56, true, (168477/500000)⟩, ⟨13, true, (21243/50000)⟩, ⟨25, true, (391699/1000000)⟩, ⟨234, true, (61663/250000)⟩, ⟨279, true, (221357/1000000)⟩, ⟨467, true, (22627/125000)⟩, ⟨178, true, (45131/250000)⟩, ⟨379, true, (130871/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def kept113 : List Endpoint := [⟨56, true, (168477/500000)⟩, ⟨13, true, (21243/50000)⟩, ⟨25, true, (391699/1000000)⟩, ⟨234, true, (61663/250000)⟩, ⟨279, true, (221357/1000000)⟩, ⟨467, true, (22627/125000)⟩, ⟨178, true, (45131/250000)⟩, ⟨379, true, (130871/1000000)⟩, ⟨479, true, (69047/500000)⟩, ⟨478, true, (245509/1000000)⟩, ⟨67, true, (75477/500000)⟩, ⟨269, true, (9511/50000)⟩, ⟨456, true, (118243/500000)⟩, ⟨149, true, (22421/200000)⟩, ⟨126, true, (12859/62500)⟩, ⟨569, true, (88811/250000)⟩, ⟨469, true, (111267/250000)⟩, ⟨124, true, (77741/100000)⟩, ⟨58, true, (777581/1000000)⟩, ⟨35, true, (362849/500000)⟩, ⟨127, true, (280689/1000000)⟩, ⟨579, true, (67741/500000)⟩, ⟨236, true, (67501/500000)⟩, ⟨678, true, (177731/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (265976605757/392187500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked113 : references state112 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 17, 21, 22, 24, 29, 30, 31, 33, 34, 41, 45, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73] = some kept113 := by decide +kernel

def steps113 : List Step := [⟨.polynomial 118, [10, 37, 23], ⟨78, true, (84337/200000)⟩⟩, ⟨.polynomial 99, [23, 15, 30], ⟨123, true, (216873/500000)⟩⟩, ⟨.polynomial 49, [37, 36, 14], ⟨245, true, (211243/500000)⟩⟩, ⟨.polynomial 51, [38, 35, 8], ⟨247, true, (45877/125000)⟩⟩, ⟨.polynomial 142, [39, 15, 20], ⟨249, true, (22759/31250)⟩⟩, ⟨.polynomial 52, [38, 9, 26], ⟨259, true, (449839/1000000)⟩⟩, ⟨.polynomial 143, [15, 14, 31], ⟨489, true, (476603/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [31, 35, 27, 3, 10, 38], ⟨347, true, (310149/1000000)⟩⟩]
def state113 : List Endpoint := [⟨347, true, (310149/1000000)⟩, ⟨489, true, (476603/1000000)⟩, ⟨259, true, (449839/1000000)⟩, ⟨249, true, (22759/31250)⟩, ⟨247, true, (45877/125000)⟩, ⟨245, true, (211243/500000)⟩, ⟨123, true, (216873/500000)⟩, ⟨78, true, (84337/200000)⟩] ++ kept113
theorem checked113 : replayWithCorners facts clauses kept113 steps113 = some state113 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-362849/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-21243/50000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-777581/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-216873/500000),[])]
def factor4 : Polynomial := [((288757/500000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-22759/31250),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-77741/100000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-449839/1000000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-22421/200000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-88811/250000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-9511/50000),[])]
def factor13 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-310149/1000000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-221357/1000000),[])]
def factor15 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-168477/500000),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-45131/250000),[])]
def factor19 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-84337/200000),[])]
def factor21 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-45877/125000),[])]
def factor22 : Polynomial := [(1,[5]),(-1,[3])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,2,6,5) [7] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (-1,[4, 7]), (1,[0, 4]), (1,[6]), ((-449/1000),[])]
namespace CoordinateRelation28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor29 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-391699/1000000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-476603/1000000),[])]
def factor35 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-130871/1000000),[])]
def factor38 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation40
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (-1,[(0,6,7)]), (1,[(4,6,7)])]
end CoordinateRelation40
def factor40 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (1,[0, 6]), (-1,[0, 8]), (-1,[3, 6]), (-1,[9]), (1,[7]), (1,[3, 8])]
def factor41 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor42 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state113, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (362849/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((362849/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (21243/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((21243/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (777581/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((777581/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (216873/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((216873/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (211243/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((211243/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (22759/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((22759/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (77741/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((77741/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (449839/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((449839/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (22421/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((22421/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨569, true, (88811/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((88811/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (9511/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((9511/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (310149/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((310149/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (221357/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((221357/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (168477/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((168477/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (45131/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((45131/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (84337/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((84337/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (45877/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((45877/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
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
  · have he := p.projected_budgets.2.t8
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,5) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation28.terms (by simpa [CoordinateRelation28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (391699/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((391699/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (476603/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((476603/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (130871/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((130871/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation40.terms (by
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
      norm_num [CoordinateRelation40.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((134297/1000000),(335811/1000000)), ((3257/20000),(295133/1000000)), ((139077/200000),(85523/100000)), ((172584089/251000000),(765923/1000000)), ((343793/500000),(765923/1000000)), ((777549/1000000),(170851/200000)), ((20119/50000),(489037/1000000)), ((32139/125000),(329327/1000000)), ((225789/500000),(503487/1000000)), ((673297/1000000),(71819/100000)), ((17861/20000),1), ((134297/1000000),(32203/125000)), ((64587/500000),(235089/1000000)), ((187219/200000),1)]

def box0 : Box := [((31/251),(48971/125000)), ((31/251),(38163/100000)), ((61837/100000),(220/251)), ((172584089/251000000),(220/251)), ((139669/250000),(783799/1000000)), ((332329/500000),(220/251)), ((155361/500000),(110777/200000)), ((43301/200000),(110287/250000)), ((32331/100000),(83581/125000)), ((62307/125000),(156699/200000)), ((887149/1000000),1), ((31/251),(60111/200000)), ((31/251),(84763/250000)), ((163603/200000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(7551/12500)⟩, ⟨1,0,false,(48971/125000)⟩, ⟨2,10,true,(887149/1000000)⟩, ⟨2,11,false,(60111/200000)⟩, ⟨3,1,false,(38163/100000)⟩, ⟨3,2,true,(61837/100000)⟩, ⟨4,4,false,(783799/1000000)⟩, ⟨5,12,false,(84763/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((31/251),(38163/100000)), ((61837/100000),(220/251)), ((172584089/251000000),(220/251)), ((115383/200000),(783799/1000000)), ((716259/1000000),(429577/500000)), ((155361/500000),(110777/200000)), ((43301/200000),(110287/250000)), ((32331/100000),(83581/125000)), ((62307/125000),(156699/200000)), ((887149/1000000),1), ((31/251),(60111/200000)), ((31/251),(33039/100000)), ((879621/1000000),1)]
def cutGroup1 : List Cut := [⟨6,5,true,(716259/1000000)⟩, ⟨7,4,true,(17917/31250)⟩, ⟨7,12,false,(8349/25000)⟩, ⟨8,13,true,(204697/250000)⟩, ⟨9,5,false,(429577/500000)⟩, ⟨9,13,true,(879621/1000000)⟩, ⟨10,4,true,(115383/200000)⟩, ⟨10,12,false,(33039/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(48971/125000)), ((31/251),(38163/100000)), ((61837/100000),(220/251)), ((172584089/251000000),(220/251)), ((115383/200000),(783799/1000000)), ((716259/1000000),(429577/500000)), ((41017/125000),(273687/500000)), ((43301/200000),(77327/200000)), ((172431/500000),(599769/1000000)), ((62307/125000),(155311/200000)), ((887149/1000000),1), ((31/251),(60111/200000)), ((31/251),(33039/100000)), ((879621/1000000),1)]
def cutGroup2 : List Cut := [⟨11,6,false,(273687/500000)⟩, ⟨12,6,true,(12549/40000)⟩, ⟨13,8,false,(158261/250000)⟩, ⟨14,8,true,(172431/500000)⟩, ⟨15,8,false,(599769/1000000)⟩, ⟨16,9,false,(155311/200000)⟩, ⟨17,6,true,(41017/125000)⟩, ⟨17,7,false,(77327/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(48971/125000)), ((31/251),(38163/100000)), ((61837/100000),(873581/1000000)), ((172584089/251000000),(429577/500000)), ((115383/200000),(783799/1000000)), ((716259/1000000),(429577/500000)), ((41017/125000),(273687/500000)), ((43301/200000),(77327/200000)), ((70119/200000),(289819/500000)), ((549531/1000000),(155311/200000)), ((887149/1000000),1), ((31/251),(60111/200000)), ((31/251),(33039/100000)), ((879621/1000000),1)]
def cutGroup3 : List Cut := [⟨18,9,true,(16219/31250)⟩, ⟨19,8,true,(70119/200000)⟩, ⟨19,9,true,(529837/1000000)⟩, ⟨20,9,true,(54519/100000)⟩, ⟨21,8,false,(289819/500000)⟩, ⟨21,9,true,(549531/1000000)⟩, ⟨22,3,false,(429577/500000)⟩, ⟨23,2,false,(873581/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((12447/100000),(48971/125000)), ((139143/1000000),(38163/100000)), ((343793/500000),(873581/1000000)), ((172584089/251000000),(783799/1000000)), ((343793/500000),(783799/1000000)), ((716259/1000000),(429577/500000)), ((66757/200000),(273687/500000)), ((43301/200000),(77327/200000)), ((70119/200000),(289819/500000)), ((549531/1000000),(155311/200000)), ((887149/1000000),1), ((31/251),(60111/200000)), ((126419/1000000),(33039/100000)), ((879621/1000000),1)]
def cutGroup4 : List Cut := [⟨24,12,true,(126419/1000000)⟩, ⟨25,1,true,(126419/1000000)⟩, ⟨26,3,false,(783799/1000000)⟩, ⟨26,4,true,(343793/500000)⟩, ⟨27,6,true,(66757/200000)⟩, ⟨28,2,true,(343793/500000)⟩, ⟨29,0,true,(12447/100000)⟩, ⟨30,1,true,(139143/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12447/100000),(93203/250000)), ((139143/1000000),(335259/1000000)), ((344137/500000),(873581/1000000)), ((172584089/251000000),(783799/1000000)), ((343793/500000),(783799/1000000)), ((716259/1000000),(429577/500000)), ((66757/200000),(273687/500000)), ((43301/200000),(77327/200000)), ((70119/200000),(289819/500000)), ((549531/1000000),(155311/200000)), ((887263/1000000),1), ((126627/1000000),(66731/250000)), ((25317/200000),(33039/100000)), ((879621/1000000),1)]
def cutGroup5 : List Cut := [⟨0,2,true,(344137/500000)⟩, ⟨1,0,false,(93203/250000)⟩, ⟨2,10,true,(887263/1000000)⟩, ⟨2,11,false,(66731/250000)⟩, ⟨31,12,true,(25317/200000)⟩, ⟨32,11,true,(126627/1000000)⟩, ⟨3,1,false,(368729/1000000)⟩, ⟨4,1,false,(335259/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((12447/100000),(93203/250000)), ((139143/1000000),(335259/1000000)), ((344137/500000),(171697/200000)), ((172584089/251000000),(783799/1000000)), ((343793/500000),(388347/500000)), ((774187/1000000),(214237/250000)), ((66757/200000),(273687/500000)), ((43301/200000),(77327/200000)), ((70119/200000),(289819/500000)), ((549531/1000000),(155311/200000)), ((887263/1000000),1), ((126627/1000000),(66507/250000)), ((25317/200000),(19491/62500)), ((116341/125000),1)]
def cutGroup6 : List Cut := [⟨4,4,false,(388347/500000)⟩, ⟨6,5,true,(774187/1000000)⟩, ⟨7,12,false,(65371/200000)⟩, ⟨33,2,false,(171697/200000)⟩, ⟨34,11,false,(66507/250000)⟩, ⟨34,12,false,(19491/62500)⟩, ⟨9,5,false,(214237/250000)⟩, ⟨9,13,true,(116341/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((12447/100000),(93203/250000)), ((139143/1000000),(335259/1000000)), ((344137/500000),(171697/200000)), ((172584089/251000000),(783799/1000000)), ((343793/500000),(388347/500000)), ((774187/1000000),(214237/250000)), ((351819/1000000),(133267/250000)), ((218211/1000000),(369439/1000000)), ((38333/100000),(289819/500000)), ((549531/1000000),(184573/250000)), ((887263/1000000),1), ((126627/1000000),(66507/250000)), ((25317/200000),(19491/62500)), ((116341/125000),1)]
def cutGroup7 : List Cut := [⟨11,6,false,(133267/250000)⟩, ⟨14,8,true,(87687/250000)⟩, ⟨16,9,false,(184573/250000)⟩, ⟨17,6,true,(171839/500000)⟩, ⟨17,7,false,(369439/1000000)⟩, ⟨35,7,true,(218211/1000000)⟩, ⟨36,6,true,(351819/1000000)⟩, ⟨37,8,true,(38333/100000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((32321/250000),(93203/250000)), ((139143/1000000),(335259/1000000)), ((344137/500000),(857911/1000000)), ((172584089/251000000),(783799/1000000)), ((343793/500000),(388347/500000)), ((774187/1000000),(214237/250000)), ((351819/1000000),(133267/250000)), ((218211/1000000),(369439/1000000)), ((212143/500000),(52971/100000)), ((128841/200000),(184573/250000)), ((887263/1000000),1), ((32321/250000),(66507/250000)), ((25317/200000),(19491/62500)), ((116341/125000),1)]
def cutGroup8 : List Cut := [⟨18,9,true,(110921/200000)⟩, ⟨19,8,true,(212143/500000)⟩, ⟨19,9,true,(71759/125000)⟩, ⟨21,8,false,(52971/100000)⟩, ⟨21,9,true,(128841/200000)⟩, ⟨38,0,true,(32321/250000)⟩, ⟨39,11,true,(32321/250000)⟩, ⟨23,2,false,(857911/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((32347/250000),(180861/500000)), ((3257/20000),(335259/1000000)), ((139077/200000),(857911/1000000)), ((172584089/251000000),(388347/500000)), ((343793/500000),(388347/500000)), ((774187/1000000),(214237/250000)), ((75047/200000),(133267/250000)), ((32139/125000),(369439/1000000)), ((212143/500000),(52971/100000)), ((128841/200000),(184573/250000)), ((887263/1000000),1), ((32321/250000),(66507/250000)), ((63903/500000),(19491/62500)), ((116341/125000),1)]
def cutGroup9 : List Cut := [⟨24,12,true,(63903/500000)⟩, ⟨26,3,false,(388347/500000)⟩, ⟨40,7,true,(32139/125000)⟩, ⟨27,6,true,(75047/200000)⟩, ⟨29,0,true,(32347/250000)⟩, ⟨30,1,true,(3257/20000)⟩, ⟨0,2,true,(139077/200000)⟩, ⟨1,0,false,(180861/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((32347/250000),(180861/500000)), ((3257/20000),(335259/1000000)), ((139077/200000),(427671/500000)), ((172584089/251000000),(388347/500000)), ((343793/500000),(765923/1000000)), ((777549/1000000),(214237/250000)), ((75047/200000),(133267/250000)), ((32139/125000),(369439/1000000)), ((212143/500000),(52971/100000)), ((128841/200000),(184573/250000)), ((17861/20000),1), ((133801/1000000),(32203/125000)), ((7989/62500),(19491/62500)), ((116341/125000),1)]
def cutGroup10 : List Cut := [⟨2,10,true,(17861/20000)⟩, ⟨2,11,false,(264689/1000000)⟩, ⟨31,12,true,(7989/62500)⟩, ⟨32,11,true,(133801/1000000)⟩, ⟨4,4,false,(765923/1000000)⟩, ⟨6,5,true,(777549/1000000)⟩, ⟨33,2,false,(427671/500000)⟩, ⟨34,11,false,(32203/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((32347/250000),(180861/500000)), ((3257/20000),(330361/1000000)), ((139077/200000),(427671/500000)), ((172584089/251000000),(388347/500000)), ((343793/500000),(765923/1000000)), ((777549/1000000),(170851/200000)), ((189931/500000),(489037/1000000)), ((32139/125000),(369439/1000000)), ((212143/500000),(52971/100000)), ((128841/200000),(728347/1000000)), ((17861/20000),1), ((133801/1000000),(32203/125000)), ((7989/62500),(28773/100000)), ((187219/200000),1)]
def cutGroup11 : List Cut := [⟨34,12,false,(4622/15625)⟩, ⟨9,5,false,(170851/200000)⟩, ⟨9,13,true,(187219/200000)⟩, ⟨10,12,false,(28773/100000)⟩, ⟨11,6,false,(489037/1000000)⟩, ⟨41,1,false,(330361/1000000)⟩, ⟨41,6,true,(189931/500000)⟩, ⟨16,9,false,(728347/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((32347/250000),(335811/1000000)), ((3257/20000),(295133/1000000)), ((139077/200000),(427671/500000)), ((172584089/251000000),(388347/500000)), ((343793/500000),(765923/1000000)), ((777549/1000000),(170851/200000)), ((20119/50000),(489037/1000000)), ((32139/125000),(329327/1000000)), ((225789/500000),(52971/100000)), ((128841/200000),(71819/100000)), ((17861/20000),1), ((133801/1000000),(32203/125000)), ((7989/62500),(235089/1000000)), ((187219/200000),1)]
def cutGroup12 : List Cut := [⟨17,6,true,(20119/50000)⟩, ⟨17,7,false,(329327/1000000)⟩, ⟨42,8,true,(450009/1000000)⟩, ⟨42,9,false,(71819/100000)⟩, ⟨35,0,false,(335811/1000000)⟩, ⟨36,1,false,(295133/1000000)⟩, ⟨19,8,true,(225789/500000)⟩, ⟨19,12,false,(235089/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨21,8,false,(503487/1000000)⟩, ⟨21,9,true,(673297/1000000)⟩, ⟨38,0,true,(134297/1000000)⟩, ⟨39,11,true,(134297/1000000)⟩, ⟨23,2,false,(85523/100000)⟩, ⟨24,12,true,(64587/500000)⟩, ⟨26,3,false,(765923/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state113, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state113, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor40.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor40 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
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
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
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
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hkept103 := retain_endpoints hstate102 retainChecked103
  have hstate103 := replayWithCorners_sound hs hx hr hkept103 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hkept107 := retain_endpoints hstate106 retainChecked107
  have hstate107 := replayWithCorners_sound hs hx hr hkept107 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hkept111 := retain_endpoints hstate110 retainChecked111
  have hstate111 := replayWithCorners_sound hs hx hr hkept111 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hkept113 := retain_endpoints hstate112 retainChecked113
  have hstate113 := replayWithCorners_sound hs hx hr hkept113 checked113
  exact coordinate_false p hbox hs hstate113


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨3,(172584089/251000000),false⟩)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmmpmpmpmpmm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpmpmpmmh
