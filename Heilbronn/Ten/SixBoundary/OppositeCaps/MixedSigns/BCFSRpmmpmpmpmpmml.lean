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

/-! The scalar contradiction of the BC/FS route Rpmmpmpmpmpmml. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpmpmpmml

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

def splitBox : Box := [((31/251),(111611/250000)), ((31/251),(209961/500000)), ((1844/3125),(220/251)), ((249339/500000),(172584089/251000000)), ((139669/250000),(220/251)), ((332329/500000),(220/251)), ((155361/500000),(110777/200000)), ((43301/200000),(110287/250000)), ((32331/100000),(83581/125000)), ((62307/125000),(156699/200000)), ((53461/62500),1), ((31/251),(84549/250000)), ((31/251),(435159/1000000)), ((163603/200000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-488743448455041/7875125000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-1315761677/10000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-34991265697/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-42245522841/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((16140689183/502000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((1454343781080283/63001000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((20691320123459/31375000000000))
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

def seeds : List Endpoint := [⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (2124690380051779/3937562500000000)⟩, ⟨148, false, (9277597982029/15687500000000)⟩, ⟨458, false, (738252792063/2510000000000)⟩, ⟨139, false, (73186224783061/125500000000000)⟩, ⟨138, false, (27396999339/49023437500)⟩, ⟨349, false, (143864707467241/196878125000000)⟩, ⟨134, false, (150016265029/196093750000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨125, false, (25833706541/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (1557424979/3150050000)⟩, ⟨124, false, (53750106759/63001000000)⟩, ⟨245, false, (20691320123459/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (32618392821/63001000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (141584089/251000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51785972179/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5180285043/7875125000)⟩, ⟨25, false, (19570339500079/31375000000000)⟩, ⟨24, false, (13747391382169/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨568, true, (42245522841/250000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (6375058555469/15687500000000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (2139629043815403/12600200000000000)⟩, ⟨145, true, (14372532873459/62750000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (65156779/125500000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (175527405679/500000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (12949881084351/31375000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (5195734364981/15687500000000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (15238865583/125000000000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (97281650358671/984390625000000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (2124690380051779/3937562500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((2124690380051779/3937562500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (9277597982029/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((9277597982029/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (738252792063/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((738252792063/2510000000000))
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
    cap_seed hs (3,4,9) true (143864707467241/196878125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((143864707467241/196878125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (150016265029/196093750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((150016265029/196093750000))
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
    cap_seed hs (2,4,8) false (1557424979/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((1557424979/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (53750106759/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((53750106759/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (20691320123459/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((20691320123459/31375000000000))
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
    cap_seed hs (2,3,4) true (32618392821/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((32618392821/63001000000))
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
    cap_seed hs (0,4,8) false (141584089/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((141584089/251000000))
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
    cap_seed hs (0,3,9) true (51785972179/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51785972179/63001000000))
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
    cap_seed hs (0,3,4) true (5180285043/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((5180285043/7875125000))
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
    cap_seed hs (0,2,4) true (13747391382169/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((13747391382169/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (42245522841/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-42245522841/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (6375058555469/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-6375058555469/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (2139629043815403/12600200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-2139629043815403/12600200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (14372532873459/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-14372532873459/62750000000000))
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
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (65156779/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-65156779/125500000))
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
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (5195734364981/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-5195734364981/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (1,[124, 457]), (-1,[247, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 1 4 7 8 9
def clause : Clause := [[(-1,[478, 19]), (-1,[789, 14]), (1,[489, 17]), (-1,[479, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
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
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 4 7 8 9
def clause : Clause := [[(-1,[478, 139]), (-1,[789, 134]), (1,[489, 137]), (-1,[479, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 1 0 7 8 9
def clause : Clause := [[(-1,[78, 149]), (-1,[789, 14]), (-1,[89, 147]), (1,[79, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 1 5 7 8 9
def clause : Clause := [[(-1,[578, 149]), (-1,[789, 145]), (-1,[589, 147]), (1,[579, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (-1,[257, 89]), (-1,[57, 289]), (1,[27, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 8 9 2 4 1 7
def clause : Clause := [[(-1,[124, 789]), (-1,[147, 289]), (1,[127, 489]), (-1,[247, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 8 9 4 5 1 7
def clause : Clause := [[(-1,[145, 789]), (1,[157, 489]), (-1,[147, 589]), (-1,[457, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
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
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.supportPent (1,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.supportPent (9,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.supportPent (6,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C76

namespace C77
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨1,2,3,7,9⟩
def clause : Clause := [[(-1,[123, 179]), (1,[127, 139]), (-1,[129, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨9,2,1,7,8⟩
def clause : Clause := [[(-1,[129, 789]), (1,[279, 189]), (-1,[289, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 4 1 6 8 9
def clause : Clause := [[(-1,[168, 249]), (1,[689, 124]), (-1,[189, 246]), (-1,[169, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [[(1,[16, 258]), (-1,[168, 25]), (-1,[68, 125]), (-1,[18, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 5 7 0 6 8 9
def clause : Clause := [[(-1,[68, 579]), (-1,[689, 57]), (-1,[89, 567]), (1,[69, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 7 8 0 5 1 9
def clause : Clause := [[(-1,[15, 789]), (-1,[159, 78]), (-1,[19, 578]), (1,[59, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 7 9 0 4 1 8
def clause : Clause := [[(-1,[14, 789]), (1,[148, 79]), (-1,[18, 479]), (-1,[48, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 7 9 2 3 4 8
def clause : Clause := [[(-1,[234, 789]), (-1,[348, 279]), (1,[248, 379]), (-1,[238, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(-1,[245, 146]), (1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [[(1,[127, 189]), (-1,[128, 179]), (-1,[129, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (-1,[78, 179]), (1,[79, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [[(-1,[237, 147]), (-1,[247, 137]), (1,[127, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨8,3,4,6,9⟩
def clause : Clause := [[(-1,[348, 689]), (-1,[368, 489]), (1,[389, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (1,[689, 35]), (-1,[389, 56]), (-1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.supportPent (4,8,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C137

namespace C138
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(-1,[246, 678]), (-1,[267, 468]), (1,[268, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨8,3,4,1,6⟩
def clause : Clause := [[(-1,[348, 168]), (1,[138, 468]), (-1,[368, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨6,3,4,1,8⟩
def clause : Clause := [[(1,[346, 168]), (-1,[136, 468]), (-1,[368, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(-1,[127, 789]), (-1,[278, 179]), (1,[279, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 1 6 2 7 8 9
def clause : Clause := [[(-1,[278, 169]), (-1,[789, 126]), (1,[289, 167]), (-1,[279, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 1 8 0 5 6 7
def clause : Clause := [[(-1,[56, 178]), (-1,[567, 18]), (1,[67, 158]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause]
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
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C76.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C76.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C77.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C77.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,6,1) false (by decide +kernel) (by decide +kernel),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    signed_clause hs C145.terms (by
      have h := p.upper_area.2
      norm_num [C145.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 40], ⟨678, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [18, 64], ⟨167, false, (253313/1000000)⟩⟩, ⟨.polynomial 2, [73, 69, 52], ⟨245, true, (355809/1000000)⟩⟩, ⟨.polynomial 3, [18, 73, 48], ⟨279, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [71, 66, 43], ⟨258, true, (177491/500000)⟩⟩, ⟨.polynomial 5, [99, 85, 97, 91, 28], ⟨36, true, (105093/1000000)⟩⟩, ⟨.polynomial 6, [104, 70, 102, 75, 23], ⟨29, true, (53031/500000)⟩⟩, ⟨.polynomial 7, [79, 74, 78, 75, 25], ⟨126, true, (19509/125000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (19509/125000)⟩, ⟨29, true, (53031/500000)⟩, ⟨36, true, (105093/1000000)⟩, ⟨258, true, (177491/500000)⟩, ⟨279, false, (100899/200000)⟩, ⟨245, true, (355809/1000000)⟩, ⟨167, false, (253313/1000000)⟩, ⟨678, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [79, 73, 77, 75, 26], ⟨269, true, (137211/1000000)⟩⟩, ⟨.polynomial 9, [103, 66, 101, 68, 40], ⟨358, true, (1823/15625)⟩⟩, ⟨.polynomial 10, [104, 65, 4, 66, 39], ⟨356, true, (18737/100000)⟩⟩, ⟨.polynomial 11, [87, 68, 84, 69, 18], ⟨234, true, (66413/500000)⟩⟩, ⟨.polynomial 11, [88, 69, 85, 70, 33], ⟨138, true, (35843/250000)⟩⟩, ⟨.polynomial 12, [10, 60, 83, 64, 30], ⟨457, true, (113687/1000000)⟩⟩, ⟨.polynomial 13, [84, 60, 83, 61, 31], ⟨479, true, (53031/500000)⟩⟩, ⟨.polynomial 14, [101, 5, 99, 4, 45], ⟨568, true, (23187/125000)⟩⟩]
def state1 : List Endpoint := [⟨568, true, (23187/125000)⟩, ⟨479, true, (53031/500000)⟩, ⟨457, true, (113687/1000000)⟩, ⟨138, true, (35843/250000)⟩, ⟨234, true, (66413/500000)⟩, ⟨356, true, (18737/100000)⟩, ⟨358, true, (1823/15625)⟩, ⟨269, true, (137211/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [103, 54, 100, 57, 17], ⟨59, true, (30431/250000)⟩⟩, ⟨.polynomial 16, [102, 1, 101, 57, 41], ⟨578, true, (160963/1000000)⟩⟩, ⟨.polynomial 17, [114, 64, 100, 90, 45], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 18, [112, 60, 101, 75, 25], ⟨15, true, (2097/15625)⟩⟩, ⟨.polynomial 18, [113, 61, 102, 76, 45], ⟨139, true, (14823/125000)⟩⟩, ⟨.polynomial 19, [104, 62, 103, 63, 46], ⟨189, true, (96577/1000000)⟩⟩, ⟨.polynomial 20, [94, 63, 3, 73, 36], ⟨149, true, (52923/500000)⟩⟩, ⟨.polynomial 21, [93, 57, 84, 8, 19], ⟨478, true, (55043/500000)⟩⟩]
def state2 : List Endpoint := [⟨478, true, (55043/500000)⟩, ⟨149, true, (52923/500000)⟩, ⟨189, true, (96577/1000000)⟩, ⟨139, true, (14823/125000)⟩, ⟨15, true, (2097/15625)⟩, ⟨129, true, (243/2500)⟩, ⟨578, true, (160963/1000000)⟩, ⟨59, true, (30431/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [116, 73, 108, 81, 50], ⟨358, true, (130713/1000000)⟩⟩, ⟨.polynomial 23, [98, 69, 85, 82, 41], ⟨389, true, (59257/500000)⟩⟩, ⟨.polynomial 24, [81, 110, 79, 6, 13, 112, 56], ⟨168, true, (133513/1000000)⟩⟩, ⟨.polynomial 25, [79, 10, 61, 121, 1, 112, 50], ⟨379, true, (49563/500000)⟩⟩, ⟨.polynomial 26, [4, 110, 62, 119, 13, 111, 31], ⟨17, true, (121899/1000000)⟩⟩, ⟨.polynomial 27, [85, 109, 72, 121, 84, 113, 51], ⟨356, true, (191811/1000000)⟩⟩, ⟨.polynomial 28, [85, 99, 67, 18, 9, 101, 47], ⟨369, true, (20611/200000)⟩⟩, ⟨.polynomial 29, [67, 19, 3, 103, 10, 101, 46], ⟨137, true, (130327/1000000)⟩⟩]
def state3 : List Endpoint := [⟨137, true, (130327/1000000)⟩, ⟨369, true, (20611/200000)⟩, ⟨356, true, (191811/1000000)⟩, ⟨17, true, (121899/1000000)⟩, ⟨379, true, (49563/500000)⟩, ⟨168, true, (133513/1000000)⟩, ⟨389, true, (59257/500000)⟩, ⟨358, true, (130713/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [125, 99, 87, 129, 26, 100, 52], ⟨16, true, (126523/1000000)⟩⟩, ⟨.polynomial 31, [67, 30, 77, 99, 18, 28, 45], ⟨478, true, (32101/250000)⟩⟩, ⟨.polynomial 32, [124, 21, 114, 92, 122, 89, 63], ⟨468, true, (66337/500000)⟩⟩, ⟨.polynomial 33, [32, 90, 102, 93, 106, 91, 54], ⟨456, true, (40513/200000)⟩⟩, ⟨.polynomial 34, [107, 4, 99, 94, 106, 91, 55], ⟨467, true, (32709/250000)⟩⟩, ⟨.polynomial 35, [3, 16, 71, 95, 22, 24, 40], ⟨137, true, (3647/25000)⟩⟩, ⟨.polynomial 36, [117, 15, 72, 129, 116, 85, 42], ⟨79, true, (14589/100000)⟩⟩, ⟨.polynomial 37, [116, 86, 105, 97, 113, 90, 56], ⟨357, true, (40477/250000)⟩⟩]
def state4 : List Endpoint := [⟨357, true, (40477/250000)⟩, ⟨79, true, (14589/100000)⟩, ⟨137, true, (3647/25000)⟩, ⟨467, true, (32709/250000)⟩, ⟨456, true, (40513/200000)⟩, ⟨468, true, (66337/500000)⟩, ⟨478, true, (32101/250000)⟩, ⟨16, true, (126523/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨357, true, (40477/250000)⟩, ⟨79, true, (14589/100000)⟩, ⟨137, true, (3647/25000)⟩, ⟨467, true, (32709/250000)⟩, ⟨456, true, (40513/200000)⟩, ⟨468, true, (66337/500000)⟩, ⟨478, true, (32101/250000)⟩, ⟨16, true, (126523/1000000)⟩, ⟨369, true, (20611/200000)⟩, ⟨356, true, (191811/1000000)⟩, ⟨17, true, (121899/1000000)⟩, ⟨168, true, (133513/1000000)⟩, ⟨358, true, (130713/1000000)⟩, ⟨149, true, (52923/500000)⟩, ⟨189, true, (96577/1000000)⟩, ⟨139, true, (14823/125000)⟩, ⟨15, true, (2097/15625)⟩, ⟨129, true, (243/2500)⟩, ⟨578, true, (160963/1000000)⟩, ⟨479, true, (53031/500000)⟩, ⟨457, true, (113687/1000000)⟩, ⟨138, true, (35843/250000)⟩, ⟨269, true, (137211/1000000)⟩, ⟨126, true, (19509/125000)⟩, ⟨29, true, (53031/500000)⟩, ⟨36, true, (105093/1000000)⟩, ⟨167, false, (253313/1000000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (2124690380051779/3937562500000000)⟩, ⟨148, false, (9277597982029/15687500000000)⟩, ⟨458, false, (738252792063/2510000000000)⟩, ⟨349, false, (143864707467241/196878125000000)⟩, ⟨134, false, (150016265029/196093750000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨125, false, (25833706541/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (53750106759/63001000000)⟩, ⟨245, false, (20691320123459/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (32618392821/63001000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (141584089/251000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51785972179/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5180285043/7875125000)⟩, ⟨25, false, (19570339500079/31375000000000)⟩, ⟨24, false, (13747391382169/25100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (6375058555469/15687500000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (14372532873459/62750000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (65156779/125500000)⟩, ⟨289, true, (175527405679/500000000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (5195734364981/15687500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (97281650358671/984390625000000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 15, 17, 18, 19, 20, 21, 22, 25, 26, 27, 31, 32, 33, 34, 38, 39, 40, 41, 42, 43, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 87, 88, 89, 91, 94, 95, 96, 97, 98, 100, 101, 102, 103, 106, 107, 109, 110, 111, 112, 113, 114, 115, 118, 120, 121, 122, 124, 125, 126, 129, 130, 132, 134, 135, 136, 137, 138, 139] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [75, 13, 58, 83, 74, 65, 32], ⟨279, true, (3348/15625)⟩⟩, ⟨.polynomial 39, [19, 14, 59, 69, 62, 66, 33], ⟨579, true, (1087/10000)⟩⟩, ⟨.polynomial 40, [14, 91, 93, 71, 98, 64, 56], ⟨678, true, (97991/1000000)⟩⟩, ⟨.polynomial 41, [86, 62, 16, 80, 20, 6, 44], ⟨167, true, (6211/62500)⟩⟩, ⟨.polynomial 42, [17, 80, 21, 9, 84, 15, 46], ⟨689, true, (67629/500000)⟩⟩, ⟨.polynomial 43, [88, 63, 18, 80, 22, 11, 46], ⟨178, true, (3799/31250)⟩⟩, ⟨.polynomial 44, [79, 64, 27, 25, 78, 66, 38], ⟨379, true, (121979/1000000)⟩⟩, ⟨.polynomial 45, [107, 65, 85, 94, 99, 81, 35], ⟨27, true, (130991/1000000)⟩⟩]
def state5 : List Endpoint := [⟨27, true, (130991/1000000)⟩, ⟨379, true, (121979/1000000)⟩, ⟨178, true, (3799/31250)⟩, ⟨689, true, (67629/500000)⟩, ⟨167, true, (6211/62500)⟩, ⟨678, true, (97991/1000000)⟩, ⟨579, true, (1087/10000)⟩, ⟨279, true, (3348/15625)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [101, 66, 70, 95, 100, 3, 36], ⟨67, true, (6349/62500)⟩⟩, ⟨.polynomial 47, [92, 67, 74, 83, 90, 23, 40], ⟨127, true, (57513/250000)⟩⟩, ⟨.polynomial 48, [78, 68, 75, 71, 30, 24, 41], ⟨157, true, (107909/1000000)⟩⟩, ⟨.polynomial 49, [3, 103, 89], ⟨25, true, (316991/1000000)⟩⟩, ⟨.polynomial 50, [37, 3, 81], ⟨37, true, (299677/1000000)⟩⟩, ⟨.polynomial 51, [107, 23, 78], ⟨14, true, (307899/1000000)⟩⟩, ⟨.polynomial 52, [109, 102, 19], ⟨48, true, (159337/500000)⟩⟩, ⟨.polynomial 53, [109, 16, 34], ⟨49, true, (43119/125000)⟩⟩]
def state6 : List Endpoint := [⟨49, true, (43119/125000)⟩, ⟨48, true, (159337/500000)⟩, ⟨14, true, (307899/1000000)⟩, ⟨37, true, (299677/1000000)⟩, ⟨25, true, (316991/1000000)⟩, ⟨157, true, (107909/1000000)⟩, ⟨127, true, (57513/250000)⟩, ⟨67, true, (6349/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [108, 7, 78], ⟨56, true, (8987/31250)⟩⟩, ⟨.polynomial 55, [24, 105, 28], ⟨18, true, (88259/250000)⟩⟩, ⟨.polynomial 56, [9, 106, 15], ⟨78, true, (11703/40000)⟩⟩, ⟨.polynomial 57, [105, 42, 89], ⟨123, true, (42759/125000)⟩⟩, ⟨.polynomial 58, [106, 42, 28], ⟨239, true, (166633/500000)⟩⟩, ⟨.polynomial 59, [103, 100, 25], ⟨245, true, (77713/200000)⟩⟩, ⟨.polynomial 60, [64, 12, 87], ⟨247, false, (530111/1000000)⟩⟩, ⟨.polynomial 61, [105, 100, 26], ⟨247, true, (79209/250000)⟩⟩]
def state7 : List Endpoint := [⟨247, true, (79209/250000)⟩, ⟨247, false, (530111/1000000)⟩, ⟨245, true, (77713/200000)⟩, ⟨239, true, (166633/500000)⟩, ⟨123, true, (42759/125000)⟩, ⟨78, true, (11703/40000)⟩, ⟨18, true, (88259/250000)⟩, ⟨56, true, (8987/31250)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 62, [102, 14, 13], ⟨125, true, (430961/1000000)⟩⟩, ⟨.polynomial 63, [103, 24, 23], ⟨259, true, (103993/250000)⟩⟩, ⟨.polynomial 64, [49, 102, 37], ⟨128, true, (76517/200000)⟩⟩, ⟨.polynomial 65, [92, 30, 23], ⟨146, true, (80803/250000)⟩⟩, ⟨.polynomial 66, [93, 34, 22], ⟨148, true, (85743/250000)⟩⟩, ⟨.polynomial 67, [32, 48, 88], ⟨469, true, (164949/500000)⟩⟩, ⟨.polynomial 68, [48, 28, 88], ⟨589, true, (362663/1000000)⟩⟩, ⟨.polynomial 69, [132, 81], ⟨28, true, (125159/1000000)⟩⟩]
def state8 : List Endpoint := [⟨28, true, (125159/1000000)⟩, ⟨589, true, (362663/1000000)⟩, ⟨469, true, (164949/500000)⟩, ⟨148, true, (85743/250000)⟩, ⟨146, true, (80803/250000)⟩, ⟨128, true, (76517/200000)⟩, ⟨259, true, (103993/250000)⟩, ⟨125, true, (430961/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 70, [17, 89], ⟨248, true, (74029/500000)⟩⟩, ⟨.polynomial 71, [7, 89], ⟨59, true, (8117/50000)⟩⟩, ⟨.polynomial 72, [119, 11], ⟨234, true, (16803/125000)⟩⟩, ⟨.polynomial 73, [7, 67], ⟨168, true, (136361/1000000)⟩⟩, ⟨.polynomial 74, [6, 67], ⟨689, true, (9743/62500)⟩⟩, ⟨.polynomial 75, [63, 64], ⟨168, false, (347207/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [94, 116, 130, 30, 134, 122, 50], ⟨378, true, (25447/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [93, 48, 22, 64, 129, 54, 102], ⟨169, true, (50697/500000)⟩⟩]
def state9 : List Endpoint := [⟨169, true, (50697/500000)⟩, ⟨378, true, (25447/250000)⟩, ⟨168, false, (347207/1000000)⟩, ⟨689, true, (9743/62500)⟩, ⟨168, true, (136361/1000000)⟩, ⟨234, true, (16803/125000)⟩, ⟨59, true, (8117/50000)⟩, ⟨248, true, (74029/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨169, true, (50697/500000)⟩, ⟨378, true, (25447/250000)⟩, ⟨168, false, (347207/1000000)⟩, ⟨689, true, (9743/62500)⟩, ⟨168, true, (136361/1000000)⟩, ⟨234, true, (16803/125000)⟩, ⟨59, true, (8117/50000)⟩, ⟨248, true, (74029/500000)⟩, ⟨28, true, (125159/1000000)⟩, ⟨589, true, (362663/1000000)⟩, ⟨148, true, (85743/250000)⟩, ⟨146, true, (80803/250000)⟩, ⟨128, true, (76517/200000)⟩, ⟨125, true, (430961/1000000)⟩, ⟨247, true, (79209/250000)⟩, ⟨247, false, (530111/1000000)⟩, ⟨245, true, (77713/200000)⟩, ⟨239, true, (166633/500000)⟩, ⟨123, true, (42759/125000)⟩, ⟨78, true, (11703/40000)⟩, ⟨18, true, (88259/250000)⟩, ⟨56, true, (8987/31250)⟩, ⟨49, true, (43119/125000)⟩, ⟨48, true, (159337/500000)⟩, ⟨14, true, (307899/1000000)⟩, ⟨37, true, (299677/1000000)⟩, ⟨25, true, (316991/1000000)⟩, ⟨127, true, (57513/250000)⟩, ⟨67, true, (6349/62500)⟩, ⟨379, true, (121979/1000000)⟩, ⟨178, true, (3799/31250)⟩, ⟨279, true, (3348/15625)⟩, ⟨357, true, (40477/250000)⟩, ⟨79, true, (14589/100000)⟩, ⟨137, true, (3647/25000)⟩, ⟨467, true, (32709/250000)⟩, ⟨456, true, (40513/200000)⟩, ⟨16, true, (126523/1000000)⟩, ⟨369, true, (20611/200000)⟩, ⟨356, true, (191811/1000000)⟩, ⟨358, true, (130713/1000000)⟩, ⟨149, true, (52923/500000)⟩, ⟨139, true, (14823/125000)⟩, ⟨15, true, (2097/15625)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (35843/250000)⟩, ⟨126, true, (19509/125000)⟩, ⟨29, true, (53031/500000)⟩, ⟨36, true, (105093/1000000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (2124690380051779/3937562500000000)⟩, ⟨148, false, (9277597982029/15687500000000)⟩, ⟨458, false, (738252792063/2510000000000)⟩, ⟨349, false, (143864707467241/196878125000000)⟩, ⟨134, false, (150016265029/196093750000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨125, false, (25833706541/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (53750106759/63001000000)⟩, ⟨245, false, (20691320123459/31375000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (32618392821/63001000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (141584089/251000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51785972179/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5180285043/7875125000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (6375058555469/15687500000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (14372532873459/62750000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (65156779/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (97281650358671/984390625000000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 34, 39, 40, 41, 42, 43, 44, 47, 48, 49, 52, 53, 55, 56, 57, 61, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 116, 117, 118, 119, 120, 122, 123, 124, 128, 130, 131, 132, 134, 135, 136, 137, 138, 139, 141, 142] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [76, 32, 101, 25, 99, 42, 80], ⟨179, true, (47857/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [76, 87, 38, 49, 24, 89, 11], ⟨468, true, (41151/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [77, 88, 39, 50, 102, 42, 83], ⟨568, true, (253981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [78, 89, 40, 51, 22, 4, 33], ⟨678, true, (131821/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [75, 83, 32, 105, 27, 88, 2], ⟨478, true, (147407/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [76, 84, 33, 106, 105, 2], ⟨578, true, (173497/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [76, 3, 104, 27, 111, 110], ⟨36, true, (106061/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [77, 4, 105, 28, 50, 27], ⟨16, true, (130073/1000000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (130073/1000000)⟩, ⟨36, true, (106061/1000000)⟩, ⟨578, true, (173497/1000000)⟩, ⟨478, true, (147407/1000000)⟩, ⟨678, true, (131821/1000000)⟩, ⟨568, true, (253981/1000000)⟩, ⟨468, true, (41151/250000)⟩, ⟨179, true, (47857/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [77, 12, 106, 0, 117, 26, 105], ⟨236, true, (61881/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 95, 55, 0, 40, 38, 8], ⟨679, true, (118631/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [75, 46, 103, 105, 106, 23], ⟨126, true, (158641/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 22, 0, 106, 108, 99, 56], ⟨368, true, (9849/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [76, 94, 39, 26, 76], ⟨127, false, (443327/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [77, 95, 40, 27, 76, 57], ⟨279, false, (209677/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [78, 96, 41, 28, 19, 103], ⟨347, true, (103729/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [79, 97, 42, 29, 32, 71, 57], ⟨379, false, (149671/500000)⟩⟩]
def state11 : List Endpoint := [⟨379, false, (149671/500000)⟩, ⟨347, true, (103729/500000)⟩, ⟨279, false, (209677/500000)⟩, ⟨127, false, (443327/1000000)⟩, ⟨368, true, (9849/100000)⟩, ⟨126, true, (158641/1000000)⟩, ⟨679, true, (118631/1000000)⟩, ⟨236, true, (61881/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [80, 98, 43, 30, 32, 101], ⟨457, true, (25483/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [81, 99, 44, 31, 111, 58], ⟨479, true, (114957/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [82, 100, 45, 32, 30, 72], ⟨178, false, (66401/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [34, 54, 110, 114, 66, 41, 52], ⟨69, true, (77479/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [35, 55, 111, 115, 116, 47], ⟨126, true, (162111/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [36, 56, 112, 116, 115, 52], ⟨269, true, (79671/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [80, 25, 0, 112, 129, 42, 121], ⟨16, true, (140273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [80, 105, 57, 8, 110, 108], ⟨157, true, (56031/500000)⟩⟩]
def state12 : List Endpoint := [⟨157, true, (56031/500000)⟩, ⟨16, true, (140273/1000000)⟩, ⟨269, true, (79671/500000)⟩, ⟨126, true, (162111/1000000)⟩, ⟨69, true, (77479/500000)⟩, ⟨178, false, (66401/250000)⟩, ⟨479, true, (114957/1000000)⟩, ⟨457, true, (25483/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [78, 54, 19, 106, 107, 104, 33], ⟨579, true, (27081/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [78, 103, 7, 20, 49, 45, 124], ⟨17, true, (46359/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [79, 104, 8, 21, 122, 38, 70], ⟨127, true, (130429/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [80, 105, 9, 22, 116, 72, 69], ⟨137, true, (192907/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 5,8, false⟩, [81, 106, 10, 23, 112, 78], ⟨578, false, (403419/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [82, 107, 11, 24, 40, 33, 29], ⟨167, true, (73537/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [82, 0, 109, 6, 56, 137, 136], ⟨27, true, (71963/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [83, 1, 110, 7, 71, 76, 19], ⟨378, true, (28067/250000)⟩⟩]
def state13 : List Endpoint := [⟨378, true, (28067/250000)⟩, ⟨27, true, (71963/500000)⟩, ⟨167, true, (73537/500000)⟩, ⟨578, false, (403419/1000000)⟩, ⟨137, true, (192907/1000000)⟩, ⟨127, true, (130429/500000)⟩, ⟨17, true, (46359/250000)⟩, ⟨579, true, (27081/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨378, true, (28067/250000)⟩, ⟨27, true, (71963/500000)⟩, ⟨167, true, (73537/500000)⟩, ⟨578, false, (403419/1000000)⟩, ⟨137, true, (192907/1000000)⟩, ⟨127, true, (130429/500000)⟩, ⟨17, true, (46359/250000)⟩, ⟨579, true, (27081/200000)⟩, ⟨157, true, (56031/500000)⟩, ⟨16, true, (140273/1000000)⟩, ⟨269, true, (79671/500000)⟩, ⟨126, true, (162111/1000000)⟩, ⟨69, true, (77479/500000)⟩, ⟨178, false, (66401/250000)⟩, ⟨479, true, (114957/1000000)⟩, ⟨457, true, (25483/200000)⟩, ⟨379, false, (149671/500000)⟩, ⟨279, false, (209677/500000)⟩, ⟨127, false, (443327/1000000)⟩, ⟨368, true, (9849/100000)⟩, ⟨679, true, (118631/1000000)⟩, ⟨236, true, (61881/500000)⟩, ⟨36, true, (106061/1000000)⟩, ⟨578, true, (173497/1000000)⟩, ⟨478, true, (147407/1000000)⟩, ⟨678, true, (131821/1000000)⟩, ⟨568, true, (253981/1000000)⟩, ⟨468, true, (41151/250000)⟩, ⟨179, true, (47857/500000)⟩, ⟨169, true, (50697/500000)⟩, ⟨168, false, (347207/1000000)⟩, ⟨689, true, (9743/62500)⟩, ⟨168, true, (136361/1000000)⟩, ⟨59, true, (8117/50000)⟩, ⟨248, true, (74029/500000)⟩, ⟨28, true, (125159/1000000)⟩, ⟨247, true, (79209/250000)⟩, ⟨245, true, (77713/200000)⟩, ⟨56, true, (8987/31250)⟩, ⟨67, true, (6349/62500)⟩, ⟨178, true, (3799/31250)⟩, ⟨279, true, (3348/15625)⟩, ⟨467, true, (32709/250000)⟩, ⟨369, true, (20611/200000)⟩, ⟨356, true, (191811/1000000)⟩, ⟨358, true, (130713/1000000)⟩, ⟨149, true, (52923/500000)⟩, ⟨129, true, (243/2500)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (2124690380051779/3937562500000000)⟩, ⟨148, false, (9277597982029/15687500000000)⟩, ⟨458, false, (738252792063/2510000000000)⟩, ⟨349, false, (143864707467241/196878125000000)⟩, ⟨134, false, (150016265029/196093750000)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨125, false, (25833706541/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (53750106759/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (32618392821/63001000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (141584089/251000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51785972179/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5180285043/7875125000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (14372532873459/62750000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (65156779/125500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (97281650358671/984390625000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38, 39, 40, 46, 48, 53, 60, 62, 63, 67, 70, 71, 72, 73, 76, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 129, 130, 131, 133, 134, 135, 136, 138, 139, 140, 141] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [49, 75, 7, 23, 44, 19, 43], ⟨367, true, (112367/1000000)⟩⟩, ⟨.polynomial 76, [0, 77], ⟨35, true, (712217/1000000)⟩⟩, ⟨.polynomial 0, [78, 27], ⟨58, true, (731671/1000000)⟩⟩, ⟨.polynomial 1, [90, 5], ⟨124, true, (186731/250000)⟩⟩, ⟨.polynomial 77, [91, 24], ⟨249, true, (718481/1000000)⟩⟩, ⟨.polynomial 78, [6, 99, 93], ⟨25, true, (164963/500000)⟩⟩, ⟨.polynomial 79, [28, 15, 88], ⟨13, true, (169667/500000)⟩⟩, ⟨.polynomial 80, [102, 13, 85], ⟨14, true, (92859/250000)⟩⟩]
def state14 : List Endpoint := [⟨14, true, (92859/250000)⟩, ⟨13, true, (169667/500000)⟩, ⟨25, true, (164963/500000)⟩, ⟨249, true, (718481/1000000)⟩, ⟨124, true, (186731/250000)⟩, ⟨58, true, (731671/1000000)⟩, ⟨35, true, (712217/1000000)⟩, ⟨367, true, (112367/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 81, [104, 100, 35], ⟨48, true, (87651/250000)⟩⟩, ⟨.polynomial 82, [18, 101, 41], ⟨18, true, (184817/500000)⟩⟩, ⟨.polynomial 83, [49, 102, 35], ⟨78, true, (65281/200000)⟩⟩, ⟨.polynomial 84, [103, 23, 42], ⟨89, true, (201923/500000)⟩⟩, ⟨.polynomial 85, [33, 101, 56], ⟨235, true, (408573/1000000)⟩⟩, ⟨.polynomial 86, [34, 24, 95], ⟨123, true, (378873/1000000)⟩⟩, ⟨.polynomial 87, [35, 101, 13], ⟨237, true, (329129/1000000)⟩⟩, ⟨.polynomial 88, [77, 20, 93], ⟨247, false, (99861/200000)⟩⟩]
def state15 : List Endpoint := [⟨247, false, (99861/200000)⟩, ⟨237, true, (329129/1000000)⟩, ⟨123, true, (378873/1000000)⟩, ⟨235, true, (408573/1000000)⟩, ⟨89, true, (201923/500000)⟩, ⟨78, true, (65281/200000)⟩, ⟨18, true, (184817/500000)⟩, ⟨48, true, (87651/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 89, [104, 21, 24], ⟨125, true, (1456/3125)⟩⟩, ⟨.polynomial 4, [106, 103, 43], ⟨258, true, (439981/1000000)⟩⟩, ⟨.polynomial 90, [105, 104, 43], ⟨278, true, (317821/1000000)⟩⟩, ⟨.polynomial 91, [105, 29, 50], ⟨289, true, (40823/100000)⟩⟩, ⟨.polynomial 92, [98, 62, 22], ⟨146, true, (37091/100000)⟩⟩, ⟨.polynomial 93, [99, 45, 61], ⟨148, true, (14479/40000)⟩⟩, ⟨.polynomial 94, [46, 36, 97], ⟨489, true, (88841/250000)⟩⟩, ⟨.polynomial 95, [31, 99, 25], ⟨156, true, (44017/125000)⟩⟩]
def state16 : List Endpoint := [⟨156, true, (44017/125000)⟩, ⟨489, true, (88841/250000)⟩, ⟨148, true, (14479/40000)⟩, ⟨146, true, (37091/100000)⟩, ⟨289, true, (40823/100000)⟩, ⟨278, true, (317821/1000000)⟩, ⟨258, true, (439981/1000000)⟩, ⟨125, true, (1456/3125)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 96, [100, 31, 44], ⟨569, true, (86759/250000)⟩⟩, ⟨.polynomial 97, [48, 32, 100], ⟨589, true, (200951/500000)⟩⟩, ⟨.polynomial 98, [24, 119, 19, 59, 97], ⟨15, true, (73799/500000)⟩⟩, ⟨.polynomial 5, [25, 119, 124, 65, 94], ⟨36, true, (53997/500000)⟩⟩, ⟨.polynomial 6, [128, 75, 127, 23, 90], ⟨29, true, (22021/200000)⟩⟩, ⟨.polynomial 99, [15, 63, 120, 25, 86], ⟨234, true, (155009/1000000)⟩⟩, ⟨.polynomial 100, [26, 117, 120, 35, 14], ⟨126, true, (46927/250000)⟩⟩, ⟨.polynomial 101, [121, 72, 26, 118, 15], ⟨269, true, (173733/1000000)⟩⟩]
def state17 : List Endpoint := [⟨269, true, (173733/1000000)⟩, ⟨126, true, (46927/250000)⟩, ⟨234, true, (155009/1000000)⟩, ⟨29, true, (22021/200000)⟩, ⟨36, true, (53997/500000)⟩, ⟨15, true, (73799/500000)⟩, ⟨589, true, (200951/500000)⟩, ⟨569, true, (86759/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 102, [133, 77, 30, 123, 96], ⟨38, true, (26027/250000)⟩⟩, ⟨.polynomial 11, [19, 117, 124, 118, 98], ⟨138, true, (5041/31250)⟩⟩, ⟨.polynomial 103, [4, 11, 29, 118, 89], ⟨248, true, (20853/125000)⟩⟩, ⟨.polynomial 13, [71, 81, 30, 113, 97], ⟨479, true, (58813/500000)⟩⟩, ⟨.polynomial 16, [130, 62, 33, 112, 104], ⟨578, true, (22549/125000)⟩⟩, ⟨.polynomial 17, [136, 83, 130, 33, 107], ⟨129, true, (105323/1000000)⟩⟩, ⟨.polynomial 104, [24, 66, 0, 42, 56], ⟨139, true, (31907/250000)⟩⟩, ⟨.polynomial 20, [35, 116, 1, 120, 99], ⟨149, true, (28529/250000)⟩⟩]
def state18 : List Endpoint := [⟨149, true, (28529/250000)⟩, ⟨139, true, (31907/250000)⟩, ⟨129, true, (105323/1000000)⟩, ⟨578, true, (22549/125000)⟩, ⟨479, true, (58813/500000)⟩, ⟨248, true, (20853/125000)⟩, ⟨138, true, (5041/31250)⟩, ⟨38, true, (26027/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨149, true, (28529/250000)⟩, ⟨139, true, (31907/250000)⟩, ⟨129, true, (105323/1000000)⟩, ⟨578, true, (22549/125000)⟩, ⟨479, true, (58813/500000)⟩, ⟨248, true, (20853/125000)⟩, ⟨138, true, (5041/31250)⟩, ⟨38, true, (26027/250000)⟩, ⟨269, true, (173733/1000000)⟩, ⟨126, true, (46927/250000)⟩, ⟨29, true, (22021/200000)⟩, ⟨36, true, (53997/500000)⟩, ⟨15, true, (73799/500000)⟩, ⟨589, true, (200951/500000)⟩, ⟨569, true, (86759/250000)⟩, ⟨156, true, (44017/125000)⟩, ⟨489, true, (88841/250000)⟩, ⟨148, true, (14479/40000)⟩, ⟨146, true, (37091/100000)⟩, ⟨289, true, (40823/100000)⟩, ⟨278, true, (317821/1000000)⟩, ⟨258, true, (439981/1000000)⟩, ⟨125, true, (1456/3125)⟩, ⟨237, true, (329129/1000000)⟩, ⟨235, true, (408573/1000000)⟩, ⟨89, true, (201923/500000)⟩, ⟨78, true, (65281/200000)⟩, ⟨18, true, (184817/500000)⟩, ⟨48, true, (87651/250000)⟩, ⟨14, true, (92859/250000)⟩, ⟨25, true, (164963/500000)⟩, ⟨249, true, (718481/1000000)⟩, ⟨124, true, (186731/250000)⟩, ⟨58, true, (731671/1000000)⟩, ⟨367, true, (112367/1000000)⟩, ⟨378, true, (28067/250000)⟩, ⟨167, true, (73537/500000)⟩, ⟨578, false, (403419/1000000)⟩, ⟨137, true, (192907/1000000)⟩, ⟨17, true, (46359/250000)⟩, ⟨579, true, (27081/200000)⟩, ⟨178, false, (66401/250000)⟩, ⟨457, true, (25483/200000)⟩, ⟨379, false, (149671/500000)⟩, ⟨279, false, (209677/500000)⟩, ⟨127, false, (443327/1000000)⟩, ⟨368, true, (9849/100000)⟩, ⟨679, true, (118631/1000000)⟩, ⟨236, true, (61881/500000)⟩, ⟨678, true, (131821/1000000)⟩, ⟨568, true, (253981/1000000)⟩, ⟨179, true, (47857/500000)⟩, ⟨169, true, (50697/500000)⟩, ⟨168, false, (347207/1000000)⟩, ⟨28, true, (125159/1000000)⟩, ⟨247, true, (79209/250000)⟩, ⟨245, true, (77713/200000)⟩, ⟨56, true, (8987/31250)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (2124690380051779/3937562500000000)⟩, ⟨148, false, (9277597982029/15687500000000)⟩, ⟨458, false, (738252792063/2510000000000)⟩, ⟨349, false, (143864707467241/196878125000000)⟩, ⟨134, false, (150016265029/196093750000)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨125, false, (25833706541/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (53750106759/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (32618392821/63001000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (141584089/251000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5180285043/7875125000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (14372532873459/62750000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (65156779/125500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 39, 40, 42, 43, 44, 46, 47, 53, 55, 56, 57, 58, 59, 60, 61, 65, 66, 68, 69, 70, 75, 76, 77, 78, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135, 138, 139, 140, 141] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 22, [7, 89, 33, 93, 79], ⟨358, true, (27559/200000)⟩⟩, ⟨.polynomial 105, [3, 85, 20, 52, 45], ⟨189, true, (29133/250000)⟩⟩, ⟨.polynomial 24, [93, 35, 48, 14, 8, 59, 84], ⟨168, true, (73573/500000)⟩⟩, ⟨.polynomial 27, [95, 103, 18, 10, 94, 36, 79], ⟨356, true, (208533/1000000)⟩⟩, ⟨.polynomial 106, [1, 35, 2, 102, 56, 9, 76], ⟨689, true, (78223/500000)⟩⟩, ⟨.polynomial 107, [2, 35, 105, 27, 32, 102, 74], ⟨16, true, (153453/1000000)⟩⟩, ⟨.polynomial 31, [90, 62, 22, 102, 10, 27, 74], ⟨478, true, (160611/1000000)⟩⟩, ⟨.polynomial 33, [63, 98, 104, 101, 105, 99, 80], ⟨456, true, (207181/1000000)⟩⟩]
def state19 : List Endpoint := [⟨456, true, (207181/1000000)⟩, ⟨478, true, (160611/1000000)⟩, ⟨16, true, (153453/1000000)⟩, ⟨689, true, (78223/500000)⟩, ⟨356, true, (208533/1000000)⟩, ⟨168, true, (73573/500000)⟩, ⟨189, true, (29133/250000)⟩, ⟨358, true, (27559/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 34, [106, 46, 103, 102, 63, 99, 81], ⟨467, true, (72493/500000)⟩⟩, ⟨.polynomial 108, [41, 55, 26, 57, 14, 100, 76], ⟨346, true, (165279/1000000)⟩⟩, ⟨.polynomial 109, [10, 58, 12, 0, 41, 101, 82], ⟨369, true, (28819/250000)⟩⟩, ⟨.polynomial 37, [35, 98, 107, 105, 34, 101, 83], ⟨357, true, (18949/100000)⟩⟩, ⟨.polynomial 38, [32, 12, 96, 44, 31, 99, 75], ⟨279, true, (121489/500000)⟩⟩, ⟨.polynomial 110, [113, 53, 8, 115, 38, 98, 50], ⟨69, true, (80189/500000)⟩⟩, ⟨.polynomial 111, [107, 23, 19, 105, 113, 32, 67], ⟨234, true, (19431/100000)⟩⟩, ⟨.polynomial 112, [122, 65, 39, 115, 45, 61, 97], ⟨268, true, (107373/1000000)⟩⟩]
def state20 : List Endpoint := [⟨268, true, (107373/1000000)⟩, ⟨234, true, (19431/100000)⟩, ⟨69, true, (80189/500000)⟩, ⟨279, true, (121489/500000)⟩, ⟨357, true, (18949/100000)⟩, ⟨369, true, (28819/250000)⟩, ⟨346, true, (165279/1000000)⟩, ⟨467, true, (72493/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 113, [15, 2, 49, 5, 23, 30, 98], ⟨689, true, (81331/500000)⟩⟩, ⟨.polynomial 114, [29, 101, 103, 43, 118, 20, 58], ⟨59, true, (229133/1000000)⟩⟩, ⟨.polynomial 43, [50, 102, 18, 38, 20, 11, 89], ⟨178, true, (13993/100000)⟩⟩, ⟨.polynomial 115, [48, 103, 46, 23, 47, 70, 82], ⟨79, true, (18867/100000)⟩⟩, ⟨.polynomial 116, [5, 104, 113, 7, 119, 24, 63], ⟨248, true, (172401/1000000)⟩⟩, ⟨.polynomial 44, [115, 105, 27, 25, 114, 72, 84], ⟨379, true, (64389/500000)⟩⟩, ⟨.polynomial 45, [52, 106, 118, 47, 124, 41, 81], ⟨27, true, (155621/1000000)⟩⟩, ⟨.polynomial 46, [80, 107, 108, 48, 125, 6, 82], ⟨67, true, (116387/1000000)⟩⟩]
def state21 : List Endpoint := [⟨67, true, (116387/1000000)⟩, ⟨27, true, (155621/1000000)⟩, ⟨379, true, (64389/500000)⟩, ⟨248, true, (172401/1000000)⟩, ⟨79, true, (18867/100000)⟩, ⟨178, true, (13993/100000)⟩, ⟨59, true, (229133/1000000)⟩, ⟨689, true, (81331/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨67, true, (116387/1000000)⟩, ⟨27, true, (155621/1000000)⟩, ⟨379, true, (64389/500000)⟩, ⟨248, true, (172401/1000000)⟩, ⟨79, true, (18867/100000)⟩, ⟨178, true, (13993/100000)⟩, ⟨59, true, (229133/1000000)⟩, ⟨268, true, (107373/1000000)⟩, ⟨234, true, (19431/100000)⟩, ⟨279, true, (121489/500000)⟩, ⟨357, true, (18949/100000)⟩, ⟨369, true, (28819/250000)⟩, ⟨467, true, (72493/500000)⟩, ⟨456, true, (207181/1000000)⟩, ⟨478, true, (160611/1000000)⟩, ⟨16, true, (153453/1000000)⟩, ⟨356, true, (208533/1000000)⟩, ⟨168, true, (73573/500000)⟩, ⟨189, true, (29133/250000)⟩, ⟨358, true, (27559/200000)⟩, ⟨149, true, (28529/250000)⟩, ⟨139, true, (31907/250000)⟩, ⟨129, true, (105323/1000000)⟩, ⟨578, true, (22549/125000)⟩, ⟨479, true, (58813/500000)⟩, ⟨138, true, (5041/31250)⟩, ⟨38, true, (26027/250000)⟩, ⟨269, true, (173733/1000000)⟩, ⟨126, true, (46927/250000)⟩, ⟨29, true, (22021/200000)⟩, ⟨36, true, (53997/500000)⟩, ⟨589, true, (200951/500000)⟩, ⟨289, true, (40823/100000)⟩, ⟨14, true, (92859/250000)⟩, ⟨249, true, (718481/1000000)⟩, ⟨124, true, (186731/250000)⟩, ⟨58, true, (731671/1000000)⟩, ⟨367, true, (112367/1000000)⟩, ⟨378, true, (28067/250000)⟩, ⟨167, true, (73537/500000)⟩, ⟨17, true, (46359/250000)⟩, ⟨579, true, (27081/200000)⟩, ⟨457, true, (25483/200000)⟩, ⟨127, false, (443327/1000000)⟩, ⟨679, true, (118631/1000000)⟩, ⟨236, true, (61881/500000)⟩, ⟨678, true, (131821/1000000)⟩, ⟨168, false, (347207/1000000)⟩, ⟨28, true, (125159/1000000)⟩, ⟨247, true, (79209/250000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (2124690380051779/3937562500000000)⟩, ⟨148, false, (9277597982029/15687500000000)⟩, ⟨458, false, (738252792063/2510000000000)⟩, ⟨349, false, (143864707467241/196878125000000)⟩, ⟨134, false, (150016265029/196093750000)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨125, false, (25833706541/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (53750106759/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (32618392821/63001000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (6377238881503/12550000000000)⟩, ⟨48, false, (141584089/251000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5180285043/7875125000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (14372532873459/62750000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (65156779/125500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 37, 43, 53, 55, 56, 57, 58, 59, 60, 63, 64, 66, 69, 71, 72, 73, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 47, [35, 75, 78, 32, 49, 18, 54], ⟨127, true, (66879/250000)⟩⟩, ⟨.polynomial 47, [44, 55, 36, 76, 79, 33, 50], ⟨189, false, (8319/20000)⟩⟩, ⟨.polynomial 48, [83, 77, 80, 33, 44, 20, 56], ⟨157, true, (136261/1000000)⟩⟩, ⟨.polynomial 49, [4, 96, 90], ⟨25, true, (341621/1000000)⟩⟩, ⟨.polynomial 50, [34, 4, 41], ⟨37, true, (84187/250000)⟩⟩, ⟨.polynomial 53, [99, 9, 29], ⟨49, true, (6239/15625)⟩⟩, ⟨.polynomial 54, [99, 6, 82], ⟨56, true, (302387/1000000)⟩⟩, ⟨.polynomial 117, [0, 75, 98], ⟨568, false, (120277/250000)⟩⟩]
def state22 : List Endpoint := [⟨568, false, (120277/250000)⟩, ⟨56, true, (302387/1000000)⟩, ⟨49, true, (6239/15625)⟩, ⟨37, true, (84187/250000)⟩, ⟨25, true, (341621/1000000)⟩, ⟨157, true, (136261/1000000)⟩, ⟨189, false, (8319/20000)⟩, ⟨127, true, (66879/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 55, [23, 99, 25], ⟨18, true, (393599/1000000)⟩⟩, ⟨.polynomial 56, [9, 100, 55], ⟨78, true, (42651/125000)⟩⟩, ⟨.polynomial 57, [55, 38, 92], ⟨123, true, (40447/100000)⟩⟩, ⟨.polynomial 58, [56, 38, 22], ⟨239, true, (412771/1000000)⟩⟩, ⟨.polynomial 59, [101, 100, 25], ⟨245, true, (393181/1000000)⟩⟩, ⟨.polynomial 60, [76, 12, 91], ⟨247, false, (492647/1000000)⟩⟩, ⟨.polynomial 61, [103, 100, 26], ⟨247, true, (165493/500000)⟩⟩, ⟨.polynomial 64, [43, 22, 32], ⟨128, true, (442227/1000000)⟩⟩]
def state23 : List Endpoint := [⟨128, true, (442227/1000000)⟩, ⟨247, true, (165493/500000)⟩, ⟨247, false, (492647/1000000)⟩, ⟨245, true, (393181/1000000)⟩, ⟨239, true, (412771/1000000)⟩, ⟨123, true, (40447/100000)⟩, ⟨78, true, (42651/125000)⟩, ⟨18, true, (393599/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 65, [94, 28, 55], ⟨146, true, (19253/50000)⟩⟩, ⟨.polynomial 66, [95, 31, 22], ⟨148, true, (393541/1000000)⟩⟩, ⟨.polynomial 67, [30, 42, 62], ⟨469, true, (381243/1000000)⟩⟩, ⟨.polynomial 118, [16, 42, 24], ⟨158, true, (456583/1000000)⟩⟩, ⟨.polynomial 68, [43, 61, 95], ⟨589, true, (408797/1000000)⟩⟩, ⟨.polynomial 73, [4, 76], ⟨168, true, (32491/200000)⟩⟩, ⟨.polynomial 74, [3, 76], ⟨689, true, (180151/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [96, 39, 16, 53, 115, 44, 100], ⟨169, true, (52473/500000)⟩⟩]
def state24 : List Endpoint := [⟨169, true, (52473/500000)⟩, ⟨689, true, (180151/1000000)⟩, ⟨168, true, (32491/200000)⟩, ⟨589, true, (408797/1000000)⟩, ⟨158, true, (456583/1000000)⟩, ⟨469, true, (381243/1000000)⟩, ⟨148, true, (393541/1000000)⟩, ⟨146, true, (19253/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [97, 34, 117, 19, 116, 45, 101], ⟨179, true, (48337/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [97, 107, 40, 55, 61, 44, 5], ⟨568, true, (136821/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [98, 108, 41, 56, 16, 64, 31], ⟨678, true, (74527/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [96, 103, 27, 120, 63, 1], ⟨578, true, (18399/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,8, false⟩, [96, 2, 119, 21, 98, 84], ⟨468, false, (10651/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [96, 7, 120, 44, 127, 18, 119], ⟨236, true, (131469/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [94, 112, 58, 0, 39, 32, 5], ⟨679, true, (6321/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [94, 14, 59, 120, 121, 115, 56], ⟨368, true, (50223/500000)⟩⟩]
def state25 : List Endpoint := [⟨368, true, (50223/500000)⟩, ⟨679, true, (6321/50000)⟩, ⟨236, true, (131469/1000000)⟩, ⟨468, false, (10651/31250)⟩, ⟨578, true, (18399/100000)⟩, ⟨678, true, (74527/500000)⟩, ⟨568, true, (136821/500000)⟩, ⟨179, true, (48337/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨368, true, (50223/500000)⟩, ⟨679, true, (6321/50000)⟩, ⟨236, true, (131469/1000000)⟩, ⟨468, false, (10651/31250)⟩, ⟨578, true, (18399/100000)⟩, ⟨678, true, (74527/500000)⟩, ⟨568, true, (136821/500000)⟩, ⟨179, true, (48337/500000)⟩, ⟨169, true, (52473/500000)⟩, ⟨689, true, (180151/1000000)⟩, ⟨168, true, (32491/200000)⟩, ⟨589, true, (408797/1000000)⟩, ⟨148, true, (393541/1000000)⟩, ⟨146, true, (19253/50000)⟩, ⟨128, true, (442227/1000000)⟩, ⟨247, true, (165493/500000)⟩, ⟨247, false, (492647/1000000)⟩, ⟨245, true, (393181/1000000)⟩, ⟨239, true, (412771/1000000)⟩, ⟨18, true, (393599/1000000)⟩, ⟨568, false, (120277/250000)⟩, ⟨56, true, (302387/1000000)⟩, ⟨49, true, (6239/15625)⟩, ⟨25, true, (341621/1000000)⟩, ⟨157, true, (136261/1000000)⟩, ⟨189, false, (8319/20000)⟩, ⟨127, true, (66879/250000)⟩, ⟨67, true, (116387/1000000)⟩, ⟨248, true, (172401/1000000)⟩, ⟨79, true, (18867/100000)⟩, ⟨178, true, (13993/100000)⟩, ⟨59, true, (229133/1000000)⟩, ⟨268, true, (107373/1000000)⟩, ⟨234, true, (19431/100000)⟩, ⟨279, true, (121489/500000)⟩, ⟨369, true, (28819/250000)⟩, ⟨467, true, (72493/500000)⟩, ⟨356, true, (208533/1000000)⟩, ⟨358, true, (27559/200000)⟩, ⟨149, true, (28529/250000)⟩, ⟨139, true, (31907/250000)⟩, ⟨129, true, (105323/1000000)⟩, ⟨138, true, (5041/31250)⟩, ⟨38, true, (26027/250000)⟩, ⟨29, true, (22021/200000)⟩, ⟨14, true, (92859/250000)⟩, ⟨249, true, (718481/1000000)⟩, ⟨124, true, (186731/250000)⟩, ⟨17, true, (46359/250000)⟩, ⟨168, false, (347207/1000000)⟩, ⟨28, true, (125159/1000000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨489, false, (2124690380051779/3937562500000000)⟩, ⟨148, false, (9277597982029/15687500000000)⟩, ⟨458, false, (738252792063/2510000000000)⟩, ⟨349, false, (143864707467241/196878125000000)⟩, ⟨134, false, (150016265029/196093750000)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨125, false, (25833706541/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (53750106759/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (32618392821/63001000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (141584089/251000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5180285043/7875125000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (14372532873459/62750000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (65156779/125500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40, 41, 43, 44, 48, 51, 52, 53, 54, 57, 58, 61, 65, 66, 67, 72, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [64, 78, 26, 15, 64], ⟨127, false, (429177/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [65, 79, 27, 16, 64, 42], ⟨279, false, (200027/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 80, 28, 17, 92, 86, 44], ⟨378, true, (119501/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [67, 81, 29, 18, 21, 61, 43], ⟨379, false, (6827/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,5, false⟩, [68, 82, 30, 19, 21, 85], ⟨457, true, (131717/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [69, 83, 31, 20, 33, 17], ⟨478, true, (171467/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [70, 84, 32, 21, 52, 45], ⟨479, true, (12259/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [71, 85, 33, 22, 21, 63], ⟨178, false, (124647/500000)⟩⟩]
def state26 : List Endpoint := [⟨178, false, (124647/500000)⟩, ⟨479, true, (12259/100000)⟩, ⟨478, true, (171467/1000000)⟩, ⟨457, true, (131717/1000000)⟩, ⟨379, false, (6827/25000)⟩, ⟨378, true, (119501/1000000)⟩, ⟨279, false, (200027/500000)⟩, ⟨127, false, (429177/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [24, 44, 94, 97, 104, 53, 56], ⟨16, true, (163011/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [25, 45, 95, 98, 53, 31, 38], ⟨69, true, (22441/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [26, 46, 96, 99, 57, 36], ⟨126, true, (95751/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [27, 47, 97, 100, 57, 45], ⟨269, true, (363/2000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [28, 48, 98, 101, 11, 90], ⟨167, false, (49917/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [69, 43, 7, 91, 92, 90, 24], ⟨579, true, (7133/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [69, 89, 7, 8, 59, 33, 106], ⟨17, true, (209281/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [70, 90, 8, 9, 62, 29, 56], ⟨127, true, (73111/250000)⟩⟩]
def state27 : List Endpoint := [⟨127, true, (73111/250000)⟩, ⟨17, true, (209281/1000000)⟩, ⟨579, true, (7133/50000)⟩, ⟨167, false, (49917/200000)⟩, ⟨269, true, (363/2000)⟩, ⟨126, true, (95751/500000)⟩, ⟨69, true, (22441/125000)⟩, ⟨16, true, (163011/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [71, 91, 9, 10, 101, 58, 56], ⟨137, true, (50691/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [72, 92, 10, 11, 30, 27, 25], ⟨167, true, (166289/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [72, 0, 94, 42, 41, 114, 113], ⟨27, true, (15691/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [71, 94, 5, 23, 56, 19, 54], ⟨367, true, (119173/1000000)⟩⟩, ⟨.polynomial 76, [0, 96], ⟨35, true, (719023/1000000)⟩⟩, ⟨.polynomial 0, [97, 26], ⟨58, true, (93613/125000)⟩⟩, ⟨.polynomial 1, [108, 4], ⟨124, true, (766139/1000000)⟩⟩, ⟨.polynomial 77, [109, 24], ⟨249, true, (72627/100000)⟩⟩]
def state28 : List Endpoint := [⟨249, true, (72627/100000)⟩, ⟨124, true, (766139/1000000)⟩, ⟨58, true, (93613/125000)⟩, ⟨35, true, (719023/1000000)⟩, ⟨367, true, (119173/1000000)⟩, ⟨27, true, (15691/100000)⟩, ⟨167, true, (166289/1000000)⟩, ⟨137, true, (50691/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 78, [5, 117, 111], ⟨25, true, (34291/100000)⟩⟩, ⟨.polynomial 82, [16, 116, 35], ⟨18, true, (209233/500000)⟩⟩, ⟨.polynomial 83, [53, 117, 31], ⟨78, true, (358441/1000000)⟩⟩, ⟨.polynomial 84, [118, 17, 36], ⟨89, true, (452679/1000000)⟩⟩, ⟨.polynomial 85, [30, 116, 65], ⟨235, true, (216501/500000)⟩⟩, ⟨.polynomial 86, [31, 18, 111], ⟨123, true, (415971/1000000)⟩⟩, ⟨.polynomial 87, [32, 116, 10], ⟨237, true, (171821/500000)⟩⟩, ⟨.polynomial 88, [95, 15, 109], ⟨247, false, (467719/1000000)⟩⟩]
def state29 : List Endpoint := [⟨247, false, (467719/1000000)⟩, ⟨237, true, (171821/500000)⟩, ⟨123, true, (415971/1000000)⟩, ⟨235, true, (216501/500000)⟩, ⟨89, true, (452679/1000000)⟩, ⟨78, true, (358441/1000000)⟩, ⟨18, true, (209233/500000)⟩, ⟨25, true, (34291/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 4, [120, 64, 38], ⟨258, true, (94803/200000)⟩⟩, ⟨.polynomial 119, [22, 65, 43], ⟨128, true, (46133/100000)⟩⟩, ⟨.polynomial 90, [120, 66, 39], ⟨278, true, (349427/1000000)⟩⟩, ⟨.polynomial 91, [67, 23, 44], ⟨289, true, (14657/31250)⟩⟩, ⟨.polynomial 92, [114, 72, 18], ⟨146, true, (16171/40000)⟩⟩, ⟨.polynomial 93, [115, 31, 67], ⟨148, true, (404397/1000000)⟩⟩, ⟨.polynomial 94, [32, 31, 113], ⟨489, true, (387057/1000000)⟩⟩, ⟨.polynomial 95, [63, 115, 21], ⟨156, true, (7911/20000)⟩⟩]
def state30 : List Endpoint := [⟨156, true, (7911/20000)⟩, ⟨489, true, (387057/1000000)⟩, ⟨148, true, (404397/1000000)⟩, ⟨146, true, (16171/40000)⟩, ⟨289, true, (14657/31250)⟩, ⟨278, true, (349427/1000000)⟩, ⟨128, true, (46133/100000)⟩, ⟨258, true, (94803/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨156, true, (7911/20000)⟩, ⟨489, true, (387057/1000000)⟩, ⟨148, true, (404397/1000000)⟩, ⟨146, true, (16171/40000)⟩, ⟨289, true, (14657/31250)⟩, ⟨278, true, (349427/1000000)⟩, ⟨128, true, (46133/100000)⟩, ⟨258, true, (94803/200000)⟩, ⟨247, false, (467719/1000000)⟩, ⟨237, true, (171821/500000)⟩, ⟨123, true, (415971/1000000)⟩, ⟨235, true, (216501/500000)⟩, ⟨89, true, (452679/1000000)⟩, ⟨78, true, (358441/1000000)⟩, ⟨18, true, (209233/500000)⟩, ⟨25, true, (34291/100000)⟩, ⟨249, true, (72627/100000)⟩, ⟨124, true, (766139/1000000)⟩, ⟨58, true, (93613/125000)⟩, ⟨35, true, (719023/1000000)⟩, ⟨367, true, (119173/1000000)⟩, ⟨167, true, (166289/1000000)⟩, ⟨137, true, (50691/250000)⟩, ⟨127, true, (73111/250000)⟩, ⟨17, true, (209281/1000000)⟩, ⟨579, true, (7133/50000)⟩, ⟨167, false, (49917/200000)⟩, ⟨178, false, (124647/500000)⟩, ⟨457, true, (131717/1000000)⟩, ⟨379, false, (6827/25000)⟩, ⟨378, true, (119501/1000000)⟩, ⟨279, false, (200027/500000)⟩, ⟨127, false, (429177/1000000)⟩, ⟨368, true, (50223/500000)⟩, ⟨236, true, (131469/1000000)⟩, ⟨468, false, (10651/31250)⟩, ⟨578, true, (18399/100000)⟩, ⟨678, true, (74527/500000)⟩, ⟨179, true, (48337/500000)⟩, ⟨689, true, (180151/1000000)⟩, ⟨168, true, (32491/200000)⟩, ⟨247, true, (165493/500000)⟩, ⟨245, true, (393181/1000000)⟩, ⟨568, false, (120277/250000)⟩, ⟨56, true, (302387/1000000)⟩, ⟨157, true, (136261/1000000)⟩, ⟨189, false, (8319/20000)⟩, ⟨178, true, (13993/100000)⟩, ⟨59, true, (229133/1000000)⟩, ⟨234, true, (19431/100000)⟩, ⟨279, true, (121489/500000)⟩, ⟨369, true, (28819/250000)⟩, ⟨358, true, (27559/200000)⟩, ⟨149, true, (28529/250000)⟩, ⟨129, true, (105323/1000000)⟩, ⟨38, true, (26027/250000)⟩, ⟨168, false, (347207/1000000)⟩, ⟨28, true, (125159/1000000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2124690380051779/3937562500000000)⟩, ⟨148, false, (9277597982029/15687500000000)⟩, ⟨458, false, (738252792063/2510000000000)⟩, ⟨349, false, (143864707467241/196878125000000)⟩, ⟨134, false, (150016265029/196093750000)⟩, ⟨128, false, (12757875769/15750250000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨125, false, (25833706541/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (53750106759/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (32618392821/63001000000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (141584089/251000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5180285043/7875125000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (14372532873459/62750000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (65156779/125500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 32, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 47, 49, 50, 55, 57, 60, 61, 64, 65, 70, 71, 73, 74, 75, 78, 79, 81, 83, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 120, [45, 36, 47], ⟨158, true, (460181/1000000)⟩⟩, ⟨.polynomial 97, [37, 26, 82], ⟨589, true, (8393/20000)⟩⟩, ⟨.polynomial 5, [21, 99, 57, 46, 77], ⟨36, true, (7013/62500)⟩⟩, ⟨.polynomial 6, [105, 57, 104, 19, 73], ⟨29, true, (11361/100000)⟩⟩, ⟨.polynomial 100, [21, 96, 99, 27, 12], ⟨126, true, (42097/200000)⟩⟩, ⟨.polynomial 101, [100, 55, 21, 97, 13], ⟨269, true, (96361/500000)⟩⟩, ⟨.polynomial 102, [109, 58, 25, 102, 78], ⟨38, true, (105823/1000000)⟩⟩, ⟨.polynomial 11, [17, 97, 103, 98, 80], ⟨138, true, (20997/125000)⟩⟩]
def state31 : List Endpoint := [⟨138, true, (20997/125000)⟩, ⟨38, true, (105823/1000000)⟩, ⟨269, true, (96361/500000)⟩, ⟨126, true, (42097/200000)⟩, ⟨29, true, (11361/100000)⟩, ⟨36, true, (7013/62500)⟩, ⟨589, true, (8393/20000)⟩, ⟨158, true, (460181/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 121, [57, 10, 25, 98, 73], ⟨248, true, (195849/1000000)⟩⟩, ⟨.polynomial 122, [51, 12, 104, 96, 79], ⟨456, true, (211277/1000000)⟩⟩, ⟨.polynomial 17, [111, 63, 108, 27, 87], ⟨129, true, (54359/500000)⟩⟩, ⟨.polynomial 19, [25, 94, 109, 10, 57], ⟨15, true, (196451/1000000)⟩⟩, ⟨.polynomial 104, [22, 50, 1, 34, 44], ⟨139, true, (72531/500000)⟩⟩, ⟨.polynomial 20, [30, 96, 2, 100, 81], ⟨149, true, (117243/1000000)⟩⟩, ⟨.polynomial 123, [20, 52, 3, 61, 46], ⟨189, true, (139363/1000000)⟩⟩, ⟨.polynomial 124, [59, 55, 112, 15, 58], ⟨16, true, (178567/1000000)⟩⟩]
def state32 : List Endpoint := [⟨16, true, (178567/1000000)⟩, ⟨189, true, (139363/1000000)⟩, ⟨149, true, (117243/1000000)⟩, ⟨139, true, (72531/500000)⟩, ⟨15, true, (196451/1000000)⟩, ⟨129, true, (54359/500000)⟩, ⟨456, true, (211277/1000000)⟩, ⟨248, true, (195849/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 125, [40, 97, 29, 54, 43], ⟨79, true, (217073/1000000)⟩⟩, ⟨.polynomial 126, [26, 101, 58, 39, 49], ⟨347, true, (115419/500000)⟩⟩, ⟨.polynomial 127, [59, 39, 110, 102, 50], ⟨467, true, (37099/250000)⟩⟩, ⟨.polynomial 128, [60, 57, 69, 103, 51], ⟨479, true, (127207/1000000)⟩⟩, ⟨.polynomial 21, [61, 101, 25, 0, 51], ⟨478, true, (47013/250000)⟩⟩, ⟨.polynomial 22, [14, 107, 39, 111, 97], ⟨358, true, (140919/1000000)⟩⟩, ⟨.polynomial 129, [112, 61, 55, 23, 57], ⟨389, true, (6529/40000)⟩⟩, ⟨.polynomial 130, [56, 71, 0, 67, 74, 41, 102], ⟨689, true, (90533/500000)⟩⟩]
def state33 : List Endpoint := [⟨689, true, (90533/500000)⟩, ⟨389, true, (6529/40000)⟩, ⟨358, true, (140919/1000000)⟩, ⟨478, true, (47013/250000)⟩, ⟨479, true, (127207/1000000)⟩, ⟨467, true, (37099/250000)⟩, ⟨347, true, (115419/500000)⟩, ⟨79, true, (217073/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 27, [113, 121, 24, 17, 112, 42, 98], ⟨356, true, (43513/200000)⟩⟩, ⟨.polynomial 131, [106, 42, 10, 66, 63, 16, 94], ⟨178, true, (155519/1000000)⟩⟩, ⟨.polynomial 132, [28, 60, 18, 121, 116, 21, 91], ⟨268, true, (115503/1000000)⟩⟩, ⟨.polynomial 108, [44, 60, 29, 61, 18, 115, 93], ⟨346, true, (183127/1000000)⟩⟩, ⟨.polynomial 109, [14, 62, 17, 0, 44, 116, 98], ⟨369, true, (12057/100000)⟩⟩, ⟨.polynomial 37, [40, 113, 122, 120, 38, 116, 99], ⟨357, true, (196049/1000000)⟩⟩, ⟨.polynomial 133, [123, 32, 35, 117, 37, 114, 100], ⟨578, true, (189561/1000000)⟩⟩, ⟨.polynomial 38, [36, 17, 112, 48, 35, 115, 93], ⟨279, true, (131753/500000)⟩⟩]
def state34 : List Endpoint := [⟨279, true, (131753/500000)⟩, ⟨578, true, (189561/1000000)⟩, ⟨357, true, (196049/1000000)⟩, ⟨369, true, (12057/100000)⟩, ⟨346, true, (183127/1000000)⟩, ⟨268, true, (115503/1000000)⟩, ⟨178, true, (155519/1000000)⟩, ⟨356, true, (43513/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨279, true, (131753/500000)⟩, ⟨578, true, (189561/1000000)⟩, ⟨357, true, (196049/1000000)⟩, ⟨369, true, (12057/100000)⟩, ⟨268, true, (115503/1000000)⟩, ⟨178, true, (155519/1000000)⟩, ⟨356, true, (43513/200000)⟩, ⟨689, true, (90533/500000)⟩, ⟨389, true, (6529/40000)⟩, ⟨358, true, (140919/1000000)⟩, ⟨478, true, (47013/250000)⟩, ⟨479, true, (127207/1000000)⟩, ⟨467, true, (37099/250000)⟩, ⟨347, true, (115419/500000)⟩, ⟨79, true, (217073/1000000)⟩, ⟨16, true, (178567/1000000)⟩, ⟨189, true, (139363/1000000)⟩, ⟨149, true, (117243/1000000)⟩, ⟨139, true, (72531/500000)⟩, ⟨15, true, (196451/1000000)⟩, ⟨129, true, (54359/500000)⟩, ⟨456, true, (211277/1000000)⟩, ⟨248, true, (195849/1000000)⟩, ⟨138, true, (20997/125000)⟩, ⟨38, true, (105823/1000000)⟩, ⟨269, true, (96361/500000)⟩, ⟨126, true, (42097/200000)⟩, ⟨29, true, (11361/100000)⟩, ⟨36, true, (7013/62500)⟩, ⟨589, true, (8393/20000)⟩, ⟨146, true, (16171/40000)⟩, ⟨289, true, (14657/31250)⟩, ⟨89, true, (452679/1000000)⟩, ⟨78, true, (358441/1000000)⟩, ⟨25, true, (34291/100000)⟩, ⟨249, true, (72627/100000)⟩, ⟨124, true, (766139/1000000)⟩, ⟨58, true, (93613/125000)⟩, ⟨367, true, (119173/1000000)⟩, ⟨167, true, (166289/1000000)⟩, ⟨137, true, (50691/250000)⟩, ⟨579, true, (7133/50000)⟩, ⟨167, false, (49917/200000)⟩, ⟨178, false, (124647/500000)⟩, ⟨457, true, (131717/1000000)⟩, ⟨379, false, (6827/25000)⟩, ⟨378, true, (119501/1000000)⟩, ⟨127, false, (429177/1000000)⟩, ⟨236, true, (131469/1000000)⟩, ⟨678, true, (74527/500000)⟩, ⟨179, true, (48337/500000)⟩, ⟨168, true, (32491/200000)⟩, ⟨247, true, (165493/500000)⟩, ⟨56, true, (302387/1000000)⟩, ⟨168, false, (347207/1000000)⟩, ⟨28, true, (125159/1000000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2124690380051779/3937562500000000)⟩, ⟨148, false, (9277597982029/15687500000000)⟩, ⟨458, false, (738252792063/2510000000000)⟩, ⟨349, false, (143864707467241/196878125000000)⟩, ⟨134, false, (150016265029/196093750000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨125, false, (25833706541/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (53750106759/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (141584089/251000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5180285043/7875125000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (14372532873459/62750000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (65156779/125500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 35, 36, 44, 45, 47, 48, 49, 50, 52, 53, 54, 57, 58, 59, 60, 61, 62, 64, 66, 69, 70, 72, 73, 76, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 111, [85, 26, 22, 83, 91, 30, 54], ⟨234, true, (217123/1000000)⟩⟩, ⟨.polynomial 114, [20, 77, 79, 34, 94, 2, 44], ⟨59, true, (6943/25000)⟩⟩, ⟨.polynomial 116, [1, 78, 87, 2, 93, 13, 47], ⟨248, true, (51751/250000)⟩⟩, ⟨.polynomial 44, [89, 79, 26, 14, 88, 53, 63], ⟨379, true, (5319/40000)⟩⟩, ⟨.polynomial 45, [38, 80, 92, 36, 98, 35, 61], ⟨27, true, (172329/1000000)⟩⟩, ⟨.polynomial 46, [58, 81, 82, 37, 99, 12, 62], ⟨67, true, (127567/1000000)⟩⟩, ⟨.polynomial 47, [42, 82, 85, 37, 58, 22, 65], ⟨127, true, (149183/500000)⟩⟩, ⟨.polynomial 47, [54, 66, 43, 83, 86, 38, 59], ⟨189, false, (352619/1000000)⟩⟩]
def state35 : List Endpoint := [⟨189, false, (352619/1000000)⟩, ⟨127, true, (149183/500000)⟩, ⟨67, true, (127567/1000000)⟩, ⟨27, true, (172329/1000000)⟩, ⟨379, true, (5319/40000)⟩, ⟨248, true, (51751/250000)⟩, ⟨59, true, (6943/25000)⟩, ⟨234, true, (217123/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 48, [90, 84, 87, 37, 52, 24, 67], ⟨157, true, (72911/500000)⟩⟩, ⟨.polynomial 49, [4, 103, 97], ⟨25, true, (358329/1000000)⟩⟩, ⟨.polynomial 50, [38, 4, 48], ⟨37, true, (89737/250000)⟩⟩, ⟨.polynomial 53, [106, 25, 22], ⟨49, true, (2733/6250)⟩⟩, ⟨.polynomial 54, [106, 6, 89], ⟨56, true, (313567/1000000)⟩⟩, ⟨.polynomial 117, [0, 83, 105], ⟨568, false, (58741/125000)⟩⟩, ⟨.polynomial 56, [8, 106, 63], ⟨78, true, (369621/1000000)⟩⟩, ⟨.polynomial 57, [63, 41, 98], ⟨123, true, (217477/500000)⟩⟩]
def state36 : List Endpoint := [⟨123, true, (217477/500000)⟩, ⟨78, true, (369621/1000000)⟩, ⟨568, false, (58741/125000)⟩, ⟨56, true, (313567/1000000)⟩, ⟨49, true, (2733/6250)⟩, ⟨37, true, (89737/250000)⟩, ⟨25, true, (358329/1000000)⟩, ⟨157, true, (72911/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 58, [64, 41, 19], ⟨239, true, (444761/1000000)⟩⟩, ⟨.polynomial 59, [107, 106, 38], ⟨245, true, (397277/1000000)⟩⟩, ⟨.polynomial 134, [85, 108, 44], ⟨146, false, (274839/500000)⟩⟩, ⟨.polynomial 60, [86, 12, 98], ⟨247, false, (461797/1000000)⟩⟩, ⟨.polynomial 61, [110, 107, 32], ⟨247, true, (83599/250000)⟩⟩, ⟨.polynomial 64, [47, 25, 72], ⟨128, true, (488443/1000000)⟩⟩, ⟨.polynomial 135, [26, 47, 29], ⟨289, true, (489291/1000000)⟩⟩, ⟨.polynomial 136, [36, 63, 102], ⟨134, true, (263301/500000)⟩⟩]
def state37 : List Endpoint := [⟨134, true, (263301/500000)⟩, ⟨289, true, (489291/1000000)⟩, ⟨128, true, (488443/1000000)⟩, ⟨247, true, (83599/250000)⟩, ⟨247, false, (461797/1000000)⟩, ⟨146, false, (274839/500000)⟩, ⟨245, true, (397277/1000000)⟩, ⟨239, true, (444761/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 65, [103, 36, 63], ⟨146, true, (81537/200000)⟩⟩, ⟨.polynomial 66, [104, 35, 30], ⟨148, true, (436571/1000000)⟩⟩, ⟨.polynomial 118, [17, 27, 31], ⟨158, true, (245451/500000)⟩⟩, ⟨.polynomial 68, [28, 68, 103], ⟨589, true, (425221/1000000)⟩⟩, ⟨.polynomial 73, [3, 88], ⟨168, true, (43/250)⟩⟩, ⟨.polynomial 137, [3, 10], ⟨468, true, (25249/125000)⟩⟩, ⟨.polynomial 75, [72, 86], ⟨168, false, (342097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [105, 37, 18, 59, 124, 49, 109], ⟨169, true, (893/8000)⟩⟩]
def state38 : List Endpoint := [⟨169, true, (893/8000)⟩, ⟨168, false, (342097/1000000)⟩, ⟨468, true, (25249/125000)⟩, ⟨168, true, (43/250)⟩, ⟨589, true, (425221/1000000)⟩, ⟨158, true, (245451/500000)⟩, ⟨148, true, (436571/1000000)⟩, ⟨146, true, (81537/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨169, true, (893/8000)⟩, ⟨168, false, (342097/1000000)⟩, ⟨468, true, (25249/125000)⟩, ⟨168, true, (43/250)⟩, ⟨589, true, (425221/1000000)⟩, ⟨158, true, (245451/500000)⟩, ⟨148, true, (436571/1000000)⟩, ⟨146, true, (81537/200000)⟩, ⟨134, true, (263301/500000)⟩, ⟨289, true, (489291/1000000)⟩, ⟨128, true, (488443/1000000)⟩, ⟨247, true, (83599/250000)⟩, ⟨247, false, (461797/1000000)⟩, ⟨245, true, (397277/1000000)⟩, ⟨239, true, (444761/1000000)⟩, ⟨123, true, (217477/500000)⟩, ⟨78, true, (369621/1000000)⟩, ⟨568, false, (58741/125000)⟩, ⟨56, true, (313567/1000000)⟩, ⟨49, true, (2733/6250)⟩, ⟨37, true, (89737/250000)⟩, ⟨25, true, (358329/1000000)⟩, ⟨157, true, (72911/500000)⟩, ⟨189, false, (352619/1000000)⟩, ⟨127, true, (149183/500000)⟩, ⟨379, true, (5319/40000)⟩, ⟨248, true, (51751/250000)⟩, ⟨59, true, (6943/25000)⟩, ⟨234, true, (217123/1000000)⟩, ⟨279, true, (131753/500000)⟩, ⟨578, true, (189561/1000000)⟩, ⟨357, true, (196049/1000000)⟩, ⟨369, true, (12057/100000)⟩, ⟨268, true, (115503/1000000)⟩, ⟨178, true, (155519/1000000)⟩, ⟨356, true, (43513/200000)⟩, ⟨389, true, (6529/40000)⟩, ⟨358, true, (140919/1000000)⟩, ⟨479, true, (127207/1000000)⟩, ⟨467, true, (37099/250000)⟩, ⟨347, true, (115419/500000)⟩, ⟨79, true, (217073/1000000)⟩, ⟨16, true, (178567/1000000)⟩, ⟨189, true, (139363/1000000)⟩, ⟨149, true, (117243/1000000)⟩, ⟨139, true, (72531/500000)⟩, ⟨129, true, (54359/500000)⟩, ⟨138, true, (20997/125000)⟩, ⟨38, true, (105823/1000000)⟩, ⟨126, true, (42097/200000)⟩, ⟨29, true, (11361/100000)⟩, ⟨36, true, (7013/62500)⟩, ⟨249, true, (72627/100000)⟩, ⟨124, true, (766139/1000000)⟩, ⟨58, true, (93613/125000)⟩, ⟨378, true, (119501/1000000)⟩, ⟨28, true, (125159/1000000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2124690380051779/3937562500000000)⟩, ⟨148, false, (9277597982029/15687500000000)⟩, ⟨458, false, (738252792063/2510000000000)⟩, ⟨349, false, (143864707467241/196878125000000)⟩, ⟨134, false, (150016265029/196093750000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨125, false, (25833706541/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (53750106759/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (141584089/251000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5180285043/7875125000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (14372532873459/62750000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 52, 55, 56, 58, 59, 60, 67, 68, 69, 78, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 31, 94, 20, 93, 45, 79], ⟨179, true, (24631/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [75, 85, 43, 52, 55, 38, 6], ⟨568, true, (286093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [76, 86, 44, 53, 18, 57, 36], ⟨678, true, (160869/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,8, false⟩, [74, 1, 95, 21, 75, 65], ⟨468, false, (333637/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [74, 7, 96, 46, 100, 19, 95], ⟨236, true, (67617/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 89, 54, 0, 34, 30, 4], ⟨679, true, (132759/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [75, 90, 55, 1, 15, 42, 49], ⟨689, true, (196281/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 14, 56, 97, 98, 93, 54], ⟨368, true, (25293/250000)⟩⟩]
def state39 : List Endpoint := [⟨368, true, (25293/250000)⟩, ⟨689, true, (196281/1000000)⟩, ⟨679, true, (132759/1000000)⟩, ⟨236, true, (67617/500000)⟩, ⟨468, false, (333637/1000000)⟩, ⟨678, true, (160869/1000000)⟩, ⟨568, true, (286093/1000000)⟩, ⟨179, true, (24631/250000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [76, 15, 57, 98, 21, 91], ⟨456, true, (107403/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [77, 89, 33, 20, 77], ⟨127, false, (425767/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [78, 90, 34, 21, 77, 56], ⟨279, false, (394799/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [79, 91, 35, 22, 102, 97, 58], ⟨378, true, (61193/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [80, 92, 36, 23, 26, 75, 57], ⟨379, false, (259329/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [81, 93, 37, 24, 39, 19], ⟨478, true, (96839/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [26, 53, 101, 104, 64, 33, 55], ⟨69, true, (199629/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [27, 54, 102, 105, 68, 39], ⟨126, true, (214377/1000000)⟩⟩]
def state40 : List Endpoint := [⟨126, true, (214377/1000000)⟩, ⟨69, true, (199629/1000000)⟩, ⟨478, true, (96839/500000)⟩, ⟨379, false, (259329/1000000)⟩, ⟨378, true, (61193/500000)⟩, ⟨279, false, (394799/1000000)⟩, ⟨127, false, (425767/1000000)⟩, ⟨456, true, (107403/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [28, 55, 103, 106, 68, 45], ⟨269, true, (6229/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [29, 56, 104, 107, 7, 97], ⟨167, false, (4711/20000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [79, 52, 4, 98, 99, 97, 22], ⟨579, true, (145243/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [79, 96, 57, 5, 72, 29, 65], ⟨127, true, (311543/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [80, 97, 58, 6, 28, 67, 65], ⟨137, true, (108111/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [81, 98, 59, 7, 28, 24, 21], ⟨167, true, (44221/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [80, 99, 3, 52, 57, 14, 54], ⟨367, true, (6121/50000)⟩⟩, ⟨.polynomial 76, [0, 101], ⟨35, true, (72227/100000)⟩⟩]
def state41 : List Endpoint := [⟨35, true, (72227/100000)⟩, ⟨367, true, (6121/50000)⟩, ⟨167, true, (44221/250000)⟩, ⟨137, true, (108111/500000)⟩, ⟨127, true, (311543/1000000)⟩, ⟨579, true, (145243/1000000)⟩, ⟨167, false, (4711/20000)⟩, ⟨269, true, (6229/31250)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 0, [102, 21], ⟨58, true, (760719/1000000)⟩⟩, ⟨.polynomial 1, [112, 3], ⟨124, true, (388367/500000)⟩⟩, ⟨.polynomial 77, [113, 20], ⟨249, true, (732609/1000000)⟩⟩, ⟨.polynomial 82, [69, 119, 30], ⟨18, true, (443567/1000000)⟩⟩, ⟨.polynomial 84, [120, 13, 21], ⟨89, true, (48891/100000)⟩⟩, ⟨.polynomial 85, [24, 118, 64], ⟨235, true, (445799/1000000)⟩⟩, ⟨.polynomial 86, [25, 14, 114], ⟨123, true, (442611/1000000)⟩⟩, ⟨.polynomial 87, [26, 118, 8], ⟨237, true, (175327/500000)⟩⟩]
def state42 : List Endpoint := [⟨237, true, (175327/500000)⟩, ⟨123, true, (442611/1000000)⟩, ⟨235, true, (445799/1000000)⟩, ⟨89, true, (48891/100000)⟩, ⟨18, true, (443567/1000000)⟩, ⟨249, true, (732609/1000000)⟩, ⟨124, true, (388367/500000)⟩, ⟨58, true, (760719/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨237, true, (175327/500000)⟩, ⟨123, true, (442611/1000000)⟩, ⟨235, true, (445799/1000000)⟩, ⟨89, true, (48891/100000)⟩, ⟨18, true, (443567/1000000)⟩, ⟨249, true, (732609/1000000)⟩, ⟨124, true, (388367/500000)⟩, ⟨58, true, (760719/1000000)⟩, ⟨35, true, (72227/100000)⟩, ⟨367, true, (6121/50000)⟩, ⟨167, true, (44221/250000)⟩, ⟨137, true, (108111/500000)⟩, ⟨127, true, (311543/1000000)⟩, ⟨579, true, (145243/1000000)⟩, ⟨167, false, (4711/20000)⟩, ⟨269, true, (6229/31250)⟩, ⟨126, true, (214377/1000000)⟩, ⟨478, true, (96839/500000)⟩, ⟨379, false, (259329/1000000)⟩, ⟨378, true, (61193/500000)⟩, ⟨279, false, (394799/1000000)⟩, ⟨127, false, (425767/1000000)⟩, ⟨456, true, (107403/500000)⟩, ⟨368, true, (25293/250000)⟩, ⟨689, true, (196281/1000000)⟩, ⟨236, true, (67617/500000)⟩, ⟨468, false, (333637/1000000)⟩, ⟨678, true, (160869/1000000)⟩, ⟨568, true, (286093/1000000)⟩, ⟨179, true, (24631/250000)⟩, ⟨169, true, (893/8000)⟩, ⟨168, false, (342097/1000000)⟩, ⟨468, true, (25249/125000)⟩, ⟨168, true, (43/250)⟩, ⟨158, true, (245451/500000)⟩, ⟨247, true, (83599/250000)⟩, ⟨568, false, (58741/125000)⟩, ⟨56, true, (313567/1000000)⟩, ⟨25, true, (358329/1000000)⟩, ⟨157, true, (72911/500000)⟩, ⟨189, false, (352619/1000000)⟩, ⟨59, true, (6943/25000)⟩, ⟨234, true, (217123/1000000)⟩, ⟨279, true, (131753/500000)⟩, ⟨578, true, (189561/1000000)⟩, ⟨369, true, (12057/100000)⟩, ⟨268, true, (115503/1000000)⟩, ⟨178, true, (155519/1000000)⟩, ⟨358, true, (140919/1000000)⟩, ⟨479, true, (127207/1000000)⟩, ⟨467, true, (37099/250000)⟩, ⟨347, true, (115419/500000)⟩, ⟨149, true, (117243/1000000)⟩, ⟨38, true, (105823/1000000)⟩, ⟨28, true, (125159/1000000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2124690380051779/3937562500000000)⟩, ⟨148, false, (9277597982029/15687500000000)⟩, ⟨458, false, (738252792063/2510000000000)⟩, ⟨349, false, (143864707467241/196878125000000)⟩, ⟨134, false, (150016265029/196093750000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨125, false, (25833706541/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (53750106759/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (141584089/251000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5180285043/7875125000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (14372532873459/62750000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 43, 49, 50, 53, 54, 55, 59, 60, 61, 62, 64, 65, 66, 69, 70, 71, 72, 76, 80, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 2, [88, 87, 22], ⟨245, true, (200403/500000)⟩⟩, ⟨.polynomial 88, [67, 13, 79], ⟨247, false, (22431/50000)⟩⟩, ⟨.polynomial 138, [0, 90, 87], ⟨467, false, (13131/50000)⟩⟩, ⟨.polynomial 4, [90, 49, 31], ⟨258, true, (123649/250000)⟩⟩, ⟨.polynomial 119, [20, 50, 37], ⟨128, true, (12547/25000)⟩⟩, ⟨.polynomial 90, [90, 51, 32], ⟨278, true, (92343/250000)⟩⟩, ⟨.polynomial 91, [52, 21, 30], ⟨289, true, (63889/125000)⟩⟩, ⟨.polynomial 139, [58, 18, 85], ⟨134, true, (27003/50000)⟩⟩]
def state43 : List Endpoint := [⟨134, true, (27003/50000)⟩, ⟨289, true, (63889/125000)⟩, ⟨278, true, (92343/250000)⟩, ⟨128, true, (12547/25000)⟩, ⟨258, true, (123649/250000)⟩, ⟨467, false, (13131/50000)⟩, ⟨247, false, (22431/50000)⟩, ⟨245, true, (200403/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 92, [86, 58, 18], ⟨146, true, (10457/25000)⟩⟩, ⟨.polynomial 93, [87, 26, 56], ⟨148, true, (442197/1000000)⟩⟩, ⟨.polynomial 94, [27, 59, 85], ⟨489, true, (82777/200000)⟩⟩, ⟨.polynomial 95, [50, 87, 21], ⟨156, true, (207853/500000)⟩⟩, ⟨.polynomial 97, [56, 25, 87], ⟨589, true, (106951/250000)⟩⟩, ⟨.polynomial 5, [21, 103, 66, 50, 82], ⟨36, true, (57247/500000)⟩⟩, ⟨.polynomial 100, [20, 99, 102, 26, 12], ⟨126, true, (112801/500000)⟩⟩, ⟨.polynomial 101, [103, 58, 20, 100, 13], ⟨269, true, (206497/1000000)⟩⟩]
def state44 : List Endpoint := [⟨269, true, (206497/1000000)⟩, ⟨126, true, (112801/500000)⟩, ⟨36, true, (57247/500000)⟩, ⟨589, true, (106951/250000)⟩, ⟨156, true, (207853/500000)⟩, ⟨489, true, (82777/200000)⟩, ⟨148, true, (442197/1000000)⟩, ⟨146, true, (10457/25000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 121, [58, 6, 22, 100, 78], ⟨248, true, (54981/250000)⟩⟩, ⟨.polynomial 122, [16, 8, 105, 98, 83], ⟨456, true, (22147/100000)⟩⟩, ⟨.polynomial 12, [17, 96, 53, 99, 84], ⟨457, true, (133463/1000000)⟩⟩, ⟨.polynomial 17, [112, 71, 110, 25, 90], ⟨129, true, (110413/1000000)⟩⟩, ⟨.polynomial 19, [24, 97, 111, 54, 60], ⟨15, true, (246457/1000000)⟩⟩, ⟨.polynomial 104, [22, 50, 1, 32, 42], ⟨139, true, (79247/500000)⟩⟩, ⟨.polynomial 20, [28, 99, 2, 103, 86], ⟨149, true, (59459/500000)⟩⟩, ⟨.polynomial 123, [18, 52, 3, 70, 44], ⟨189, true, (156467/1000000)⟩⟩]
def state45 : List Endpoint := [⟨189, true, (156467/1000000)⟩, ⟨149, true, (59459/500000)⟩, ⟨139, true, (79247/500000)⟩, ⟨15, true, (246457/1000000)⟩, ⟨129, true, (110413/1000000)⟩, ⟨457, true, (133463/1000000)⟩, ⟨456, true, (22147/100000)⟩, ⟨248, true, (54981/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 124, [61, 57, 114, 12, 60], ⟨16, true, (197039/1000000)⟩⟩, ⟨.polynomial 140, [113, 52, 110, 57, 22], ⟨268, true, (128497/1000000)⟩⟩, ⟨.polynomial 127, [61, 36, 111, 104, 47], ⟨467, true, (79619/500000)⟩⟩, ⟨.polynomial 128, [62, 56, 70, 105, 48], ⟨479, true, (134937/1000000)⟩⟩, ⟨.polynomial 21, [63, 103, 22, 0, 48], ⟨478, true, (205017/1000000)⟩⟩, ⟨.polynomial 141, [83, 77, 36, 118, 92], ⟨38, true, (4297/40000)⟩⟩, ⟨.polynomial 22, [0, 110, 37, 114, 100], ⟨358, true, (143131/1000000)⟩⟩, ⟨.polynomial 142, [115, 64, 54, 21, 57], ⟨138, true, (45509/250000)⟩⟩]
def state46 : List Endpoint := [⟨138, true, (45509/250000)⟩, ⟨358, true, (143131/1000000)⟩, ⟨38, true, (4297/40000)⟩, ⟨478, true, (205017/1000000)⟩, ⟨479, true, (134937/1000000)⟩, ⟨467, true, (79619/500000)⟩, ⟨268, true, (128497/1000000)⟩, ⟨16, true, (197039/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨138, true, (45509/250000)⟩, ⟨358, true, (143131/1000000)⟩, ⟨38, true, (4297/40000)⟩, ⟨478, true, (205017/1000000)⟩, ⟨479, true, (134937/1000000)⟩, ⟨467, true, (79619/500000)⟩, ⟨268, true, (128497/1000000)⟩, ⟨16, true, (197039/1000000)⟩, ⟨189, true, (156467/1000000)⟩, ⟨149, true, (59459/500000)⟩, ⟨139, true, (79247/500000)⟩, ⟨15, true, (246457/1000000)⟩, ⟨129, true, (110413/1000000)⟩, ⟨457, true, (133463/1000000)⟩, ⟨456, true, (22147/100000)⟩, ⟨248, true, (54981/250000)⟩, ⟨269, true, (206497/1000000)⟩, ⟨126, true, (112801/500000)⟩, ⟨36, true, (57247/500000)⟩, ⟨589, true, (106951/250000)⟩, ⟨156, true, (207853/500000)⟩, ⟨489, true, (82777/200000)⟩, ⟨148, true, (442197/1000000)⟩, ⟨146, true, (10457/25000)⟩, ⟨134, true, (27003/50000)⟩, ⟨289, true, (63889/125000)⟩, ⟨278, true, (92343/250000)⟩, ⟨258, true, (123649/250000)⟩, ⟨237, true, (175327/500000)⟩, ⟨235, true, (445799/1000000)⟩, ⟨89, true, (48891/100000)⟩, ⟨249, true, (732609/1000000)⟩, ⟨124, true, (388367/500000)⟩, ⟨58, true, (760719/1000000)⟩, ⟨367, true, (6121/50000)⟩, ⟨167, true, (44221/250000)⟩, ⟨137, true, (108111/500000)⟩, ⟨579, true, (145243/1000000)⟩, ⟨167, false, (4711/20000)⟩, ⟨379, false, (259329/1000000)⟩, ⟨378, true, (61193/500000)⟩, ⟨127, false, (425767/1000000)⟩, ⟨368, true, (25293/250000)⟩, ⟨689, true, (196281/1000000)⟩, ⟨236, true, (67617/500000)⟩, ⟨468, false, (333637/1000000)⟩, ⟨678, true, (160869/1000000)⟩, ⟨179, true, (24631/250000)⟩, ⟨169, true, (893/8000)⟩, ⟨168, false, (342097/1000000)⟩, ⟨247, true, (83599/250000)⟩, ⟨56, true, (313567/1000000)⟩, ⟨25, true, (358329/1000000)⟩, ⟨59, true, (6943/25000)⟩, ⟨234, true, (217123/1000000)⟩, ⟨369, true, (12057/100000)⟩, ⟨678, false, (55329/200000)⟩, ⟨589, false, (8599205057/12600200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2124690380051779/3937562500000000)⟩, ⟨148, false, (9277597982029/15687500000000)⟩, ⟨458, false, (738252792063/2510000000000)⟩, ⟨349, false, (143864707467241/196878125000000)⟩, ⟨134, false, (150016265029/196093750000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (53750106759/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (141584089/251000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5180285043/7875125000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (14372532873459/62750000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (353003/627500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 32, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 50, 51, 53, 55, 56, 57, 58, 59, 61, 62, 63, 67, 69, 70, 73, 74, 77, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 129, [84, 43, 42, 21, 45], ⟨389, true, (90109/500000)⟩⟩, ⟨.polynomial 24, [83, 34, 43, 12, 1, 52, 74], ⟨168, true, (174287/1000000)⟩⟩, ⟨.polynomial 130, [44, 55, 1, 53, 57, 35, 75], ⟨689, true, (201173/1000000)⟩⟩, ⟨.polynomial 27, [86, 93, 23, 5, 85, 36, 71], ⟨356, true, (222741/1000000)⟩⟩, ⟨.polynomial 28, [86, 35, 52, 58, 14, 92, 70], ⟨369, true, (125543/1000000)⟩⟩, ⟨.polynomial 131, [80, 37, 13, 55, 52, 20, 70], ⟨178, true, (16683/100000)⟩⟩, ⟨.polynomial 37, [35, 84, 92, 30, 34, 87, 72], ⟨357, true, (201603/1000000)⟩⟩, ⟨.polynomial 133, [93, 29, 33, 88, 34, 85, 73], ⟨578, true, (201279/1000000)⟩⟩]
def state47 : List Endpoint := [⟨578, true, (201279/1000000)⟩, ⟨357, true, (201603/1000000)⟩, ⟨178, true, (16683/100000)⟩, ⟨369, true, (125543/1000000)⟩, ⟨356, true, (222741/1000000)⟩, ⟨689, true, (201173/1000000)⟩, ⟨168, true, (174287/1000000)⟩, ⟨389, true, (90109/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 38, [34, 17, 83, 40, 33, 86, 68], ⟨279, true, (276791/1000000)⟩⟩, ⟨.polynomial 111, [93, 26, 24, 91, 98, 32, 58], ⟨234, true, (58707/250000)⟩⟩, ⟨.polynomial 116, [0, 85, 94, 1, 99, 14, 49], ⟨248, true, (115933/500000)⟩⟩, ⟨.polynomial 45, [63, 86, 97, 41, 103, 36, 68], ⟨27, true, (185103/1000000)⟩⟩, ⟨.polynomial 46, [63, 87, 88, 42, 104, 9, 69], ⟨67, true, (136767/1000000)⟩⟩, ⟨.polynomial 47, [45, 88, 91, 38, 63, 21, 72], ⟨127, true, (318927/1000000)⟩⟩, ⟨.polynomial 47, [55, 73, 46, 89, 92, 39, 64], ⟨189, false, (328869/1000000)⟩⟩, ⟨.polynomial 48, [96, 90, 93, 34, 28, 23, 74], ⟨157, true, (151909/1000000)⟩⟩]
def state48 : List Endpoint := [⟨157, true, (151909/1000000)⟩, ⟨189, false, (328869/1000000)⟩, ⟨127, true, (318927/1000000)⟩, ⟨67, true, (136767/1000000)⟩, ⟨27, true, (185103/1000000)⟩, ⟨248, true, (115933/500000)⟩, ⟨234, true, (58707/250000)⟩, ⟨279, true, (276791/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨157, true, (151909/1000000)⟩, ⟨189, false, (328869/1000000)⟩, ⟨127, true, (318927/1000000)⟩, ⟨67, true, (136767/1000000)⟩, ⟨27, true, (185103/1000000)⟩, ⟨248, true, (115933/500000)⟩, ⟨234, true, (58707/250000)⟩, ⟨279, true, (276791/1000000)⟩, ⟨578, true, (201279/1000000)⟩, ⟨357, true, (201603/1000000)⟩, ⟨178, true, (16683/100000)⟩, ⟨369, true, (125543/1000000)⟩, ⟨356, true, (222741/1000000)⟩, ⟨168, true, (174287/1000000)⟩, ⟨138, true, (45509/250000)⟩, ⟨358, true, (143131/1000000)⟩, ⟨38, true, (4297/40000)⟩, ⟨478, true, (205017/1000000)⟩, ⟨479, true, (134937/1000000)⟩, ⟨467, true, (79619/500000)⟩, ⟨268, true, (128497/1000000)⟩, ⟨16, true, (197039/1000000)⟩, ⟨149, true, (59459/500000)⟩, ⟨139, true, (79247/500000)⟩, ⟨15, true, (246457/1000000)⟩, ⟨129, true, (110413/1000000)⟩, ⟨456, true, (22147/100000)⟩, ⟨269, true, (206497/1000000)⟩, ⟨126, true, (112801/500000)⟩, ⟨36, true, (57247/500000)⟩, ⟨124, true, (388367/500000)⟩, ⟨58, true, (760719/1000000)⟩, ⟨367, true, (6121/50000)⟩, ⟨167, true, (44221/250000)⟩, ⟨137, true, (108111/500000)⟩, ⟨579, true, (145243/1000000)⟩, ⟨167, false, (4711/20000)⟩, ⟨378, true, (61193/500000)⟩, ⟨236, true, (67617/500000)⟩, ⟨678, true, (160869/1000000)⟩, ⟨678, false, (55329/200000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2124690380051779/3937562500000000)⟩, ⟨148, false, (9277597982029/15687500000000)⟩, ⟨458, false, (738252792063/2510000000000)⟩, ⟨349, false, (143864707467241/196878125000000)⟩, ⟨134, false, (150016265029/196093750000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (53750106759/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (141584089/251000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5180285043/7875125000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (14372532873459/62750000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 32, 33, 34, 48, 49, 50, 51, 52, 53, 54, 56, 60, 62, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 49, [4, 74, 68], ⟨25, true, (371103/1000000)⟩⟩, ⟨.polynomial 50, [30, 4, 33], ⟨37, true, (373681/1000000)⟩⟩, ⟨.polynomial 54, [76, 5, 61], ⟨56, true, (322767/1000000)⟩⟩, ⟨.polynomial 117, [0, 55, 75], ⟨568, false, (57591/125000)⟩⟩, ⟨.polynomial 55, [25, 76, 17], ⟨18, true, (232163/500000)⟩⟩, ⟨.polynomial 57, [43, 33, 70], ⟨123, true, (113459/250000)⟩⟩, ⟨.polynomial 58, [44, 33, 17], ⟨239, true, (233637/500000)⟩⟩, ⟨.polynomial 59, [77, 76, 33], ⟨245, true, (40747/100000)⟩⟩]
def state49 : List Endpoint := [⟨245, true, (40747/100000)⟩, ⟨239, true, (233637/500000)⟩, ⟨123, true, (113459/250000)⟩, ⟨18, true, (232163/500000)⟩, ⟨568, false, (57591/125000)⟩, ⟨56, true, (322767/1000000)⟩, ⟨37, true, (373681/1000000)⟩, ⟨25, true, (371103/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 134, [57, 78, 36], ⟨146, false, (534561/1000000)⟩⟩, ⟨.polynomial 60, [58, 11, 70], ⟨247, false, (110309/250000)⟩⟩, ⟨.polynomial 61, [80, 77, 29], ⟨247, true, (172619/500000)⟩⟩, ⟨.polynomial 64, [39, 31, 24], ⟨128, true, (264193/500000)⟩⟩, ⟨.polynomial 143, [79, 32, 51], ⟨278, true, (191183/500000)⟩⟩, ⟨.polynomial 144, [22, 47, 13], ⟨135, true, (284867/500000)⟩⟩, ⟨.polynomial 65, [75, 33, 47], ⟨146, true, (214561/500000)⟩⟩, ⟨.polynomial 66, [76, 32, 25], ⟨148, true, (464847/1000000)⟩⟩]
def state50 : List Endpoint := [⟨148, true, (464847/1000000)⟩, ⟨146, true, (214561/500000)⟩, ⟨135, true, (284867/500000)⟩, ⟨278, true, (191183/500000)⟩, ⟨128, true, (264193/500000)⟩, ⟨247, true, (172619/500000)⟩, ⟨247, false, (110309/250000)⟩, ⟨146, false, (534561/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 118, [16, 24, 26], ⟨158, true, (260009/500000)⟩⟩, ⟨.polynomial 68, [25, 52, 75], ⟨589, true, (219761/500000)⟩⟩, ⟨.polynomial 73, [3, 61], ⟨168, true, (45261/250000)⟩⟩, ⟨.polynomial 137, [3, 10], ⟨468, true, (27743/125000)⟩⟩, ⟨.polynomial 75, [56, 60], ⟨168, false, (16143/50000)⟩⟩, ⟨.polynomial 145, [7], ⟨345, false, (215133/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 34, 19, 51, 95, 45, 82], ⟨169, true, (58559/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [79, 32, 97, 21, 96, 46, 83], ⟨179, true, (99949/1000000)⟩⟩]
def state51 : List Endpoint := [⟨179, true, (99949/1000000)⟩, ⟨169, true, (58559/500000)⟩, ⟨345, false, (215133/500000)⟩, ⟨168, false, (16143/50000)⟩, ⟨468, true, (27743/125000)⟩, ⟨168, true, (45261/250000)⟩, ⟨589, true, (219761/500000)⟩, ⟨158, true, (260009/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [79, 89, 45, 53, 55, 39, 7], ⟨568, true, (295537/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [77, 0, 97, 22, 49, 20], ⟨16, true, (197137/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,4, true⟩, [78, 1, 98, 23, 83, 4, 92], ⟨346, false, (17859/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,8, false⟩, [79, 2, 99, 24, 80, 71], ⟨468, false, (81929/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [79, 9, 100, 2, 104, 22, 99], ⟨236, true, (68783/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [79, 94, 57, 0, 16, 66, 39], ⟨678, true, (168283/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [79, 15, 58, 100, 101, 96, 44], ⟨368, true, (20541/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [80, 16, 59, 101, 23, 95], ⟨456, true, (45983/200000)⟩⟩]
def state52 : List Endpoint := [⟨456, true, (45983/200000)⟩, ⟨368, true, (20541/200000)⟩, ⟨678, true, (168283/1000000)⟩, ⟨236, true, (68783/500000)⟩, ⟨468, false, (81929/250000)⟩, ⟨346, false, (17859/50000)⟩, ⟨16, true, (197137/1000000)⟩, ⟨568, true, (295537/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨456, true, (45983/200000)⟩, ⟨368, true, (20541/200000)⟩, ⟨678, true, (168283/1000000)⟩, ⟨468, false, (81929/250000)⟩, ⟨346, false, (17859/50000)⟩, ⟨16, true, (197137/1000000)⟩, ⟨568, true, (295537/1000000)⟩, ⟨179, true, (99949/1000000)⟩, ⟨169, true, (58559/500000)⟩, ⟨168, false, (16143/50000)⟩, ⟨468, true, (27743/125000)⟩, ⟨168, true, (45261/250000)⟩, ⟨589, true, (219761/500000)⟩, ⟨158, true, (260009/500000)⟩, ⟨148, true, (464847/1000000)⟩, ⟨146, true, (214561/500000)⟩, ⟨278, true, (191183/500000)⟩, ⟨128, true, (264193/500000)⟩, ⟨247, true, (172619/500000)⟩, ⟨247, false, (110309/250000)⟩, ⟨239, true, (233637/500000)⟩, ⟨568, false, (57591/125000)⟩, ⟨56, true, (322767/1000000)⟩, ⟨25, true, (371103/1000000)⟩, ⟨157, true, (151909/1000000)⟩, ⟨189, false, (328869/1000000)⟩, ⟨127, true, (318927/1000000)⟩, ⟨248, true, (115933/500000)⟩, ⟨234, true, (58707/250000)⟩, ⟨279, true, (276791/1000000)⟩, ⟨578, true, (201279/1000000)⟩, ⟨178, true, (16683/100000)⟩, ⟨356, true, (222741/1000000)⟩, ⟨358, true, (143131/1000000)⟩, ⟨38, true, (4297/40000)⟩, ⟨479, true, (134937/1000000)⟩, ⟨467, true, (79619/500000)⟩, ⟨149, true, (59459/500000)⟩, ⟨139, true, (79247/500000)⟩, ⟨129, true, (110413/1000000)⟩, ⟨124, true, (388367/500000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2124690380051779/3937562500000000)⟩, ⟨148, false, (9277597982029/15687500000000)⟩, ⟨349, false, (143864707467241/196878125000000)⟩, ⟨134, false, (150016265029/196093750000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (53750106759/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (141584089/251000000)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (14372532873459/62750000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 28, 29, 31, 32, 33, 34, 37, 38, 39, 40, 42, 44, 47, 48, 50, 51, 54, 55, 57, 62, 73, 74, 75, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [48, 57, 26, 18, 48], ⟨127, false, (16597/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [49, 58, 27, 19, 48, 40], ⟨279, false, (381593/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [50, 59, 28, 20, 22, 46, 40], ⟨379, false, (24031/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [51, 60, 29, 21, 30, 17], ⟨478, true, (106689/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [52, 61, 30, 22, 21, 47], ⟨178, false, (230023/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [24, 41, 68, 71, 45, 31], ⟨126, true, (115467/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,8, false⟩, [25, 42, 69, 72, 33, 22], ⟨268, true, (64731/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [26, 43, 70, 73, 6, 64], ⟨167, false, (44083/200000)⟩⟩]
def state53 : List Endpoint := [⟨167, false, (44083/200000)⟩, ⟨268, true, (64731/500000)⟩, ⟨126, true, (115467/500000)⟩, ⟨178, false, (230023/1000000)⟩, ⟨478, true, (106689/500000)⟩, ⟨379, false, (24031/100000)⟩, ⟨279, false, (381593/1000000)⟩, ⟨127, false, (16597/40000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [51, 39, 4, 65, 66, 64, 20], ⟨579, true, (147491/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [51, 63, 44, 5, 49, 26, 48], ⟨127, true, (329777/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [52, 64, 45, 6, 25, 21, 18], ⟨167, true, (93439/500000)⟩⟩, ⟨.polynomial 0, [66, 13], ⟨58, true, (768133/1000000)⟩⟩, ⟨.polynomial 1, [75, 1], ⟨124, true, (98341/125000)⟩⟩, ⟨.polynomial 82, [18, 81, 24], ⟨18, true, (471181/1000000)⟩⟩, ⟨.polynomial 2, [80, 79, 14], ⟨245, true, (83183/200000)⟩⟩, ⟨.polynomial 88, [63, 5, 72], ⟨247, false, (215193/500000)⟩⟩]
def state54 : List Endpoint := [⟨247, false, (215193/500000)⟩, ⟨245, true, (83183/200000)⟩, ⟨18, true, (471181/1000000)⟩, ⟨124, true, (98341/125000)⟩, ⟨58, true, (768133/1000000)⟩, ⟨167, true, (93439/500000)⟩, ⟨127, true, (329777/1000000)⟩, ⟨579, true, (147491/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 4, [81, 9, 22], ⟨258, true, (517999/1000000)⟩⟩, ⟨.polynomial 119, [11, 10, 28], ⟨128, true, (1692/3125)⟩⟩, ⟨.polynomial 90, [81, 11, 20], ⟨278, true, (78149/200000)⟩⟩, ⟨.polynomial 92, [76, 55, 8], ⟨146, true, (109779/250000)⟩⟩, ⟨.polynomial 93, [77, 16, 51], ⟨148, true, (59151/125000)⟩⟩, ⟨.polynomial 95, [45, 76, 10], ⟨156, true, (431787/1000000)⟩⟩, ⟨.polynomial 97, [52, 13, 76], ⟨589, true, (44177/100000)⟩⟩, ⟨.polynomial 146, [95, 11, 46, 57, 76], ⟨28, true, (25397/200000)⟩⟩]
def state55 : List Endpoint := [⟨28, true, (25397/200000)⟩, ⟨589, true, (44177/100000)⟩, ⟨156, true, (431787/1000000)⟩, ⟨148, true, (59151/125000)⟩, ⟨146, true, (109779/250000)⟩, ⟨278, true, (78149/200000)⟩, ⟨128, true, (1692/3125)⟩, ⟨258, true, (517999/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 100, [11, 87, 90, 14, 8], ⟨126, true, (12063/50000)⟩⟩, ⟨.polynomial 121, [53, 4, 12, 87, 70], ⟨248, true, (60223/250000)⟩⟩, ⟨.polynomial 12, [11, 83, 44, 86, 74], ⟨457, true, (138021/1000000)⟩⟩, ⟨.polynomial 17, [98, 64, 96, 14, 78], ⟨129, true, (55927/500000)⟩⟩, ⟨.polynomial 19, [14, 84, 97, 41, 53], ⟨15, true, (140149/500000)⟩⟩, ⟨.polynomial 123, [11, 36, 1, 60, 28], ⟨189, true, (175397/1000000)⟩⟩, ⟨.polynomial 147, [52, 31, 98, 62, 51], ⟨36, true, (7307/62500)⟩⟩, ⟨.polynomial 124, [53, 42, 99, 9, 52], ⟨16, true, (21399/100000)⟩⟩]
def state56 : List Endpoint := [⟨16, true, (21399/100000)⟩, ⟨36, true, (7307/62500)⟩, ⟨189, true, (175397/1000000)⟩, ⟨15, true, (140149/500000)⟩, ⟨129, true, (55927/500000)⟩, ⟨457, true, (138021/1000000)⟩, ⟨248, true, (60223/250000)⟩, ⟨126, true, (12063/50000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨16, true, (21399/100000)⟩, ⟨36, true, (7307/62500)⟩, ⟨189, true, (175397/1000000)⟩, ⟨15, true, (140149/500000)⟩, ⟨457, true, (138021/1000000)⟩, ⟨248, true, (60223/250000)⟩, ⟨126, true, (12063/50000)⟩, ⟨28, true, (25397/200000)⟩, ⟨589, true, (44177/100000)⟩, ⟨148, true, (59151/125000)⟩, ⟨146, true, (109779/250000)⟩, ⟨278, true, (78149/200000)⟩, ⟨258, true, (517999/1000000)⟩, ⟨18, true, (471181/1000000)⟩, ⟨124, true, (98341/125000)⟩, ⟨58, true, (768133/1000000)⟩, ⟨167, true, (93439/500000)⟩, ⟨127, true, (329777/1000000)⟩, ⟨167, false, (44083/200000)⟩, ⟨178, false, (230023/1000000)⟩, ⟨379, false, (24031/100000)⟩, ⟨279, false, (381593/1000000)⟩, ⟨127, false, (16597/40000)⟩, ⟨368, true, (20541/200000)⟩, ⟨468, false, (81929/250000)⟩, ⟨346, false, (17859/50000)⟩, ⟨179, true, (99949/1000000)⟩, ⟨169, true, (58559/500000)⟩, ⟨168, false, (16143/50000)⟩, ⟨468, true, (27743/125000)⟩, ⟨247, true, (172619/500000)⟩, ⟨56, true, (322767/1000000)⟩, ⟨279, true, (276791/1000000)⟩, ⟨358, true, (143131/1000000)⟩, ⟨158, false, (25504648051/31500500000)⟩, ⟨489, false, (2124690380051779/3937562500000000)⟩, ⟨148, false, (9277597982029/15687500000000)⟩, ⟨258, false, (12958485511/15750250000)⟩, ⟨124, false, (53750106759/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (141584089/251000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (14372532873459/62750000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 15, 18, 19, 20, 21, 22, 24, 27, 29, 30, 31, 33, 35, 36, 39, 40, 41, 42, 50, 54, 61, 65, 73, 74, 75, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 148, [49, 29, 23, 10, 25], ⟨168, true, (184053/1000000)⟩⟩, ⟨.polynomial 127, [31, 17, 52, 47, 23], ⟨467, true, (11021/62500)⟩⟩, ⟨.polynomial 128, [32, 28, 34, 48, 24], ⟨479, true, (145201/1000000)⟩⟩, ⟨.polynomial 21, [33, 46, 14, 0, 24], ⟨478, true, (232823/1000000)⟩⟩, ⟨.polynomial 149, [21, 47, 15, 30, 23], ⟨279, true, (75779/250000)⟩⟩, ⟨.polynomial 149, [22, 48, 16, 31, 26], ⟨178, true, (182717/1000000)⟩⟩, ⟨.polynomial 141, [13, 39, 21, 60, 43], ⟨38, true, (108917/1000000)⟩⟩, ⟨.polynomial 22, [0, 54, 22, 57, 47], ⟨358, true, (144599/1000000)⟩⟩]
def state57 : List Endpoint := [⟨358, true, (144599/1000000)⟩, ⟨38, true, (108917/1000000)⟩, ⟨178, true, (182717/1000000)⟩, ⟨279, true, (75779/250000)⟩, ⟨478, true, (232823/1000000)⟩, ⟨479, true, (145201/1000000)⟩, ⟨467, true, (11021/62500)⟩, ⟨168, true, (184053/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 142, [58, 7, 31, 17, 32], ⟨138, true, (50133/250000)⟩⟩, ⟨.polynomial 24, [58, 24, 32, 12, 0, 40, 51], ⟨168, true, (5881/31250)⟩⟩, ⟨.polynomial 133, [62, 19, 21, 58, 22, 56, 48], ⟨578, true, (212949/1000000)⟩⟩, ⟨.polynomial 111, [61, 17, 16, 60, 65, 21, 39], ⟨234, true, (265371/1000000)⟩⟩, ⟨.polynomial 150, [23, 39, 55, 18, 7, 2, 30], ⟨289, true, (568221/1000000)⟩⟩, ⟨.polynomial 151, [44, 7, 57, 26, 70, 3, 47], ⟨67, true, (148577/1000000)⟩⟩, ⟨.polynomial 116, [2, 57, 64, 9, 68, 11, 34], ⟨248, true, (276197/1000000)⟩⟩, ⟨.polynomial 47, [29, 58, 61, 2, 45, 17, 50], ⟨127, true, (345747/1000000)⟩⟩]
def state58 : List Endpoint := [⟨127, true, (345747/1000000)⟩, ⟨248, true, (276197/1000000)⟩, ⟨67, true, (148577/1000000)⟩, ⟨289, true, (568221/1000000)⟩, ⟨234, true, (265371/1000000)⟩, ⟨578, true, (212949/1000000)⟩, ⟨168, true, (5881/31250)⟩, ⟨138, true, (50133/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨127, true, (345747/1000000)⟩, ⟨248, true, (276197/1000000)⟩, ⟨67, true, (148577/1000000)⟩, ⟨578, true, (212949/1000000)⟩, ⟨358, true, (144599/1000000)⟩, ⟨178, true, (182717/1000000)⟩, ⟨478, true, (232823/1000000)⟩, ⟨479, true, (145201/1000000)⟩, ⟨467, true, (11021/62500)⟩, ⟨16, true, (21399/100000)⟩, ⟨36, true, (7307/62500)⟩, ⟨189, true, (175397/1000000)⟩, ⟨457, true, (138021/1000000)⟩, ⟨589, true, (44177/100000)⟩, ⟨58, true, (768133/1000000)⟩, ⟨167, true, (93439/500000)⟩, ⟨489, false, (2124690380051779/3937562500000000)⟩, ⟨148, false, (9277597982029/15687500000000)⟩, ⟨124, false, (53750106759/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (14372532873459/62750000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 5, 8, 10, 12, 13, 14, 16, 17, 18, 20, 24, 31, 32, 51, 52, 54, 55, 57, 59, 60, 61, 62, 64, 65, 67, 69, 71, 72, 73] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 48, [25, 21, 24, 13, 12, 11, 16], ⟨157, true, (160479/1000000)⟩⟩, ⟨.polynomial 54, [32, 3, 23], ⟨56, true, (334577/1000000)⟩⟩, ⟨.polynomial 60, [20, 2, 26], ⟨247, false, (25901/62500)⟩⟩, ⟨.polynomial 61, [31, 30, 11], ⟨247, true, (11323/31250)⟩⟩, ⟨.polynomial 65, [28, 12, 19], ⟨146, true, (228107/500000)⟩⟩, ⟨.polynomial 66, [29, 11, 10], ⟨148, true, (25427/50000)⟩⟩, ⟨.polynomial 118, [5, 9, 11], ⟨158, true, (111229/200000)⟩⟩, ⟨.polynomial 73, [2, 24], ⟨168, true, (96237/500000)⟩⟩]
def state59 : List Endpoint := [⟨168, true, (96237/500000)⟩, ⟨158, true, (111229/200000)⟩, ⟨148, true, (25427/50000)⟩, ⟨146, true, (228107/500000)⟩, ⟨247, true, (11323/31250)⟩, ⟨247, false, (25901/62500)⟩, ⟨56, true, (334577/1000000)⟩, ⟨157, true, (160479/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [28, 34, 17, 18, 22, 12, 1], ⟨568, true, (76341/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [28, 0, 38, 7, 39, 32, 20], ⟨169, true, (31113/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [28, 34, 10, 6, 28], ⟨127, false, (397827/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [29, 35, 11, 7, 12, 5], ⟨478, true, (123041/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [9, 20, 39, 40, 1, 36], ⟨167, false, (198403/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [29, 34, 20, 1, 8, 5, 3], ⟨167, true, (39987/200000)⟩⟩]
def state60 : List Endpoint := [⟨167, true, (39987/200000)⟩, ⟨167, false, (198403/1000000)⟩, ⟨478, true, (123041/500000)⟩, ⟨127, false, (397827/1000000)⟩, ⟨169, true, (31113/250000)⟩, ⟨568, true, (76341/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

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
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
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
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  exact false_of_endpoints (index := areaIndex (1,6,7))
    (l := 0) (u := 1) (low := (39987/200000)) (high := (198403/1000000))
    hstate60 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨3,(172584089/251000000),true⟩)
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

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpmpmpmml
