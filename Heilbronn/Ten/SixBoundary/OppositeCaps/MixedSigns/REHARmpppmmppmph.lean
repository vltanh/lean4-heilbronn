module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRmpppmmppmp

/-! The scalar contradiction of the HA/RE route Rmpppmmppmph. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmppmph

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

open MixedSigns.RE_HA (base)

def splitBox : Box := [((124391/1000000),(457739/1000000)), ((63097/500000),(30463/62500)), ((316429/500000),(436903/500000)), ((257153/500000),(17227/20000)), ((257153/500000),(436903/500000)), ((620279/1000000),(17227/20000)), ((28883/200000),(214561/500000)), ((3433/12500),(153147/250000)), ((56341/125000),(390403/500000)), ((972471/2000000),(679881/1000000)), ((807501/1000000),1), ((124391/1000000),(22607/50000)), ((203097/1000000),(21763/40000)), ((831447/1000000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (6,9,0) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (3,6,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-224350021989/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((22682250397/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-8230857509/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((32726489/1562500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-25675094323/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-626853607/12500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-45967216363/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((75206816627/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-4097264607/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-17566451319/200000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((62431809871/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-8012808379/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((6883269341/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb17 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (3,6,9) false) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht13 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    change sarea (W 2) (W 5) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,5,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,5,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (0,2,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((332138717061/500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (2,5,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    apply Bracket.fact_intro (0,4,7) false
    change sarea (W 0) (W 4) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (0,4,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (0,4,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (0,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((67507337601/100000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (0,4,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨189, false, (1623803159/2500000000)⟩, ⟨179, false, (738836304777/2000000000000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨147, false, (750229/2000000)⟩, ⟨389, false, (28072706927/50000000000)⟩, ⟨139, false, (669280785051/1000000000000)⟩, ⟨359, false, (670709/1000000)⟩, ⟨135, false, (436903/500000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨134, false, (17227/20000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨129, false, (10724362409/20000000000)⟩, ⟨125, false, (8202319173/10000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨124, false, (17227/20000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨235, false, (186903/250000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨14, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨25, false, (332138717061/500000000000)⟩, ⟨24, false, (40903889393/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (3454515829/31250000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨345, true, (63097/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (22933232703/62500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (329469515147/1000000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (224350021989/1000000000000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (101729111481/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (1623803159/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((1623803159/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,7,9) true (738836304777/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((738836304777/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (25407215929/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25407215929/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,7) true (750229/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 7 true
              [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8])] ((750229/2000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (28072706927/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((28072706927/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (669280785051/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((669280785051/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (670709/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((670709/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (436903/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((436903/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (14746332747/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((14746332747/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (17227/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((17227/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (864239958927/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((864239958927/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (10724362409/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((10724362409/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (8202319173/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((8202319173/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (417127162841/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((417127162841/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (17227/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((17227/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (3219777981/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((3219777981/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (186903/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((186903/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (875609/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((875609/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (736959/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((736959/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (875609/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((875609/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,7) false (497581963437/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 7 false
              [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8])] ((497581963437/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (736959/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((736959/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (736959/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((736959/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (67507337601/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((67507337601/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (832790431179/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((832790431179/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (321979597977/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((321979597977/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (436903/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((436903/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (405208356733/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((405208356733/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (513346695913/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((513346695913/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (332138717061/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((332138717061/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (40903889393/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((40903889393/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (3454515829/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-3454515829/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (1326858087/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1326858087/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (263839578381/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-263839578381/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (63097/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-63097/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (22933232703/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-22933232703/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (329469515147/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-329469515147/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (224350021989/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-224350021989/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (101729111481/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-101729111481/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(-1,[56, 78]), (1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,5,7,9⟩
def clause : Clause := [[(1,[15, 179]), (-1,[17, 159]), (-1,[19, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 5 1 7 8 9
def clause : Clause := [[(-1,[178, 59]), (-1,[789, 15]), (-1,[189, 57]), (1,[179, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 9 0 5 7 8
def clause : Clause := [[(-1,[57, 189]), (-1,[578, 19]), (-1,[78, 159]), (1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (1,[35, 279]), (-1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.supportPent (3,8,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 9 0 2 3 8
def clause : Clause := [[(-1,[23, 689]), (-1,[238, 69]), (-1,[38, 269]), (1,[28, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    signed_clause hs C83.terms (by
      have h := p.upper_area.2
      norm_num [C83.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [89, 80, 61], ⟨24, true, (287729/1000000)⟩⟩, ⟨.polynomial 1, [86, 81, 53], ⟨34, true, (8207/20000)⟩⟩, ⟨.polynomial 2, [28, 79, 51], ⟨37, false, (250903/500000)⟩⟩, ⟨.polynomial 3, [84, 81, 44], ⟨45, true, (9267/31250)⟩⟩, ⟨.polynomial 4, [96, 70, 92, 88, 28], ⟨28, true, (108657/1000000)⟩⟩, ⟨.polynomial 5, [92, 76, 91, 80, 29], ⟨15, true, (108657/1000000)⟩⟩, ⟨.polynomial 6, [93, 76, 91, 84, 26], ⟨36, true, (171643/1000000)⟩⟩, ⟨.polynomial 7, [85, 75, 83, 77, 27], ⟨68, true, (147093/1000000)⟩⟩]
def state0 : List Endpoint := [⟨68, true, (147093/1000000)⟩, ⟨36, true, (171643/1000000)⟩, ⟨15, true, (108657/1000000)⟩, ⟨28, true, (108657/1000000)⟩, ⟨45, true, (9267/31250)⟩, ⟨37, false, (250903/500000)⟩, ⟨34, true, (8207/20000)⟩, ⟨24, true, (287729/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [100, 56, 95, 71, 24], ⟨38, true, (97899/1000000)⟩⟩, ⟨.polynomial 9, [96, 60, 0, 63, 36], ⟨358, true, (23721/250000)⟩⟩, ⟨.polynomial 10, [92, 71, 90, 72, 40], ⟨147, true, (17283/125000)⟩⟩, ⟨.polynomial 11, [5, 60, 88, 61, 37], ⟨157, true, (90513/500000)⟩⟩, ⟨.polynomial 12, [99, 48, 6, 59, 19], ⟨59, true, (27139/250000)⟩⟩, ⟨.polynomial 13, [90, 3, 89, 62, 39], ⟨578, true, (52079/500000)⟩⟩, ⟨.polynomial 14, [90, 53, 1, 54, 37], ⟨589, true, (55281/500000)⟩⟩, ⟨.polynomial 15, [80, 51, 75, 62, 22], ⟨259, true, (36713/250000)⟩⟩]
def state1 : List Endpoint := [⟨259, true, (36713/250000)⟩, ⟨589, true, (55281/500000)⟩, ⟨578, true, (52079/500000)⟩, ⟨59, true, (27139/250000)⟩, ⟨157, true, (90513/500000)⟩, ⟨147, true, (17283/125000)⟩, ⟨358, true, (23721/250000)⟩, ⟨38, true, (97899/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [89, 52, 87, 4, 17], ⟨15, true, (11581/100000)⟩⟩, ⟨.polynomial 17, [79, 63, 75, 70, 32], ⟨146, true, (88217/500000)⟩⟩, ⟨.polynomial 18, [82, 54, 74, 68, 30], ⟨139, true, (53041/250000)⟩⟩, ⟨.polynomial 19, [99, 76, 92, 80, 22], ⟨27, true, (138341/1000000)⟩⟩, ⟨.polynomial 20, [97, 63, 87, 69, 17], ⟨579, true, (51707/500000)⟩⟩, ⟨.polynomial 21, [94, 52, 88, 55, 22], ⟨78, true, (70237/500000)⟩⟩, ⟨.polynomial 22, [17, 64, 88, 85, 32], ⟨38, true, (54879/500000)⟩⟩, ⟨.polynomial 23, [0, 63, 99, 74, 44], ⟨358, true, (101429/1000000)⟩⟩]
def state2 : List Endpoint := [⟨358, true, (101429/1000000)⟩, ⟨38, true, (54879/500000)⟩, ⟨78, true, (70237/500000)⟩, ⟨579, true, (51707/500000)⟩, ⟨27, true, (138341/1000000)⟩, ⟨139, true, (53041/250000)⟩, ⟨146, true, (88217/500000)⟩, ⟨15, true, (11581/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [1, 57, 96, 66, 41], ⟨138, true, (3871/31250)⟩⟩, ⟨.polynomial 25, [96, 10, 91, 61, 25], ⟨59, true, (115199/1000000)⟩⟩, ⟨.polynomial 26, [90, 107, 72, 25, 84, 24, 48], ⟨236, true, (123301/1000000)⟩⟩, ⟨.polynomial 27, [61, 114, 71, 10, 2, 104, 46], ⟨137, true, (125481/1000000)⟩⟩, ⟨.polynomial 28, [62, 2, 59, 11, 61, 105, 47], ⟨179, true, (22687/200000)⟩⟩, ⟨.polynomial 29, [79, 84, 65, 2, 76, 87, 34], ⟨256, true, (129651/1000000)⟩⟩, ⟨.polynomial 30, [110, 77, 97, 84, 109, 79, 56], ⟨479, true, (99681/1000000)⟩⟩, ⟨.polynomial 31, [27, 77, 109, 84, 112, 81, 56], ⟨456, true, (195683/1000000)⟩⟩]
def state3 : List Endpoint := [⟨456, true, (195683/1000000)⟩, ⟨479, true, (99681/1000000)⟩, ⟨256, true, (129651/1000000)⟩, ⟨179, true, (22687/200000)⟩, ⟨137, true, (125481/1000000)⟩, ⟨236, true, (123301/1000000)⟩, ⟨59, true, (115199/1000000)⟩, ⟨138, true, (3871/31250)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨456, true, (195683/1000000)⟩, ⟨479, true, (99681/1000000)⟩, ⟨256, true, (129651/1000000)⟩, ⟨179, true, (22687/200000)⟩, ⟨137, true, (125481/1000000)⟩, ⟨236, true, (123301/1000000)⟩, ⟨59, true, (115199/1000000)⟩, ⟨138, true, (3871/31250)⟩, ⟨358, true, (101429/1000000)⟩, ⟨38, true, (54879/500000)⟩, ⟨78, true, (70237/500000)⟩, ⟨579, true, (51707/500000)⟩, ⟨27, true, (138341/1000000)⟩, ⟨139, true, (53041/250000)⟩, ⟨146, true, (88217/500000)⟩, ⟨259, true, (36713/250000)⟩, ⟨578, true, (52079/500000)⟩, ⟨147, true, (17283/125000)⟩, ⟨68, true, (147093/1000000)⟩, ⟨36, true, (171643/1000000)⟩, ⟨189, false, (1623803159/2500000000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨147, false, (750229/2000000)⟩, ⟨389, false, (28072706927/50000000000)⟩, ⟨359, false, (670709/1000000)⟩, ⟨135, false, (436903/500000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨134, false, (17227/20000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨129, false, (10724362409/20000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨124, false, (17227/20000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨25, false, (332138717061/500000000000)⟩, ⟨24, false, (40903889393/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (329469515147/1000000000000)⟩, ⟨37, true, (224350021989/1000000000000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 21, 24, 25, 32, 34, 35, 36, 38, 39, 40, 41, 42, 43, 45, 46, 47, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 77, 78, 81, 82, 83, 84, 85, 87, 88, 90, 91, 93, 94, 95, 97, 98, 99, 101, 102, 103, 105, 106, 108, 109, 110, 112, 113, 115, 117, 119, 122, 123, 124] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [82, 4, 76, 61, 81, 59, 40], ⟨567, true, (16883/125000)⟩⟩, ⟨.polynomial 33, [49, 20, 74, 60, 78, 59, 35], ⟨369, true, (32859/200000)⟩⟩, ⟨.polynomial 34, [11, 52, 58, 81, 75, 61, 41], ⟨168, true, (60457/500000)⟩⟩, ⟨.polynomial 35, [12, 6, 59, 81, 88, 52, 36], ⟨137, true, (138111/1000000)⟩⟩, ⟨.polynomial 36, [85, 52, 20, 81, 14, 55, 39], ⟨179, true, (57441/500000)⟩⟩, ⟨.polynomial 37, [93, 87, 7], ⟨25, true, (315651/1000000)⟩⟩, ⟨.polynomial 38, [90, 88, 6], ⟨45, true, (381683/1000000)⟩⟩, ⟨.polynomial 39, [91, 86, 21], ⟨14, true, (181217/500000)⟩⟩]
def state4 : List Endpoint := [⟨14, true, (181217/500000)⟩, ⟨45, true, (381683/1000000)⟩, ⟨25, true, (315651/1000000)⟩, ⟨179, true, (57441/500000)⟩, ⟨137, true, (138111/1000000)⟩, ⟨168, true, (60457/500000)⟩, ⟨369, true, (32859/200000)⟩, ⟨567, true, (16883/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [90, 84, 7], ⟨57, true, (40133/125000)⟩⟩, ⟨.polynomial 41, [88, 27, 6], ⟨18, true, (361007/1000000)⟩⟩, ⟨.polynomial 42, [15, 77, 69], ⟨123, true, (309301/1000000)⟩⟩, ⟨.polynomial 43, [42, 80, 28], ⟨127, false, (315043/500000)⟩⟩, ⟨.polynomial 44, [72, 69, 23], ⟨359, true, (144707/500000)⟩⟩, ⟨.polynomial 45, [12, 29, 60], ⟨568, true, (166111/500000)⟩⟩, ⟨.polynomial 46, [63, 9, 60], ⟨189, true, (150441/500000)⟩⟩, ⟨.polynomial 47, [89, 58], ⟨279, true, (34749/250000)⟩⟩]
def state5 : List Endpoint := [⟨279, true, (34749/250000)⟩, ⟨189, true, (150441/500000)⟩, ⟨568, true, (166111/500000)⟩, ⟨359, true, (144707/500000)⟩, ⟨127, false, (315043/500000)⟩, ⟨123, true, (309301/1000000)⟩, ⟨18, true, (361007/1000000)⟩, ⟨57, true, (40133/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [94, 52], ⟨15, true, (28659/200000)⟩⟩, ⟨.polynomial 49, [6, 5], ⟨237, true, (29699/250000)⟩⟩, ⟨.polynomial 50, [5, 41], ⟨589, true, (65287/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [64, 88, 102, 31, 28, 90, 81], ⟨378, true, (95381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [65, 89, 103, 32, 12, 90], ⟨147, true, (3753/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [66, 90, 104, 33, 27, 36, 75], ⟨579, true, (51903/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [66, 24, 104, 110, 99, 88, 73], ⟨169, true, (372/3125)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 88, 98, 111, 110, 95, 10], ⟨356, true, (356069/1000000)⟩⟩]
def state6 : List Endpoint := [⟨356, true, (356069/1000000)⟩, ⟨169, true, (372/3125)⟩, ⟨579, true, (51903/500000)⟩, ⟨147, true, (3753/25000)⟩, ⟨378, true, (95381/1000000)⟩, ⟨589, true, (65287/500000)⟩, ⟨237, true, (29699/250000)⟩, ⟨15, true, (28659/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [67, 89, 99, 112, 110, 6, 81], ⟨367, true, (121469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [68, 90, 100, 113, 16, 93, 3], ⟨567, true, (68137/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [67, 86, 17, 112, 67], ⟨37, false, (229871/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [68, 87, 18, 113, 68], ⟨357, false, (41049/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [69, 88, 19, 114, 11, 89], ⟨157, true, (105131/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [70, 89, 20, 115, 109, 37], ⟨578, true, (111131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 90, 21, 116, 107, 43, 81], ⟨179, true, (8549/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [71, 90, 110, 50, 41, 11, 80], ⟨678, true, (501/5000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (501/5000)⟩, ⟨179, true, (8549/62500)⟩, ⟨578, true, (111131/1000000)⟩, ⟨157, true, (105131/500000)⟩, ⟨357, false, (41049/125000)⟩, ⟨37, false, (229871/500000)⟩, ⟨567, true, (68137/500000)⟩, ⟨367, true, (121469/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨678, true, (501/5000)⟩, ⟨179, true, (8549/62500)⟩, ⟨578, true, (111131/1000000)⟩, ⟨157, true, (105131/500000)⟩, ⟨357, false, (41049/125000)⟩, ⟨37, false, (229871/500000)⟩, ⟨567, true, (68137/500000)⟩, ⟨367, true, (121469/1000000)⟩, ⟨356, true, (356069/1000000)⟩, ⟨169, true, (372/3125)⟩, ⟨147, true, (3753/25000)⟩, ⟨589, true, (65287/500000)⟩, ⟨15, true, (28659/200000)⟩, ⟨279, true, (34749/250000)⟩, ⟨189, true, (150441/500000)⟩, ⟨568, true, (166111/500000)⟩, ⟨359, true, (144707/500000)⟩, ⟨123, true, (309301/1000000)⟩, ⟨18, true, (361007/1000000)⟩, ⟨57, true, (40133/125000)⟩, ⟨45, true, (381683/1000000)⟩, ⟨25, true, (315651/1000000)⟩, ⟨137, true, (138111/1000000)⟩, ⟨168, true, (60457/500000)⟩, ⟨369, true, (32859/200000)⟩, ⟨456, true, (195683/1000000)⟩, ⟨479, true, (99681/1000000)⟩, ⟨59, true, (115199/1000000)⟩, ⟨138, true, (3871/31250)⟩, ⟨358, true, (101429/1000000)⟩, ⟨38, true, (54879/500000)⟩, ⟨78, true, (70237/500000)⟩, ⟨146, true, (88217/500000)⟩, ⟨36, true, (171643/1000000)⟩, ⟨189, false, (1623803159/2500000000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨147, false, (750229/2000000)⟩, ⟨359, false, (670709/1000000)⟩, ⟨135, false, (436903/500000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨134, false, (17227/20000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨129, false, (10724362409/20000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨25, false, (332138717061/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (224350021989/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 28, 29, 30, 32, 33, 38, 39, 40, 41, 42, 46, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 81, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104, 105, 106, 108, 109, 111, 112, 114, 115, 116, 118, 120, 121, 122] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [52, 66, 82, 33, 79, 65, 1], ⟨679, true, (32883/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [53, 67, 83, 34, 79, 65, 15], ⟨689, true, (172383/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [52, 27, 86, 88, 49, 65], ⟨568, false, (124309/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [51, 9, 83, 87, 86, 34], ⟨68, true, (77983/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [52, 10, 84, 88, 57, 8], ⟨356, false, (608549/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [52, 20, 1, 89, 32, 83], ⟨69, true, (9423/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [53, 8, 37, 25, 87, 65, 20], ⟨179, true, (6769/40000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [53, 30, 3, 89, 97, 24, 83], ⟨236, true, (17347/125000)⟩⟩]
def state8 : List Endpoint := [⟨236, true, (17347/125000)⟩, ⟨179, true, (6769/40000)⟩, ⟨69, true, (9423/100000)⟩, ⟨356, false, (608549/1000000)⟩, ⟨68, true, (77983/500000)⟩, ⟨568, false, (124309/200000)⟩, ⟨689, true, (172383/500000)⟩, ⟨679, true, (32883/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [53, 6, 2, 4, 28, 71, 70], ⟨456, true, (206667/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [54, 66, 88, 40, 29, 72, 71], ⟨457, true, (123661/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [53, 36, 23, 85, 86, 79, 74], ⟨378, true, (56867/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [53, 20, 83, 84, 87, 39, 75], ⟨368, true, (130613/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [52, 22, 34, 82, 28, 74, 71], ⟨579, true, (127231/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 39, 78, 83, 79, 45, 22], ⟨167, true, (13351/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [9, 20, 21, 81, 83, 77, 74], ⟨478, true, (7589/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [50, 73, 17, 18, 92, 32, 91], ⟨237, true, (143841/1000000)⟩⟩]
def state9 : List Endpoint := [⟨237, true, (143841/1000000)⟩, ⟨478, true, (7589/62500)⟩, ⟨167, true, (13351/125000)⟩, ⟨579, true, (127231/1000000)⟩, ⟨368, true, (130613/1000000)⟩, ⟨378, true, (56867/500000)⟩, ⟨457, true, (123661/1000000)⟩, ⟨456, true, (206667/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [51, 74, 18, 19, 24, 82, 4], ⟨367, true, (66409/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [51, 74, 10, 75, 35, 95], ⟨78, true, (75529/500000)⟩⟩, ⟨.polynomial 51, [98, 1], ⟨35, true, (183167/250000)⟩⟩, ⟨.polynomial 52, [99, 19], ⟨58, true, (14001/20000)⟩⟩, ⟨.polynomial 53, [100, 20], ⟨89, true, (14001/20000)⟩⟩, ⟨.polynomial 54, [82, 7], ⟨124, true, (353329/500000)⟩⟩, ⟨.polynomial 55, [110, 16, 94], ⟨29, true, (28023/100000)⟩⟩, ⟨.polynomial 56, [56, 17, 47], ⟨39, true, (53771/125000)⟩⟩]
def state10 : List Endpoint := [⟨39, true, (53771/125000)⟩, ⟨29, true, (28023/100000)⟩, ⟨124, true, (353329/500000)⟩, ⟨89, true, (14001/20000)⟩, ⟨58, true, (14001/20000)⟩, ⟨35, true, (183167/250000)⟩, ⟨78, true, (75529/500000)⟩, ⟨367, true, (66409/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨39, true, (53771/125000)⟩, ⟨29, true, (28023/100000)⟩, ⟨124, true, (353329/500000)⟩, ⟨89, true, (14001/20000)⟩, ⟨58, true, (14001/20000)⟩, ⟨35, true, (183167/250000)⟩, ⟨78, true, (75529/500000)⟩, ⟨367, true, (66409/500000)⟩, ⟨237, true, (143841/1000000)⟩, ⟨478, true, (7589/62500)⟩, ⟨167, true, (13351/125000)⟩, ⟨579, true, (127231/1000000)⟩, ⟨368, true, (130613/1000000)⟩, ⟨378, true, (56867/500000)⟩, ⟨457, true, (123661/1000000)⟩, ⟨456, true, (206667/1000000)⟩, ⟨236, true, (17347/125000)⟩, ⟨179, true, (6769/40000)⟩, ⟨69, true, (9423/100000)⟩, ⟨356, false, (608549/1000000)⟩, ⟨68, true, (77983/500000)⟩, ⟨568, false, (124309/200000)⟩, ⟨679, true, (32883/250000)⟩, ⟨678, true, (501/5000)⟩, ⟨37, false, (229871/500000)⟩, ⟨567, true, (68137/500000)⟩, ⟨169, true, (372/3125)⟩, ⟨589, true, (65287/500000)⟩, ⟨15, true, (28659/200000)⟩, ⟨25, true, (315651/1000000)⟩, ⟨168, true, (60457/500000)⟩, ⟨59, true, (115199/1000000)⟩, ⟨358, true, (101429/1000000)⟩, ⟨38, true, (54879/500000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨147, false, (750229/2000000)⟩, ⟨359, false, (670709/1000000)⟩, ⟨135, false, (436903/500000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨129, false, (10724362409/20000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨25, false, (332138717061/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (224350021989/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 29, 30, 33, 35, 36, 45, 47, 51, 53, 54, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 3, [77, 75, 15], ⟨45, true, (392667/1000000)⟩⟩, ⟨.polynomial 57, [77, 7, 10], ⟨48, true, (182741/500000)⟩⟩, ⟨.polynomial 58, [77, 74, 27], ⟨57, true, (161137/500000)⟩⟩, ⟨.polynomial 59, [77, 75, 13], ⟨17, true, (36601/125000)⟩⟩, ⟨.polynomial 60, [78, 24, 34], ⟨18, true, (9247/25000)⟩⟩, ⟨.polynomial 61, [77, 23, 27], ⟨79, true, (159381/500000)⟩⟩, ⟨.polynomial 62, [14, 75, 69], ⟨235, true, (329841/1000000)⟩⟩, ⟨.polynomial 63, [23, 75, 69], ⟨123, true, (40597/125000)⟩⟩]
def state11 : List Endpoint := [⟨123, true, (40597/125000)⟩, ⟨235, true, (329841/1000000)⟩, ⟨79, true, (159381/500000)⟩, ⟨18, true, (9247/25000)⟩, ⟨17, true, (36601/125000)⟩, ⟨57, true, (161137/500000)⟩, ⟨48, true, (182741/500000)⟩, ⟨45, true, (392667/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [76, 75, 34], ⟨129, true, (3813/12500)⟩⟩, ⟨.polynomial 65, [72, 70, 20], ⟨359, true, (313231/1000000)⟩⟩, ⟨.polynomial 66, [23, 71, 65], ⟨389, true, (149867/500000)⟩⟩, ⟨.polynomial 67, [69, 20, 34], ⟨468, true, (4916/15625)⟩⟩, ⟨.polynomial 68, [68, 29, 67], ⟨189, true, (14209/40000)⟩⟩, ⟨.polynomial 4, [94, 16, 14, 46, 62], ⟨28, true, (115109/1000000)⟩⟩, ⟨.polynomial 6, [19, 86, 92, 89, 60], ⟨36, true, (17887/100000)⟩⟩, ⟨.polynomial 7, [90, 21, 19, 87, 61], ⟨68, true, (6363/40000)⟩⟩]
def state12 : List Endpoint := [⟨68, true, (6363/40000)⟩, ⟨36, true, (17887/100000)⟩, ⟨28, true, (115109/1000000)⟩, ⟨189, true, (14209/40000)⟩, ⟨468, true, (4916/15625)⟩, ⟨389, true, (149867/500000)⟩, ⟨359, true, (313231/1000000)⟩, ⟨129, true, (3813/12500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [91, 19, 47, 0, 61], ⟨69, true, (47641/500000)⟩⟩, ⟨.polynomial 12, [22, 74, 45, 7, 54], ⟨59, true, (25869/200000)⟩⟩, ⟨.polynomial 13, [15, 50, 22, 81, 69], ⟨578, true, (22383/200000)⟩⟩, ⟨.polynomial 17, [21, 81, 87, 85, 61], ⟨146, true, (89131/500000)⟩⟩, ⟨.polynomial 20, [17, 81, 14, 83, 44], ⟨579, true, (129673/1000000)⟩⟩, ⟨.polynomial 22, [7, 10, 24, 92, 60], ⟨38, true, (115253/1000000)⟩⟩, ⟨.polynomial 23, [0, 82, 26, 87, 69], ⟨358, true, (51443/500000)⟩⟩, ⟨.polynomial 24, [1, 10, 18, 12, 66], ⟨138, true, (43343/250000)⟩⟩]
def state13 : List Endpoint := [⟨138, true, (43343/250000)⟩, ⟨358, true, (51443/500000)⟩, ⟨38, true, (115253/1000000)⟩, ⟨579, true, (129673/1000000)⟩, ⟨146, true, (89131/500000)⟩, ⟨578, true, (22383/200000)⟩, ⟨59, true, (25869/200000)⟩, ⟨69, true, (47641/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 27, [80, 29, 37, 52, 0, 21, 69], ⟨137, true, (160241/1000000)⟩⟩, ⟨.polynomial 70, [30, 92, 15, 104, 7, 41, 74], ⟨256, true, (8647/62500)⟩⟩, ⟨.polynomial 71, [98, 3, 49, 31, 10, 89, 45], ⟨78, true, (16067/100000)⟩⟩, ⟨.polynomial 31, [26, 89, 102, 93, 104, 91, 77], ⟨456, true, (41913/200000)⟩⟩, ⟨.polynomial 32, [103, 3, 100, 92, 25, 90, 78], ⟨567, true, (146333/1000000)⟩⟩, ⟨.polynomial 33, [16, 14, 32, 91, 102, 41, 73], ⟨369, true, (95521/500000)⟩⟩, ⟨.polynomial 72, [29, 43, 90, 108, 28, 93, 75], ⟨347, true, (113651/1000000)⟩⟩, ⟨.polynomial 73, [58, 107, 34, 45, 13, 40, 76], ⟨479, true, (8167/62500)⟩⟩]
def state14 : List Endpoint := [⟨479, true, (8167/62500)⟩, ⟨347, true, (113651/1000000)⟩, ⟨369, true, (95521/500000)⟩, ⟨567, true, (146333/1000000)⟩, ⟨456, true, (41913/200000)⟩, ⟨78, true, (16067/100000)⟩, ⟨256, true, (8647/62500)⟩, ⟨137, true, (160241/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 34, [10, 58, 21, 106, 35, 94, 81], ⟨168, true, (128123/1000000)⟩⟩, ⟨.polynomial 35, [11, 50, 22, 29, 33, 89, 76], ⟨137, true, (33639/200000)⟩⟩, ⟨.polynomial 74, [115, 13, 27, 28, 63, 95, 85], ⟨279, true, (167721/1000000)⟩⟩, ⟨.polynomial 37, [114, 110, 9], ⟨25, true, (5068/15625)⟩⟩, ⟨.polynomial 75, [87, 21, 111], ⟨356, false, (37621/62500)⟩⟩, ⟨.polynomial 38, [114, 112, 9], ⟨45, true, (79113/200000)⟩⟩, ⟨.polynomial 40, [113, 110, 9], ⟨57, true, (332333/1000000)⟩⟩, ⟨.polynomial 76, [111, 22, 61], ⟨79, true, (159907/500000)⟩⟩]
def state15 : List Endpoint := [⟨79, true, (159907/500000)⟩, ⟨57, true, (332333/1000000)⟩, ⟨45, true, (79113/200000)⟩, ⟨356, false, (37621/62500)⟩, ⟨25, true, (5068/15625)⟩, ⟨279, true, (167721/1000000)⟩, ⟨137, true, (33639/200000)⟩, ⟨168, true, (128123/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨79, true, (159907/500000)⟩, ⟨57, true, (332333/1000000)⟩, ⟨45, true, (79113/200000)⟩, ⟨356, false, (37621/62500)⟩, ⟨25, true, (5068/15625)⟩, ⟨279, true, (167721/1000000)⟩, ⟨137, true, (33639/200000)⟩, ⟨168, true, (128123/1000000)⟩, ⟨479, true, (8167/62500)⟩, ⟨347, true, (113651/1000000)⟩, ⟨369, true, (95521/500000)⟩, ⟨567, true, (146333/1000000)⟩, ⟨78, true, (16067/100000)⟩, ⟨256, true, (8647/62500)⟩, ⟨138, true, (43343/250000)⟩, ⟨38, true, (115253/1000000)⟩, ⟨579, true, (129673/1000000)⟩, ⟨146, true, (89131/500000)⟩, ⟨578, true, (22383/200000)⟩, ⟨59, true, (25869/200000)⟩, ⟨69, true, (47641/500000)⟩, ⟨36, true, (17887/100000)⟩, ⟨189, true, (14209/40000)⟩, ⟨468, true, (4916/15625)⟩, ⟨389, true, (149867/500000)⟩, ⟨129, true, (3813/12500)⟩, ⟨123, true, (40597/125000)⟩, ⟨235, true, (329841/1000000)⟩, ⟨17, true, (36601/125000)⟩, ⟨124, true, (353329/500000)⟩, ⟨89, true, (14001/20000)⟩, ⟨58, true, (14001/20000)⟩, ⟨35, true, (183167/250000)⟩, ⟨367, true, (66409/500000)⟩, ⟨237, true, (143841/1000000)⟩, ⟨378, true, (56867/500000)⟩, ⟨179, true, (6769/40000)⟩, ⟨568, false, (124309/200000)⟩, ⟨678, true, (501/5000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨147, false, (750229/2000000)⟩, ⟨359, false, (670709/1000000)⟩, ⟨135, false, (436903/500000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨129, false, (10724362409/20000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨25, false, (332138717061/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (224350021989/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 32, 33, 36, 42, 43, 44, 45, 47, 48, 53, 57, 61, 63, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [68, 66, 16], ⟨359, true, (315673/1000000)⟩⟩, ⟨.polynomial 45, [12, 38, 39], ⟨578, false, (93753/250000)⟩⟩, ⟨.polynomial 45, [13, 20, 40], ⟨568, true, (22403/62500)⟩⟩, ⟨.polynomial 48, [31, 54], ⟨15, true, (150387/1000000)⟩⟩, ⟨.polynomial 77, [28, 45], ⟨358, true, (103219/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [64, 18, 85, 89, 83, 30, 67], ⟨169, true, (24537/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [64, 78, 26, 90, 38, 33, 5], ⟨356, true, (393847/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [63, 75, 8, 90, 63], ⟨37, false, (448473/1000000)⟩⟩]
def state16 : List Endpoint := [⟨37, false, (448473/1000000)⟩, ⟨356, true, (393847/1000000)⟩, ⟨169, true, (24537/200000)⟩, ⟨358, true, (103219/1000000)⟩, ⟨15, true, (150387/1000000)⟩, ⟨568, true, (22403/62500)⟩, ⟨578, false, (93753/250000)⟩, ⟨359, true, (315673/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [64, 76, 9, 91, 4, 77], ⟨157, true, (108931/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [65, 77, 10, 92, 40, 4], ⟨578, true, (28441/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [66, 78, 11, 93, 29, 9], ⟨579, true, (5353/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [66, 78, 90, 32, 23, 46, 72], ⟨678, true, (105767/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [67, 79, 91, 33, 12, 78, 48], ⟨679, true, (9183/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [68, 80, 92, 34, 43, 37, 35], ⟨689, true, (2331/6250)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [65, 25, 91, 94, 45, 26], ⟨68, true, (160871/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [66, 26, 92, 95, 101, 42, 49], ⟨236, true, (9173/62500)⟩⟩]
def state17 : List Endpoint := [⟨236, true, (9173/62500)⟩, ⟨68, true, (160871/1000000)⟩, ⟨689, true, (2331/6250)⟩, ⟨679, true, (9183/62500)⟩, ⟨678, true, (105767/1000000)⟩, ⟨579, true, (5353/40000)⟩, ⟨578, true, (28441/250000)⟩, ⟨157, true, (108931/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [67, 27, 93, 96, 70, 15, 82], ⟨369, false, (89021/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [68, 28, 94, 97, 67, 15], ⟨568, false, (618391/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [68, 15, 3, 98, 37, 48], ⟨69, true, (98117/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [69, 9, 31, 20, 97, 81, 41], ⟨179, true, (96263/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [68, 6, 1, 5, 22, 85, 84], ⟨456, true, (71/320)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [67, 29, 26, 96, 97, 91, 45], ⟨378, true, (58023/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [67, 16, 94, 95, 98, 36, 46], ⟨368, true, (71397/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [66, 31, 89, 32, 49, 52, 48], ⟨127, true, (71839/200000)⟩⟩]
def state18 : List Endpoint := [⟨127, true, (71839/200000)⟩, ⟨368, true, (71397/500000)⟩, ⟨378, true, (58023/500000)⟩, ⟨456, true, (71/320)⟩, ⟨179, true, (96263/500000)⟩, ⟨69, true, (98117/1000000)⟩, ⟨568, false, (618391/1000000)⟩, ⟨369, false, (89021/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [67, 32, 90, 33, 91, 41, 18], ⟨167, true, (10833/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [28, 36, 58, 93, 95, 90, 48], ⟨478, true, (127241/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [65, 87, 16, 17, 53, 52, 102], ⟨237, true, (76261/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [66, 88, 17, 18, 20, 94, 4], ⟨367, true, (28151/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [10, 16, 18, 39, 60, 49, 43], ⟨37, true, (58139/250000)⟩⟩, ⟨.polynomial 51, [106, 1], ⟨35, true, (148121/200000)⟩⟩, ⟨.polynomial 52, [107, 18], ⟨58, true, (705617/1000000)⟩⟩, ⟨.polynomial 53, [108, 19], ⟨89, true, (705617/1000000)⟩⟩]
def state19 : List Endpoint := [⟨89, true, (705617/1000000)⟩, ⟨58, true, (705617/1000000)⟩, ⟨35, true, (148121/200000)⟩, ⟨37, true, (58139/250000)⟩, ⟨367, true, (28151/200000)⟩, ⟨237, true, (76261/500000)⟩, ⟨478, true, (127241/1000000)⟩, ⟨167, true, (10833/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨89, true, (705617/1000000)⟩, ⟨58, true, (705617/1000000)⟩, ⟨35, true, (148121/200000)⟩, ⟨37, true, (58139/250000)⟩, ⟨367, true, (28151/200000)⟩, ⟨237, true, (76261/500000)⟩, ⟨478, true, (127241/1000000)⟩, ⟨167, true, (10833/100000)⟩, ⟨127, true, (71839/200000)⟩, ⟨368, true, (71397/500000)⟩, ⟨378, true, (58023/500000)⟩, ⟨456, true, (71/320)⟩, ⟨179, true, (96263/500000)⟩, ⟨69, true, (98117/1000000)⟩, ⟨568, false, (618391/1000000)⟩, ⟨369, false, (89021/200000)⟩, ⟨236, true, (9173/62500)⟩, ⟨68, true, (160871/1000000)⟩, ⟨689, true, (2331/6250)⟩, ⟨679, true, (9183/62500)⟩, ⟨678, true, (105767/1000000)⟩, ⟨579, true, (5353/40000)⟩, ⟨37, false, (448473/1000000)⟩, ⟨169, true, (24537/200000)⟩, ⟨358, true, (103219/1000000)⟩, ⟨15, true, (150387/1000000)⟩, ⟨57, true, (332333/1000000)⟩, ⟨356, false, (37621/62500)⟩, ⟨25, true, (5068/15625)⟩, ⟨137, true, (33639/200000)⟩, ⟨168, true, (128123/1000000)⟩, ⟨369, true, (95521/500000)⟩, ⟨78, true, (16067/100000)⟩, ⟨38, true, (115253/1000000)⟩, ⟨59, true, (25869/200000)⟩, ⟨36, true, (17887/100000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨147, false, (750229/2000000)⟩, ⟨359, false, (670709/1000000)⟩, ⟨135, false, (436903/500000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨129, false, (10724362409/20000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28, 33, 35, 36, 38, 39, 42, 44, 47, 51, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [59, 7], ⟨124, true, (35409/50000)⟩⟩, ⟨.polynomial 55, [80, 14, 69], ⟨29, true, (284117/1000000)⟩⟩, ⟨.polynomial 56, [37, 15, 33], ⟨39, true, (468029/1000000)⟩⟩, ⟨.polynomial 3, [81, 79, 14], ⟨45, true, (3263/8000)⟩⟩, ⟨.polynomial 57, [81, 36, 10], ⟨48, true, (380911/1000000)⟩⟩, ⟨.polynomial 59, [80, 78, 12], ⟨17, true, (29433/100000)⟩⟩, ⟨.polynomial 60, [81, 23, 36], ⟨18, true, (190997/500000)⟩⟩, ⟨.polynomial 61, [80, 20, 26], ⟨79, true, (67609/200000)⟩⟩]
def state20 : List Endpoint := [⟨79, true, (67609/200000)⟩, ⟨18, true, (190997/500000)⟩, ⟨17, true, (29433/100000)⟩, ⟨48, true, (380911/1000000)⟩, ⟨45, true, (3263/8000)⟩, ⟨39, true, (468029/1000000)⟩, ⟨29, true, (284117/1000000)⟩, ⟨124, true, (35409/50000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [13, 78, 72], ⟨235, true, (169261/500000)⟩⟩, ⟨.polynomial 63, [25, 78, 72], ⟨123, true, (10399/31250)⟩⟩, ⟨.polynomial 64, [79, 78, 33], ⟨129, true, (61737/200000)⟩⟩, ⟨.polynomial 65, [75, 73, 32], ⟨359, true, (12793/40000)⟩⟩, ⟨.polynomial 66, [22, 74, 68], ⟨389, true, (151023/500000)⟩⟩, ⟨.polynomial 67, [72, 19, 33], ⟨468, true, (40751/125000)⟩⟩, ⟨.polynomial 68, [71, 26, 70], ⟨189, true, (189263/500000)⟩⟩, ⟨.polynomial 4, [96, 15, 13, 48, 66], ⟨28, true, (59059/500000)⟩⟩]
def state21 : List Endpoint := [⟨28, true, (59059/500000)⟩, ⟨189, true, (189263/500000)⟩, ⟨468, true, (40751/125000)⟩, ⟨389, true, (151023/500000)⟩, ⟨359, true, (12793/40000)⟩, ⟨129, true, (61737/200000)⟩, ⟨123, true, (10399/31250)⟩, ⟨235, true, (169261/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 6, [18, 89, 19, 92, 64], ⟨36, true, (181887/1000000)⟩⟩, ⟨.polynomial 7, [93, 49, 18, 90, 65], ⟨68, true, (20239/125000)⟩⟩, ⟨.polynomial 69, [94, 18, 52, 0, 65], ⟨69, true, (49431/500000)⟩⟩, ⟨.polynomial 78, [21, 80, 15, 43, 66], ⟨345, true, (63371/500000)⟩⟩, ⟨.polynomial 12, [22, 78, 45, 8, 59], ⟨59, true, (66933/500000)⟩⟩, ⟨.polynomial 17, [20, 84, 90, 88, 65], ⟨146, true, (89241/500000)⟩⟩, ⟨.polynomial 19, [99, 30, 16, 93, 59], ⟨27, true, (20253/125000)⟩⟩, ⟨.polynomial 79, [49, 33, 55, 87, 45], ⟨578, true, (7457/62500)⟩⟩]
def state22 : List Endpoint := [⟨578, true, (7457/62500)⟩, ⟨27, true, (20253/125000)⟩, ⟨146, true, (89241/500000)⟩, ⟨59, true, (66933/500000)⟩, ⟨345, true, (63371/500000)⟩, ⟨69, true, (49431/500000)⟩, ⟨68, true, (20239/125000)⟩, ⟨36, true, (181887/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 20, [50, 86, 16, 88, 46], ⟨579, true, (17377/125000)⟩⟩, ⟨.polynomial 22, [9, 12, 25, 97, 66], ⟨38, true, (29303/250000)⟩⟩, ⟨.polynomial 23, [0, 87, 27, 92, 75], ⟨358, true, (25959/250000)⟩⟩, ⟨.polynomial 24, [1, 12, 20, 14, 72], ⟨138, true, (182441/1000000)⟩⟩, ⟨.polynomial 70, [30, 96, 16, 107, 7, 44, 79], ⟨256, true, (142013/1000000)⟩⟩, ⟨.polynomial 71, [102, 2, 49, 31, 11, 93, 56], ⟨78, true, (171191/1000000)⟩⟩, ⟨.polynomial 32, [106, 59, 103, 95, 56, 93, 82], ⟨567, true, (29787/200000)⟩⟩, ⟨.polynomial 33, [16, 14, 31, 94, 105, 40, 77], ⟨369, true, (200487/1000000)⟩⟩]
def state23 : List Endpoint := [⟨369, true, (200487/1000000)⟩, ⟨567, true, (29787/200000)⟩, ⟨78, true, (171191/1000000)⟩, ⟨256, true, (142013/1000000)⟩, ⟨138, true, (182441/1000000)⟩, ⟨358, true, (25959/250000)⟩, ⟨38, true, (29303/250000)⟩, ⟨579, true, (17377/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 72, [28, 42, 93, 35, 27, 96, 79], ⟨347, true, (119213/1000000)⟩⟩, ⟨.polynomial 34, [7, 56, 20, 108, 33, 96, 84], ⟨168, true, (25959/200000)⟩⟩, ⟨.polynomial 35, [8, 46, 21, 28, 31, 91, 79], ⟨137, true, (177013/1000000)⟩⟩, ⟨.polynomial 80, [116, 53, 107, 16, 9, 103, 50], ⟨28, true, (1923/15625)⟩⟩, ⟨.polynomial 74, [117, 11, 27, 28, 64, 98, 89], ⟨279, true, (180279/1000000)⟩⟩, ⟨.polynomial 81, [33, 93, 98, 29, 32, 12, 84], ⟨479, true, (1397/10000)⟩⟩, ⟨.polynomial 82, [15, 115, 109], ⟨24, true, (43503/125000)⟩⟩, ⟨.polynomial 37, [118, 115, 10], ⟨25, true, (328013/1000000)⟩⟩]
def state24 : List Endpoint := [⟨25, true, (328013/1000000)⟩, ⟨24, true, (43503/125000)⟩, ⟨479, true, (1397/10000)⟩, ⟨279, true, (180279/1000000)⟩, ⟨28, true, (1923/15625)⟩, ⟨137, true, (177013/1000000)⟩, ⟨168, true, (25959/200000)⟩, ⟨347, true, (119213/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨25, true, (328013/1000000)⟩, ⟨24, true, (43503/125000)⟩, ⟨479, true, (1397/10000)⟩, ⟨279, true, (180279/1000000)⟩, ⟨28, true, (1923/15625)⟩, ⟨137, true, (177013/1000000)⟩, ⟨168, true, (25959/200000)⟩, ⟨347, true, (119213/1000000)⟩, ⟨369, true, (200487/1000000)⟩, ⟨567, true, (29787/200000)⟩, ⟨78, true, (171191/1000000)⟩, ⟨256, true, (142013/1000000)⟩, ⟨138, true, (182441/1000000)⟩, ⟨38, true, (29303/250000)⟩, ⟨579, true, (17377/125000)⟩, ⟨578, true, (7457/62500)⟩, ⟨146, true, (89241/500000)⟩, ⟨59, true, (66933/500000)⟩, ⟨345, true, (63371/500000)⟩, ⟨69, true, (49431/500000)⟩, ⟨36, true, (181887/1000000)⟩, ⟨189, true, (189263/500000)⟩, ⟨468, true, (40751/125000)⟩, ⟨389, true, (151023/500000)⟩, ⟨129, true, (61737/200000)⟩, ⟨123, true, (10399/31250)⟩, ⟨235, true, (169261/500000)⟩, ⟨17, true, (29433/100000)⟩, ⟨45, true, (3263/8000)⟩, ⟨124, true, (35409/50000)⟩, ⟨89, true, (705617/1000000)⟩, ⟨58, true, (705617/1000000)⟩, ⟨35, true, (148121/200000)⟩, ⟨37, true, (58139/250000)⟩, ⟨367, true, (28151/200000)⟩, ⟨237, true, (76261/500000)⟩, ⟨378, true, (58023/500000)⟩, ⟨456, true, (71/320)⟩, ⟨179, true, (96263/500000)⟩, ⟨568, false, (618391/1000000)⟩, ⟨679, true, (9183/62500)⟩, ⟨678, true, (105767/1000000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨147, false, (750229/2000000)⟩, ⟨359, false, (670709/1000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨129, false, (10724362409/20000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 23, 25, 26, 27, 29, 30, 31, 34, 36, 39, 40, 41, 42, 43, 44, 45, 50, 51, 52, 54, 59, 60, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 75, [58, 20, 81], ⟨356, false, (598919/1000000)⟩⟩, ⟨.polynomial 40, [82, 79, 10], ⟨57, true, (66987/200000)⟩⟩, ⟨.polynomial 76, [80, 21, 42], ⟨79, true, (33879/100000)⟩⟩, ⟨.polynomial 44, [72, 70, 17], ⟨359, true, (40627/125000)⟩⟩, ⟨.polynomial 45, [13, 43, 45], ⟨578, false, (363689/1000000)⟩⟩, ⟨.polynomial 45, [14, 20, 46], ⟨568, true, (187007/500000)⟩⟩, ⟨.polynomial 48, [33, 59], ⟨15, true, (151169/1000000)⟩⟩, ⟨.polynomial 77, [30, 51], ⟨358, true, (20803/200000)⟩⟩]
def state25 : List Endpoint := [⟨358, true, (20803/200000)⟩, ⟨15, true, (151169/1000000)⟩, ⟨568, true, (187007/500000)⟩, ⟨578, false, (363689/1000000)⟩, ⟨359, true, (40627/125000)⟩, ⟨79, true, (33879/100000)⟩, ⟨57, true, (66987/200000)⟩, ⟨356, false, (598919/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 83, [26], ⟨135, false, (436629/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [69, 82, 28, 93, 41, 35, 5], ⟨356, true, (201453/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [68, 79, 8, 43, 68], ⟨37, false, (445871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [69, 80, 9, 44, 4, 81], ⟨157, true, (109763/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [69, 80, 92, 32, 22, 48, 74], ⟨678, true, (5381/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [70, 81, 93, 33, 10, 80, 51], ⟨679, true, (156607/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [71, 82, 94, 34, 44, 37, 35], ⟨689, true, (381931/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [70, 52, 96, 98, 16, 15], ⟨26, true, (23283/250000)⟩⟩]
def state26 : List Endpoint := [⟨26, true, (23283/250000)⟩, ⟨689, true, (381931/1000000)⟩, ⟨679, true, (156607/1000000)⟩, ⟨678, true, (5381/50000)⟩, ⟨157, true, (109763/500000)⟩, ⟨37, false, (445871/1000000)⟩, ⟨356, true, (201453/500000)⟩, ⟨135, false, (436629/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [69, 25, 94, 97, 47, 26], ⟨68, true, (81939/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [70, 26, 95, 98, 103, 43, 52], ⟨236, true, (150013/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [71, 27, 96, 99, 74, 14, 85], ⟨369, false, (443359/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [72, 28, 97, 100, 71, 14], ⟨568, false, (24651/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [72, 14, 3, 101, 37, 50], ⟨69, true, (99999/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [73, 15, 4, 102, 100, 84, 42], ⟨169, true, (61663/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [74, 37, 32, 20, 101, 85, 43], ⟨179, true, (101109/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [73, 8, 2, 6, 51, 89, 88], ⟨456, true, (46069/200000)⟩⟩]
def state27 : List Endpoint := [⟨456, true, (46069/200000)⟩, ⟨179, true, (101109/500000)⟩, ⟨169, true, (61663/500000)⟩, ⟨69, true, (99999/1000000)⟩, ⟨568, false, (24651/40000)⟩, ⟨369, false, (443359/1000000)⟩, ⟨236, true, (150013/1000000)⟩, ⟨68, true, (81939/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 26, 27, 100, 101, 95, 47], ⟨378, true, (116303/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [72, 3, 98, 99, 102, 37, 48], ⟨368, true, (2262/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [71, 28, 93, 33, 51, 55, 50], ⟨127, true, (363637/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [72, 29, 94, 34, 95, 43, 5], ⟨167, true, (21737/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [27, 37, 62, 97, 99, 94, 50], ⟨478, true, (129181/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [71, 91, 44, 17, 55, 54, 106], ⟨237, true, (15627/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [72, 92, 45, 18, 20, 98, 4], ⟨367, true, (142427/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [11, 18, 46, 40, 63, 51, 44], ⟨37, true, (59649/250000)⟩⟩]
def state28 : List Endpoint := [⟨37, true, (59649/250000)⟩, ⟨367, true, (142427/1000000)⟩, ⟨237, true, (15627/100000)⟩, ⟨478, true, (129181/1000000)⟩, ⟨167, true, (21737/200000)⟩, ⟨127, true, (363637/1000000)⟩, ⟨368, true, (2262/15625)⟩, ⟨378, true, (116303/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨37, true, (59649/250000)⟩, ⟨367, true, (142427/1000000)⟩, ⟨237, true, (15627/100000)⟩, ⟨478, true, (129181/1000000)⟩, ⟨167, true, (21737/200000)⟩, ⟨127, true, (363637/1000000)⟩, ⟨368, true, (2262/15625)⟩, ⟨378, true, (116303/1000000)⟩, ⟨456, true, (46069/200000)⟩, ⟨179, true, (101109/500000)⟩, ⟨169, true, (61663/500000)⟩, ⟨69, true, (99999/1000000)⟩, ⟨568, false, (24651/40000)⟩, ⟨369, false, (443359/1000000)⟩, ⟨236, true, (150013/1000000)⟩, ⟨68, true, (81939/500000)⟩, ⟨26, true, (23283/250000)⟩, ⟨689, true, (381931/1000000)⟩, ⟨679, true, (156607/1000000)⟩, ⟨678, true, (5381/50000)⟩, ⟨37, false, (445871/1000000)⟩, ⟨356, true, (201453/500000)⟩, ⟨135, false, (436629/500000)⟩, ⟨358, true, (20803/200000)⟩, ⟨15, true, (151169/1000000)⟩, ⟨359, true, (40627/125000)⟩, ⟨57, true, (66987/200000)⟩, ⟨356, false, (598919/1000000)⟩, ⟨24, true, (43503/125000)⟩, ⟨28, true, (1923/15625)⟩, ⟨137, true, (177013/1000000)⟩, ⟨168, true, (25959/200000)⟩, ⟨369, true, (200487/1000000)⟩, ⟨78, true, (171191/1000000)⟩, ⟨256, true, (142013/1000000)⟩, ⟨59, true, (66933/500000)⟩, ⟨36, true, (181887/1000000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨147, false, (750229/2000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 28, 30, 31, 33, 36, 37, 38, 40, 42, 43, 49, 52, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 51, [71, 1], ⟨35, true, (742277/1000000)⟩⟩, ⟨.polynomial 52, [72, 20], ⟨58, true, (70747/100000)⟩⟩, ⟨.polynomial 53, [73, 21], ⟨89, true, (70747/100000)⟩⟩, ⟨.polynomial 54, [60, 7], ⟨124, true, (141707/200000)⟩⟩, ⟨.polynomial 84, [20, 78, 38], ⟨25, true, (65629/200000)⟩⟩, ⟨.polynomial 56, [41, 16, 37], ⟨39, true, (482373/1000000)⟩⟩, ⟨.polynomial 3, [82, 80, 14], ⟨45, true, (83269/200000)⟩⟩, ⟨.polynomial 57, [82, 40, 10], ⟨48, true, (98343/250000)⟩⟩]
def state29 : List Endpoint := [⟨48, true, (98343/250000)⟩, ⟨45, true, (83269/200000)⟩, ⟨39, true, (482373/1000000)⟩, ⟨25, true, (65629/200000)⟩, ⟨124, true, (141707/200000)⟩, ⟨89, true, (70747/100000)⟩, ⟨58, true, (70747/100000)⟩, ⟨35, true, (742277/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 59, [81, 79, 12], ⟨17, true, (58937/200000)⟩⟩, ⟨.polynomial 60, [82, 24, 40], ⟨18, true, (386673/1000000)⟩⟩, ⟨.polynomial 61, [81, 21, 28], ⟨79, true, (174803/500000)⟩⟩, ⟨.polynomial 62, [13, 79, 73], ⟨235, true, (34227/100000)⟩⟩, ⟨.polynomial 63, [26, 79, 73], ⟨123, true, (336013/1000000)⟩⟩, ⟨.polynomial 64, [80, 79, 23], ⟨129, true, (154663/500000)⟩⟩, ⟨.polynomial 66, [21, 74, 68], ⟨389, true, (302303/1000000)⟩⟩, ⟨.polynomial 67, [72, 18, 34], ⟨468, true, (329801/1000000)⟩⟩]
def state30 : List Endpoint := [⟨468, true, (329801/1000000)⟩, ⟨389, true, (302303/1000000)⟩, ⟨129, true, (154663/500000)⟩, ⟨123, true, (336013/1000000)⟩, ⟨235, true, (34227/100000)⟩, ⟨79, true, (174803/500000)⟩, ⟨18, true, (386673/1000000)⟩, ⟨17, true, (58937/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 68, [71, 25, 70], ⟨189, true, (194109/500000)⟩⟩, ⟨.polynomial 85, [45, 91, 12, 93, 65], ⟨26, true, (1863/20000)⟩⟩, ⟨.polynomial 6, [17, 89, 18, 92, 64], ⟨36, true, (5729/31250)⟩⟩, ⟨.polynomial 7, [93, 52, 17, 90, 65], ⟨68, true, (6569/40000)⟩⟩, ⟨.polynomial 69, [94, 17, 55, 0, 65], ⟨69, true, (12531/125000)⟩⟩, ⟨.polynomial 78, [20, 80, 14, 44, 66], ⟨345, true, (16037/125000)⟩⟩, ⟨.polynomial 12, [21, 78, 46, 47, 44], ⟨59, true, (67657/500000)⟩⟩, ⟨.polynomial 17, [19, 84, 90, 88, 65], ⟨146, true, (178533/1000000)⟩⟩]
def state31 : List Endpoint := [⟨146, true, (178533/1000000)⟩, ⟨59, true, (67657/500000)⟩, ⟨345, true, (16037/125000)⟩, ⟨69, true, (12531/125000)⟩, ⟨68, true, (6569/40000)⟩, ⟨36, true, (5729/31250)⟩, ⟨26, true, (1863/20000)⟩, ⟨189, true, (194109/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 19, [99, 29, 15, 93, 62], ⟨27, true, (81607/500000)⟩⟩, ⟨.polynomial 79, [51, 32, 58, 87, 45], ⟨578, true, (123073/1000000)⟩⟩, ⟨.polynomial 20, [52, 86, 15, 88, 46], ⟨579, true, (142781/1000000)⟩⟩, ⟨.polynomial 22, [56, 12, 24, 97, 67], ⟨38, true, (119179/1000000)⟩⟩, ⟨.polynomial 23, [0, 87, 26, 92, 75], ⟨358, true, (52159/500000)⟩⟩, ⟨.polynomial 70, [28, 95, 54, 11, 6, 43, 78], ⟨256, true, (7181/50000)⟩⟩, ⟨.polynomial 71, [101, 1, 49, 29, 10, 92, 57], ⟨78, true, (175079/1000000)⟩⟩, ⟨.polynomial 32, [105, 61, 102, 94, 57, 92, 81], ⟨567, true, (18823/125000)⟩⟩]
def state32 : List Endpoint := [⟨567, true, (18823/125000)⟩, ⟨78, true, (175079/1000000)⟩, ⟨256, true, (7181/50000)⟩, ⟨358, true, (52159/500000)⟩, ⟨38, true, (119179/1000000)⟩, ⟨579, true, (142781/1000000)⟩, ⟨578, true, (123073/1000000)⟩, ⟨27, true, (81607/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 86, [88, 13, 104, 53, 9, 93, 45], ⟨15, true, (151353/1000000)⟩⟩, ⟨.polynomial 33, [16, 14, 30, 94, 105, 39, 77], ⟨369, true, (204121/1000000)⟩⟩, ⟨.polynomial 72, [27, 41, 93, 34, 26, 96, 79], ⟨347, true, (122423/1000000)⟩⟩, ⟨.polynomial 87, [25, 8, 18, 61, 107, 9, 78], ⟨157, true, (14039/62500)⟩⟩, ⟨.polynomial 34, [8, 46, 21, 109, 33, 97, 85], ⟨168, true, (130413/1000000)⟩⟩, ⟨.polynomial 35, [9, 46, 22, 28, 31, 92, 80], ⟨137, true, (180497/1000000)⟩⟩, ⟨.polynomial 80, [116, 55, 108, 17, 10, 104, 51], ⟨28, true, (63071/500000)⟩⟩, ⟨.polynomial 74, [117, 12, 27, 28, 34, 99, 90], ⟨279, true, (187061/1000000)⟩⟩]
def state33 : List Endpoint := [⟨279, true, (187061/1000000)⟩, ⟨28, true, (63071/500000)⟩, ⟨137, true, (180497/1000000)⟩, ⟨168, true, (130413/1000000)⟩, ⟨157, true, (14039/62500)⟩, ⟨347, true, (122423/1000000)⟩, ⟨369, true, (204121/1000000)⟩, ⟨15, true, (151353/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨279, true, (187061/1000000)⟩, ⟨28, true, (63071/500000)⟩, ⟨137, true, (180497/1000000)⟩, ⟨168, true, (130413/1000000)⟩, ⟨157, true, (14039/62500)⟩, ⟨347, true, (122423/1000000)⟩, ⟨369, true, (204121/1000000)⟩, ⟨15, true, (151353/1000000)⟩, ⟨567, true, (18823/125000)⟩, ⟨78, true, (175079/1000000)⟩, ⟨256, true, (7181/50000)⟩, ⟨358, true, (52159/500000)⟩, ⟨38, true, (119179/1000000)⟩, ⟨579, true, (142781/1000000)⟩, ⟨578, true, (123073/1000000)⟩, ⟨27, true, (81607/500000)⟩, ⟨146, true, (178533/1000000)⟩, ⟨59, true, (67657/500000)⟩, ⟨345, true, (16037/125000)⟩, ⟨69, true, (12531/125000)⟩, ⟨36, true, (5729/31250)⟩, ⟨26, true, (1863/20000)⟩, ⟨189, true, (194109/500000)⟩, ⟨468, true, (329801/1000000)⟩, ⟨389, true, (302303/1000000)⟩, ⟨129, true, (154663/500000)⟩, ⟨123, true, (336013/1000000)⟩, ⟨235, true, (34227/100000)⟩, ⟨79, true, (174803/500000)⟩, ⟨48, true, (98343/250000)⟩, ⟨45, true, (83269/200000)⟩, ⟨124, true, (141707/200000)⟩, ⟨89, true, (70747/100000)⟩, ⟨58, true, (70747/100000)⟩, ⟨35, true, (742277/1000000)⟩, ⟨37, true, (59649/250000)⟩, ⟨367, true, (142427/1000000)⟩, ⟨237, true, (15627/100000)⟩, ⟨378, true, (116303/1000000)⟩, ⟨456, true, (46069/200000)⟩, ⟨179, true, (101109/500000)⟩, ⟨568, false, (24651/40000)⟩, ⟨679, true, (156607/1000000)⟩, ⟨678, true, (5381/50000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨147, false, (750229/2000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 36, 37, 38, 39, 40, 41, 42, 47, 48, 49, 52, 58, 59, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 81, [30, 61, 66, 28, 29, 13, 52], ⟨479, true, (72749/500000)⟩⟩, ⟨.polynomial 82, [16, 83, 77], ⟨24, true, (174607/500000)⟩⟩, ⟨.polynomial 37, [23, 83, 12], ⟨25, true, (32977/100000)⟩⟩, ⟨.polynomial 75, [61, 23, 84], ⟨356, false, (298739/500000)⟩⟩, ⟨.polynomial 40, [85, 82, 12], ⟨57, true, (42073/125000)⟩⟩, ⟨.polynomial 76, [83, 24, 47], ⟨79, true, (69971/200000)⟩⟩, ⟨.polynomial 88, [15, 56, 67], ⟨79, false, (60753/100000)⟩⟩, ⟨.polynomial 44, [76, 74, 20], ⟨359, true, (328781/1000000)⟩⟩]
def state34 : List Endpoint := [⟨359, true, (328781/1000000)⟩, ⟨79, false, (60753/100000)⟩, ⟨79, true, (69971/200000)⟩, ⟨57, true, (42073/125000)⟩, ⟨356, false, (298739/500000)⟩, ⟨25, true, (32977/100000)⟩, ⟨24, true, (174607/500000)⟩, ⟨479, true, (72749/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 45, [16, 49, 51], ⟨578, false, (358071/1000000)⟩⟩, ⟨.polynomial 45, [17, 23, 52], ⟨568, true, (381277/1000000)⟩⟩, ⟨.polynomial 83, [28], ⟨135, false, (108963/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [71, 84, 30, 32, 45, 38, 3], ⟨356, true, (16253/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [70, 81, 7, 47, 70], ⟨37, false, (222111/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [70, 81, 93, 33, 22, 51, 75], ⟨678, true, (108219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [71, 82, 94, 34, 8, 81, 54], ⟨679, true, (161187/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [72, 83, 95, 35, 47, 39, 37], ⟨689, true, (15411/40000)⟩⟩]
def state35 : List Endpoint := [⟨689, true, (15411/40000)⟩, ⟨679, true, (161187/1000000)⟩, ⟨678, true, (108219/1000000)⟩, ⟨37, false, (222111/500000)⟩, ⟨356, true, (16253/40000)⟩, ⟨135, false, (108963/125000)⟩, ⟨568, true, (381277/1000000)⟩, ⟨578, false, (358071/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [71, 55, 97, 99, 14, 13], ⟨26, true, (46769/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [70, 25, 95, 98, 50, 26], ⟨68, true, (164951/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [71, 26, 96, 99, 103, 45, 55], ⟨236, true, (75707/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [72, 27, 97, 100, 75, 11, 86], ⟨369, false, (88531/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [73, 28, 98, 101, 72, 11], ⟨568, false, (24609/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [73, 11, 3, 102, 38, 53], ⟨69, true, (12579/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [74, 12, 4, 103, 101, 85, 44], ⟨169, true, (24871/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [75, 37, 32, 18, 102, 86, 45], ⟨179, true, (206481/1000000)⟩⟩]
def state36 : List Endpoint := [⟨179, true, (206481/1000000)⟩, ⟨169, true, (24871/200000)⟩, ⟨69, true, (12579/125000)⟩, ⟨568, false, (24609/40000)⟩, ⟨369, false, (88531/200000)⟩, ⟨236, true, (75707/500000)⟩, ⟨68, true, (164951/1000000)⟩, ⟨26, true, (46769/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [17, 9, 2, 102, 36, 62, 48], ⟨368, true, (72769/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [75, 9, 3, 7, 55, 91, 90], ⟨456, true, (117637/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [74, 25, 26, 102, 103, 97, 50], ⟨378, true, (29083/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [73, 26, 94, 32, 53, 58, 52], ⟨127, true, (72989/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [74, 27, 95, 33, 96, 44, 5], ⟨167, true, (54497/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [25, 37, 65, 98, 100, 95, 52], ⟨478, true, (129859/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [74, 92, 44, 34, 57, 56, 107], ⟨237, true, (158299/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [75, 93, 45, 35, 19, 99, 6], ⟨367, true, (28671/200000)⟩⟩]
def state37 : List Endpoint := [⟨367, true, (28671/200000)⟩, ⟨237, true, (158299/1000000)⟩, ⟨478, true, (129859/1000000)⟩, ⟨167, true, (54497/500000)⟩, ⟨127, true, (72989/200000)⟩, ⟨378, true, (29083/250000)⟩, ⟨456, true, (117637/500000)⟩, ⟨368, true, (72769/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨367, true, (28671/200000)⟩, ⟨237, true, (158299/1000000)⟩, ⟨478, true, (129859/1000000)⟩, ⟨167, true, (54497/500000)⟩, ⟨127, true, (72989/200000)⟩, ⟨378, true, (29083/250000)⟩, ⟨456, true, (117637/500000)⟩, ⟨368, true, (72769/500000)⟩, ⟨179, true, (206481/1000000)⟩, ⟨169, true, (24871/200000)⟩, ⟨69, true, (12579/125000)⟩, ⟨568, false, (24609/40000)⟩, ⟨369, false, (88531/200000)⟩, ⟨236, true, (75707/500000)⟩, ⟨68, true, (164951/1000000)⟩, ⟨26, true, (46769/500000)⟩, ⟨689, true, (15411/40000)⟩, ⟨679, true, (161187/1000000)⟩, ⟨678, true, (108219/1000000)⟩, ⟨37, false, (222111/500000)⟩, ⟨356, true, (16253/40000)⟩, ⟨135, false, (108963/125000)⟩, ⟨359, true, (328781/1000000)⟩, ⟨57, true, (42073/125000)⟩, ⟨356, false, (298739/500000)⟩, ⟨24, true, (174607/500000)⟩, ⟨28, true, (63071/500000)⟩, ⟨137, true, (180497/1000000)⟩, ⟨168, true, (130413/1000000)⟩, ⟨369, true, (204121/1000000)⟩, ⟨15, true, (151353/1000000)⟩, ⟨567, true, (18823/125000)⟩, ⟨78, true, (175079/1000000)⟩, ⟨256, true, (7181/50000)⟩, ⟨358, true, (52159/500000)⟩, ⟨38, true, (119179/1000000)⟩, ⟨578, true, (123073/1000000)⟩, ⟨59, true, (67657/500000)⟩, ⟨36, true, (5729/31250)⟩, ⟨35, true, (742277/1000000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨147, false, (750229/2000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 27, 28, 30, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 46, 49, 52, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [11, 18, 36, 31, 39, 38, 35], ⟨37, true, (48323/200000)⟩⟩, ⟨.polynomial 51, [75, 1], ⟨35, true, (148641/200000)⟩⟩, ⟨.polynomial 52, [76, 20], ⟨58, true, (708069/1000000)⟩⟩, ⟨.polynomial 53, [77, 21], ⟨89, true, (708069/1000000)⟩⟩, ⟨.polynomial 54, [64, 7], ⟨124, true, (177211/250000)⟩⟩, ⟨.polynomial 84, [20, 82, 38], ⟨25, true, (165079/500000)⟩⟩, ⟨.polynomial 56, [44, 16, 35], ⟨39, true, (488081/1000000)⟩⟩, ⟨.polynomial 3, [86, 84, 13], ⟨45, true, (210637/500000)⟩⟩]
def state38 : List Endpoint := [⟨45, true, (210637/500000)⟩, ⟨39, true, (488081/1000000)⟩, ⟨25, true, (165079/500000)⟩, ⟨124, true, (177211/250000)⟩, ⟨89, true, (708069/1000000)⟩, ⟨58, true, (708069/1000000)⟩, ⟨35, true, (148641/200000)⟩, ⟨37, true, (48323/200000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 57, [86, 40, 10], ⟨48, true, (198969/500000)⟩⟩, ⟨.polynomial 59, [85, 83, 12], ⟨17, true, (147497/500000)⟩⟩, ⟨.polynomial 60, [86, 24, 38], ⟨18, true, (97091/250000)⟩⟩, ⟨.polynomial 61, [85, 21, 28], ⟨79, true, (354819/1000000)⟩⟩, ⟨.polynomial 62, [13, 83, 77], ⟨235, true, (344299/1000000)⟩⟩, ⟨.polynomial 63, [26, 83, 77], ⟨123, true, (168707/500000)⟩⟩, ⟨.polynomial 64, [84, 83, 23], ⟨129, true, (62071/200000)⟩⟩, ⟨.polynomial 66, [20, 78, 72], ⟨389, true, (75583/250000)⟩⟩]
def state39 : List Endpoint := [⟨389, true, (75583/250000)⟩, ⟨129, true, (62071/200000)⟩, ⟨123, true, (168707/500000)⟩, ⟨235, true, (344299/1000000)⟩, ⟨79, true, (354819/1000000)⟩, ⟨18, true, (97091/250000)⟩, ⟨17, true, (147497/500000)⟩, ⟨48, true, (198969/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 67, [76, 18, 34], ⟨468, true, (165539/500000)⟩⟩, ⟨.polynomial 68, [75, 25, 74], ⟨189, true, (392481/1000000)⟩⟩, ⟨.polynomial 85, [43, 95, 12, 97, 69], ⟨26, true, (11699/125000)⟩⟩, ⟨.polynomial 6, [17, 93, 18, 96, 68], ⟨36, true, (92033/500000)⟩⟩, ⟨.polynomial 7, [97, 52, 17, 94, 69], ⟨68, true, (165063/1000000)⟩⟩, ⟨.polynomial 69, [98, 17, 58, 0, 69], ⟨69, true, (100713/1000000)⟩⟩, ⟨.polynomial 78, [20, 84, 14, 56, 70], ⟨345, true, (64563/500000)⟩⟩, ⟨.polynomial 12, [21, 82, 53, 45, 44], ⟨59, true, (17047/125000)⟩⟩]
def state40 : List Endpoint := [⟨59, true, (17047/125000)⟩, ⟨345, true, (64563/500000)⟩, ⟨69, true, (100713/1000000)⟩, ⟨68, true, (165063/1000000)⟩, ⟨36, true, (92033/500000)⟩, ⟨26, true, (11699/125000)⟩, ⟨189, true, (392481/1000000)⟩, ⟨468, true, (165539/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 17, [19, 88, 94, 92, 69], ⟨146, true, (89289/500000)⟩⟩, ⟨.polynomial 19, [103, 29, 15, 97, 66], ⟨27, true, (81807/500000)⟩⟩, ⟨.polynomial 79, [49, 31, 58, 91, 45], ⟨578, true, (124797/1000000)⟩⟩, ⟨.polynomial 20, [50, 90, 15, 92, 46], ⟨579, true, (36187/250000)⟩⟩, ⟨.polynomial 22, [54, 12, 24, 101, 71], ⟨38, true, (60161/500000)⟩⟩, ⟨.polynomial 23, [0, 91, 26, 96, 79], ⟨358, true, (52269/500000)⟩⟩, ⟨.polynomial 70, [28, 99, 52, 11, 6, 43, 82], ⟨256, true, (7237/50000)⟩⟩, ⟨.polynomial 71, [105, 1, 49, 29, 10, 96, 55], ⟨78, true, (88289/500000)⟩⟩]
def state41 : List Endpoint := [⟨78, true, (88289/500000)⟩, ⟨256, true, (7237/50000)⟩, ⟨358, true, (52269/500000)⟩, ⟨38, true, (60161/500000)⟩, ⟨579, true, (36187/250000)⟩, ⟨578, true, (124797/1000000)⟩, ⟨27, true, (81807/500000)⟩, ⟨146, true, (89289/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 32, [109, 59, 106, 98, 55, 96, 85], ⟨567, true, (6053/40000)⟩⟩, ⟨.polynomial 86, [92, 13, 108, 53, 9, 97, 45], ⟨15, true, (15269/100000)⟩⟩, ⟨.polynomial 33, [16, 14, 30, 98, 109, 41, 81], ⟨369, true, (51437/250000)⟩⟩, ⟨.polynomial 72, [27, 40, 97, 34, 26, 100, 83], ⟨347, true, (123897/1000000)⟩⟩, ⟨.polynomial 87, [25, 8, 18, 59, 111, 9, 82], ⟨157, true, (9133/40000)⟩⟩, ⟨.polynomial 34, [8, 46, 21, 113, 33, 101, 89], ⟨168, true, (130801/1000000)⟩⟩, ⟨.polynomial 35, [9, 46, 22, 28, 31, 96, 84], ⟨137, true, (182069/1000000)⟩⟩, ⟨.polynomial 80, [120, 55, 112, 17, 10, 108, 51], ⟨28, true, (127383/1000000)⟩⟩]
def state42 : List Endpoint := [⟨28, true, (127383/1000000)⟩, ⟨137, true, (182069/1000000)⟩, ⟨168, true, (130801/1000000)⟩, ⟨157, true, (9133/40000)⟩, ⟨347, true, (123897/1000000)⟩, ⟨369, true, (51437/250000)⟩, ⟨15, true, (15269/100000)⟩, ⟨567, true, (6053/40000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨28, true, (127383/1000000)⟩, ⟨137, true, (182069/1000000)⟩, ⟨168, true, (130801/1000000)⟩, ⟨157, true, (9133/40000)⟩, ⟨347, true, (123897/1000000)⟩, ⟨369, true, (51437/250000)⟩, ⟨15, true, (15269/100000)⟩, ⟨567, true, (6053/40000)⟩, ⟨78, true, (88289/500000)⟩, ⟨256, true, (7237/50000)⟩, ⟨358, true, (52269/500000)⟩, ⟨38, true, (60161/500000)⟩, ⟨579, true, (36187/250000)⟩, ⟨578, true, (124797/1000000)⟩, ⟨27, true, (81807/500000)⟩, ⟨146, true, (89289/500000)⟩, ⟨59, true, (17047/125000)⟩, ⟨345, true, (64563/500000)⟩, ⟨69, true, (100713/1000000)⟩, ⟨36, true, (92033/500000)⟩, ⟨26, true, (11699/125000)⟩, ⟨189, true, (392481/1000000)⟩, ⟨468, true, (165539/500000)⟩, ⟨389, true, (75583/250000)⟩, ⟨129, true, (62071/200000)⟩, ⟨123, true, (168707/500000)⟩, ⟨235, true, (344299/1000000)⟩, ⟨79, true, (354819/1000000)⟩, ⟨48, true, (198969/500000)⟩, ⟨45, true, (210637/500000)⟩, ⟨25, true, (165079/500000)⟩, ⟨124, true, (177211/250000)⟩, ⟨89, true, (708069/1000000)⟩, ⟨58, true, (708069/1000000)⟩, ⟨35, true, (148641/200000)⟩, ⟨37, true, (48323/200000)⟩, ⟨367, true, (28671/200000)⟩, ⟨237, true, (158299/1000000)⟩, ⟨378, true, (29083/250000)⟩, ⟨456, true, (117637/500000)⟩, ⟨179, true, (206481/1000000)⟩, ⟨568, false, (24609/40000)⟩, ⟨679, true, (161187/1000000)⟩, ⟨678, true, (108219/1000000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨147, false, (750229/2000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 45, 46, 48, 51, 57, 58, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 74, [85, 12, 26, 27, 30, 67, 58], ⟨279, true, (190351/1000000)⟩⟩, ⟨.polynomial 81, [30, 62, 67, 28, 29, 13, 53], ⟨479, true, (148213/1000000)⟩⟩, ⟨.polynomial 82, [16, 84, 78], ⟨24, true, (174807/500000)⟩⟩, ⟨.polynomial 37, [23, 84, 12], ⟨25, true, (82833/250000)⟩⟩, ⟨.polynomial 75, [62, 23, 85], ⟨356, false, (29837/50000)⟩⟩, ⟨.polynomial 40, [86, 83, 12], ⟨57, true, (13493/40000)⟩⟩, ⟨.polynomial 76, [84, 24, 48], ⟨79, true, (3549/10000)⟩⟩, ⟨.polynomial 88, [15, 57, 68], ⟨79, false, (606031/1000000)⟩⟩]
def state43 : List Endpoint := [⟨79, false, (606031/1000000)⟩, ⟨79, true, (3549/10000)⟩, ⟨57, true, (13493/40000)⟩, ⟨356, false, (29837/50000)⟩, ⟨25, true, (82833/250000)⟩, ⟨24, true, (174807/500000)⟩, ⟨479, true, (148213/1000000)⟩, ⟨279, true, (190351/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 44, [77, 75, 20], ⟨359, true, (82687/250000)⟩⟩, ⟨.polynomial 45, [16, 50, 52], ⟨578, false, (355681/1000000)⟩⟩, ⟨.polynomial 45, [17, 23, 53], ⟨568, true, (384341/1000000)⟩⟩, ⟨.polynomial 83, [28], ⟨135, false, (435437/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [72, 85, 30, 32, 46, 38, 3], ⟨356, true, (6377/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [71, 82, 7, 48, 71], ⟨37, false, (443481/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [71, 82, 94, 33, 22, 52, 76], ⟨678, true, (108439/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [72, 83, 95, 34, 8, 82, 55], ⟨679, true, (8163/50000)⟩⟩]
def state44 : List Endpoint := [⟨679, true, (8163/50000)⟩, ⟨678, true, (108439/1000000)⟩, ⟨37, false, (443481/1000000)⟩, ⟨356, true, (6377/15625)⟩, ⟨135, false, (435437/500000)⟩, ⟨568, true, (384341/1000000)⟩, ⟨578, false, (355681/1000000)⟩, ⟨359, true, (82687/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [73, 84, 96, 35, 48, 39, 37], ⟨689, true, (77339/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [72, 56, 98, 100, 14, 13], ⟨26, true, (93809/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [71, 25, 96, 99, 51, 26], ⟨68, true, (165343/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [72, 26, 97, 100, 104, 45, 56], ⟨236, true, (152173/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [73, 27, 98, 101, 76, 11, 87], ⟨369, false, (442287/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [74, 28, 99, 102, 73, 11], ⟨568, false, (307389/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [74, 11, 3, 103, 38, 54], ⟨69, true, (100957/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [75, 12, 4, 104, 102, 86, 44], ⟨169, true, (15601/125000)⟩⟩]
def state45 : List Endpoint := [⟨169, true, (15601/125000)⟩, ⟨69, true, (100957/1000000)⟩, ⟨568, false, (307389/500000)⟩, ⟨369, false, (442287/1000000)⟩, ⟨236, true, (152173/1000000)⟩, ⟨68, true, (165343/1000000)⟩, ⟨26, true, (93809/1000000)⟩, ⟨689, true, (77339/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [76, 37, 32, 18, 103, 87, 45], ⟨179, true, (208373/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [17, 9, 2, 103, 36, 63, 48], ⟨368, true, (145949/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [76, 9, 3, 7, 55, 92, 91], ⟨456, true, (9519/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [75, 25, 26, 103, 104, 98, 50], ⟨378, true, (23267/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [74, 26, 95, 32, 53, 59, 52], ⟨127, true, (45757/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [75, 27, 96, 33, 97, 44, 5], ⟨167, true, (109139/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [25, 37, 66, 99, 101, 96, 52], ⟨478, true, (130103/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [75, 93, 44, 34, 57, 56, 108], ⟨237, true, (159261/1000000)⟩⟩]
def state46 : List Endpoint := [⟨237, true, (159261/1000000)⟩, ⟨478, true, (130103/1000000)⟩, ⟨167, true, (109139/1000000)⟩, ⟨127, true, (45757/125000)⟩, ⟨378, true, (23267/200000)⟩, ⟨456, true, (9519/40000)⟩, ⟨368, true, (145949/1000000)⟩, ⟨179, true, (208373/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨237, true, (159261/1000000)⟩, ⟨478, true, (130103/1000000)⟩, ⟨167, true, (109139/1000000)⟩, ⟨127, true, (45757/125000)⟩, ⟨378, true, (23267/200000)⟩, ⟨456, true, (9519/40000)⟩, ⟨368, true, (145949/1000000)⟩, ⟨179, true, (208373/1000000)⟩, ⟨169, true, (15601/125000)⟩, ⟨69, true, (100957/1000000)⟩, ⟨568, false, (307389/500000)⟩, ⟨369, false, (442287/1000000)⟩, ⟨236, true, (152173/1000000)⟩, ⟨68, true, (165343/1000000)⟩, ⟨26, true, (93809/1000000)⟩, ⟨689, true, (77339/200000)⟩, ⟨679, true, (8163/50000)⟩, ⟨678, true, (108439/1000000)⟩, ⟨37, false, (443481/1000000)⟩, ⟨356, true, (6377/15625)⟩, ⟨135, false, (435437/500000)⟩, ⟨359, true, (82687/250000)⟩, ⟨57, true, (13493/40000)⟩, ⟨356, false, (29837/50000)⟩, ⟨24, true, (174807/500000)⟩, ⟨28, true, (127383/1000000)⟩, ⟨137, true, (182069/1000000)⟩, ⟨168, true, (130801/1000000)⟩, ⟨157, true, (9133/40000)⟩, ⟨369, true, (51437/250000)⟩, ⟨15, true, (15269/100000)⟩, ⟨567, true, (6053/40000)⟩, ⟨78, true, (88289/500000)⟩, ⟨256, true, (7237/50000)⟩, ⟨358, true, (52269/500000)⟩, ⟨38, true, (60161/500000)⟩, ⟨578, true, (124797/1000000)⟩, ⟨59, true, (17047/125000)⟩, ⟨36, true, (92033/500000)⟩, ⟨35, true, (148641/200000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨147, false, (750229/2000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 26, 27, 29, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 45, 48, 51, 66, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [40, 57, 36, 28, 19, 63, 6], ⟨367, true, (35979/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [11, 18, 37, 32, 40, 39, 36], ⟨37, true, (24313/100000)⟩⟩, ⟨.polynomial 51, [75, 1], ⟨35, true, (371883/500000)⟩⟩, ⟨.polynomial 52, [76, 20], ⟨58, true, (708289/1000000)⟩⟩, ⟨.polynomial 53, [77, 21], ⟨89, true, (708289/1000000)⟩⟩, ⟨.polynomial 54, [64, 7], ⟨124, true, (708989/1000000)⟩⟩, ⟨.polynomial 84, [20, 82, 39], ⟨25, true, (331549/1000000)⟩⟩, ⟨.polynomial 56, [45, 16, 36], ⟨39, true, (490771/1000000)⟩⟩]
def state47 : List Endpoint := [⟨39, true, (490771/1000000)⟩, ⟨25, true, (331549/1000000)⟩, ⟨124, true, (708989/1000000)⟩, ⟨89, true, (708289/1000000)⟩, ⟨58, true, (708289/1000000)⟩, ⟨35, true, (371883/500000)⟩, ⟨37, true, (24313/100000)⟩, ⟨367, true, (35979/250000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 3, [86, 84, 13], ⟨45, true, (16959/40000)⟩⟩, ⟨.polynomial 57, [86, 41, 10], ⟨48, true, (399681/1000000)⟩⟩, ⟨.polynomial 59, [85, 83, 12], ⟨17, true, (295139/1000000)⟩⟩, ⟨.polynomial 60, [86, 24, 38], ⟨18, true, (48643/125000)⟩⟩, ⟨.polynomial 61, [85, 21, 28], ⟨79, true, (357217/1000000)⟩⟩, ⟨.polynomial 62, [13, 83, 77], ⟨235, true, (345261/1000000)⟩⟩, ⟨.polynomial 63, [26, 83, 77], ⟨123, true, (338173/1000000)⟩⟩, ⟨.polynomial 64, [84, 83, 23], ⟨129, true, (38851/125000)⟩⟩]
def state48 : List Endpoint := [⟨129, true, (38851/125000)⟩, ⟨123, true, (338173/1000000)⟩, ⟨235, true, (345261/1000000)⟩, ⟨79, true, (357217/1000000)⟩, ⟨18, true, (48643/125000)⟩, ⟨17, true, (295139/1000000)⟩, ⟨48, true, (399681/1000000)⟩, ⟨45, true, (16959/40000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 66, [20, 78, 72], ⟨389, true, (60467/200000)⟩⟩, ⟨.polynomial 67, [76, 18, 34], ⟨468, true, (165771/500000)⟩⟩, ⟨.polynomial 68, [75, 25, 74], ⟨189, true, (394373/1000000)⟩⟩, ⟨.polynomial 85, [43, 95, 12, 97, 69], ⟨26, true, (46919/500000)⟩⟩, ⟨.polynomial 6, [17, 93, 18, 96, 68], ⟨36, true, (92227/500000)⟩⟩, ⟨.polynomial 7, [97, 53, 17, 94, 69], ⟨68, true, (33077/200000)⟩⟩, ⟨.polynomial 69, [98, 17, 59, 0, 69], ⟨69, true, (100987/1000000)⟩⟩, ⟨.polynomial 78, [20, 84, 14, 57, 70], ⟨345, true, (64807/500000)⟩⟩]
def state49 : List Endpoint := [⟨345, true, (64807/500000)⟩, ⟨69, true, (100987/1000000)⟩, ⟨68, true, (33077/200000)⟩, ⟨36, true, (92227/500000)⟩, ⟨26, true, (46919/500000)⟩, ⟨189, true, (394373/1000000)⟩, ⟨468, true, (165771/500000)⟩, ⟨389, true, (60467/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 12, [21, 82, 54, 45, 44], ⟨59, true, (17177/125000)⟩⟩, ⟨.polynomial 17, [19, 88, 94, 92, 69], ⟨146, true, (178599/1000000)⟩⟩, ⟨.polynomial 19, [103, 29, 15, 97, 67], ⟨27, true, (81963/500000)⟩⟩, ⟨.polynomial 79, [49, 31, 59, 91, 45], ⟨578, true, (125517/1000000)⟩⟩, ⟨.polynomial 20, [50, 90, 15, 92, 46], ⟨579, true, (9103/62500)⟩⟩, ⟨.polynomial 22, [54, 12, 24, 101, 72], ⟨38, true, (6039/50000)⟩⟩, ⟨.polynomial 23, [0, 91, 26, 96, 79], ⟨358, true, (104623/1000000)⟩⟩, ⟨.polynomial 70, [28, 99, 52, 11, 6, 43, 82], ⟨256, true, (36359/250000)⟩⟩]
def state50 : List Endpoint := [⟨256, true, (36359/250000)⟩, ⟨358, true, (104623/1000000)⟩, ⟨38, true, (6039/50000)⟩, ⟨579, true, (9103/62500)⟩, ⟨578, true, (125517/1000000)⟩, ⟨27, true, (81963/500000)⟩, ⟨146, true, (178599/1000000)⟩, ⟨59, true, (17177/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 71, [105, 1, 49, 29, 10, 96, 55], ⟨78, true, (44309/250000)⟩⟩, ⟨.polynomial 32, [109, 59, 106, 98, 55, 96, 85], ⟨567, true, (151659/1000000)⟩⟩, ⟨.polynomial 86, [92, 13, 108, 53, 9, 97, 45], ⟨15, true, (153497/1000000)⟩⟩, ⟨.polynomial 33, [16, 14, 30, 98, 109, 41, 81], ⟨369, true, (206507/1000000)⟩⟩, ⟨.polynomial 72, [27, 40, 97, 34, 26, 100, 83], ⟨347, true, (31151/250000)⟩⟩, ⟨.polynomial 87, [25, 8, 18, 59, 111, 9, 82], ⟨157, true, (229991/1000000)⟩⟩, ⟨.polynomial 34, [8, 46, 21, 113, 33, 101, 89], ⟨168, true, (1637/12500)⟩⟩, ⟨.polynomial 35, [9, 46, 22, 28, 31, 96, 84], ⟨137, true, (7311/40000)⟩⟩]
def state51 : List Endpoint := [⟨137, true, (7311/40000)⟩, ⟨168, true, (1637/12500)⟩, ⟨157, true, (229991/1000000)⟩, ⟨347, true, (31151/250000)⟩, ⟨369, true, (206507/1000000)⟩, ⟨15, true, (153497/1000000)⟩, ⟨567, true, (151659/1000000)⟩, ⟨78, true, (44309/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨137, true, (7311/40000)⟩, ⟨168, true, (1637/12500)⟩, ⟨157, true, (229991/1000000)⟩, ⟨347, true, (31151/250000)⟩, ⟨369, true, (206507/1000000)⟩, ⟨15, true, (153497/1000000)⟩, ⟨567, true, (151659/1000000)⟩, ⟨78, true, (44309/250000)⟩, ⟨256, true, (36359/250000)⟩, ⟨38, true, (6039/50000)⟩, ⟨579, true, (9103/62500)⟩, ⟨578, true, (125517/1000000)⟩, ⟨27, true, (81963/500000)⟩, ⟨146, true, (178599/1000000)⟩, ⟨59, true, (17177/125000)⟩, ⟨345, true, (64807/500000)⟩, ⟨69, true, (100987/1000000)⟩, ⟨36, true, (92227/500000)⟩, ⟨26, true, (46919/500000)⟩, ⟨189, true, (394373/1000000)⟩, ⟨468, true, (165771/500000)⟩, ⟨389, true, (60467/200000)⟩, ⟨129, true, (38851/125000)⟩, ⟨123, true, (338173/1000000)⟩, ⟨235, true, (345261/1000000)⟩, ⟨79, true, (357217/1000000)⟩, ⟨48, true, (399681/1000000)⟩, ⟨45, true, (16959/40000)⟩, ⟨124, true, (708989/1000000)⟩, ⟨89, true, (708289/1000000)⟩, ⟨58, true, (708289/1000000)⟩, ⟨35, true, (371883/500000)⟩, ⟨37, true, (24313/100000)⟩, ⟨367, true, (35979/250000)⟩, ⟨237, true, (159261/1000000)⟩, ⟨378, true, (23267/200000)⟩, ⟨456, true, (9519/40000)⟩, ⟨179, true, (208373/1000000)⟩, ⟨568, false, (307389/500000)⟩, ⟨369, false, (442287/1000000)⟩, ⟨689, true, (77339/200000)⟩, ⟨679, true, (8163/50000)⟩, ⟨678, true, (108439/1000000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨147, false, (750229/2000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 34, 35, 36, 37, 38, 39, 40, 44, 45, 47, 50, 51, 55, 56, 57, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 80, [82, 40, 74, 16, 9, 70, 39], ⟨28, true, (127941/1000000)⟩⟩, ⟨.polynomial 81, [28, 59, 64, 26, 27, 11, 51], ⟨479, true, (74727/500000)⟩⟩, ⟨.polynomial 82, [14, 81, 75], ⟨24, true, (174963/500000)⟩⟩, ⟨.polynomial 37, [21, 81, 11], ⟨25, true, (166137/500000)⟩⟩, ⟨.polynomial 75, [59, 21, 82], ⟨356, false, (9318/15625)⟩⟩, ⟨.polynomial 40, [83, 80, 11], ⟨57, true, (337659/1000000)⟩⟩, ⟨.polynomial 76, [81, 22, 47], ⟨79, true, (357247/1000000)⟩⟩, ⟨.polynomial 88, [14, 55, 65], ⟨79, false, (605373/1000000)⟩⟩]
def state52 : List Endpoint := [⟨79, false, (605373/1000000)⟩, ⟨79, true, (357247/1000000)⟩, ⟨57, true, (337659/1000000)⟩, ⟨356, false, (9318/15625)⟩, ⟨25, true, (166137/500000)⟩, ⟨24, true, (174963/500000)⟩, ⟨479, true, (74727/500000)⟩, ⟨28, true, (127941/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 44, [74, 72, 18], ⟨359, true, (5182/15625)⟩⟩, ⟨.polynomial 45, [15, 47, 51], ⟨578, false, (8867/25000)⟩⟩, ⟨.polynomial 45, [16, 21, 52], ⟨568, true, (77123/200000)⟩⟩, ⟨.polynomial 83, [26], ⟨135, false, (435193/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [69, 82, 28, 30, 43, 36, 3], ⟨356, true, (204493/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [68, 79, 7, 45, 68], ⟨37, false, (443147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [68, 79, 91, 31, 21, 49, 73], ⟨678, true, (21707/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [69, 80, 92, 32, 8, 79, 52], ⟨679, true, (164209/1000000)⟩⟩]
def state53 : List Endpoint := [⟨679, true, (164209/1000000)⟩, ⟨678, true, (21707/200000)⟩, ⟨37, false, (443147/1000000)⟩, ⟨356, true, (204493/500000)⟩, ⟨135, false, (435193/500000)⟩, ⟨568, true, (77123/200000)⟩, ⟨578, false, (8867/25000)⟩, ⟨359, true, (5182/15625)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [70, 81, 93, 33, 45, 37, 35], ⟨689, true, (15493/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [69, 53, 95, 97, 14, 13], ⟨26, true, (93981/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [69, 24, 93, 96, 48, 25], ⟨68, true, (41377/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [70, 25, 94, 97, 101, 43, 53], ⟨236, true, (38133/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [71, 26, 95, 98, 73, 11, 84], ⟨369, false, (442119/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [72, 27, 96, 99, 71, 11], ⟨568, false, (614591/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [72, 11, 3, 100, 36, 51], ⟨69, true, (101203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [73, 12, 4, 101, 99, 83, 42], ⟨169, true, (125009/1000000)⟩⟩]
def state54 : List Endpoint := [⟨169, true, (125009/1000000)⟩, ⟨69, true, (101203/1000000)⟩, ⟨568, false, (614591/1000000)⟩, ⟨369, false, (442119/1000000)⟩, ⟨236, true, (38133/250000)⟩, ⟨68, true, (41377/250000)⟩, ⟨26, true, (93981/1000000)⟩, ⟨689, true, (15493/40000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [74, 35, 31, 18, 100, 84, 43], ⟨179, true, (209217/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [17, 9, 2, 100, 34, 60, 46], ⟨368, true, (73057/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [74, 9, 3, 7, 53, 89, 88], ⟨456, true, (119703/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [72, 25, 91, 30, 50, 55, 49], ⟨127, true, (183289/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [73, 26, 92, 31, 93, 41, 4], ⟨167, true, (54603/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [24, 35, 62, 95, 97, 92, 49], ⟨478, true, (651/5000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [73, 89, 41, 32, 54, 53, 104], ⟨237, true, (31941/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [74, 90, 42, 33, 18, 96, 5], ⟨367, true, (144169/1000000)⟩⟩]
def state55 : List Endpoint := [⟨367, true, (144169/1000000)⟩, ⟨237, true, (31941/200000)⟩, ⟨478, true, (651/5000)⟩, ⟨167, true, (54603/500000)⟩, ⟨127, true, (183289/500000)⟩, ⟨456, true, (119703/500000)⟩, ⟨368, true, (73057/500000)⟩, ⟨179, true, (209217/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨367, true, (144169/1000000)⟩, ⟨237, true, (31941/200000)⟩, ⟨478, true, (651/5000)⟩, ⟨167, true, (54603/500000)⟩, ⟨127, true, (183289/500000)⟩, ⟨456, true, (119703/500000)⟩, ⟨368, true, (73057/500000)⟩, ⟨179, true, (209217/1000000)⟩, ⟨169, true, (125009/1000000)⟩, ⟨69, true, (101203/1000000)⟩, ⟨568, false, (614591/1000000)⟩, ⟨369, false, (442119/1000000)⟩, ⟨236, true, (38133/250000)⟩, ⟨68, true, (41377/250000)⟩, ⟨26, true, (93981/1000000)⟩, ⟨689, true, (15493/40000)⟩, ⟨679, true, (164209/1000000)⟩, ⟨678, true, (21707/200000)⟩, ⟨37, false, (443147/1000000)⟩, ⟨356, true, (204493/500000)⟩, ⟨135, false, (435193/500000)⟩, ⟨359, true, (5182/15625)⟩, ⟨57, true, (337659/1000000)⟩, ⟨356, false, (9318/15625)⟩, ⟨24, true, (174963/500000)⟩, ⟨28, true, (127941/1000000)⟩, ⟨137, true, (7311/40000)⟩, ⟨168, true, (1637/12500)⟩, ⟨369, true, (206507/1000000)⟩, ⟨15, true, (153497/1000000)⟩, ⟨567, true, (151659/1000000)⟩, ⟨78, true, (44309/250000)⟩, ⟨256, true, (36359/250000)⟩, ⟨38, true, (6039/50000)⟩, ⟨578, true, (125517/1000000)⟩, ⟨59, true, (17177/125000)⟩, ⟨345, true, (64807/500000)⟩, ⟨36, true, (92227/500000)⟩, ⟨389, true, (60467/200000)⟩, ⟨35, true, (371883/500000)⟩, ⟨378, true, (23267/200000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨147, false, (750229/2000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 26, 27, 29, 31, 32, 33, 36, 37, 38, 39, 40, 41, 43, 46, 47, 49, 53, 63, 67, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [10, 17, 34, 30, 39, 37, 33], ⟨37, true, (243801/1000000)⟩⟩, ⟨.polynomial 51, [74, 1], ⟨35, true, (744019/1000000)⟩⟩, ⟨.polynomial 52, [75, 19], ⟨58, true, (141677/200000)⟩⟩, ⟨.polynomial 53, [76, 20], ⟨89, true, (141677/200000)⟩⟩, ⟨.polynomial 54, [63, 7], ⟨124, true, (11079/15625)⟩⟩, ⟨.polynomial 84, [19, 81, 37], ⟨25, true, (332417/1000000)⟩⟩, ⟨.polynomial 56, [43, 15, 34], ⟨39, true, (123041/250000)⟩⟩, ⟨.polynomial 3, [85, 83, 12], ⟨45, true, (212703/500000)⟩⟩]
def state56 : List Endpoint := [⟨45, true, (212703/500000)⟩, ⟨39, true, (123041/250000)⟩, ⟨25, true, (332417/1000000)⟩, ⟨124, true, (11079/15625)⟩, ⟨89, true, (141677/200000)⟩, ⟨58, true, (141677/200000)⟩, ⟨35, true, (744019/1000000)⟩, ⟨37, true, (243801/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 57, [85, 39, 10], ⟨48, true, (100109/250000)⟩⟩, ⟨.polynomial 59, [84, 82, 12], ⟨17, true, (147603/500000)⟩⟩, ⟨.polynomial 60, [85, 23, 37], ⟨18, true, (97367/250000)⟩⟩, ⟨.polynomial 61, [84, 20, 27], ⟨79, true, (89603/250000)⟩⟩, ⟨.polynomial 62, [13, 82, 76], ⟨235, true, (69141/200000)⟩⟩, ⟨.polynomial 63, [25, 82, 76], ⟨123, true, (84633/250000)⟩⟩, ⟨.polynomial 64, [83, 82, 22], ⟨129, true, (311009/1000000)⟩⟩, ⟨.polynomial 67, [74, 17, 32], ⟨468, true, (66347/200000)⟩⟩]
def state57 : List Endpoint := [⟨468, true, (66347/200000)⟩, ⟨129, true, (311009/1000000)⟩, ⟨123, true, (84633/250000)⟩, ⟨235, true, (69141/200000)⟩, ⟨79, true, (89603/250000)⟩, ⟨18, true, (97367/250000)⟩, ⟨17, true, (147603/500000)⟩, ⟨48, true, (100109/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 68, [73, 23, 72], ⟨189, true, (395217/1000000)⟩⟩, ⟨.polynomial 85, [41, 93, 11, 95, 67], ⟨26, true, (94001/1000000)⟩⟩, ⟨.polynomial 6, [16, 91, 17, 94, 67], ⟨36, true, (184627/1000000)⟩⟩, ⟨.polynomial 7, [95, 50, 16, 92, 68], ⟨68, true, (82763/500000)⟩⟩, ⟨.polynomial 69, [96, 16, 55, 0, 68], ⟨69, true, (3163/31250)⟩⟩, ⟨.polynomial 9, [19, 87, 54, 57, 75], ⟨358, true, (104697/1000000)⟩⟩, ⟨.polynomial 78, [20, 83, 14, 0, 70], ⟨345, true, (129889/1000000)⟩⟩, ⟨.polynomial 12, [21, 81, 52, 44, 43], ⟨59, true, (27597/200000)⟩⟩]
def state58 : List Endpoint := [⟨59, true, (27597/200000)⟩, ⟨345, true, (129889/1000000)⟩, ⟨358, true, (104697/1000000)⟩, ⟨69, true, (3163/31250)⟩, ⟨68, true, (82763/500000)⟩, ⟨36, true, (184627/1000000)⟩, ⟨26, true, (94001/1000000)⟩, ⟨189, true, (395217/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 17, [19, 87, 93, 91, 69], ⟨146, true, (178609/1000000)⟩⟩, ⟨.polynomial 19, [102, 29, 15, 96, 67], ⟨27, true, (20509/125000)⟩⟩, ⟨.polynomial 79, [48, 66, 57, 90, 44], ⟨578, true, (125837/1000000)⟩⟩, ⟨.polynomial 20, [49, 89, 15, 91, 45], ⟨579, true, (146079/1000000)⟩⟩, ⟨.polynomial 22, [53, 66, 24, 100, 72], ⟨38, true, (24197/200000)⟩⟩, ⟨.polynomial 70, [27, 97, 50, 11, 5, 41, 80], ⟨256, true, (72897/500000)⟩⟩, ⟨.polynomial 71, [103, 8, 47, 28, 10, 94, 53], ⟨78, true, (3551/20000)⟩⟩, ⟨.polynomial 32, [107, 57, 104, 96, 53, 94, 83], ⟨567, true, (15181/100000)⟩⟩]
def state59 : List Endpoint := [⟨567, true, (15181/100000)⟩, ⟨78, true, (3551/20000)⟩, ⟨256, true, (72897/500000)⟩, ⟨38, true, (24197/200000)⟩, ⟨579, true, (146079/1000000)⟩, ⟨578, true, (125837/1000000)⟩, ⟨27, true, (20509/125000)⟩, ⟨146, true, (178609/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 86, [90, 13, 106, 51, 8, 95, 43], ⟨15, true, (38473/250000)⟩⟩, ⟨.polynomial 33, [16, 14, 29, 96, 107, 39, 80], ⟨369, true, (51711/250000)⟩⟩, ⟨.polynomial 72, [26, 74, 95, 33, 25, 98, 82], ⟨347, true, (24989/200000)⟩⟩, ⟨.polynomial 87, [24, 7, 18, 57, 109, 8, 81], ⟨157, true, (230747/1000000)⟩⟩, ⟨.polynomial 34, [7, 44, 74, 111, 32, 99, 87], ⟨168, true, (13103/100000)⟩⟩, ⟨.polynomial 35, [8, 44, 75, 27, 30, 94, 83], ⟨137, true, (183111/1000000)⟩⟩, ⟨.polynomial 80, [118, 53, 110, 17, 9, 106, 49], ⟨28, true, (64107/500000)⟩⟩, ⟨.polynomial 81, [31, 95, 100, 27, 30, 11, 87], ⟨479, true, (30011/200000)⟩⟩]
def state60 : List Endpoint := [⟨479, true, (30011/200000)⟩, ⟨28, true, (64107/500000)⟩, ⟨137, true, (183111/1000000)⟩, ⟨168, true, (13103/100000)⟩, ⟨157, true, (230747/1000000)⟩, ⟨347, true, (24989/200000)⟩, ⟨369, true, (51711/250000)⟩, ⟨15, true, (38473/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨479, true, (30011/200000)⟩, ⟨28, true, (64107/500000)⟩, ⟨137, true, (183111/1000000)⟩, ⟨168, true, (13103/100000)⟩, ⟨157, true, (230747/1000000)⟩, ⟨347, true, (24989/200000)⟩, ⟨369, true, (51711/250000)⟩, ⟨15, true, (38473/250000)⟩, ⟨567, true, (15181/100000)⟩, ⟨78, true, (3551/20000)⟩, ⟨256, true, (72897/500000)⟩, ⟨38, true, (24197/200000)⟩, ⟨579, true, (146079/1000000)⟩, ⟨578, true, (125837/1000000)⟩, ⟨27, true, (20509/125000)⟩, ⟨146, true, (178609/1000000)⟩, ⟨59, true, (27597/200000)⟩, ⟨345, true, (129889/1000000)⟩, ⟨69, true, (3163/31250)⟩, ⟨36, true, (184627/1000000)⟩, ⟨26, true, (94001/1000000)⟩, ⟨189, true, (395217/1000000)⟩, ⟨468, true, (66347/200000)⟩, ⟨129, true, (311009/1000000)⟩, ⟨123, true, (84633/250000)⟩, ⟨235, true, (69141/200000)⟩, ⟨45, true, (212703/500000)⟩, ⟨124, true, (11079/15625)⟩, ⟨89, true, (141677/200000)⟩, ⟨58, true, (141677/200000)⟩, ⟨35, true, (744019/1000000)⟩, ⟨37, true, (243801/1000000)⟩, ⟨367, true, (144169/1000000)⟩, ⟨237, true, (31941/200000)⟩, ⟨456, true, (119703/500000)⟩, ⟨179, true, (209217/1000000)⟩, ⟨568, false, (614591/1000000)⟩, ⟨679, true, (164209/1000000)⟩, ⟨678, true, (21707/200000)⟩, ⟨389, true, (60467/200000)⟩, ⟨378, true, (23267/200000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨147, false, (750229/2000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27, 32, 35, 36, 37, 38, 39, 40, 41, 45, 47, 50, 56, 57, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 82, [14, 77, 71], ⟨24, true, (43759/125000)⟩⟩, ⟨.polynomial 37, [21, 77, 11], ⟨25, true, (66559/200000)⟩⟩, ⟨.polynomial 75, [55, 21, 78], ⟨356, false, (596179/1000000)⟩⟩, ⟨.polynomial 40, [79, 76, 11], ⟨57, true, (33781/100000)⟩⟩, ⟨.polynomial 76, [77, 22, 41], ⟨79, true, (14337/40000)⟩⟩, ⟨.polynomial 88, [14, 51, 61], ⟨79, false, (605059/1000000)⟩⟩, ⟨.polynomial 44, [70, 68, 18], ⟨359, true, (332079/1000000)⟩⟩, ⟨.polynomial 45, [15, 43, 45], ⟨578, false, (177123/500000)⟩⟩]
def state61 : List Endpoint := [⟨578, false, (177123/500000)⟩, ⟨359, true, (332079/1000000)⟩, ⟨79, false, (605059/1000000)⟩, ⟨79, true, (14337/40000)⟩, ⟨57, true, (33781/100000)⟩, ⟨356, false, (596179/1000000)⟩, ⟨25, true, (66559/200000)⟩, ⟨24, true, (43759/125000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 45, [16, 21, 46], ⟨568, true, (193091/500000)⟩⟩, ⟨.polynomial 83, [26], ⟨135, false, (870111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [65, 78, 28, 30, 40, 35, 3], ⟨356, true, (204697/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [64, 75, 7, 42, 64], ⟨37, false, (110749/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [64, 75, 87, 31, 21, 52, 69], ⟨678, true, (5429/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [65, 76, 88, 32, 8, 75, 48], ⟨679, true, (41163/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [66, 77, 89, 33, 42, 53, 35], ⟨689, true, (193803/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [65, 49, 91, 93, 14, 13], ⟨26, true, (94073/1000000)⟩⟩]
def state62 : List Endpoint := [⟨26, true, (94073/1000000)⟩, ⟨689, true, (193803/500000)⟩, ⟨679, true, (41163/250000)⟩, ⟨678, true, (5429/50000)⟩, ⟨37, false, (110749/250000)⟩, ⟨356, true, (204697/500000)⟩, ⟨135, false, (870111/1000000)⟩, ⟨568, true, (193091/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [65, 24, 89, 92, 45, 25], ⟨68, true, (10349/62500)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [66, 25, 90, 93, 97, 42, 50], ⟨236, true, (76349/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [67, 26, 91, 94, 69, 11, 80], ⟨369, false, (221019/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [68, 27, 92, 95, 67, 11], ⟨568, false, (61451/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [68, 11, 3, 96, 36, 48], ⟨69, true, (25333/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [69, 12, 4, 97, 95, 79, 42], ⟨169, true, (125099/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [70, 35, 31, 18, 96, 80, 43], ⟨179, true, (41919/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [17, 9, 2, 96, 34, 63, 62], ⟨368, true, (146189/1000000)⟩⟩]
def state63 : List Endpoint := [⟨368, true, (146189/1000000)⟩, ⟨179, true, (41919/200000)⟩, ⟨169, true, (125099/1000000)⟩, ⟨69, true, (25333/250000)⟩, ⟨568, false, (61451/100000)⟩, ⟨369, false, (221019/500000)⟩, ⟨236, true, (76349/500000)⟩, ⟨68, true, (10349/62500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [70, 9, 3, 7, 50, 85, 84], ⟨456, true, (120073/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [68, 25, 87, 30, 49, 52, 48], ⟨127, true, (366817/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [69, 26, 88, 31, 89, 41, 4], ⟨167, true, (109237/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [24, 35, 59, 91, 93, 88, 49], ⟨478, true, (130241/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [69, 85, 41, 32, 53, 52, 100], ⟨237, true, (39977/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [70, 86, 42, 33, 18, 92, 5], ⟨367, true, (72143/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [10, 17, 43, 38, 60, 49, 41], ⟨37, true, (244103/1000000)⟩⟩, ⟨.polynomial 51, [104, 1], ⟨35, true, (93017/125000)⟩⟩]
def state64 : List Endpoint := [⟨35, true, (93017/125000)⟩, ⟨37, true, (244103/1000000)⟩, ⟨367, true, (72143/500000)⟩, ⟨237, true, (39977/250000)⟩, ⟨478, true, (130241/1000000)⟩, ⟨167, true, (109237/1000000)⟩, ⟨127, true, (366817/1000000)⟩, ⟨456, true, (120073/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨35, true, (93017/125000)⟩, ⟨37, true, (244103/1000000)⟩, ⟨367, true, (72143/500000)⟩, ⟨237, true, (39977/250000)⟩, ⟨478, true, (130241/1000000)⟩, ⟨167, true, (109237/1000000)⟩, ⟨127, true, (366817/1000000)⟩, ⟨456, true, (120073/500000)⟩, ⟨368, true, (146189/1000000)⟩, ⟨179, true, (41919/200000)⟩, ⟨169, true, (125099/1000000)⟩, ⟨69, true, (25333/250000)⟩, ⟨568, false, (61451/100000)⟩, ⟨369, false, (221019/500000)⟩, ⟨236, true, (76349/500000)⟩, ⟨68, true, (10349/62500)⟩, ⟨26, true, (94073/1000000)⟩, ⟨689, true, (193803/500000)⟩, ⟨679, true, (41163/250000)⟩, ⟨678, true, (5429/50000)⟩, ⟨37, false, (110749/250000)⟩, ⟨356, true, (204697/500000)⟩, ⟨135, false, (870111/1000000)⟩, ⟨359, true, (332079/1000000)⟩, ⟨57, true, (33781/100000)⟩, ⟨356, false, (596179/1000000)⟩, ⟨24, true, (43759/125000)⟩, ⟨28, true, (64107/500000)⟩, ⟨137, true, (183111/1000000)⟩, ⟨168, true, (13103/100000)⟩, ⟨369, true, (51711/250000)⟩, ⟨15, true, (38473/250000)⟩, ⟨78, true, (3551/20000)⟩, ⟨256, true, (72897/500000)⟩, ⟨38, true, (24197/200000)⟩, ⟨59, true, (27597/200000)⟩, ⟨345, true, (129889/1000000)⟩, ⟨36, true, (184627/1000000)⟩, ⟨389, true, (60467/200000)⟩, ⟨378, true, (23267/200000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨147, false, (750229/2000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 28, 29, 31, 33, 34, 35, 38, 39, 41, 42, 43, 48, 49, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 52, [72, 19], ⟨58, true, (70843/100000)⟩⟩, ⟨.polynomial 53, [73, 20], ⟨89, true, (70843/100000)⟩⟩, ⟨.polynomial 54, [60, 7], ⟨124, true, (709087/1000000)⟩⟩, ⟨.polynomial 84, [19, 78, 36], ⟨25, true, (332867/1000000)⟩⟩, ⟨.polynomial 56, [41, 15, 34], ⟨39, true, (492803/1000000)⟩⟩, ⟨.polynomial 3, [82, 80, 12], ⟨45, true, (213073/500000)⟩⟩, ⟨.polynomial 57, [82, 38, 10], ⟨48, true, (400791/1000000)⟩⟩, ⟨.polynomial 59, [81, 79, 12], ⟨17, true, (295237/1000000)⟩⟩]
def state65 : List Endpoint := [⟨17, true, (295237/1000000)⟩, ⟨48, true, (400791/1000000)⟩, ⟨45, true, (213073/500000)⟩, ⟨39, true, (492803/1000000)⟩, ⟨25, true, (332867/1000000)⟩, ⟨124, true, (709087/1000000)⟩, ⟨89, true, (70843/100000)⟩, ⟨58, true, (70843/100000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 60, [82, 23, 37], ⟨18, true, (194807/500000)⟩⟩, ⟨.polynomial 61, [81, 20, 27], ⟨79, true, (44873/125000)⟩⟩, ⟨.polynomial 62, [13, 79, 73], ⟨235, true, (86477/250000)⟩⟩, ⟨.polynomial 63, [25, 79, 73], ⟨123, true, (169349/500000)⟩⟩, ⟨.polynomial 67, [70, 16, 31], ⟨468, true, (331821/1000000)⟩⟩, ⟨.polynomial 68, [69, 22, 68], ⟨189, true, (79119/200000)⟩⟩, ⟨.polynomial 85, [40, 89, 10, 91, 63], ⟨26, true, (94083/1000000)⟩⟩, ⟨.polynomial 6, [15, 87, 16, 90, 63], ⟨36, true, (36941/200000)⟩⟩]
def state66 : List Endpoint := [⟨36, true, (36941/200000)⟩, ⟨26, true, (94083/1000000)⟩, ⟨189, true, (79119/200000)⟩, ⟨468, true, (331821/1000000)⟩, ⟨123, true, (169349/500000)⟩, ⟨235, true, (86477/250000)⟩, ⟨79, true, (44873/125000)⟩, ⟨18, true, (194807/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 7, [91, 48, 15, 88, 64], ⟨68, true, (165593/1000000)⟩⟩, ⟨.polynomial 69, [92, 15, 52, 0, 64], ⟨69, true, (50669/500000)⟩⟩, ⟨.polynomial 9, [18, 83, 52, 54, 71], ⟨358, true, (6549/62500)⟩⟩, ⟨.polynomial 78, [19, 79, 13, 0, 66], ⟨345, true, (8127/62500)⟩⟩, ⟨.polynomial 12, [20, 77, 51, 43, 42], ⟨59, true, (34567/250000)⟩⟩, ⟨.polynomial 17, [18, 83, 89, 87, 65], ⟨146, true, (178613/1000000)⟩⟩, ⟨.polynomial 19, [98, 28, 14, 92, 63], ⟨27, true, (164139/1000000)⟩⟩, ⟨.polynomial 79, [47, 62, 55, 86, 43], ⟨578, true, (25197/200000)⟩⟩]
def state67 : List Endpoint := [⟨578, true, (25197/200000)⟩, ⟨27, true, (164139/1000000)⟩, ⟨146, true, (178613/1000000)⟩, ⟨59, true, (34567/250000)⟩, ⟨345, true, (8127/62500)⟩, ⟨358, true, (6549/62500)⟩, ⟨69, true, (50669/500000)⟩, ⟨68, true, (165593/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 20, [48, 85, 14, 87, 44], ⟨579, true, (3657/25000)⟩⟩, ⟨.polynomial 22, [52, 63, 23, 96, 68], ⟨38, true, (60543/500000)⟩⟩, ⟨.polynomial 70, [26, 93, 49, 11, 5, 40, 76], ⟨256, true, (9123/62500)⟩⟩, ⟨.polynomial 71, [99, 8, 46, 27, 10, 90, 52], ⟨78, true, (177703/1000000)⟩⟩, ⟨.polynomial 32, [103, 56, 100, 92, 52, 90, 79], ⟨567, true, (3797/25000)⟩⟩, ⟨.polynomial 86, [86, 13, 102, 50, 8, 91, 42], ⟨15, true, (77041/500000)⟩⟩, ⟨.polynomial 33, [16, 14, 28, 92, 103, 38, 76], ⟨369, true, (51749/250000)⟩⟩, ⟨.polynomial 72, [25, 70, 91, 32, 24, 94, 78], ⟨347, true, (125113/1000000)⟩⟩]
def state68 : List Endpoint := [⟨347, true, (125113/1000000)⟩, ⟨369, true, (51749/250000)⟩, ⟨15, true, (77041/500000)⟩, ⟨567, true, (3797/25000)⟩, ⟨78, true, (177703/1000000)⟩, ⟨256, true, (9123/62500)⟩, ⟨38, true, (60543/500000)⟩, ⟨579, true, (3657/25000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨347, true, (125113/1000000)⟩, ⟨369, true, (51749/250000)⟩, ⟨15, true, (77041/500000)⟩, ⟨567, true, (3797/25000)⟩, ⟨78, true, (177703/1000000)⟩, ⟨256, true, (9123/62500)⟩, ⟨38, true, (60543/500000)⟩, ⟨579, true, (3657/25000)⟩, ⟨578, true, (25197/200000)⟩, ⟨27, true, (164139/1000000)⟩, ⟨146, true, (178613/1000000)⟩, ⟨59, true, (34567/250000)⟩, ⟨345, true, (8127/62500)⟩, ⟨69, true, (50669/500000)⟩, ⟨36, true, (36941/200000)⟩, ⟨26, true, (94083/1000000)⟩, ⟨189, true, (79119/200000)⟩, ⟨468, true, (331821/1000000)⟩, ⟨123, true, (169349/500000)⟩, ⟨235, true, (86477/250000)⟩, ⟨79, true, (44873/125000)⟩, ⟨18, true, (194807/500000)⟩, ⟨17, true, (295237/1000000)⟩, ⟨48, true, (400791/1000000)⟩, ⟨45, true, (213073/500000)⟩, ⟨39, true, (492803/1000000)⟩, ⟨89, true, (70843/100000)⟩, ⟨58, true, (70843/100000)⟩, ⟨35, true, (93017/125000)⟩, ⟨37, true, (244103/1000000)⟩, ⟨367, true, (72143/500000)⟩, ⟨456, true, (120073/500000)⟩, ⟨179, true, (41919/200000)⟩, ⟨169, true, (125099/1000000)⟩, ⟨568, false, (61451/100000)⟩, ⟨369, false, (221019/500000)⟩, ⟨689, true, (193803/500000)⟩, ⟨679, true, (41163/250000)⟩, ⟨678, true, (5429/50000)⟩, ⟨57, true, (33781/100000)⟩, ⟨389, true, (60467/200000)⟩, ⟨378, true, (23267/200000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 39, 41, 42, 44, 45, 49, 50, 51, 56, 70, 71, 72, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 87, [21, 7, 16, 39, 71, 8, 45], ⟨157, true, (23109/100000)⟩⟩, ⟨.polynomial 34, [7, 34, 41, 73, 27, 62, 50], ⟨168, true, (16383/125000)⟩⟩, ⟨.polynomial 35, [8, 34, 42, 24, 27, 57, 47], ⟨137, true, (91633/500000)⟩⟩, ⟨.polynomial 80, [80, 39, 72, 16, 9, 68, 38], ⟨28, true, (128343/1000000)⟩⟩, ⟨.polynomial 81, [28, 58, 63, 24, 27, 11, 50], ⟨479, true, (75173/500000)⟩⟩, ⟨.polynomial 82, [14, 79, 73], ⟨24, true, (350139/1000000)⟩⟩, ⟨.polynomial 37, [21, 79, 11], ⟨25, true, (333051/1000000)⟩⟩, ⟨.polynomial 75, [58, 21, 80], ⟨356, false, (596101/1000000)⟩⟩]
def state69 : List Endpoint := [⟨356, false, (596101/1000000)⟩, ⟨25, true, (333051/1000000)⟩, ⟨24, true, (350139/1000000)⟩, ⟨479, true, (75173/500000)⟩, ⟨28, true, (128343/1000000)⟩, ⟨137, true, (91633/500000)⟩, ⟨168, true, (16383/125000)⟩, ⟨157, true, (23109/100000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 40, [81, 78, 11], ⟨57, true, (8447/25000)⟩⟩, ⟨.polynomial 76, [79, 22, 46], ⟨79, true, (35899/100000)⟩⟩, ⟨.polynomial 88, [14, 55, 64], ⟨79, false, (302453/500000)⟩⟩, ⟨.polynomial 44, [73, 71, 18], ⟨359, true, (8307/25000)⟩⟩, ⟨.polynomial 45, [15, 46, 50], ⟨578, false, (7081/20000)⟩⟩, ⟨.polynomial 45, [16, 21, 51], ⟨568, true, (77289/200000)⟩⟩, ⟨.polynomial 83, [26], ⟨135, false, (54373/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [68, 80, 28, 30, 43, 34, 3], ⟨356, true, (409583/1000000)⟩⟩]
def state70 : List Endpoint := [⟨356, true, (409583/1000000)⟩, ⟨135, false, (54373/62500)⟩, ⟨568, true, (77289/200000)⟩, ⟨578, false, (7081/20000)⟩, ⟨359, true, (8307/25000)⟩, ⟨79, false, (302453/500000)⟩, ⟨79, true, (35899/100000)⟩, ⟨57, true, (8447/25000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [67, 78, 7, 45, 67], ⟨37, false, (221463/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [67, 78, 89, 31, 21, 58, 72], ⟨678, true, (54301/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [68, 79, 90, 32, 8, 78, 50], ⟨679, true, (20607/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [69, 80, 91, 33, 45, 59, 35], ⟨689, true, (96933/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [68, 51, 93, 95, 14, 13], ⟨26, true, (47059/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [68, 24, 91, 94, 48, 25], ⟨68, true, (165621/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [69, 25, 92, 95, 68, 9], ⟨568, false, (614473/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [69, 9, 1, 96, 34, 49], ⟨69, true, (25349/250000)⟩⟩]
def state71 : List Endpoint := [⟨69, true, (25349/250000)⟩, ⟨568, false, (614473/1000000)⟩, ⟨68, true, (165621/1000000)⟩, ⟨26, true, (47059/500000)⟩, ⟨689, true, (96933/250000)⟩, ⟨679, true, (20607/125000)⟩, ⟨678, true, (54301/500000)⟩, ⟨37, false, (221463/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [70, 10, 2, 97, 95, 80, 40], ⟨169, true, (125139/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [71, 33, 29, 16, 96, 81, 41], ⟨179, true, (41953/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [15, 7, 2, 96, 32, 67, 66], ⟨368, true, (5849/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [72, 7, 3, 5, 51, 86, 85], ⟨456, true, (240521/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [71, 23, 88, 28, 89, 38, 3], ⟨167, true, (27313/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [21, 32, 59, 91, 93, 88, 46], ⟨478, true, (130259/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [72, 85, 38, 29, 49, 48, 99], ⟨237, true, (80001/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [73, 86, 39, 30, 15, 92, 4], ⟨367, true, (144341/1000000)⟩⟩]
def state72 : List Endpoint := [⟨367, true, (144341/1000000)⟩, ⟨237, true, (80001/500000)⟩, ⟨478, true, (130259/1000000)⟩, ⟨167, true, (27313/250000)⟩, ⟨456, true, (240521/1000000)⟩, ⟨368, true, (5849/40000)⟩, ⟨179, true, (41953/200000)⟩, ⟨169, true, (125139/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨367, true, (144341/1000000)⟩, ⟨237, true, (80001/500000)⟩, ⟨478, true, (130259/1000000)⟩, ⟨167, true, (27313/250000)⟩, ⟨456, true, (240521/1000000)⟩, ⟨179, true, (41953/200000)⟩, ⟨69, true, (25349/250000)⟩, ⟨568, false, (614473/1000000)⟩, ⟨68, true, (165621/1000000)⟩, ⟨26, true, (47059/500000)⟩, ⟨679, true, (20607/125000)⟩, ⟨678, true, (54301/500000)⟩, ⟨37, false, (221463/500000)⟩, ⟨135, false, (54373/62500)⟩, ⟨359, true, (8307/25000)⟩, ⟨57, true, (8447/25000)⟩, ⟨356, false, (596101/1000000)⟩, ⟨24, true, (350139/1000000)⟩, ⟨28, true, (128343/1000000)⟩, ⟨137, true, (91633/500000)⟩, ⟨168, true, (16383/125000)⟩, ⟨369, true, (51749/250000)⟩, ⟨15, true, (77041/500000)⟩, ⟨567, true, (3797/25000)⟩, ⟨78, true, (177703/1000000)⟩, ⟨256, true, (9123/62500)⟩, ⟨38, true, (60543/500000)⟩, ⟨578, true, (25197/200000)⟩, ⟨59, true, (34567/250000)⟩, ⟨345, true, (8127/62500)⟩, ⟨36, true, (36941/200000)⟩, ⟨35, true, (93017/125000)⟩, ⟨389, true, (60467/200000)⟩, ⟨378, true, (23267/200000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 14, 15, 17, 20, 23, 24, 26, 28, 29, 30, 33, 34, 35, 36, 37, 38, 40, 43, 44, 46, 60, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [7, 11, 27, 23, 31, 30, 26], ⟨37, true, (244247/1000000)⟩⟩, ⟨.polynomial 51, [60, 1], ⟨35, true, (744191/1000000)⟩⟩, ⟨.polynomial 52, [61, 13], ⟨58, true, (177113/250000)⟩⟩, ⟨.polynomial 53, [62, 14], ⟨89, true, (177113/250000)⟩⟩, ⟨.polynomial 84, [13, 66, 29], ⟨25, true, (166543/500000)⟩⟩, ⟨.polynomial 56, [35, 11, 26], ⟨39, true, (493097/1000000)⟩⟩, ⟨.polynomial 3, [70, 68, 10], ⟨45, true, (426521/1000000)⟩⟩, ⟨.polynomial 59, [68, 66, 10], ⟨17, true, (73813/250000)⟩⟩]
def state73 : List Endpoint := [⟨17, true, (73813/250000)⟩, ⟨45, true, (426521/1000000)⟩, ⟨39, true, (493097/1000000)⟩, ⟨25, true, (166543/500000)⟩, ⟨89, true, (177113/250000)⟩, ⟨58, true, (177113/250000)⟩, ⟨35, true, (744191/1000000)⟩, ⟨37, true, (244247/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 60, [69, 16, 28], ⟨18, true, (77937/200000)⟩⟩, ⟨.polynomial 61, [68, 15, 19], ⟨79, true, (89813/250000)⟩⟩, ⟨.polynomial 62, [11, 67, 62], ⟨235, true, (173001/500000)⟩⟩, ⟨.polynomial 67, [58, 13, 22], ⟨468, true, (331861/1000000)⟩⟩, ⟨.polynomial 68, [57, 17, 56], ⟨189, true, (79153/200000)⟩⟩, ⟨.polynomial 85, [30, 75, 8, 77, 52], ⟨26, true, (47061/500000)⟩⟩, ⟨.polynomial 6, [12, 73, 13, 76, 52], ⟨36, true, (92371/500000)⟩⟩, ⟨.polynomial 7, [77, 39, 12, 74, 53], ⟨68, true, (53/320)⟩⟩]
def state74 : List Endpoint := [⟨68, true, (53/320)⟩, ⟨36, true, (92371/500000)⟩, ⟨26, true, (47061/500000)⟩, ⟨189, true, (79153/200000)⟩, ⟨468, true, (331861/1000000)⟩, ⟨235, true, (173001/500000)⟩, ⟨79, true, (89813/250000)⟩, ⟨18, true, (77937/200000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 69, [78, 12, 44, 0, 53], ⟨69, true, (101399/1000000)⟩⟩, ⟨.polynomial 9, [15, 71, 43, 46, 59], ⟨358, true, (26207/250000)⟩⟩, ⟨.polynomial 78, [16, 67, 11, 0, 55], ⟨345, true, (16263/125000)⟩⟩, ⟨.polynomial 12, [17, 65, 41, 33, 32], ⟨59, true, (27681/200000)⟩⟩, ⟨.polynomial 79, [35, 53, 44, 72, 32], ⟨578, true, (15757/125000)⟩⟩, ⟨.polynomial 20, [36, 71, 11, 73, 33], ⟨579, true, (73187/500000)⟩⟩, ⟨.polynomial 22, [40, 54, 18, 80, 57], ⟨38, true, (121133/1000000)⟩⟩, ⟨.polynomial 71, [82, 5, 34, 21, 7, 75, 39], ⟨78, true, (11111/62500)⟩⟩]
def state75 : List Endpoint := [⟨78, true, (11111/62500)⟩, ⟨38, true, (121133/1000000)⟩, ⟨579, true, (73187/500000)⟩, ⟨578, true, (15757/125000)⟩, ⟨59, true, (27681/200000)⟩, ⟨345, true, (16263/125000)⟩, ⟨358, true, (26207/250000)⟩, ⟨69, true, (101399/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 32, [86, 43, 83, 77, 39, 75, 64], ⟨567, true, (18989/125000)⟩⟩, ⟨.polynomial 87, [16, 3, 12, 40, 85, 4, 61], ⟨157, true, (231249/1000000)⟩⟩, ⟨.polynomial 35, [3, 31, 58, 18, 20, 71, 62], ⟨137, true, (91669/500000)⟩⟩, ⟨.polynomial 75, [68, 12, 89], ⟨356, false, (18627/31250)⟩⟩, ⟨.polynomial 40, [90, 87, 3], ⟨57, true, (42239/125000)⟩⟩, ⟨.polynomial 76, [88, 12, 39], ⟨79, true, (71851/200000)⟩⟩, ⟨.polynomial 88, [6, 66, 74], ⟨79, false, (604833/1000000)⟩⟩, ⟨.polynomial 44, [83, 81, 9], ⟨359, true, (166187/500000)⟩⟩]
def state76 : List Endpoint := [⟨359, true, (166187/500000)⟩, ⟨79, false, (604833/1000000)⟩, ⟨79, true, (71851/200000)⟩, ⟨57, true, (42239/125000)⟩, ⟨356, false, (18627/31250)⟩, ⟨137, true, (91669/500000)⟩, ⟨157, true, (231249/1000000)⟩, ⟨567, true, (18989/125000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨359, true, (166187/500000)⟩, ⟨79, false, (604833/1000000)⟩, ⟨79, true, (71851/200000)⟩, ⟨57, true, (42239/125000)⟩, ⟨356, false, (18627/31250)⟩, ⟨137, true, (91669/500000)⟩, ⟨157, true, (231249/1000000)⟩, ⟨567, true, (18989/125000)⟩, ⟨78, true, (11111/62500)⟩, ⟨38, true, (121133/1000000)⟩, ⟨578, true, (15757/125000)⟩, ⟨59, true, (27681/200000)⟩, ⟨345, true, (16263/125000)⟩, ⟨69, true, (101399/1000000)⟩, ⟨36, true, (92371/500000)⟩, ⟨26, true, (47061/500000)⟩, ⟨189, true, (79153/200000)⟩, ⟨468, true, (331861/1000000)⟩, ⟨235, true, (173001/500000)⟩, ⟨45, true, (426521/1000000)⟩, ⟨89, true, (177113/250000)⟩, ⟨58, true, (177113/250000)⟩, ⟨35, true, (744191/1000000)⟩, ⟨37, true, (244247/1000000)⟩, ⟨367, true, (144341/1000000)⟩, ⟨237, true, (80001/500000)⟩, ⟨179, true, (41953/200000)⟩, ⟨568, false, (614473/1000000)⟩, ⟨678, true, (54301/500000)⟩, ⟨389, true, (60467/200000)⟩, ⟨378, true, (23267/200000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 17, 18, 19, 20, 21, 25, 28, 29, 30, 31, 32, 33, 37, 39, 43, 64, 65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 45, [7, 27, 28], ⟨578, false, (353959/1000000)⟩⟩, ⟨.polynomial 45, [8, 11, 29], ⟨568, true, (38657/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [40, 52, 15, 17, 24, 20, 2], ⟨356, true, (51209/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [39, 50, 6, 26, 39], ⟨37, false, (221447/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [39, 50, 59, 18, 12, 34, 44], ⟨678, true, (108613/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [40, 51, 60, 19, 7, 50, 31], ⟨679, true, (3299/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [41, 52, 61, 20, 26, 35, 22], ⟨689, true, (387789/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [41, 14, 60, 63, 28, 15], ⟨68, true, (165639/1000000)⟩⟩]
def state77 : List Endpoint := [⟨68, true, (165639/1000000)⟩, ⟨689, true, (387789/1000000)⟩, ⟨679, true, (3299/20000)⟩, ⟨678, true, (108613/1000000)⟩, ⟨37, false, (221447/500000)⟩, ⟨356, true, (51209/125000)⟩, ⟨568, true, (38657/100000)⟩, ⟨578, false, (353959/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [42, 15, 61, 64, 68, 26, 33], ⟨236, true, (152809/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 5,8, false⟩, [43, 16, 62, 65, 42, 8], ⟨568, false, (76807/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [43, 8, 2, 66, 21, 30], ⟨69, true, (25357/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [44, 9, 3, 67, 65, 52, 27], ⟨169, true, (125157/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [13, 6, 1, 65, 21, 42, 41], ⟨368, true, (146243/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [45, 6, 2, 5, 32, 57, 56], ⟨456, true, (240709/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [18, 21, 38, 61, 63, 58, 31], ⟨478, true, (130267/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [46, 55, 25, 21, 12, 61, 2], ⟨367, true, (72183/500000)⟩⟩]
def state78 : List Endpoint := [⟨367, true, (72183/500000)⟩, ⟨478, true, (130267/1000000)⟩, ⟨456, true, (240709/1000000)⟩, ⟨368, true, (146243/1000000)⟩, ⟨169, true, (125157/1000000)⟩, ⟨69, true, (25357/250000)⟩, ⟨568, false, (76807/125000)⟩, ⟨236, true, (152809/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨367, true, (72183/500000)⟩, ⟨478, true, (130267/1000000)⟩, ⟨456, true, (240709/1000000)⟩, ⟨169, true, (125157/1000000)⟩, ⟨69, true, (25357/250000)⟩, ⟨568, false, (76807/125000)⟩, ⟨236, true, (152809/1000000)⟩, ⟨679, true, (3299/20000)⟩, ⟨678, true, (108613/1000000)⟩, ⟨37, false, (221447/500000)⟩, ⟨57, true, (42239/125000)⟩, ⟨356, false, (18627/31250)⟩, ⟨137, true, (91669/500000)⟩, ⟨567, true, (18989/125000)⟩, ⟨78, true, (11111/62500)⟩, ⟨38, true, (121133/1000000)⟩, ⟨578, true, (15757/125000)⟩, ⟨345, true, (16263/125000)⟩, ⟨36, true, (92371/500000)⟩, ⟨35, true, (744191/1000000)⟩, ⟨378, true, (23267/200000)⟩, ⟨57, false, (497581963437/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 4, 5, 6, 7, 10, 11, 12, 19, 20, 21, 23, 24, 25, 26, 28, 30, 38, 46, 50, 51, 53, 55, 57, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [5, 8, 16, 13, 19, 18, 15], ⟨37, true, (48863/200000)⟩⟩, ⟨.polynomial 51, [36, 1], ⟨35, true, (93027/125000)⟩⟩, ⟨.polynomial 52, [37, 10], ⟨58, true, (708463/1000000)⟩⟩, ⟨.polynomial 53, [38, 11], ⟨89, true, (708463/1000000)⟩⟩, ⟨.polynomial 3, [43, 41, 6], ⟨45, true, (426709/1000000)⟩⟩, ⟨.polynomial 61, [40, 9, 12], ⟨79, true, (179689/500000)⟩⟩, ⟨.polynomial 63, [12, 39, 34], ⟨123, true, (338809/1000000)⟩⟩, ⟨.polynomial 64, [40, 39, 10], ⟨129, true, (311157/1000000)⟩⟩]
def state79 : List Endpoint := [⟨129, true, (311157/1000000)⟩, ⟨123, true, (338809/1000000)⟩, ⟨79, true, (179689/500000)⟩, ⟨45, true, (426709/1000000)⟩, ⟨89, true, (708463/1000000)⟩, ⟨58, true, (708463/1000000)⟩, ⟨35, true, (93027/125000)⟩, ⟨37, true, (48863/200000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 6, [6, 43, 7, 45, 29], ⟨36, true, (4619/25000)⟩⟩, ⟨.polynomial 7, [46, 23, 6, 44, 30], ⟨68, true, (165641/1000000)⟩⟩, ⟨.polynomial 9, [8, 41, 25, 27, 33], ⟨358, true, (104849/1000000)⟩⟩, ⟨.polynomial 20, [21, 38, 5, 40, 20], ⟨579, true, (73209/500000)⟩⟩, ⟨.polynomial 71, [47, 1, 20, 10, 2, 41, 23], ⟨78, true, (177811/1000000)⟩⟩, ⟨.polynomial 32, [50, 25, 48, 43, 23, 41, 35], ⟨567, true, (151927/1000000)⟩⟩, ⟨.polynomial 89, [5, 50, 42], ⟨13, true, (9269/25000)⟩⟩, ⟨.polynomial 90, [53, 2, 16], ⟨48, true, (200539/500000)⟩⟩]
def state80 : List Endpoint := [⟨48, true, (200539/500000)⟩, ⟨13, true, (9269/25000)⟩, ⟨567, true, (151927/1000000)⟩, ⟨78, true, (177811/1000000)⟩, ⟨579, true, (73209/500000)⟩, ⟨358, true, (104849/1000000)⟩, ⟨68, true, (165641/1000000)⟩, ⟨36, true, (4619/25000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 40, [53, 51, 2], ⟨57, true, (337927/1000000)⟩⟩, ⟨.polynomial 44, [46, 44, 5], ⟨359, true, (166209/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,8, false⟩, [39, 4, 53, 55, 15, 5], ⟨68, true, (10353/62500)⟩⟩]
def state81 : List Endpoint := [⟨68, true, (10353/62500)⟩, ⟨359, true, (166209/500000)⟩, ⟨57, true, (337927/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-93027/125000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-9269/25000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-200539/500000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-708463/1000000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-708463/1000000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-338809/1000000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-311157/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-166209/500000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-10353/62500),[])]
def factor11 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-337927/1000000),[])]
def factor16 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,7,4,5) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[9]), (1,[3, 8]), (-1,[0, 8])]
def factor26 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [((573291/1000000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2]),(-1,[4])]
def factor34 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-23267/200000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (93027/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((93027/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (9269/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((9269/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (200539/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((200539/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (708463/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((708463/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (708463/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((708463/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (338809/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((338809/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (311157/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((311157/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (166209/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((166209/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (10353/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((10353/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (337927/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((337927/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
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
  · have he := p.lower_support_cost
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,7,4,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (426709/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((426709/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨378, true, (23267/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((23267/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((62429/500000),(434531/1000000)), ((126609/1000000),(477637/1000000)), ((10089/15625),(174271/200000)), ((620949/1000000),(847723/1000000)), ((620949/1000000),(174271/200000)), ((77753/125000),(859401/1000000)), ((14493/100000),(105553/250000)), ((15593/50000),(609983/1000000)), ((160579/250000),(388117/500000)), ((972471/2000000),(132453/200000)), ((210329/250000),1), ((62429/500000),(393561/1000000)), ((104951/500000),(539237/1000000)), ((208313/250000),1)]

def box0 : Box := [((124391/1000000),(218523/500000)), ((63097/500000),(24023/50000)), ((25393/40000),(436903/500000)), ((525469/1000000),(17227/20000)), ((257153/500000),(436903/500000)), ((620279/1000000),(17227/20000)), ((28883/200000),(214561/500000)), ((3433/12500),(153147/250000)), ((56341/125000),(390403/500000)), ((972471/2000000),(679881/1000000)), ((202277/250000),1), ((124391/1000000),(89877/200000)), ((207513/1000000),(21763/40000)), ((416427/500000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(25393/40000)⟩, ⟨1,0,false,(218523/500000)⟩, ⟨2,3,true,(525469/1000000)⟩, ⟨3,11,false,(89877/200000)⟩, ⟨4,10,true,(202277/250000)⟩, ⟨4,13,true,(416427/500000)⟩, ⟨5,1,false,(24023/50000)⟩, ⟨6,12,true,(207513/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124391/1000000),(218523/500000)), ((63097/500000),(24023/50000)), ((25393/40000),(436903/500000)), ((564707/1000000),(17227/20000)), ((257153/500000),(436903/500000)), ((620279/1000000),(430211/500000)), ((18069/125000),(13273/31250)), ((38803/125000),(611789/1000000)), ((56341/125000),(390403/500000)), ((972471/2000000),(679881/1000000)), ((202277/250000),1), ((124391/1000000),(89877/200000)), ((207513/1000000),(135347/250000)), ((416427/500000),1)]
def cutGroup1 : List Cut := [⟨7,12,false,(135347/250000)⟩, ⟨8,5,false,(430211/500000)⟩, ⟨9,7,false,(611789/1000000)⟩, ⟨10,7,true,(290039/1000000)⟩, ⟨11,7,true,(38803/125000)⟩, ⟨12,3,true,(564707/1000000)⟩, ⟨13,6,true,(18069/125000)⟩, ⟨14,6,false,(13273/31250)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124391/1000000),(218523/500000)), ((63097/500000),(24023/50000)), ((25393/40000),(873647/1000000)), ((38697/62500),(860389/1000000)), ((257153/500000),(873647/1000000)), ((620279/1000000),(860389/1000000)), ((18069/125000),(13273/31250)), ((38803/125000),(611789/1000000)), ((59847/100000),(390403/500000)), ((972471/2000000),(337673/500000)), ((202277/250000),1), ((124391/1000000),(89877/200000)), ((207513/1000000),(135347/250000)), ((416427/500000),1)]
def cutGroup2 : List Cut := [⟨15,8,true,(59847/100000)⟩, ⟨16,3,true,(38697/62500)⟩, ⟨16,9,false,(337673/500000)⟩, ⟨17,3,false,(430211/500000)⟩, ⟨18,2,false,(873647/1000000)⟩, ⟨19,4,false,(873647/1000000)⟩, ⟨20,3,false,(860389/1000000)⟩, ⟨21,5,false,(860389/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((2489/20000),(54501/125000)), ((126369/1000000),(24023/50000)), ((643733/1000000),(873647/1000000)), ((38697/62500),(860389/1000000)), ((38697/62500),(873647/1000000)), ((77549/125000),(860389/1000000)), ((18069/125000),(13273/31250)), ((38803/125000),(611789/1000000)), ((59847/100000),(390403/500000)), ((972471/2000000),(334989/500000)), ((202277/250000),1), ((124391/1000000),(89877/200000)), ((207513/1000000),(135347/250000)), ((416427/500000),1)]
def cutGroup3 : List Cut := [⟨22,1,true,(126359/1000000)⟩, ⟨23,5,true,(77549/125000)⟩, ⟨24,4,true,(38697/62500)⟩, ⟨25,9,false,(334989/500000)⟩, ⟨26,0,true,(2489/20000)⟩, ⟨27,1,true,(126369/1000000)⟩, ⟨0,2,true,(643733/1000000)⟩, ⟨1,0,false,(54501/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((2489/20000),(54501/125000)), ((126369/1000000),(239931/500000)), ((643733/1000000),(27241/31250)), ((38697/62500),(849379/1000000)), ((38697/62500),(873647/1000000)), ((77549/125000),(860389/1000000)), ((18069/125000),(13273/31250)), ((38803/125000),(611789/1000000)), ((59847/100000),(390403/500000)), ((972471/2000000),(334989/500000)), ((404563/500000),1), ((124451/1000000),(78863/200000)), ((207929/1000000),(135347/250000)), ((832881/1000000),1)]
def cutGroup4 : List Cut := [⟨3,11,false,(78863/200000)⟩, ⟨4,10,true,(404563/500000)⟩, ⟨4,13,true,(832881/1000000)⟩, ⟨28,3,false,(849379/1000000)⟩, ⟨29,11,true,(124451/1000000)⟩, ⟨5,1,false,(239931/500000)⟩, ⟨6,12,true,(207929/1000000)⟩, ⟨30,2,false,(27241/31250)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((2489/20000),(54501/125000)), ((126369/1000000),(239931/500000)), ((643733/1000000),(27241/31250)), ((38697/62500),(849379/1000000)), ((38697/62500),(873647/1000000)), ((77549/125000),(430151/500000)), ((144727/1000000),(84871/200000)), ((62107/200000),(152739/250000)), ((59847/100000),(776831/1000000)), ((972471/2000000),(334989/500000)), ((404563/500000),1), ((124451/1000000),(78863/200000)), ((207929/1000000),(541229/1000000)), ((832881/1000000),1)]
def cutGroup5 : List Cut := [⟨7,12,false,(541229/1000000)⟩, ⟨8,5,false,(430151/500000)⟩, ⟨9,7,false,(152739/250000)⟩, ⟨11,7,true,(62107/200000)⟩, ⟨13,6,true,(144727/1000000)⟩, ⟨14,6,false,(84871/200000)⟩, ⟨31,8,false,(780009/1000000)⟩, ⟨32,8,false,(776831/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((62387/500000),(54501/125000)), ((126369/1000000),(239931/500000)), ((643733/1000000),(174331/200000)), ((310191/500000),(849379/1000000)), ((38697/62500),(174331/200000)), ((77549/125000),(430151/500000)), ((144727/1000000),(84871/200000)), ((62107/200000),(152739/250000)), ((641799/1000000),(776831/1000000)), ((972471/2000000),(10377/15625)), ((404563/500000),1), ((62387/500000),(78863/200000)), ((207929/1000000),(541229/1000000)), ((832881/1000000),1)]
def cutGroup6 : List Cut := [⟨15,8,true,(641799/1000000)⟩, ⟨16,3,true,(310191/500000)⟩, ⟨16,9,false,(10377/15625)⟩, ⟨33,4,false,(27241/31250)⟩, ⟨34,0,true,(62387/500000)⟩, ⟨35,11,true,(62387/500000)⟩, ⟨18,2,false,(174331/200000)⟩, ⟨19,4,false,(174331/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((15601/125000),(434531/1000000)), ((7907/62500),(239931/500000)), ((10089/15625),(174331/200000)), ((310191/500000),(849379/1000000)), ((310191/500000),(174331/200000)), ((62181/100000),(429941/500000)), ((144727/1000000),(84871/200000)), ((62107/200000),(152739/250000)), ((641799/1000000),(776831/1000000)), ((972471/2000000),(10377/15625)), ((404563/500000),1), ((62387/500000),(393561/1000000)), ((207929/1000000),(541229/1000000)), ((832881/1000000),1)]
def cutGroup7 : List Cut := [⟨21,5,false,(429941/500000)⟩, ⟨22,1,true,(7907/62500)⟩, ⟨23,5,true,(62181/100000)⟩, ⟨24,4,true,(310191/500000)⟩, ⟨26,0,true,(15601/125000)⟩, ⟨0,2,true,(10089/15625)⟩, ⟨1,0,false,(434531/1000000)⟩, ⟨3,11,false,(393561/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((15601/125000),(434531/1000000)), ((7907/62500),(477637/1000000)), ((10089/15625),(174271/200000)), ((310191/500000),(847723/1000000)), ((310191/500000),(174331/200000)), ((62181/100000),(429941/500000)), ((144727/1000000),(84871/200000)), ((62107/200000),(152739/250000)), ((641799/1000000),(776831/1000000)), ((972471/2000000),(10377/15625)), ((809473/1000000),1), ((15601/125000),(393561/1000000)), ((104951/500000),(539237/1000000)), ((208313/250000),1)]
def cutGroup8 : List Cut := [⟨4,10,true,(809473/1000000)⟩, ⟨4,13,true,(208313/250000)⟩, ⟨28,3,false,(847723/1000000)⟩, ⟨29,11,true,(15601/125000)⟩, ⟨5,1,false,(477637/1000000)⟩, ⟨6,12,true,(104951/500000)⟩, ⟨30,2,false,(174271/200000)⟩, ⟨7,12,false,(539237/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((15601/125000),(434531/1000000)), ((7907/62500),(477637/1000000)), ((10089/15625),(174271/200000)), ((310191/500000),(847723/1000000)), ((310191/500000),(174331/200000)), ((62181/100000),(171893/200000)), ((14493/100000),(105553/250000)), ((15593/50000),(609983/1000000)), ((641799/1000000),(388117/500000)), ((972471/2000000),(663173/1000000)), ((204639/250000),1), ((15601/125000),(393561/1000000)), ((104951/500000),(539237/1000000)), ((208313/250000),1)]
def cutGroup9 : List Cut := [⟨8,5,false,(171893/200000)⟩, ⟨9,7,false,(609983/1000000)⟩, ⟨36,10,true,(204639/250000)⟩, ⟨11,7,true,(15593/50000)⟩, ⟨13,6,true,(14493/100000)⟩, ⟨14,6,false,(105553/250000)⟩, ⟨32,8,false,(388117/500000)⟩, ⟨32,9,false,(663173/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((62429/500000),(434531/1000000)), ((7907/62500),(477637/1000000)), ((10089/15625),(174271/200000)), ((620949/1000000),(847723/1000000)), ((310191/500000),(174271/200000)), ((62181/100000),(859401/1000000)), ((14493/100000),(105553/250000)), ((15593/50000),(609983/1000000)), ((160579/250000),(388117/500000)), ((972471/2000000),(132453/200000)), ((210329/250000),1), ((62429/500000),(393561/1000000)), ((104951/500000),(539237/1000000)), ((208313/250000),1)]
def cutGroup10 : List Cut := [⟨32,10,true,(210329/250000)⟩, ⟨15,8,true,(160579/250000)⟩, ⟨16,3,true,(620949/1000000)⟩, ⟨16,9,false,(132453/200000)⟩, ⟨33,4,false,(174271/200000)⟩, ⟨34,0,true,(62429/500000)⟩, ⟨35,11,true,(62429/500000)⟩, ⟨21,5,false,(859401/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨22,1,true,(126609/1000000)⟩, ⟨23,5,true,(77753/125000)⟩, ⟨24,4,true,(620949/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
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
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  exact coordinate_bounds p hbox hs hstate81


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-78122900657/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-93845432387/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-66651139439/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-21786255291/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-669356711619/2000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-106550712737/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-4745400519/80000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-24105895527/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-208388750699/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((39804220767/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1943361553/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-1486250413/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-103234371891/500000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((2458831069/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((4711978887/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb17 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: tb15
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht15 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    change sarea (W 2) (W 5) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,5,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,5,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (0,2,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((324359838129/500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (2,5,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    apply Bracket.fact_intro (0,4,7) false
    change sarea (W 0) (W 4) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 0 4 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (0,4,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (0,4,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (0,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((567094789641/1000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (0,4,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨789, false, (69685018653/400000000000)⟩, ⟨189, false, (323033151171/500000000000)⟩, ⟨179, false, (733240011517/2000000000000)⟩, ⟨158, false, (81118407993/100000000000)⟩, ⟨157, false, (868594696837/2000000000000)⟩, ⟨478, false, (12927862233/50000000000)⟩, ⟨457, false, (382978489661/2000000000000)⟩, ⟨145, false, (3031301653/8000000000)⟩, ⟨389, false, (262907761217/500000000000)⟩, ⟨378, false, (11798668737/50000000000)⟩, ⟨139, false, (41548102073/62500000000)⟩, ⟨135, false, (174271/200000)⟩, ⟨349, false, (361868298531/500000000000)⟩, ⟨134, false, (13310321283/15625000000)⟩, ⟨345, false, (375282601081/1000000000000)⟩, ⟨289, false, (431495601303/500000000000)⟩, ⟨129, false, (663220127/1250000000)⟩, ⟨125, false, (407999321459/500000000000)⟩, ⟨249, false, (821670294943/1000000000000)⟩, ⟨124, false, (428961230049/500000000000)⟩, ⟨123, false, (320017728573/500000000000)⟩, ⟨235, false, (372373/500000)⟩, ⟨89, false, (437571/500000)⟩, ⟨18, false, (734543/1000000)⟩, ⟨58, false, (437571/500000)⟩, ⟨57, false, (909835955961/2000000000000)⟩, ⟨48, false, (144573/200000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨45, false, (567094789641/1000000000000)⟩, ⟨39, false, (207471852689/250000000000)⟩, ⟨13, false, (128009543153/200000000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨34, false, (19864197879/25000000000)⟩, ⟨29, false, (630505137/1250000000)⟩, ⟨25, false, (324359838129/500000000000)⟩, ⟨24, false, (78985848413/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (1943361553/20000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (14820985697/125000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (453694776927/2000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨345, true, (25729/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (669356711619/2000000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (2713127151/6250000000)⟩, ⟨249, true, (5905633617/15625000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (116423590857/1000000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (95742765881/1000000000000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (251903870051/2000000000000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (7,8,9) true (69685018653/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 true
              [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12])] ((69685018653/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,8,9) true (323033151171/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((323033151171/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,7,9) true (733240011517/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((733240011517/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (81118407993/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((81118407993/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,7) true (868594696837/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 true
              [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8])] ((868594696837/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,8) true (12927862233/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((12927862233/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (382978489661/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((382978489661/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (3031301653/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((3031301653/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (262907761217/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((262907761217/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (11798668737/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((11798668737/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (41548102073/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((41548102073/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (174271/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((174271/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (361868298531/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((361868298531/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (13310321283/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((13310321283/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (375282601081/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((375282601081/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (431495601303/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((431495601303/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (663220127/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((663220127/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (407999321459/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((407999321459/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (821670294943/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((821670294943/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (428961230049/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((428961230049/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (320017728573/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((320017728573/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (372373/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((372373/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (437571/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((437571/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (734543/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((734543/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (437571/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((437571/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,7) false (909835955961/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 false
              [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8])] ((909835955961/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (144573/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((144573/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (734543/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((734543/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (567094789641/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((567094789641/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (207471852689/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((207471852689/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (128009543153/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((128009543153/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (174271/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((174271/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (19864197879/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((19864197879/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (630505137/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((630505137/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (324359838129/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((324359838129/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (78985848413/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((78985848413/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (1943361553/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1943361553/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (14820985697/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-14820985697/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,7) false (453694776927/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 true
              [(-1,[2, 9]), (-1,[5, 8]), (1,[2, 5])] ((-453694776927/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (624428403453/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-624428403453/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (4968698347/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-4968698347/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (25729/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-25729/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (669356711619/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-669356711619/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (2713127151/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-2713127151/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (5905633617/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-5905633617/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,1) true (116423590857/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-116423590857/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (95742765881/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-95742765881/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (78122900657/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-78122900657/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (251903870051/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-251903870051/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(1,[237, 157]), (-1,[257, 137]), (-1,[127, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(-1,[137, 789]), (1,[378, 179]), (-1,[379, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (1,[469, 13]), (-1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(-1,[67, 139]), (1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(-1,[45]), (1,[57]), (-1,[47]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (4,5,9,7,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨0,5,1,6,7⟩
def clause : Clause := [[(-1,[15, 67]), (-1,[56, 17]), (1,[57, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (1,[35, 279]), (-1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 7 9 4 5 6 8
def clause : Clause := [[(-1,[456, 789]), (1,[568, 479]), (-1,[468, 579]), (-1,[458, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [[(-1,[45]), (1,[58]), (-1,[48]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(-1,[16]), (-1,[67]), (1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.supportPent (5,9,1,6,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [[(-1,[46, 568]), (-1,[56, 468]), (1,[68, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 6 9 0 2 3 8
def clause : Clause := [[(-1,[23, 689]), (-1,[238, 69]), (-1,[38, 269]), (1,[28, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(1,[35, 457]), (-1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,3,4,5)
def clause : Clause := [[(-1,[34]), (-1,[45]), (1,[35]), (1,[345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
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
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,7,8) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,6,3) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C86.terms (by
      have h := p.upper_area.2
      norm_num [C86.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [91, 84, 67], ⟨24, true, (311951/1000000)⟩⟩, ⟨.polynomial 1, [89, 85, 58], ⟨34, true, (498491/1000000)⟩⟩, ⟨.polynomial 2, [33, 83, 56], ⟨37, false, (99871/200000)⟩⟩, ⟨.polynomial 3, [88, 85, 50], ⟨45, true, (304567/1000000)⟩⟩, ⟨.polynomial 4, [89, 79, 46], ⟨49, true, (8849/31250)⟩⟩, ⟨.polynomial 5, [98, 78, 95, 92, 34], ⟨28, true, (109959/1000000)⟩⟩, ⟨.polynomial 6, [5, 88, 98, 91, 34], ⟨26, true, (6057/62500)⟩⟩, ⟨.polynomial 7, [96, 83, 95, 89, 32], ⟨36, true, (205759/1000000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (205759/1000000)⟩, ⟨26, true, (6057/62500)⟩, ⟨28, true, (109959/1000000)⟩, ⟨49, true, (8849/31250)⟩, ⟨45, true, (304567/1000000)⟩, ⟨37, false, (99871/200000)⟩, ⟨34, true, (498491/1000000)⟩, ⟨24, true, (311951/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [101, 61, 97, 79, 29], ⟨38, true, (24569/250000)⟩⟩, ⟨.polynomial 9, [98, 65, 0, 68, 41], ⟨358, true, (4857/50000)⟩⟩, ⟨.polynomial 10, [69, 60, 68, 64, 21], ⟨347, true, (4989/50000)⟩⟩, ⟨.polynomial 11, [97, 78, 95, 80, 46], ⟨147, true, (35801/250000)⟩⟩, ⟨.polynomial 12, [101, 52, 95, 64, 23], ⟨59, true, (27837/250000)⟩⟩, ⟨.polynomial 13, [94, 3, 93, 67, 44], ⟨578, true, (52587/500000)⟩⟩, ⟨.polynomial 14, [94, 59, 1, 60, 42], ⟨589, true, (16509/125000)⟩⟩, ⟨.polynomial 15, [85, 55, 80, 60, 22], ⟨259, true, (87511/500000)⟩⟩]
def state1 : List Endpoint := [⟨259, true, (87511/500000)⟩, ⟨589, true, (16509/125000)⟩, ⟨578, true, (52587/500000)⟩, ⟨59, true, (27837/250000)⟩, ⟨147, true, (35801/250000)⟩, ⟨347, true, (4989/50000)⟩, ⟨358, true, (4857/50000)⟩, ⟨38, true, (24569/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [85, 67, 79, 74, 36], ⟨146, true, (11943/62500)⟩⟩, ⟨.polynomial 17, [89, 57, 78, 72, 34], ⟨139, true, (245297/1000000)⟩⟩, ⟨.polynomial 18, [102, 82, 99, 85, 24], ⟨27, true, (45167/250000)⟩⟩, ⟨.polynomial 19, [100, 68, 93, 73, 16], ⟨579, true, (51961/500000)⟩⟩, ⟨.polynomial 20, [98, 56, 94, 58, 22], ⟨78, true, (141547/1000000)⟩⟩, ⟨.polynomial 21, [85, 71, 83, 75, 25], ⟨237, true, (30061/250000)⟩⟩, ⟨.polynomial 22, [72, 58, 71, 60, 31], ⟨179, true, (25211/200000)⟩⟩, ⟨.polynomial 23, [17, 71, 96, 94, 38], ⟨38, true, (110337/1000000)⟩⟩]
def state2 : List Endpoint := [⟨38, true, (110337/1000000)⟩, ⟨179, true, (25211/200000)⟩, ⟨237, true, (30061/250000)⟩, ⟨78, true, (141547/1000000)⟩, ⟨579, true, (51961/500000)⟩, ⟨27, true, (45167/250000)⟩, ⟨139, true, (245297/1000000)⟩, ⟨146, true, (11943/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [0, 70, 104, 80, 50], ⟨358, true, (103481/1000000)⟩⟩, ⟨.polynomial 25, [102, 10, 98, 65, 26], ⟨59, true, (118911/1000000)⟩⟩, ⟨.polynomial 26, [98, 111, 77, 25, 89, 24, 53], ⟨236, true, (137933/1000000)⟩⟩, ⟨.polynomial 27, [82, 87, 67, 0, 79, 90, 37], ⟨256, true, (36421/250000)⟩⟩, ⟨.polynomial 28, [24, 79, 110, 86, 113, 83, 58], ⟨456, true, (225229/1000000)⟩⟩, ⟨.polynomial 29, [114, 11, 104, 87, 24, 80, 59], ⟨469, true, (167031/1000000)⟩⟩, ⟨.polynomial 30, [112, 80, 106, 85, 111, 81, 60], ⟨567, true, (16423/100000)⟩⟩, ⟨.polynomial 31, [107, 13, 105, 82, 106, 81, 61], ⟨679, true, (54571/500000)⟩⟩]
def state3 : List Endpoint := [⟨679, true, (54571/500000)⟩, ⟨567, true, (16423/100000)⟩, ⟨469, true, (167031/1000000)⟩, ⟨456, true, (225229/1000000)⟩, ⟨256, true, (36421/250000)⟩, ⟨236, true, (137933/1000000)⟩, ⟨59, true, (118911/1000000)⟩, ⟨358, true, (103481/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨679, true, (54571/500000)⟩, ⟨567, true, (16423/100000)⟩, ⟨469, true, (167031/1000000)⟩, ⟨456, true, (225229/1000000)⟩, ⟨256, true, (36421/250000)⟩, ⟨236, true, (137933/1000000)⟩, ⟨59, true, (118911/1000000)⟩, ⟨358, true, (103481/1000000)⟩, ⟨38, true, (110337/1000000)⟩, ⟨179, true, (25211/200000)⟩, ⟨237, true, (30061/250000)⟩, ⟨78, true, (141547/1000000)⟩, ⟨579, true, (51961/500000)⟩, ⟨27, true, (45167/250000)⟩, ⟨139, true, (245297/1000000)⟩, ⟨146, true, (11943/62500)⟩, ⟨259, true, (87511/500000)⟩, ⟨578, true, (52587/500000)⟩, ⟨147, true, (35801/250000)⟩, ⟨347, true, (4989/50000)⟩, ⟨36, true, (205759/1000000)⟩, ⟨26, true, (6057/62500)⟩, ⟨789, false, (69685018653/400000000000)⟩, ⟨158, false, (81118407993/100000000000)⟩, ⟨478, false, (12927862233/50000000000)⟩, ⟨457, false, (382978489661/2000000000000)⟩, ⟨389, false, (262907761217/500000000000)⟩, ⟨135, false, (174271/200000)⟩, ⟨349, false, (361868298531/500000000000)⟩, ⟨134, false, (13310321283/15625000000)⟩, ⟨345, false, (375282601081/1000000000000)⟩, ⟨289, false, (431495601303/500000000000)⟩, ⟨129, false, (663220127/1250000000)⟩, ⟨249, false, (821670294943/1000000000000)⟩, ⟨124, false, (428961230049/500000000000)⟩, ⟨123, false, (320017728573/500000000000)⟩, ⟨89, false, (437571/500000)⟩, ⟨18, false, (734543/1000000)⟩, ⟨58, false, (437571/500000)⟩, ⟨57, false, (909835955961/2000000000000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨39, false, (207471852689/250000000000)⟩, ⟨13, false, (128009543153/200000000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨34, false, (19864197879/25000000000)⟩, ⟨29, false, (630505137/1250000000)⟩, ⟨25, false, (324359838129/500000000000)⟩, ⟨24, false, (78985848413/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (453694776927/2000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨345, true, (25729/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (669356711619/2000000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (5905633617/15625000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 24, 25, 32, 35, 37, 38, 40, 43, 44, 45, 46, 47, 48, 50, 51, 52, 54, 55, 56, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 80, 81, 82, 83, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 103, 104, 105, 107, 108, 109, 111, 112, 114, 116, 117, 120, 125] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [74, 60, 55, 76, 73, 61, 29], ⟨267, true, (28727/250000)⟩⟩, ⟨.polynomial 33, [9, 52, 59, 82, 78, 62, 42], ⟨168, true, (60701/500000)⟩⟩, ⟨.polynomial 34, [15, 86, 75], ⟨24, true, (91667/250000)⟩⟩, ⟨.polynomial 35, [24, 86, 7], ⟨25, true, (83899/250000)⟩⟩, ⟨.polynomial 36, [90, 88, 23], ⟨34, true, (505271/1000000)⟩⟩, ⟨.polynomial 37, [90, 88, 8], ⟨45, true, (411229/1000000)⟩⟩, ⟨.polynomial 38, [90, 45, 31], ⟨45, false, (8647/15625)⟩⟩, ⟨.polynomial 39, [92, 88, 22], ⟨14, true, (5892/15625)⟩⟩]
def state4 : List Endpoint := [⟨14, true, (5892/15625)⟩, ⟨45, false, (8647/15625)⟩, ⟨45, true, (411229/1000000)⟩, ⟨34, true, (505271/1000000)⟩, ⟨25, true, (83899/250000)⟩, ⟨24, true, (91667/250000)⟩, ⟨168, true, (60701/500000)⟩, ⟨267, true, (28727/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [93, 86, 10], ⟨49, true, (353031/1000000)⟩⟩, ⟨.polynomial 41, [93, 20, 62], ⟨48, true, (327547/1000000)⟩⟩, ⟨.polynomial 42, [93, 89, 11], ⟨57, true, (35023/100000)⟩⟩, ⟨.polynomial 43, [90, 89, 11], ⟨79, true, (147571/500000)⟩⟩, ⟨.polynomial 44, [22, 83, 74], ⟨235, true, (76561/250000)⟩⟩, ⟨.polynomial 45, [18, 83, 74], ⟨123, true, (323933/1000000)⟩⟩, ⟨.polynomial 46, [48, 87, 32], ⟨127, false, (621719/1000000)⟩⟩, ⟨.polynomial 47, [88, 14, 70], ⟨246, true, (75227/250000)⟩⟩]
def state5 : List Endpoint := [⟨246, true, (75227/250000)⟩, ⟨127, false, (621719/1000000)⟩, ⟨123, true, (323933/1000000)⟩, ⟨235, true, (76561/250000)⟩, ⟨79, true, (147571/500000)⟩, ⟨57, true, (35023/100000)⟩, ⟨48, true, (327547/1000000)⟩, ⟨49, true, (353031/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [78, 75, 28], ⟨359, true, (144961/500000)⟩⟩, ⟨.polynomial 49, [18, 34, 66], ⟨568, true, (90601/250000)⟩⟩, ⟨.polynomial 50, [68, 27, 66], ⟨189, true, (62411/200000)⟩⟩, ⟨.polynomial 51, [11, 12], ⟨15, true, (21637/125000)⟩⟩, ⟨.polynomial 52, [6, 5], ⟨237, true, (25413/200000)⟩⟩, ⟨.polynomial 53, [90, 53], ⟨279, true, (80549/500000)⟩⟩, ⟨.polynomial 54, [5, 48], ⟨589, true, (140903/1000000)⟩⟩, ⟨.polynomial 55, [48, 47], ⟨458, false, (256257/1000000)⟩⟩]
def state6 : List Endpoint := [⟨458, false, (256257/1000000)⟩, ⟨589, true, (140903/1000000)⟩, ⟨279, true, (80549/500000)⟩, ⟨237, true, (25413/200000)⟩, ⟨15, true, (21637/125000)⟩, ⟨189, true, (62411/200000)⟩, ⟨568, true, (90601/250000)⟩, ⟨359, true, (144961/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [71, 97, 108, 37, 32, 99, 88], ⟨378, true, (95551/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [72, 98, 109, 38, 16, 97], ⟨479, true, (53793/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [72, 30, 109, 47, 106, 94, 78], ⟨169, true, (7479/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [72, 94, 105, 48, 113, 6, 86], ⟨367, true, (139749/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [71, 90, 17, 114, 71], ⟨37, false, (137/320)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [72, 91, 18, 115, 37, 67], ⟨78, false, (192819/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, false⟩, [73, 92, 19, 116, 25, 96], ⟨347, true, (100063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [74, 93, 20, 117, 11, 94], ⟨157, true, (53891/200000)⟩⟩]
def state7 : List Endpoint := [⟨157, true, (53891/200000)⟩, ⟨347, true, (100063/1000000)⟩, ⟨78, false, (192819/500000)⟩, ⟨37, false, (137/320)⟩, ⟨367, true, (139749/1000000)⟩, ⟨169, true, (7479/62500)⟩, ⟨479, true, (53793/500000)⟩, ⟨378, true, (95551/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [75, 94, 21, 118, 114, 39], ⟨578, true, (115663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [76, 95, 22, 119, 113, 47, 85], ⟨179, true, (154213/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [76, 95, 115, 54, 45, 9, 84], ⟨678, true, (12553/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [77, 96, 116, 55, 23, 94, 1], ⟨679, true, (142049/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [78, 97, 117, 56, 113, 94, 17], ⟨689, true, (174963/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [30, 40, 120, 122, 34, 33], ⟨26, true, (23603/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [31, 41, 121, 123, 28, 120], ⟨68, true, (17167/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,4, true⟩, [32, 42, 122, 124, 83, 69], ⟨346, false, (590581/1000000)⟩⟩]
def state8 : List Endpoint := [⟨346, false, (590581/1000000)⟩, ⟨68, true, (17167/100000)⟩, ⟨26, true, (23603/200000)⟩, ⟨689, true, (174963/500000)⟩, ⟨679, true, (142049/1000000)⟩, ⟨678, true, (12553/125000)⟩, ⟨179, true, (154213/1000000)⟩, ⟨578, true, (115663/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨346, false, (590581/1000000)⟩, ⟨68, true, (17167/100000)⟩, ⟨26, true, (23603/200000)⟩, ⟨689, true, (174963/500000)⟩, ⟨679, true, (142049/1000000)⟩, ⟨678, true, (12553/125000)⟩, ⟨578, true, (115663/1000000)⟩, ⟨157, true, (53891/200000)⟩, ⟨347, true, (100063/1000000)⟩, ⟨78, false, (192819/500000)⟩, ⟨37, false, (137/320)⟩, ⟨367, true, (139749/1000000)⟩, ⟨169, true, (7479/62500)⟩, ⟨479, true, (53793/500000)⟩, ⟨458, false, (256257/1000000)⟩, ⟨589, true, (140903/1000000)⟩, ⟨279, true, (80549/500000)⟩, ⟨15, true, (21637/125000)⟩, ⟨189, true, (62411/200000)⟩, ⟨568, true, (90601/250000)⟩, ⟨359, true, (144961/500000)⟩, ⟨246, true, (75227/250000)⟩, ⟨123, true, (323933/1000000)⟩, ⟨235, true, (76561/250000)⟩, ⟨57, true, (35023/100000)⟩, ⟨45, false, (8647/15625)⟩, ⟨45, true, (411229/1000000)⟩, ⟨24, true, (91667/250000)⟩, ⟨168, true, (60701/500000)⟩, ⟨567, true, (16423/100000)⟩, ⟨456, true, (225229/1000000)⟩, ⟨256, true, (36421/250000)⟩, ⟨59, true, (118911/1000000)⟩, ⟨38, true, (110337/1000000)⟩, ⟨78, true, (141547/1000000)⟩, ⟨146, true, (11943/62500)⟩, ⟨259, true, (87511/500000)⟩, ⟨789, false, (69685018653/400000000000)⟩, ⟨158, false, (81118407993/100000000000)⟩, ⟨457, false, (382978489661/2000000000000)⟩, ⟨135, false, (174271/200000)⟩, ⟨349, false, (361868298531/500000000000)⟩, ⟨134, false, (13310321283/15625000000)⟩, ⟨289, false, (431495601303/500000000000)⟩, ⟨249, false, (821670294943/1000000000000)⟩, ⟨123, false, (320017728573/500000000000)⟩, ⟨89, false, (437571/500000)⟩, ⟨18, false, (734543/1000000)⟩, ⟨58, false, (437571/500000)⟩, ⟨57, false, (909835955961/2000000000000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨39, false, (207471852689/250000000000)⟩, ⟨13, false, (128009543153/200000000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨34, false, (19864197879/25000000000)⟩, ⟨29, false, (630505137/1250000000)⟩, ⟨25, false, (324359838129/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (453694776927/2000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨345, true, (25729/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 29, 33, 34, 37, 38, 41, 43, 44, 46, 48, 51, 55, 56, 62, 63, 65, 67, 68, 69, 71, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 110, 111, 113, 115, 117, 119, 120, 121, 123, 124, 125, 126, 127] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [25, 30, 82, 84, 53, 72], ⟨356, false, (891/1600)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [26, 31, 83, 85, 49, 64], ⟨568, false, (565379/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 4,5, true⟩, [51, 31, 81, 84, 27, 41], ⟨456, false, (183143/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 8,9, true⟩, [52, 32, 82, 85, 49, 18, 40], ⟨689, false, (524137/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [52, 23, 5, 86, 36, 82], ⟨69, true, (24269/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [53, 11, 39, 29, 85, 64, 23], ⟨179, true, (36133/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [53, 34, 7, 87, 92, 28, 83], ⟨236, true, (146971/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [52, 74, 81, 0, 43, 27, 66], ⟨569, true, (133531/1000000)⟩⟩]
def state9 : List Endpoint := [⟨569, true, (133531/1000000)⟩, ⟨236, true, (146971/1000000)⟩, ⟨179, true, (36133/200000)⟩, ⟨69, true, (24269/250000)⟩, ⟨689, false, (524137/1000000)⟩, ⟨456, false, (183143/500000)⟩, ⟨568, false, (565379/1000000)⟩, ⟨356, false, (891/1600)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [52, 21, 24, 84, 85, 78, 72], ⟨378, true, (28513/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 5,9, false⟩, [9, 70, 20, 17, 29, 71, 1], ⟨579, true, (32719/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [51, 23, 75, 18, 3, 31, 83], ⟨267, true, (127739/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 24, 76, 19, 78, 46, 23], ⟨167, true, (10929/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [11, 41, 23, 80, 82, 75, 72], ⟨478, true, (62031/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [51, 71, 19, 20, 36, 35, 90], ⟨237, true, (1203/8000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, false⟩, [10, 71, 18, 19, 15, 92], ⟨78, true, (163429/1000000)⟩⟩, ⟨.polynomial 56, [94, 20], ⟨58, true, (350137/500000)⟩⟩]
def state10 : List Endpoint := [⟨58, true, (350137/500000)⟩, ⟨78, true, (163429/1000000)⟩, ⟨237, true, (1203/8000)⟩, ⟨478, true, (62031/500000)⟩, ⟨167, true, (10929/100000)⟩, ⟨267, true, (127739/1000000)⟩, ⟨579, true, (32719/250000)⟩, ⟨378, true, (28513/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [95, 21], ⟨89, true, (350137/500000)⟩⟩, ⟨.polynomial 58, [78, 5], ⟨124, true, (35457/50000)⟩⟩, ⟨.polynomial 59, [20, 100, 49], ⟨25, true, (356699/1000000)⟩⟩, ⟨.polynomial 1, [104, 102, 27], ⟨34, true, (252777/500000)⟩⟩, ⟨.polynomial 2, [105, 44, 88], ⟨35, true, (755721/1000000)⟩⟩, ⟨.polynomial 60, [104, 6, 8], ⟨48, true, (380491/1000000)⟩⟩, ⟨.polynomial 61, [103, 101, 10], ⟨17, true, (29529/100000)⟩⟩, ⟨.polynomial 62, [102, 18, 27], ⟨79, true, (2657/8000)⟩⟩]
def state11 : List Endpoint := [⟨79, true, (2657/8000)⟩, ⟨17, true, (29529/100000)⟩, ⟨48, true, (380491/1000000)⟩, ⟨35, true, (755721/1000000)⟩, ⟨34, true, (252777/500000)⟩, ⟨25, true, (356699/1000000)⟩, ⟨124, true, (35457/50000)⟩, ⟨89, true, (350137/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [10, 99, 92], ⟨235, true, (2691/8000)⟩⟩, ⟨.polynomial 64, [18, 99, 92], ⟨123, true, (332971/1000000)⟩⟩, ⟨.polynomial 65, [102, 15, 87], ⟨246, true, (313739/1000000)⟩⟩, ⟨.polynomial 66, [101, 100, 39], ⟨129, true, (4776/15625)⟩⟩, ⟨.polynomial 67, [96, 93, 18], ⟨359, true, (79219/250000)⟩⟩, ⟨.polynomial 68, [20, 94, 86], ⟨389, true, (75013/250000)⟩⟩, ⟨.polynomial 69, [91, 17, 35], ⟨468, true, (158743/500000)⟩⟩, ⟨.polynomial 70, [89, 25, 88], ⟨189, true, (73333/200000)⟩⟩]
def state12 : List Endpoint := [⟨189, true, (73333/200000)⟩, ⟨468, true, (158743/500000)⟩, ⟨389, true, (75013/250000)⟩, ⟨359, true, (79219/250000)⟩, ⟨129, true, (4776/15625)⟩, ⟨246, true, (313739/1000000)⟩, ⟨123, true, (332971/1000000)⟩, ⟨235, true, (2691/8000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨189, true, (73333/200000)⟩, ⟨468, true, (158743/500000)⟩, ⟨389, true, (75013/250000)⟩, ⟨359, true, (79219/250000)⟩, ⟨129, true, (4776/15625)⟩, ⟨246, true, (313739/1000000)⟩, ⟨123, true, (332971/1000000)⟩, ⟨235, true, (2691/8000)⟩, ⟨79, true, (2657/8000)⟩, ⟨17, true, (29529/100000)⟩, ⟨48, true, (380491/1000000)⟩, ⟨35, true, (755721/1000000)⟩, ⟨34, true, (252777/500000)⟩, ⟨25, true, (356699/1000000)⟩, ⟨124, true, (35457/50000)⟩, ⟨89, true, (350137/500000)⟩, ⟨58, true, (350137/500000)⟩, ⟨78, true, (163429/1000000)⟩, ⟨237, true, (1203/8000)⟩, ⟨478, true, (62031/500000)⟩, ⟨167, true, (10929/100000)⟩, ⟨378, true, (28513/250000)⟩, ⟨569, true, (133531/1000000)⟩, ⟨179, true, (36133/200000)⟩, ⟨456, false, (183143/500000)⟩, ⟨568, false, (565379/1000000)⟩, ⟨356, false, (891/1600)⟩, ⟨689, true, (174963/500000)⟩, ⟨679, true, (142049/1000000)⟩, ⟨678, true, (12553/125000)⟩, ⟨78, false, (192819/500000)⟩, ⟨37, false, (137/320)⟩, ⟨169, true, (7479/62500)⟩, ⟨458, false, (256257/1000000)⟩, ⟨15, true, (21637/125000)⟩, ⟨57, true, (35023/100000)⟩, ⟨45, false, (8647/15625)⟩, ⟨45, true, (411229/1000000)⟩, ⟨24, true, (91667/250000)⟩, ⟨38, true, (110337/1000000)⟩, ⟨158, false, (81118407993/100000000000)⟩, ⟨457, false, (382978489661/2000000000000)⟩, ⟨135, false, (174271/200000)⟩, ⟨349, false, (361868298531/500000000000)⟩, ⟨134, false, (13310321283/15625000000)⟩, ⟨289, false, (431495601303/500000000000)⟩, ⟨249, false, (821670294943/1000000000000)⟩, ⟨123, false, (320017728573/500000000000)⟩, ⟨89, false, (437571/500000)⟩, ⟨18, false, (734543/1000000)⟩, ⟨58, false, (437571/500000)⟩, ⟨57, false, (909835955961/2000000000000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨39, false, (207471852689/250000000000)⟩, ⟨13, false, (128009543153/200000000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨34, false, (19864197879/25000000000)⟩, ⟨29, false, (630505137/1250000000)⟩, ⟨25, false, (324359838129/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (453694776927/2000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨345, true, (25729/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 26, 29, 30, 31, 35, 36, 37, 41, 42, 44, 46, 49, 56, 57, 58, 59, 65, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 114, 115, 116, 117, 118] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [84, 16, 13, 39, 55], ⟨28, true, (29977/250000)⟩⟩, ⟨.polynomial 6, [39, 81, 14, 83, 37], ⟨26, true, (121561/1000000)⟩⟩, ⟨.polynomial 7, [13, 80, 85, 82, 53], ⟨36, true, (218377/1000000)⟩⟩, ⟨.polynomial 72, [85, 19, 13, 83, 39], ⟨68, true, (90811/500000)⟩⟩, ⟨.polynomial 73, [38, 82, 84, 13, 55], ⟨16, true, (95753/1000000)⟩⟩, ⟨.polynomial 9, [16, 75, 44, 77, 61], ⟨358, true, (106317/1000000)⟩⟩, ⟨.polynomial 74, [17, 70, 43, 0, 56], ⟨345, true, (130267/1000000)⟩⟩, ⟨.polynomial 12, [18, 68, 41, 10, 49], ⟨59, true, (71803/500000)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (71803/500000)⟩, ⟨345, true, (130267/1000000)⟩, ⟨358, true, (106317/1000000)⟩, ⟨16, true, (95753/1000000)⟩, ⟨68, true, (90811/500000)⟩, ⟨36, true, (218377/1000000)⟩, ⟨26, true, (121561/1000000)⟩, ⟨28, true, (29977/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 16, [22, 75, 82, 79, 55], ⟨146, true, (193287/1000000)⟩⟩, ⟨.polynomial 75, [89, 36, 5, 31, 34], ⟨69, true, (20091/200000)⟩⟩, ⟨.polynomial 18, [91, 85, 45, 86, 51], ⟨27, true, (107631/500000)⟩⟩, ⟨.polynomial 76, [46, 32, 28, 79, 42], ⟨578, true, (128801/1000000)⟩⟩, ⟨.polynomial 19, [47, 77, 20, 80, 43], ⟨579, true, (5929/40000)⟩⟩, ⟨.polynomial 23, [12, 15, 28, 90, 58], ⟨38, true, (23431/200000)⟩⟩, ⟨.polynomial 26, [20, 96, 81, 52, 88, 26, 66], ⟨236, true, (38147/250000)⟩⟩, ⟨.polynomial 77, [26, 88, 18, 13, 7, 0, 68], ⟨256, true, (39377/250000)⟩⟩]
def state14 : List Endpoint := [⟨256, true, (39377/250000)⟩, ⟨236, true, (38147/250000)⟩, ⟨38, true, (23431/200000)⟩, ⟨579, true, (5929/40000)⟩, ⟨578, true, (128801/1000000)⟩, ⟨27, true, (107631/500000)⟩, ⟨69, true, (20091/200000)⟩, ⟨146, true, (193287/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [94, 10, 45, 27, 12, 84, 42], ⟨78, true, (184369/1000000)⟩⟩, ⟨.polynomial 28, [54, 84, 97, 88, 99, 86, 71], ⟨456, true, (240727/1000000)⟩⟩, ⟨.polynomial 30, [98, 84, 96, 87, 53, 85, 72], ⟨567, true, (8729/50000)⟩⟩, ⟨.polynomial 32, [24, 85, 81, 25, 95, 86, 63], ⟨267, true, (32513/250000)⟩⟩, ⟨.polynomial 79, [57, 41, 84, 103, 30, 88, 70], ⟨347, true, (25447/200000)⟩⟩, ⟨.polynomial 33, [7, 53, 23, 16, 36, 88, 74], ⟨168, true, (32497/250000)⟩⟩, ⟨.polynomial 80, [106, 9, 29, 30, 35, 87, 77], ⟨279, true, (182103/1000000)⟩⟩, ⟨.polynomial 81, [5, 82, 24, 10, 87, 51, 48], ⟨479, true, (73099/500000)⟩⟩]
def state15 : List Endpoint := [⟨479, true, (73099/500000)⟩, ⟨279, true, (182103/1000000)⟩, ⟨168, true, (32497/250000)⟩, ⟨347, true, (25447/200000)⟩, ⟨267, true, (32513/250000)⟩, ⟨567, true, (8729/50000)⟩, ⟨456, true, (240727/1000000)⟩, ⟨78, true, (184369/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 34, [13, 105, 100], ⟨24, true, (200631/500000)⟩⟩, ⟨.polynomial 35, [23, 105, 9], ⟨25, true, (372069/1000000)⟩⟩, ⟨.polynomial 36, [109, 107, 5], ⟨34, true, (266363/500000)⟩⟩, ⟨.polynomial 37, [109, 107, 9], ⟨45, true, (426727/1000000)⟩⟩, ⟨.polynomial 82, [0, 78, 61], ⟨48, false, (22021/31250)⟩⟩, ⟨.polynomial 39, [111, 24, 20], ⟨14, true, (9551/25000)⟩⟩, ⟨.polynomial 41, [111, 13, 49], ⟨48, true, (401431/1000000)⟩⟩, ⟨.polynomial 42, [111, 109, 12], ⟨57, true, (18029/50000)⟩⟩]
def state16 : List Endpoint := [⟨57, true, (18029/50000)⟩, ⟨48, true, (401431/1000000)⟩, ⟨14, true, (9551/25000)⟩, ⟨48, false, (22021/31250)⟩, ⟨45, true, (426727/1000000)⟩, ⟨34, true, (266363/500000)⟩, ⟨25, true, (372069/1000000)⟩, ⟨24, true, (200631/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 83, [27, 110, 52], ⟨17, true, (298043/1000000)⟩⟩, ⟨.polynomial 43, [111, 23, 61], ⟨79, true, (20969/62500)⟩⟩, ⟨.polynomial 45, [19, 108, 101], ⟨123, true, (84647/250000)⟩⟩, ⟨.polynomial 47, [111, 15, 97], ⟨246, true, (79013/250000)⟩⟩, ⟨.polynomial 48, [104, 101, 23], ⟨359, true, (13369/40000)⟩⟩, ⟨.polynomial 49, [18, 25, 66], ⟨568, true, (80761/200000)⟩⟩, ⟨.polynomial 84, [27, 68], ⟨28, true, (26823/200000)⟩⟩, ⟨.polynomial 51, [9, 75], ⟨15, true, (175369/1000000)⟩⟩]
def state17 : List Endpoint := [⟨15, true, (175369/1000000)⟩, ⟨28, true, (26823/200000)⟩, ⟨568, true, (80761/200000)⟩, ⟨359, true, (13369/40000)⟩, ⟨246, true, (79013/250000)⟩, ⟨123, true, (84647/250000)⟩, ⟨79, true, (20969/62500)⟩, ⟨17, true, (298043/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨15, true, (175369/1000000)⟩, ⟨28, true, (26823/200000)⟩, ⟨568, true, (80761/200000)⟩, ⟨359, true, (13369/40000)⟩, ⟨246, true, (79013/250000)⟩, ⟨123, true, (84647/250000)⟩, ⟨79, true, (20969/62500)⟩, ⟨17, true, (298043/1000000)⟩, ⟨57, true, (18029/50000)⟩, ⟨48, true, (401431/1000000)⟩, ⟨48, false, (22021/31250)⟩, ⟨45, true, (426727/1000000)⟩, ⟨34, true, (266363/500000)⟩, ⟨25, true, (372069/1000000)⟩, ⟨24, true, (200631/500000)⟩, ⟨479, true, (73099/500000)⟩, ⟨279, true, (182103/1000000)⟩, ⟨168, true, (32497/250000)⟩, ⟨347, true, (25447/200000)⟩, ⟨567, true, (8729/50000)⟩, ⟨456, true, (240727/1000000)⟩, ⟨78, true, (184369/1000000)⟩, ⟨256, true, (39377/250000)⟩, ⟨38, true, (23431/200000)⟩, ⟨578, true, (128801/1000000)⟩, ⟨69, true, (20091/200000)⟩, ⟨146, true, (193287/1000000)⟩, ⟨59, true, (71803/500000)⟩, ⟨345, true, (130267/1000000)⟩, ⟨16, true, (95753/1000000)⟩, ⟨36, true, (218377/1000000)⟩, ⟨26, true, (121561/1000000)⟩, ⟨189, true, (73333/200000)⟩, ⟨468, true, (158743/500000)⟩, ⟨389, true, (75013/250000)⟩, ⟨129, true, (4776/15625)⟩, ⟨235, true, (2691/8000)⟩, ⟨35, true, (755721/1000000)⟩, ⟨89, true, (350137/500000)⟩, ⟨58, true, (350137/500000)⟩, ⟨237, true, (1203/8000)⟩, ⟨378, true, (28513/250000)⟩, ⟨179, true, (36133/200000)⟩, ⟨456, false, (183143/500000)⟩, ⟨568, false, (565379/1000000)⟩, ⟨356, false, (891/1600)⟩, ⟨458, false, (256257/1000000)⟩, ⟨45, false, (8647/15625)⟩, ⟨158, false, (81118407993/100000000000)⟩, ⟨457, false, (382978489661/2000000000000)⟩, ⟨349, false, (361868298531/500000000000)⟩, ⟨289, false, (431495601303/500000000000)⟩, ⟨249, false, (821670294943/1000000000000)⟩, ⟨123, false, (320017728573/500000000000)⟩, ⟨89, false, (437571/500000)⟩, ⟨18, false, (734543/1000000)⟩, ⟨58, false, (437571/500000)⟩, ⟨57, false, (909835955961/2000000000000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨39, false, (207471852689/250000000000)⟩, ⟨13, false, (128009543153/200000000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨34, false, (19864197879/25000000000)⟩, ⟨29, false, (630505137/1250000000)⟩, ⟨25, false, (324359838129/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (453694776927/2000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 28, 30, 31, 32, 33, 35, 37, 38, 40, 41, 42, 44, 47, 51, 55, 56, 58, 61, 63, 64, 65, 66, 73, 76, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 85, [3, 45], ⟨569, true, (4759/31250)⟩⟩, ⟨.polynomial 86, [29], ⟨135, false, (869733/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [66, 24, 87, 33, 86, 37, 69], ⟨169, true, (123487/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 81, 28, 34, 40, 39, 6], ⟨356, true, (206183/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [67, 82, 29, 35, 92, 44, 75], ⟨367, true, (28979/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [68, 83, 30, 36, 28, 87, 39], ⟨368, true, (18419/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [67, 80, 14, 94, 67], ⟨37, false, (16711/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [68, 81, 15, 95, 68], ⟨357, false, (49571/250000)⟩⟩]
def state18 : List Endpoint := [⟨357, false, (49571/250000)⟩, ⟨37, false, (16711/40000)⟩, ⟨368, true, (18419/125000)⟩, ⟨367, true, (28979/200000)⟩, ⟨356, true, (206183/500000)⟩, ⟨169, true, (123487/1000000)⟩, ⟨135, false, (869733/1000000)⟩, ⟨569, true, (4759/31250)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [69, 82, 16, 96, 8, 83], ⟨157, true, (55423/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [70, 83, 17, 97, 36, 12], ⟨579, true, (76817/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [70, 83, 39, 40, 31, 51, 76], ⟨678, true, (4377/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [71, 84, 40, 41, 17, 82, 53], ⟨679, true, (79073/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [72, 85, 41, 42, 50, 46, 44], ⟨689, true, (95233/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [60, 33, 98, 100, 27, 26], ⟨26, true, (129957/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [61, 34, 99, 101, 23, 53], ⟨68, true, (185141/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,1, true⟩, [72, 34, 98, 100, 15, 22], ⟨16, true, (4839/50000)⟩⟩]
def state19 : List Endpoint := [⟨16, true, (4839/50000)⟩, ⟨68, true, (185141/1000000)⟩, ⟨26, true, (129957/1000000)⟩, ⟨689, true, (95233/250000)⟩, ⟨679, true, (79073/500000)⟩, ⟨678, true, (4377/40000)⟩, ⟨579, true, (76817/500000)⟩, ⟨157, true, (55423/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [73, 35, 99, 101, 77, 8], ⟨356, false, (889/1600)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [74, 36, 100, 102, 76, 20, 88], ⟨369, false, (403237/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [74, 20, 3, 103, 45, 56], ⟨69, true, (104797/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [75, 43, 40, 27, 103, 86, 51], ⟨179, true, (51439/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [75, 37, 5, 4, 109, 25, 102], ⟨236, true, (1549/10000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [73, 36, 37, 102, 103, 97, 55], ⟨378, true, (58217/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [72, 37, 93, 40, 1, 26, 100], ⟨267, true, (67083/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [73, 38, 94, 41, 96, 49, 20], ⟨167, true, (55623/500000)⟩⟩]
def state20 : List Endpoint := [⟨167, true, (55623/500000)⟩, ⟨267, true, (67083/500000)⟩, ⟨378, true, (58217/500000)⟩, ⟨236, true, (1549/10000)⟩, ⟨179, true, (51439/250000)⟩, ⟨69, true, (104797/1000000)⟩, ⟨369, false, (403237/1000000)⟩, ⟨356, false, (889/1600)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨167, true, (55623/500000)⟩, ⟨267, true, (67083/500000)⟩, ⟨378, true, (58217/500000)⟩, ⟨236, true, (1549/10000)⟩, ⟨179, true, (51439/250000)⟩, ⟨69, true, (104797/1000000)⟩, ⟨369, false, (403237/1000000)⟩, ⟨356, false, (889/1600)⟩, ⟨16, true, (4839/50000)⟩, ⟨26, true, (129957/1000000)⟩, ⟨689, true, (95233/250000)⟩, ⟨679, true, (79073/500000)⟩, ⟨678, true, (4377/40000)⟩, ⟨579, true, (76817/500000)⟩, ⟨157, true, (55423/200000)⟩, ⟨37, false, (16711/40000)⟩, ⟨368, true, (18419/125000)⟩, ⟨367, true, (28979/200000)⟩, ⟨356, true, (206183/500000)⟩, ⟨135, false, (869733/1000000)⟩, ⟨569, true, (4759/31250)⟩, ⟨15, true, (175369/1000000)⟩, ⟨28, true, (26823/200000)⟩, ⟨123, true, (84647/250000)⟩, ⟨57, true, (18029/50000)⟩, ⟨48, false, (22021/31250)⟩, ⟨45, true, (426727/1000000)⟩, ⟨34, true, (266363/500000)⟩, ⟨24, true, (200631/500000)⟩, ⟨567, true, (8729/50000)⟩, ⟨78, true, (184369/1000000)⟩, ⟨256, true, (39377/250000)⟩, ⟨38, true, (23431/200000)⟩, ⟨578, true, (128801/1000000)⟩, ⟨345, true, (130267/1000000)⟩, ⟨468, true, (158743/500000)⟩, ⟨235, true, (2691/8000)⟩, ⟨456, false, (183143/500000)⟩, ⟨568, false, (565379/1000000)⟩, ⟨458, false, (256257/1000000)⟩, ⟨45, false, (8647/15625)⟩, ⟨158, false, (81118407993/100000000000)⟩, ⟨457, false, (382978489661/2000000000000)⟩, ⟨349, false, (361868298531/500000000000)⟩, ⟨289, false, (431495601303/500000000000)⟩, ⟨249, false, (821670294943/1000000000000)⟩, ⟨123, false, (320017728573/500000000000)⟩, ⟨89, false, (437571/500000)⟩, ⟨58, false, (437571/500000)⟩, ⟨57, false, (909835955961/2000000000000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨39, false, (207471852689/250000000000)⟩, ⟨13, false, (128009543153/200000000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨34, false, (19864197879/25000000000)⟩, ⟨29, false, (630505137/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (453694776927/2000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 29, 32, 34, 35, 36, 38, 43, 45, 46, 47, 48, 52, 57, 60, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [7, 29, 17, 65, 67, 61, 35], ⟨478, true, (65287/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [42, 58, 34, 15, 37, 24, 74], ⟨237, true, (159897/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [43, 59, 35, 16, 20, 66, 18], ⟨367, true, (74091/500000)⟩⟩, ⟨.polynomial 56, [77, 15], ⟨58, true, (28371/40000)⟩⟩, ⟨.polynomial 57, [78, 16], ⟨89, true, (28371/40000)⟩⟩, ⟨.polynomial 58, [64, 5], ⟨124, true, (88887/125000)⟩⟩, ⟨.polynomial 59, [15, 82, 37], ⟨25, true, (76093/200000)⟩⟩, ⟨.polynomial 2, [86, 31, 72], ⟨35, true, (766071/1000000)⟩⟩]
def state21 : List Endpoint := [⟨35, true, (766071/1000000)⟩, ⟨25, true, (76093/200000)⟩, ⟨124, true, (88887/125000)⟩, ⟨89, true, (28371/40000)⟩, ⟨58, true, (28371/40000)⟩, ⟨367, true, (74091/500000)⟩, ⟨237, true, (159897/1000000)⟩, ⟨478, true, (65287/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 60, [85, 38, 7], ⟨48, true, (407943/1000000)⟩⟩, ⟨.polynomial 61, [17, 83, 9], ⟨17, true, (150513/500000)⟩⟩, ⟨.polynomial 62, [84, 15, 21], ⟨79, true, (355943/1000000)⟩⟩, ⟨.polynomial 63, [9, 82, 76], ⟨235, true, (345897/1000000)⟩⟩, ⟨.polynomial 64, [15, 82, 76], ⟨123, true, (3409/10000)⟩⟩, ⟨.polynomial 65, [85, 14, 72], ⟨246, true, (160083/500000)⟩⟩, ⟨.polynomial 87, [79, 11, 43], ⟨356, true, (207881/500000)⟩⟩, ⟨.polynomial 67, [80, 77, 28], ⟨359, true, (169817/500000)⟩⟩]
def state22 : List Endpoint := [⟨359, true, (169817/500000)⟩, ⟨356, true, (207881/500000)⟩, ⟨246, true, (160083/500000)⟩, ⟨123, true, (3409/10000)⟩, ⟨235, true, (345897/1000000)⟩, ⟨79, true, (355943/1000000)⟩, ⟨17, true, (150513/500000)⟩, ⟨48, true, (407943/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 68, [18, 78, 72], ⟨389, true, (151217/500000)⟩⟩, ⟨.polynomial 69, [76, 16, 29], ⟨468, true, (332999/1000000)⟩⟩, ⟨.polynomial 88, [47, 51, 30], ⟨568, true, (206403/500000)⟩⟩, ⟨.polynomial 70, [76, 23, 75], ⟨189, true, (97939/250000)⟩⟩, ⟨.polynomial 6, [48, 96, 13, 98, 60], ⟨26, true, (16421/125000)⟩⟩, ⟨.polynomial 7, [13, 95, 100, 97, 70], ⟨36, true, (220493/1000000)⟩⟩, ⟨.polynomial 73, [43, 96, 98, 12, 71], ⟨16, true, (9739/100000)⟩⟩, ⟨.polynomial 9, [15, 90, 55, 57, 77], ⟨358, true, (108871/1000000)⟩⟩]
def state23 : List Endpoint := [⟨358, true, (108871/1000000)⟩, ⟨16, true, (9739/100000)⟩, ⟨36, true, (220493/1000000)⟩, ⟨26, true, (16421/125000)⟩, ⟨189, true, (97939/250000)⟩, ⟨568, true, (206403/500000)⟩, ⟨468, true, (332999/1000000)⟩, ⟨389, true, (151217/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 74, [16, 85, 50, 0, 72], ⟨345, true, (26899/200000)⟩⟩, ⟨.polynomial 12, [17, 83, 46, 9, 44], ⟨59, true, (150397/1000000)⟩⟩, ⟨.polynomial 16, [20, 90, 96, 94, 72], ⟨146, true, (48393/250000)⟩⟩, ⟨.polynomial 89, [105, 8, 103, 9, 64], ⟨68, true, (189359/1000000)⟩⟩, ⟨.polynomial 75, [104, 38, 0, 48, 66], ⟨69, true, (1776/15625)⟩⟩, ⟨.polynomial 18, [106, 100, 53, 101, 71], ⟨27, true, (3442/15625)⟩⟩, ⟨.polynomial 76, [54, 32, 60, 95, 45], ⟨578, true, (28307/200000)⟩⟩, ⟨.polynomial 19, [55, 93, 20, 96, 46], ⟨579, true, (159503/1000000)⟩⟩]
def state24 : List Endpoint := [⟨579, true, (159503/1000000)⟩, ⟨578, true, (28307/200000)⟩, ⟨27, true, (3442/15625)⟩, ⟨69, true, (1776/15625)⟩, ⟨68, true, (189359/1000000)⟩, ⟨146, true, (48393/250000)⟩, ⟨59, true, (150397/1000000)⟩, ⟨345, true, (26899/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 23, [54, 15, 27, 105, 76], ⟨38, true, (24687/200000)⟩⟩, ⟨.polynomial 24, [0, 94, 29, 100, 58], ⟨358, true, (109897/1000000)⟩⟩, ⟨.polynomial 26, [21, 112, 98, 62, 104, 61, 84], ⟨236, true, (40353/250000)⟩⟩, ⟨.polynomial 77, [27, 104, 19, 14, 9, 0, 86], ⟨256, true, (168863/1000000)⟩⟩, ⟨.polynomial 78, [110, 2, 48, 28, 8, 101, 43], ⟨78, true, (200959/1000000)⟩⟩, ⟨.polynomial 28, [63, 101, 113, 105, 115, 103, 89], ⟨456, true, (242979/1000000)⟩⟩, ⟨.polynomial 30, [114, 101, 112, 104, 62, 102, 90], ⟨567, true, (44021/250000)⟩⟩, ⟨.polynomial 90, [97, 17, 114, 24, 13, 103, 45], ⟨15, true, (45357/250000)⟩⟩]
def state25 : List Endpoint := [⟨15, true, (45357/250000)⟩, ⟨567, true, (44021/250000)⟩, ⟨456, true, (242979/1000000)⟩, ⟨78, true, (200959/1000000)⟩, ⟨256, true, (168863/1000000)⟩, ⟨236, true, (40353/250000)⟩, ⟨358, true, (109897/1000000)⟩, ⟨38, true, (24687/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨15, true, (45357/250000)⟩, ⟨567, true, (44021/250000)⟩, ⟨456, true, (242979/1000000)⟩, ⟨78, true, (200959/1000000)⟩, ⟨256, true, (168863/1000000)⟩, ⟨236, true, (40353/250000)⟩, ⟨38, true, (24687/200000)⟩, ⟨579, true, (159503/1000000)⟩, ⟨578, true, (28307/200000)⟩, ⟨27, true, (3442/15625)⟩, ⟨69, true, (1776/15625)⟩, ⟨146, true, (48393/250000)⟩, ⟨59, true, (150397/1000000)⟩, ⟨345, true, (26899/200000)⟩, ⟨16, true, (9739/100000)⟩, ⟨36, true, (220493/1000000)⟩, ⟨26, true, (16421/125000)⟩, ⟨189, true, (97939/250000)⟩, ⟨468, true, (332999/1000000)⟩, ⟨389, true, (151217/500000)⟩, ⟨246, true, (160083/500000)⟩, ⟨235, true, (345897/1000000)⟩, ⟨79, true, (355943/1000000)⟩, ⟨48, true, (407943/1000000)⟩, ⟨35, true, (766071/1000000)⟩, ⟨25, true, (76093/200000)⟩, ⟨89, true, (28371/40000)⟩, ⟨58, true, (28371/40000)⟩, ⟨237, true, (159897/1000000)⟩, ⟨478, true, (65287/500000)⟩, ⟨167, true, (55623/500000)⟩, ⟨378, true, (58217/500000)⟩, ⟨179, true, (51439/250000)⟩, ⟨369, false, (403237/1000000)⟩, ⟨356, false, (889/1600)⟩, ⟨689, true, (95233/250000)⟩, ⟨679, true, (79073/500000)⟩, ⟨678, true, (4377/40000)⟩, ⟨45, true, (426727/1000000)⟩, ⟨456, false, (183143/500000)⟩, ⟨568, false, (565379/1000000)⟩, ⟨458, false, (256257/1000000)⟩, ⟨45, false, (8647/15625)⟩, ⟨158, false, (81118407993/100000000000)⟩, ⟨457, false, (382978489661/2000000000000)⟩, ⟨349, false, (361868298531/500000000000)⟩, ⟨289, false, (431495601303/500000000000)⟩, ⟨249, false, (821670294943/1000000000000)⟩, ⟨123, false, (320017728573/500000000000)⟩, ⟨89, false, (437571/500000)⟩, ⟨58, false, (437571/500000)⟩, ⟨57, false, (909835955961/2000000000000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨39, false, (207471852689/250000000000)⟩, ⟨13, false, (128009543153/200000000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨34, false, (19864197879/25000000000)⟩, ⟨29, false, (630505137/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (453694776927/2000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 22, 23, 26, 28, 29, 31, 32, 33, 35, 36, 38, 39, 40, 42, 44, 46, 47, 50, 51, 52, 66, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 79, [38, 31, 63, 81, 23, 67, 50], ⟨347, true, (133333/1000000)⟩⟩, ⟨.polynomial 91, [83, 36, 76, 11, 7, 72, 34], ⟨28, true, (71269/500000)⟩⟩, ⟨.polynomial 80, [84, 9, 23, 24, 27, 66, 57], ⟨279, true, (198927/1000000)⟩⟩, ⟨.polynomial 81, [5, 61, 21, 10, 66, 39, 43], ⟨479, true, (79963/500000)⟩⟩, ⟨.polynomial 34, [13, 83, 78], ⟨24, true, (25393/62500)⟩⟩, ⟨.polynomial 35, [21, 83, 9], ⟨25, true, (393231/1000000)⟩⟩, ⟨.polynomial 36, [87, 85, 5], ⟨34, true, (67353/125000)⟩⟩, ⟨.polynomial 37, [87, 85, 9], ⟨45, true, (428979/1000000)⟩⟩]
def state26 : List Endpoint := [⟨45, true, (428979/1000000)⟩, ⟨34, true, (67353/125000)⟩, ⟨25, true, (393231/1000000)⟩, ⟨24, true, (25393/62500)⟩, ⟨479, true, (79963/500000)⟩, ⟨279, true, (198927/1000000)⟩, ⟨28, true, (71269/500000)⟩, ⟨347, true, (133333/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 82, [0, 58, 49], ⟨48, false, (35121/50000)⟩⟩, ⟨.polynomial 41, [88, 12, 38], ⟨48, true, (424533/1000000)⟩⟩, ⟨.polynomial 42, [88, 86, 11], ⟨57, true, (90521/250000)⟩⟩, ⟨.polynomial 83, [25, 87, 41], ⟨17, true, (75409/250000)⟩⟩, ⟨.polynomial 43, [88, 22, 48], ⟨79, true, (36481/100000)⟩⟩, ⟨.polynomial 45, [18, 85, 79], ⟨123, true, (86853/250000)⟩⟩, ⟨.polynomial 48, [81, 78, 21], ⟨359, true, (345503/1000000)⟩⟩, ⟨.polynomial 49, [16, 23, 52], ⟨568, true, (106761/250000)⟩⟩]
def state27 : List Endpoint := [⟨568, true, (106761/250000)⟩, ⟨359, true, (345503/1000000)⟩, ⟨123, true, (86853/250000)⟩, ⟨79, true, (36481/100000)⟩, ⟨17, true, (75409/250000)⟩, ⟨57, true, (90521/250000)⟩, ⟨48, true, (424533/1000000)⟩, ⟨48, false, (35121/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 85, [1, 50], ⟨569, true, (19731/125000)⟩⟩, ⟨.polynomial 86, [30], ⟨135, false, (173101/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [75, 89, 28, 34, 42, 39, 3], ⟨356, true, (211567/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [76, 90, 29, 35, 100, 47, 83], ⟨367, true, (148543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [77, 91, 30, 36, 26, 95, 39], ⟨368, true, (38289/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [76, 88, 10, 102, 76], ⟨37, false, (416271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [77, 89, 11, 103, 77], ⟨357, false, (9839/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [78, 90, 12, 104, 23, 91], ⟨157, true, (278839/1000000)⟩⟩]
def state28 : List Endpoint := [⟨157, true, (278839/1000000)⟩, ⟨357, false, (9839/50000)⟩, ⟨37, false, (416271/1000000)⟩, ⟨368, true, (38289/250000)⟩, ⟨367, true, (148543/1000000)⟩, ⟨356, true, (211567/500000)⟩, ⟨135, false, (173101/200000)⟩, ⟨569, true, (19731/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [79, 91, 13, 105, 36, 9], ⟨579, true, (79811/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [79, 91, 39, 40, 28, 56, 84], ⟨678, true, (28063/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [80, 92, 40, 41, 13, 90, 58], ⟨679, true, (85669/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [81, 93, 41, 42, 53, 46, 44], ⟨689, true, (392319/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [70, 30, 106, 108, 23, 22], ⟨26, true, (67179/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [71, 31, 107, 109, 19, 56], ⟨68, true, (38107/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,1, true⟩, [81, 31, 106, 108, 30, 18], ⟨16, true, (98753/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [82, 32, 107, 109, 86, 8], ⟨356, false, (555317/1000000)⟩⟩]
def state29 : List Endpoint := [⟨356, false, (555317/1000000)⟩, ⟨16, true, (98753/1000000)⟩, ⟨68, true, (38107/200000)⟩, ⟨26, true, (67179/500000)⟩, ⟨689, true, (392319/1000000)⟩, ⟨679, true, (85669/500000)⟩, ⟨678, true, (28063/250000)⟩, ⟨579, true, (79811/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [83, 33, 108, 110, 85, 17, 96], ⟨369, false, (100233/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [83, 17, 3, 111, 110, 93, 50], ⟨169, true, (31187/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [84, 42, 37, 23, 111, 94, 51], ⟨179, true, (6769/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [84, 7, 45, 5, 27, 98, 97], ⟨456, true, (7613/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [83, 32, 33, 110, 111, 105, 55], ⟨378, true, (3647/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [82, 33, 101, 36, 42, 57, 108], ⟨267, true, (137307/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [83, 34, 102, 37, 104, 49, 4], ⟨167, true, (27943/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [7, 40, 19, 106, 108, 102, 57], ⟨478, true, (133193/1000000)⟩⟩]
def state30 : List Endpoint := [⟨478, true, (133193/1000000)⟩, ⟨167, true, (27943/250000)⟩, ⟨267, true, (137307/1000000)⟩, ⟨378, true, (3647/31250)⟩, ⟨456, true, (7613/31250)⟩, ⟨179, true, (6769/31250)⟩, ⟨169, true, (31187/250000)⟩, ⟨369, false, (100233/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨478, true, (133193/1000000)⟩, ⟨167, true, (27943/250000)⟩, ⟨267, true, (137307/1000000)⟩, ⟨378, true, (3647/31250)⟩, ⟨456, true, (7613/31250)⟩, ⟨179, true, (6769/31250)⟩, ⟨369, false, (100233/250000)⟩, ⟨356, false, (555317/1000000)⟩, ⟨16, true, (98753/1000000)⟩, ⟨26, true, (67179/500000)⟩, ⟨689, true, (392319/1000000)⟩, ⟨679, true, (85669/500000)⟩, ⟨678, true, (28063/250000)⟩, ⟨579, true, (79811/500000)⟩, ⟨157, true, (278839/1000000)⟩, ⟨37, false, (416271/1000000)⟩, ⟨368, true, (38289/250000)⟩, ⟨356, true, (211567/500000)⟩, ⟨135, false, (173101/200000)⟩, ⟨569, true, (19731/125000)⟩, ⟨123, true, (86853/250000)⟩, ⟨57, true, (90521/250000)⟩, ⟨48, false, (35121/50000)⟩, ⟨34, true, (67353/125000)⟩, ⟨24, true, (25393/62500)⟩, ⟨28, true, (71269/500000)⟩, ⟨15, true, (45357/250000)⟩, ⟨567, true, (44021/250000)⟩, ⟨78, true, (200959/1000000)⟩, ⟨256, true, (168863/1000000)⟩, ⟨38, true, (24687/200000)⟩, ⟨578, true, (28307/200000)⟩, ⟨69, true, (1776/15625)⟩, ⟨345, true, (26899/200000)⟩, ⟨235, true, (345897/1000000)⟩, ⟨456, false, (183143/500000)⟩, ⟨568, false, (565379/1000000)⟩, ⟨458, false, (256257/1000000)⟩, ⟨45, false, (8647/15625)⟩, ⟨158, false, (81118407993/100000000000)⟩, ⟨457, false, (382978489661/2000000000000)⟩, ⟨349, false, (361868298531/500000000000)⟩, ⟨289, false, (431495601303/500000000000)⟩, ⟨249, false, (821670294943/1000000000000)⟩, ⟨123, false, (320017728573/500000000000)⟩, ⟨89, false, (437571/500000)⟩, ⟨58, false, (437571/500000)⟩, ⟨57, false, (909835955961/2000000000000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨39, false, (207471852689/250000000000)⟩, ⟨13, false, (128009543153/200000000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨34, false, (19864197879/25000000000)⟩, ⟨29, false, (630505137/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (453694776927/2000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 26, 29, 31, 33, 35, 38, 40, 41, 43, 44, 46, 48, 50, 53, 61, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [39, 55, 31, 14, 34, 20, 71], ⟨237, true, (166383/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [40, 56, 32, 15, 18, 63, 17], ⟨367, true, (151527/1000000)⟩⟩, ⟨.polynomial 56, [74, 14], ⟨58, true, (356051/500000)⟩⟩, ⟨.polynomial 57, [75, 15], ⟨89, true, (356051/500000)⟩⟩, ⟨.polynomial 58, [61, 5], ⟨124, true, (355811/500000)⟩⟩, ⟨.polynomial 59, [14, 79, 34], ⟨25, true, (396221/1000000)⟩⟩, ⟨.polynomial 2, [83, 27, 69], ⟨35, true, (30703/40000)⟩⟩, ⟨.polynomial 3, [83, 81, 11], ⟨45, true, (26851/62500)⟩⟩]
def state31 : List Endpoint := [⟨45, true, (26851/62500)⟩, ⟨35, true, (30703/40000)⟩, ⟨25, true, (396221/1000000)⟩, ⟨124, true, (355811/500000)⟩, ⟨89, true, (356051/500000)⟩, ⟨58, true, (356051/500000)⟩, ⟨367, true, (151527/1000000)⟩, ⟨237, true, (166383/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 60, [83, 36, 8], ⟨48, true, (26697/62500)⟩⟩, ⟨.polynomial 61, [17, 81, 10], ⟨17, true, (12141/40000)⟩⟩, ⟨.polynomial 62, [82, 42, 21], ⟨79, true, (189001/500000)⟩⟩, ⟨.polynomial 63, [10, 80, 74], ⟨235, true, (352383/1000000)⟩⟩, ⟨.polynomial 65, [82, 14, 69], ⟨246, true, (323307/1000000)⟩⟩, ⟨.polynomial 67, [76, 73, 26], ⟨359, true, (172811/500000)⟩⟩, ⟨.polynomial 68, [17, 74, 68], ⟨389, true, (18919/62500)⟩⟩, ⟨.polynomial 69, [72, 15, 27], ⟨468, true, (67689/200000)⟩⟩]
def state32 : List Endpoint := [⟨468, true, (67689/200000)⟩, ⟨389, true, (18919/62500)⟩, ⟨359, true, (172811/500000)⟩, ⟨246, true, (323307/1000000)⟩, ⟨235, true, (352383/1000000)⟩, ⟨79, true, (189001/500000)⟩, ⟨17, true, (12141/40000)⟩, ⟨48, true, (26697/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 88, [43, 47, 28], ⟨568, true, (429871/1000000)⟩⟩, ⟨.polynomial 70, [72, 22, 71], ⟨189, true, (25163/62500)⟩⟩, ⟨.polynomial 6, [42, 92, 12, 94, 56], ⟨26, true, (134861/1000000)⟩⟩, ⟨.polynomial 7, [12, 91, 96, 93, 66], ⟨36, true, (138/625)⟩⟩, ⟨.polynomial 73, [46, 92, 94, 10, 67], ⟨16, true, (4957/50000)⟩⟩, ⟨.polynomial 9, [14, 86, 51, 54, 73], ⟨358, true, (55367/500000)⟩⟩, ⟨.polynomial 92, [73, 62, 14, 85, 43], ⟨345, false, (175237/500000)⟩⟩, ⟨.polynomial 74, [16, 82, 15, 1, 69], ⟨345, true, (135929/1000000)⟩⟩]
def state33 : List Endpoint := [⟨345, true, (135929/1000000)⟩, ⟨345, false, (175237/500000)⟩, ⟨358, true, (55367/500000)⟩, ⟨16, true, (4957/50000)⟩, ⟨36, true, (138/625)⟩, ⟨26, true, (134861/1000000)⟩, ⟨189, true, (25163/62500)⟩, ⟨568, true, (429871/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 12, [17, 80, 50, 10, 42], ⟨59, true, (77463/500000)⟩⟩, ⟨.polynomial 16, [20, 87, 93, 91, 69], ⟨146, true, (12103/62500)⟩⟩, ⟨.polynomial 89, [102, 9, 100, 10, 61], ⟨68, true, (7803/40000)⟩⟩, ⟨.polynomial 75, [101, 37, 0, 46, 63], ⟨69, true, (29749/250000)⟩⟩, ⟨.polynomial 18, [103, 97, 49, 98, 68], ⟨27, true, (221019/1000000)⟩⟩, ⟨.polynomial 76, [50, 32, 57, 92, 44], ⟨578, true, (146409/1000000)⟩⟩, ⟨.polynomial 19, [51, 90, 19, 93, 45], ⟨579, true, (5167/31250)⟩⟩, ⟨.polynomial 23, [56, 16, 27, 102, 73], ⟨38, true, (7921/62500)⟩⟩]
def state34 : List Endpoint := [⟨38, true, (7921/62500)⟩, ⟨579, true, (5167/31250)⟩, ⟨578, true, (146409/1000000)⟩, ⟨27, true, (221019/1000000)⟩, ⟨69, true, (29749/250000)⟩, ⟨68, true, (7803/40000)⟩, ⟨146, true, (12103/62500)⟩, ⟨59, true, (77463/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 24, [0, 91, 29, 97, 54], ⟨358, true, (111061/1000000)⟩⟩, ⟨.polynomial 26, [53, 109, 95, 57, 101, 56, 81], ⟨236, true, (32729/200000)⟩⟩, ⟨.polynomial 77, [27, 101, 20, 15, 9, 0, 83], ⟨256, true, (43183/250000)⟩⟩, ⟨.polynomial 78, [107, 2, 47, 28, 8, 98, 42], ⟨78, true, (206427/1000000)⟩⟩, ⟨.polynomial 30, [110, 97, 108, 100, 57, 98, 86], ⟨567, true, (176303/1000000)⟩⟩, ⟨.polynomial 90, [93, 17, 110, 54, 12, 99, 43], ⟨15, true, (185303/1000000)⟩⟩, ⟨.polynomial 79, [30, 41, 97, 115, 29, 101, 84], ⟨347, true, (135891/1000000)⟩⟩, ⟨.polynomial 91, [117, 49, 110, 11, 7, 106, 45], ⟨28, true, (74001/500000)⟩⟩]
def state35 : List Endpoint := [⟨28, true, (74001/500000)⟩, ⟨347, true, (135891/1000000)⟩, ⟨15, true, (185303/1000000)⟩, ⟨567, true, (176303/1000000)⟩, ⟨78, true, (206427/1000000)⟩, ⟨256, true, (43183/250000)⟩, ⟨236, true, (32729/200000)⟩, ⟨358, true, (111061/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨28, true, (74001/500000)⟩, ⟨347, true, (135891/1000000)⟩, ⟨15, true, (185303/1000000)⟩, ⟨567, true, (176303/1000000)⟩, ⟨78, true, (206427/1000000)⟩, ⟨256, true, (43183/250000)⟩, ⟨236, true, (32729/200000)⟩, ⟨38, true, (7921/62500)⟩, ⟨579, true, (5167/31250)⟩, ⟨578, true, (146409/1000000)⟩, ⟨27, true, (221019/1000000)⟩, ⟨69, true, (29749/250000)⟩, ⟨68, true, (7803/40000)⟩, ⟨146, true, (12103/62500)⟩, ⟨345, true, (135929/1000000)⟩, ⟨345, false, (175237/500000)⟩, ⟨16, true, (4957/50000)⟩, ⟨36, true, (138/625)⟩, ⟨26, true, (134861/1000000)⟩, ⟨189, true, (25163/62500)⟩, ⟨468, true, (67689/200000)⟩, ⟨389, true, (18919/62500)⟩, ⟨246, true, (323307/1000000)⟩, ⟨235, true, (352383/1000000)⟩, ⟨79, true, (189001/500000)⟩, ⟨45, true, (26851/62500)⟩, ⟨35, true, (30703/40000)⟩, ⟨25, true, (396221/1000000)⟩, ⟨89, true, (356051/500000)⟩, ⟨367, true, (151527/1000000)⟩, ⟨167, true, (27943/250000)⟩, ⟨378, true, (3647/31250)⟩, ⟨456, true, (7613/31250)⟩, ⟨179, true, (6769/31250)⟩, ⟨356, false, (555317/1000000)⟩, ⟨679, true, (85669/500000)⟩, ⟨678, true, (28063/250000)⟩, ⟨456, false, (183143/500000)⟩, ⟨568, false, (565379/1000000)⟩, ⟨458, false, (256257/1000000)⟩, ⟨45, false, (8647/15625)⟩, ⟨158, false, (81118407993/100000000000)⟩, ⟨457, false, (382978489661/2000000000000)⟩, ⟨349, false, (361868298531/500000000000)⟩, ⟨289, false, (431495601303/500000000000)⟩, ⟨249, false, (821670294943/1000000000000)⟩, ⟨123, false, (320017728573/500000000000)⟩, ⟨89, false, (437571/500000)⟩, ⟨58, false, (437571/500000)⟩, ⟨57, false, (909835955961/2000000000000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨39, false, (207471852689/250000000000)⟩, ⟨13, false, (128009543153/200000000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨29, false, (630505137/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (453694776927/2000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 24, 25, 27, 28, 29, 32, 33, 34, 36, 38, 41, 43, 44, 45, 47, 51, 52, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 80, [79, 8, 23, 24, 27, 61, 53], ⟨279, true, (212803/1000000)⟩⟩, ⟨.polynomial 81, [33, 56, 21, 9, 61, 36, 39], ⟨479, true, (167233/1000000)⟩⟩, ⟨.polynomial 34, [12, 78, 73], ⟨24, true, (407019/1000000)⟩⟩, ⟨.polynomial 35, [21, 78, 8], ⟨25, true, (400593/1000000)⟩⟩, ⟨.polynomial 93, [57, 29, 19], ⟨34, false, (792213/1000000)⟩⟩, ⟨.polynomial 36, [83, 81, 6], ⟨34, true, (270691/500000)⟩⟩, ⟨.polynomial 82, [31, 54, 45], ⟨48, false, (701783/1000000)⟩⟩, ⟨.polynomial 42, [82, 80, 10], ⟨57, true, (362303/1000000)⟩⟩]
def state36 : List Endpoint := [⟨57, true, (362303/1000000)⟩, ⟨48, false, (701783/1000000)⟩, ⟨34, true, (270691/500000)⟩, ⟨34, false, (792213/1000000)⟩, ⟨25, true, (400593/1000000)⟩, ⟨24, true, (407019/1000000)⟩, ⟨479, true, (167233/1000000)⟩, ⟨279, true, (212803/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 83, [24, 81, 38], ⟨17, true, (37989/125000)⟩⟩, ⟨.polynomial 43, [82, 20, 44], ⟨79, true, (191667/500000)⟩⟩, ⟨.polynomial 45, [16, 79, 73], ⟨123, true, (69929/200000)⟩⟩, ⟨.polynomial 48, [75, 72, 19], ⟨359, true, (21959/62500)⟩⟩, ⟨.polynomial 49, [15, 21, 48], ⟨568, true, (108741/250000)⟩⟩, ⟨.polynomial 85, [1, 47], ⟨569, true, (160623/1000000)⟩⟩, ⟨.polynomial 86, [28], ⟨135, false, (864071/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [69, 83, 26, 33, 41, 38, 3], ⟨356, true, (107083/250000)⟩⟩]
def state37 : List Endpoint := [⟨356, true, (107083/250000)⟩, ⟨135, false, (864071/1000000)⟩, ⟨569, true, (160623/1000000)⟩, ⟨568, true, (108741/250000)⟩, ⟨359, true, (21959/62500)⟩, ⟨123, true, (69929/200000)⟩, ⟨79, true, (191667/500000)⟩, ⟨17, true, (37989/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [70, 84, 27, 34, 23, 88, 37], ⟨368, true, (19411/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [70, 81, 9, 95, 70], ⟨37, false, (104013/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [71, 82, 10, 96, 71], ⟨357, false, (196561/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [72, 83, 11, 97, 21, 84], ⟨157, true, (27941/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [72, 83, 36, 37, 24, 51, 76], ⟨678, true, (1768/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [73, 84, 37, 38, 11, 82, 54], ⟨679, true, (177827/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [74, 85, 38, 39, 50, 43, 41], ⟨689, true, (198327/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [63, 55, 98, 100, 20, 19], ⟨26, true, (67859/500000)⟩⟩]
def state38 : List Endpoint := [⟨26, true, (67859/500000)⟩, ⟨689, true, (198327/500000)⟩, ⟨679, true, (177827/1000000)⟩, ⟨678, true, (1768/15625)⟩, ⟨157, true, (27941/100000)⟩, ⟨357, false, (196561/1000000)⟩, ⟨37, false, (104013/250000)⟩, ⟨368, true, (19411/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,1, true⟩, [73, 27, 97, 99, 26, 15], ⟨16, true, (100011/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [74, 28, 98, 100, 78, 6], ⟨356, false, (69409/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [75, 29, 99, 101, 77, 14, 87], ⟨369, false, (199869/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [75, 14, 39, 102, 101, 84, 46], ⟨169, true, (125901/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [76, 37, 32, 20, 102, 85, 47], ⟨179, true, (8847/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [76, 6, 40, 41, 54, 89, 88], ⟨456, true, (245569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [75, 28, 29, 101, 102, 96, 51], ⟨378, true, (23347/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [74, 29, 92, 32, 37, 53, 99], ⟨267, true, (69459/500000)⟩⟩]
def state39 : List Endpoint := [⟨267, true, (69459/500000)⟩, ⟨378, true, (23347/200000)⟩, ⟨456, true, (245569/1000000)⟩, ⟨179, true, (8847/40000)⟩, ⟨169, true, (125901/1000000)⟩, ⟨369, false, (199869/500000)⟩, ⟨356, false, (69409/125000)⟩, ⟨16, true, (100011/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [75, 30, 93, 33, 95, 45, 4], ⟨167, true, (11211/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [7, 36, 62, 97, 99, 93, 53], ⟨478, true, (33527/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [75, 90, 43, 14, 57, 23, 106], ⟨237, true, (84529/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [76, 91, 44, 15, 19, 98, 18], ⟨367, true, (152899/1000000)⟩⟩, ⟨.polynomial 57, [109, 15], ⟨89, true, (356501/500000)⟩⟩, ⟨.polynomial 58, [95, 4], ⟨124, true, (17799/25000)⟩⟩, ⟨.polynomial 59, [14, 113, 43], ⟨25, true, (8029/20000)⟩⟩, ⟨.polynomial 2, [117, 31, 103], ⟨35, true, (383897/500000)⟩⟩]
def state40 : List Endpoint := [⟨35, true, (383897/500000)⟩, ⟨25, true, (8029/20000)⟩, ⟨124, true, (17799/25000)⟩, ⟨89, true, (356501/500000)⟩, ⟨367, true, (152899/1000000)⟩, ⟨237, true, (84529/500000)⟩, ⟨478, true, (33527/250000)⟩, ⟨167, true, (11211/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨35, true, (383897/500000)⟩, ⟨25, true, (8029/20000)⟩, ⟨124, true, (17799/25000)⟩, ⟨89, true, (356501/500000)⟩, ⟨367, true, (152899/1000000)⟩, ⟨237, true, (84529/500000)⟩, ⟨478, true, (33527/250000)⟩, ⟨167, true, (11211/100000)⟩, ⟨267, true, (69459/500000)⟩, ⟨378, true, (23347/200000)⟩, ⟨456, true, (245569/1000000)⟩, ⟨179, true, (8847/40000)⟩, ⟨369, false, (199869/500000)⟩, ⟨356, false, (69409/125000)⟩, ⟨16, true, (100011/1000000)⟩, ⟨689, true, (198327/500000)⟩, ⟨679, true, (177827/1000000)⟩, ⟨678, true, (1768/15625)⟩, ⟨37, false, (104013/250000)⟩, ⟨356, true, (107083/250000)⟩, ⟨135, false, (864071/1000000)⟩, ⟨569, true, (160623/1000000)⟩, ⟨568, true, (108741/250000)⟩, ⟨359, true, (21959/62500)⟩, ⟨123, true, (69929/200000)⟩, ⟨57, true, (362303/1000000)⟩, ⟨48, false, (701783/1000000)⟩, ⟨34, true, (270691/500000)⟩, ⟨34, false, (792213/1000000)⟩, ⟨24, true, (407019/1000000)⟩, ⟨28, true, (74001/500000)⟩, ⟨15, true, (185303/1000000)⟩, ⟨567, true, (176303/1000000)⟩, ⟨78, true, (206427/1000000)⟩, ⟨38, true, (7921/62500)⟩, ⟨578, true, (146409/1000000)⟩, ⟨69, true, (29749/250000)⟩, ⟨68, true, (7803/40000)⟩, ⟨345, true, (135929/1000000)⟩, ⟨456, false, (183143/500000)⟩, ⟨568, false, (565379/1000000)⟩, ⟨458, false, (256257/1000000)⟩, ⟨45, false, (8647/15625)⟩, ⟨158, false, (81118407993/100000000000)⟩, ⟨457, false, (382978489661/2000000000000)⟩, ⟨349, false, (361868298531/500000000000)⟩, ⟨289, false, (431495601303/500000000000)⟩, ⟨249, false, (821670294943/1000000000000)⟩, ⟨123, false, (320017728573/500000000000)⟩, ⟨89, false, (437571/500000)⟩, ⟨58, false, (437571/500000)⟩, ⟨57, false, (909835955961/2000000000000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨39, false, (207471852689/250000000000)⟩, ⟨13, false, (128009543153/200000000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨29, false, (630505137/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (453694776927/2000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 40, 42, 43, 44, 47, 49, 51, 52, 54, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 3, [79, 77, 10], ⟨45, true, (431569/1000000)⟩⟩, ⟨.polynomial 60, [79, 34, 7], ⟨48, true, (86707/200000)⟩⟩, ⟨.polynomial 94, [79, 39, 24], ⟨58, true, (723039/1000000)⟩⟩, ⟨.polynomial 61, [17, 78, 10], ⟨17, true, (305121/1000000)⟩⟩, ⟨.polynomial 62, [79, 40, 20], ⟨79, true, (389823/1000000)⟩⟩, ⟨.polynomial 63, [10, 77, 71], ⟨235, true, (177529/500000)⟩⟩, ⟨.polynomial 65, [79, 14, 66], ⟨246, true, (162459/500000)⟩⟩, ⟨.polynomial 68, [16, 70, 64], ⟨389, true, (60547/200000)⟩⟩]
def state41 : List Endpoint := [⟨389, true, (60547/200000)⟩, ⟨246, true, (162459/500000)⟩, ⟨235, true, (177529/500000)⟩, ⟨79, true, (389823/1000000)⟩, ⟨17, true, (305121/1000000)⟩, ⟨58, true, (723039/1000000)⟩, ⟨48, true, (86707/200000)⟩, ⟨45, true, (431569/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 69, [68, 14, 25], ⟨468, true, (17013/50000)⟩⟩, ⟨.polynomial 88, [41, 44, 26], ⟨568, true, (54483/125000)⟩⟩, ⟨.polynomial 70, [68, 21, 67], ⟨189, true, (16287/40000)⟩⟩, ⟨.polynomial 6, [40, 88, 12, 90, 53], ⟨26, true, (67931/500000)⟩⟩, ⟨.polynomial 7, [12, 87, 92, 89, 63], ⟨36, true, (44169/200000)⟩⟩, ⟨.polynomial 73, [44, 88, 90, 9, 64], ⟨16, true, (50129/500000)⟩⟩, ⟨.polynomial 9, [14, 82, 48, 52, 42], ⟨358, true, (55939/500000)⟩⟩, ⟨.polynomial 74, [15, 77, 14, 0, 65], ⟨345, true, (136763/1000000)⟩⟩]
def state42 : List Endpoint := [⟨345, true, (136763/1000000)⟩, ⟨358, true, (55939/500000)⟩, ⟨16, true, (50129/500000)⟩, ⟨36, true, (44169/200000)⟩, ⟨26, true, (67931/500000)⟩, ⟨189, true, (16287/40000)⟩, ⟨568, true, (54483/125000)⟩, ⟨468, true, (17013/50000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 12, [16, 75, 47, 39, 36], ⟨59, true, (4937/31250)⟩⟩, ⟨.polynomial 16, [19, 82, 88, 86, 65], ⟨146, true, (193697/1000000)⟩⟩, ⟨.polynomial 89, [97, 8, 95, 9, 57], ⟨68, true, (197057/1000000)⟩⟩, ⟨.polynomial 75, [96, 34, 0, 40, 59], ⟨69, true, (121229/1000000)⟩⟩, ⟨.polynomial 18, [98, 92, 45, 93, 64], ⟨27, true, (1769/8000)⟩⟩, ⟨.polynomial 76, [46, 30, 54, 87, 39], ⟨578, true, (36949/250000)⟩⟩, ⟨.polynomial 19, [47, 85, 17, 88, 40], ⟨579, true, (84061/500000)⟩⟩, ⟨.polynomial 23, [53, 15, 26, 97, 69], ⟨38, true, (25751/200000)⟩⟩]
def state43 : List Endpoint := [⟨38, true, (25751/200000)⟩, ⟨579, true, (84061/500000)⟩, ⟨578, true, (36949/250000)⟩, ⟨27, true, (1769/8000)⟩, ⟨69, true, (121229/1000000)⟩, ⟨68, true, (197057/1000000)⟩, ⟨146, true, (193697/1000000)⟩, ⟨59, true, (4937/31250)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 24, [0, 86, 21, 92, 50], ⟨358, true, (112879/1000000)⟩⟩, ⟨.polynomial 26, [49, 104, 90, 54, 96, 52, 77], ⟨236, true, (20543/125000)⟩⟩, ⟨.polynomial 77, [26, 96, 49, 14, 9, 0, 79], ⟨256, true, (87423/500000)⟩⟩, ⟨.polynomial 78, [102, 2, 44, 27, 8, 93, 40], ⟨78, true, (208369/1000000)⟩⟩, ⟨.polynomial 30, [105, 92, 103, 95, 53, 93, 82], ⟨567, true, (35267/200000)⟩⟩, ⟨.polynomial 90, [88, 16, 105, 48, 12, 94, 41], ⟨15, true, (187787/1000000)⟩⟩, ⟨.polynomial 79, [29, 39, 92, 110, 28, 96, 80], ⟨347, true, (27369/200000)⟩⟩, ⟨.polynomial 91, [112, 46, 105, 11, 7, 101, 43], ⟨28, true, (150441/1000000)⟩⟩]
def state44 : List Endpoint := [⟨28, true, (150441/1000000)⟩, ⟨347, true, (27369/200000)⟩, ⟨15, true, (187787/1000000)⟩, ⟨567, true, (35267/200000)⟩, ⟨78, true, (208369/1000000)⟩, ⟨256, true, (87423/500000)⟩, ⟨236, true, (20543/125000)⟩, ⟨358, true, (112879/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨28, true, (150441/1000000)⟩, ⟨347, true, (27369/200000)⟩, ⟨15, true, (187787/1000000)⟩, ⟨567, true, (35267/200000)⟩, ⟨78, true, (208369/1000000)⟩, ⟨256, true, (87423/500000)⟩, ⟨236, true, (20543/125000)⟩, ⟨358, true, (112879/1000000)⟩, ⟨38, true, (25751/200000)⟩, ⟨579, true, (84061/500000)⟩, ⟨578, true, (36949/250000)⟩, ⟨27, true, (1769/8000)⟩, ⟨69, true, (121229/1000000)⟩, ⟨68, true, (197057/1000000)⟩, ⟨146, true, (193697/1000000)⟩, ⟨345, true, (136763/1000000)⟩, ⟨16, true, (50129/500000)⟩, ⟨36, true, (44169/200000)⟩, ⟨26, true, (67931/500000)⟩, ⟨189, true, (16287/40000)⟩, ⟨468, true, (17013/50000)⟩, ⟨389, true, (60547/200000)⟩, ⟨246, true, (162459/500000)⟩, ⟨235, true, (177529/500000)⟩, ⟨79, true, (389823/1000000)⟩, ⟨45, true, (431569/1000000)⟩, ⟨35, true, (383897/500000)⟩, ⟨25, true, (8029/20000)⟩, ⟨367, true, (152899/1000000)⟩, ⟨167, true, (11211/100000)⟩, ⟨378, true, (23347/200000)⟩, ⟨456, true, (245569/1000000)⟩, ⟨179, true, (8847/40000)⟩, ⟨356, false, (69409/125000)⟩, ⟨689, true, (198327/500000)⟩, ⟨679, true, (177827/1000000)⟩, ⟨678, true, (1768/15625)⟩, ⟨456, false, (183143/500000)⟩, ⟨568, false, (565379/1000000)⟩, ⟨458, false, (256257/1000000)⟩, ⟨45, false, (8647/15625)⟩, ⟨158, false, (81118407993/100000000000)⟩, ⟨457, false, (382978489661/2000000000000)⟩, ⟨349, false, (361868298531/500000000000)⟩, ⟨289, false, (431495601303/500000000000)⟩, ⟨249, false, (821670294943/1000000000000)⟩, ⟨89, false, (437571/500000)⟩, ⟨58, false, (437571/500000)⟩, ⟨57, false, (909835955961/2000000000000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨39, false, (207471852689/250000000000)⟩, ⟨13, false, (128009543153/200000000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨29, false, (630505137/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (453694776927/2000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 31, 32, 33, 36, 39, 41, 42, 43, 45, 47, 48, 49, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 80, [78, 9, 23, 24, 27, 60, 52], ⟨279, true, (109817/500000)⟩⟩, ⟨.polynomial 81, [32, 55, 21, 10, 60, 36, 39], ⟨479, true, (6833/40000)⟩⟩, ⟨.polynomial 34, [13, 77, 72], ⟨24, true, (3257/8000)⟩⟩, ⟨.polynomial 35, [21, 77, 8], ⟨25, true, (100927/250000)⟩⟩, ⟨.polynomial 36, [81, 79, 5], ⟨34, true, (8474/15625)⟩⟩, ⟨.polynomial 82, [30, 52, 44], ⟨48, false, (69983/100000)⟩⟩, ⟨.polynomial 42, [80, 78, 9], ⟨57, true, (72467/200000)⟩⟩, ⟨.polynomial 83, [23, 79, 36], ⟨17, true, (38171/125000)⟩⟩]
def state45 : List Endpoint := [⟨17, true, (38171/125000)⟩, ⟨57, true, (72467/200000)⟩, ⟨48, false, (69983/100000)⟩, ⟨34, true, (8474/15625)⟩, ⟨25, true, (100927/250000)⟩, ⟨24, true, (3257/8000)⟩, ⟨479, true, (6833/40000)⟩, ⟨279, true, (109817/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 43, [80, 20, 43], ⟨79, true, (49007/125000)⟩⟩, ⟨.polynomial 95, [22, 21, 43], ⟨89, true, (35747/50000)⟩⟩, ⟨.polynomial 45, [16, 78, 72], ⟨123, true, (43793/125000)⟩⟩, ⟨.polynomial 48, [74, 71, 20], ⟨359, true, (177061/500000)⟩⟩, ⟨.polynomial 49, [15, 22, 48], ⟨568, true, (437283/1000000)⟩⟩, ⟨.polynomial 85, [1, 46], ⟨569, true, (40477/250000)⟩⟩, ⟨.polynomial 86, [29], ⟨135, false, (863237/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [68, 82, 27, 33, 41, 38, 3], ⟨356, true, (215309/500000)⟩⟩]
def state46 : List Endpoint := [⟨356, true, (215309/500000)⟩, ⟨135, false, (863237/1000000)⟩, ⟨569, true, (40477/250000)⟩, ⟨568, true, (437283/1000000)⟩, ⟨359, true, (177061/500000)⟩, ⟨123, true, (43793/125000)⟩, ⟨89, true, (35747/50000)⟩, ⟨79, true, (49007/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [69, 83, 28, 34, 24, 87, 37], ⟨368, true, (39021/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [69, 80, 10, 94, 69], ⟨37, false, (20801/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [70, 81, 11, 95, 70], ⟨357, false, (196529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [71, 82, 12, 96, 21, 83], ⟨157, true, (139849/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [71, 82, 36, 37, 24, 50, 75], ⟨678, true, (113481/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [72, 83, 37, 38, 12, 81, 53], ⟨679, true, (180679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [73, 84, 38, 39, 12, 43, 41], ⟨689, true, (79733/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [63, 54, 97, 99, 20, 19], ⟨26, true, (6813/50000)⟩⟩]
def state47 : List Endpoint := [⟨26, true, (6813/50000)⟩, ⟨689, true, (79733/200000)⟩, ⟨679, true, (180679/1000000)⟩, ⟨678, true, (113481/1000000)⟩, ⟨157, true, (139849/500000)⟩, ⟨357, false, (196529/1000000)⟩, ⟨37, false, (20801/50000)⟩, ⟨368, true, (39021/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 0,1, true⟩, [72, 27, 96, 98, 26, 16], ⟨16, true, (6301/62500)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [73, 28, 97, 99, 77, 6], ⟨356, false, (277633/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [74, 29, 98, 100, 76, 14, 86], ⟨369, false, (39917/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [74, 14, 40, 101, 100, 83, 46], ⟨169, true, (63193/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [75, 38, 32, 21, 101, 84, 47], ⟨179, true, (223077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [75, 6, 41, 42, 54, 88, 87], ⟨456, true, (3863/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [75, 28, 29, 100, 101, 95, 51], ⟨378, true, (58369/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [74, 29, 91, 32, 37, 53, 98], ⟨267, true, (3491/25000)⟩⟩]
def state48 : List Endpoint := [⟨267, true, (3491/25000)⟩, ⟨378, true, (58369/500000)⟩, ⟨456, true, (3863/15625)⟩, ⟨179, true, (223077/1000000)⟩, ⟨169, true, (63193/500000)⟩, ⟨369, false, (39917/100000)⟩, ⟨356, false, (277633/500000)⟩, ⟨16, true, (6301/62500)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [75, 30, 92, 33, 94, 46, 4], ⟨167, true, (28063/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [7, 36, 61, 96, 98, 92, 53], ⟨478, true, (33603/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [75, 89, 44, 14, 57, 23, 105], ⟨237, true, (169931/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [76, 90, 45, 15, 19, 97, 18], ⟨367, true, (76729/500000)⟩⟩, ⟨.polynomial 59, [12, 110, 41], ⟨25, true, (202053/500000)⟩⟩, ⟨.polynomial 2, [114, 30, 100], ⟨35, true, (383913/500000)⟩⟩, ⟨.polynomial 3, [114, 112, 8], ⟨45, true, (27077/62500)⟩⟩, ⟨.polynomial 60, [114, 43, 5], ⟨48, true, (435781/1000000)⟩⟩]
def state49 : List Endpoint := [⟨48, true, (435781/1000000)⟩, ⟨45, true, (27077/62500)⟩, ⟨35, true, (383913/500000)⟩, ⟨25, true, (202053/500000)⟩, ⟨367, true, (76729/500000)⟩, ⟨237, true, (169931/1000000)⟩, ⟨478, true, (33603/250000)⟩, ⟨167, true, (28063/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨48, true, (435781/1000000)⟩, ⟨45, true, (27077/62500)⟩, ⟨35, true, (383913/500000)⟩, ⟨25, true, (202053/500000)⟩, ⟨367, true, (76729/500000)⟩, ⟨237, true, (169931/1000000)⟩, ⟨478, true, (33603/250000)⟩, ⟨167, true, (28063/250000)⟩, ⟨267, true, (3491/25000)⟩, ⟨378, true, (58369/500000)⟩, ⟨456, true, (3863/15625)⟩, ⟨179, true, (223077/1000000)⟩, ⟨369, false, (39917/100000)⟩, ⟨356, false, (277633/500000)⟩, ⟨16, true, (6301/62500)⟩, ⟨689, true, (79733/200000)⟩, ⟨679, true, (180679/1000000)⟩, ⟨678, true, (113481/1000000)⟩, ⟨37, false, (20801/50000)⟩, ⟨356, true, (215309/500000)⟩, ⟨135, false, (863237/1000000)⟩, ⟨569, true, (40477/250000)⟩, ⟨568, true, (437283/1000000)⟩, ⟨359, true, (177061/500000)⟩, ⟨123, true, (43793/125000)⟩, ⟨57, true, (72467/200000)⟩, ⟨48, false, (69983/100000)⟩, ⟨34, true, (8474/15625)⟩, ⟨24, true, (3257/8000)⟩, ⟨28, true, (150441/1000000)⟩, ⟨347, true, (27369/200000)⟩, ⟨15, true, (187787/1000000)⟩, ⟨567, true, (35267/200000)⟩, ⟨78, true, (208369/1000000)⟩, ⟨358, true, (112879/1000000)⟩, ⟨578, true, (36949/250000)⟩, ⟨69, true, (121229/1000000)⟩, ⟨68, true, (197057/1000000)⟩, ⟨456, false, (183143/500000)⟩, ⟨568, false, (565379/1000000)⟩, ⟨458, false, (256257/1000000)⟩, ⟨45, false, (8647/15625)⟩, ⟨158, false, (81118407993/100000000000)⟩, ⟨457, false, (382978489661/2000000000000)⟩, ⟨349, false, (361868298531/500000000000)⟩, ⟨289, false, (431495601303/500000000000)⟩, ⟨249, false, (821670294943/1000000000000)⟩, ⟨89, false, (437571/500000)⟩, ⟨58, false, (437571/500000)⟩, ⟨57, false, (909835955961/2000000000000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨39, false, (207471852689/250000000000)⟩, ⟨13, false, (128009543153/200000000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨29, false, (630505137/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (453694776927/2000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 22, 24, 25, 26, 27, 28, 29, 33, 34, 35, 37, 40, 41, 42, 43, 44, 47, 50, 52, 53, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 94, [75, 37, 22], ⟨58, true, (36367/50000)⟩⟩, ⟨.polynomial 61, [15, 74, 8], ⟨17, true, (76517/250000)⟩⟩, ⟨.polynomial 62, [75, 38, 18], ⟨79, true, (98727/250000)⟩⟩, ⟨.polynomial 96, [40, 39, 18], ⟨89, true, (716951/1000000)⟩⟩, ⟨.polynomial 63, [9, 74, 68], ⟨235, true, (355931/1000000)⟩⟩, ⟨.polynomial 65, [76, 13, 63], ⟨246, true, (8141/25000)⟩⟩, ⟨.polynomial 97, [36, 10, 64], ⟨346, true, (383303/1000000)⟩⟩, ⟨.polynomial 68, [16, 68, 62], ⟨389, true, (151369/500000)⟩⟩]
def state50 : List Endpoint := [⟨389, true, (151369/500000)⟩, ⟨346, true, (383303/1000000)⟩, ⟨246, true, (8141/25000)⟩, ⟨235, true, (355931/1000000)⟩, ⟨89, true, (716951/1000000)⟩, ⟨79, true, (98727/250000)⟩, ⟨17, true, (76517/250000)⟩, ⟨58, true, (36367/50000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 69, [66, 14, 25], ⟨468, true, (340893/1000000)⟩⟩, ⟨.polynomial 88, [41, 44, 26], ⟨568, true, (109403/250000)⟩⟩, ⟨.polynomial 70, [66, 21, 65], ⟨189, true, (409077/1000000)⟩⟩, ⟨.polynomial 6, [39, 86, 14, 88, 52], ⟨26, true, (136327/1000000)⟩⟩, ⟨.polynomial 7, [14, 85, 90, 87, 61], ⟨36, true, (220851/1000000)⟩⟩, ⟨.polynomial 73, [44, 86, 88, 11, 62], ⟨16, true, (100959/1000000)⟩⟩, ⟨.polynomial 74, [16, 74, 15, 48, 62], ⟨345, true, (5499/40000)⟩⟩, ⟨.polynomial 12, [17, 72, 46, 38, 35], ⟨59, true, (39939/250000)⟩⟩]
def state51 : List Endpoint := [⟨59, true, (39939/250000)⟩, ⟨345, true, (5499/40000)⟩, ⟨16, true, (100959/1000000)⟩, ⟨36, true, (220851/1000000)⟩, ⟨26, true, (136327/1000000)⟩, ⟨189, true, (409077/1000000)⟩, ⟨568, true, (109403/250000)⟩, ⟨468, true, (340893/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 89, [93, 6, 91, 7, 54], ⟨68, true, (98831/500000)⟩⟩, ⟨.polynomial 75, [92, 32, 0, 38, 56], ⟨69, true, (122181/1000000)⟩⟩, ⟨.polynomial 18, [94, 88, 43, 89, 61], ⟨27, true, (221141/1000000)⟩⟩, ⟨.polynomial 76, [44, 28, 52, 83, 37], ⟨578, true, (148253/1000000)⟩⟩, ⟨.polynomial 19, [45, 81, 17, 84, 38], ⟨579, true, (169279/1000000)⟩⟩, ⟨.polynomial 23, [50, 13, 17, 93, 66], ⟨38, true, (32509/250000)⟩⟩, ⟨.polynomial 24, [0, 82, 21, 88, 48], ⟨358, true, (7121/62500)⟩⟩, ⟨.polynomial 26, [47, 100, 86, 51, 92, 50, 73], ⟨236, true, (164567/1000000)⟩⟩]
def state52 : List Endpoint := [⟨236, true, (164567/1000000)⟩, ⟨358, true, (7121/62500)⟩, ⟨38, true, (32509/250000)⟩, ⟨579, true, (169279/1000000)⟩, ⟨578, true, (148253/1000000)⟩, ⟨27, true, (221141/1000000)⟩, ⟨69, true, (122181/1000000)⟩, ⟨68, true, (98831/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 98, [91, 99, 87, 25, 17, 55, 77], ⟨146, true, (97567/500000)⟩⟩, ⟨.polynomial 77, [27, 93, 48, 13, 9, 1, 76], ⟨256, true, (175897/1000000)⟩⟩, ⟨.polynomial 78, [99, 3, 43, 28, 9, 90, 39], ⟨78, true, (209111/1000000)⟩⟩, ⟨.polynomial 30, [102, 89, 100, 92, 52, 90, 79], ⟨567, true, (176339/1000000)⟩⟩, ⟨.polynomial 90, [85, 15, 102, 47, 12, 91, 40], ⟨15, true, (189001/1000000)⟩⟩, ⟨.polynomial 79, [30, 38, 89, 107, 29, 93, 77], ⟨347, true, (137307/1000000)⟩⟩, ⟨.polynomial 91, [109, 45, 102, 12, 8, 98, 42], ⟨28, true, (37911/250000)⟩⟩, ⟨.polynomial 80, [110, 10, 26, 28, 34, 92, 84], ⟨279, true, (222509/1000000)⟩⟩]
def state53 : List Endpoint := [⟨279, true, (222509/1000000)⟩, ⟨28, true, (37911/250000)⟩, ⟨347, true, (137307/1000000)⟩, ⟨15, true, (189001/1000000)⟩, ⟨567, true, (176339/1000000)⟩, ⟨78, true, (209111/1000000)⟩, ⟨256, true, (175897/1000000)⟩, ⟨146, true, (97567/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨279, true, (222509/1000000)⟩, ⟨28, true, (37911/250000)⟩, ⟨347, true, (137307/1000000)⟩, ⟨15, true, (189001/1000000)⟩, ⟨567, true, (176339/1000000)⟩, ⟨78, true, (209111/1000000)⟩, ⟨256, true, (175897/1000000)⟩, ⟨146, true, (97567/500000)⟩, ⟨236, true, (164567/1000000)⟩, ⟨358, true, (7121/62500)⟩, ⟨38, true, (32509/250000)⟩, ⟨579, true, (169279/1000000)⟩, ⟨578, true, (148253/1000000)⟩, ⟨27, true, (221141/1000000)⟩, ⟨69, true, (122181/1000000)⟩, ⟨68, true, (98831/500000)⟩, ⟨345, true, (5499/40000)⟩, ⟨16, true, (100959/1000000)⟩, ⟨36, true, (220851/1000000)⟩, ⟨26, true, (136327/1000000)⟩, ⟨189, true, (409077/1000000)⟩, ⟨468, true, (340893/1000000)⟩, ⟨389, true, (151369/500000)⟩, ⟨246, true, (8141/25000)⟩, ⟨235, true, (355931/1000000)⟩, ⟨45, true, (27077/62500)⟩, ⟨35, true, (383913/500000)⟩, ⟨367, true, (76729/500000)⟩, ⟨167, true, (28063/250000)⟩, ⟨378, true, (58369/500000)⟩, ⟨456, true, (3863/15625)⟩, ⟨179, true, (223077/1000000)⟩, ⟨356, false, (277633/500000)⟩, ⟨689, true, (79733/200000)⟩, ⟨679, true, (180679/1000000)⟩, ⟨678, true, (113481/1000000)⟩, ⟨456, false, (183143/500000)⟩, ⟨568, false, (565379/1000000)⟩, ⟨458, false, (256257/1000000)⟩, ⟨45, false, (8647/15625)⟩, ⟨158, false, (81118407993/100000000000)⟩, ⟨457, false, (382978489661/2000000000000)⟩, ⟨349, false, (361868298531/500000000000)⟩, ⟨289, false, (431495601303/500000000000)⟩, ⟨249, false, (821670294943/1000000000000)⟩, ⟨89, false, (437571/500000)⟩, ⟨58, false, (437571/500000)⟩, ⟨57, false, (909835955961/2000000000000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨39, false, (207471852689/250000000000)⟩, ⟨13, false, (128009543153/200000000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨29, false, (630505137/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (453694776927/2000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 26, 27, 33, 34, 36, 39, 41, 42, 43, 45, 47, 48, 49, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 81, [30, 53, 21, 11, 58, 34, 37], ⟨479, true, (172453/1000000)⟩⟩, ⟨.polynomial 34, [14, 75, 70], ⟨24, true, (407141/1000000)⟩⟩, ⟨.polynomial 35, [21, 75, 8], ⟨25, true, (50653/125000)⟩⟩, ⟨.polynomial 36, [79, 77, 5], ⟨34, true, (271399/500000)⟩⟩, ⟨.polynomial 82, [29, 50, 42], ⟨48, false, (698167/1000000)⟩⟩, ⟨.polynomial 42, [78, 76, 9], ⟨57, true, (362339/1000000)⟩⟩, ⟨.polynomial 83, [23, 77, 34], ⟨17, true, (306211/1000000)⟩⟩, ⟨.polynomial 43, [78, 21, 41], ⟨79, true, (19793/50000)⟩⟩]
def state54 : List Endpoint := [⟨79, true, (19793/50000)⟩, ⟨17, true, (306211/1000000)⟩, ⟨57, true, (362339/1000000)⟩, ⟨48, false, (698167/1000000)⟩, ⟨34, true, (271399/500000)⟩, ⟨25, true, (50653/125000)⟩, ⟨24, true, (407141/1000000)⟩, ⟨479, true, (172453/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 95, [23, 22, 41], ⟨89, true, (179627/250000)⟩⟩, ⟨.polynomial 45, [17, 76, 70], ⟨123, true, (350567/1000000)⟩⟩, ⟨.polynomial 48, [72, 69, 21], ⟨359, true, (355279/1000000)⟩⟩, ⟨.polynomial 49, [15, 23, 46], ⟨568, true, (438073/1000000)⟩⟩, ⟨.polynomial 85, [1, 44], ⟨569, true, (162439/1000000)⟩⟩, ⟨.polynomial 86, [29], ⟨135, false, (34501/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 80, 28, 33, 40, 38, 3], ⟨356, true, (863/2000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [67, 81, 29, 34, 25, 85, 37], ⟨368, true, (31303/200000)⟩⟩]
def state55 : List Endpoint := [⟨368, true, (31303/200000)⟩, ⟨356, true, (863/2000)⟩, ⟨135, false, (34501/40000)⟩, ⟨569, true, (162439/1000000)⟩, ⟨568, true, (438073/1000000)⟩, ⟨359, true, (355279/1000000)⟩, ⟨123, true, (350567/1000000)⟩, ⟨89, true, (179627/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [67, 78, 10, 92, 67], ⟨37, false, (26001/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [68, 79, 11, 93, 68], ⟨357, false, (7861/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [69, 80, 12, 94, 21, 81], ⟨157, true, (27983/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [69, 80, 36, 37, 24, 48, 73], ⟨678, true, (22723/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [70, 81, 37, 38, 12, 79, 51], ⟨679, true, (181889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [71, 82, 38, 39, 12, 43, 41], ⟨689, true, (199921/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [61, 52, 95, 97, 20, 19], ⟨26, true, (136517/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,1, true⟩, [70, 27, 94, 96, 26, 16], ⟨16, true, (101237/1000000)⟩⟩]
def state56 : List Endpoint := [⟨16, true, (101237/1000000)⟩, ⟨26, true, (136517/1000000)⟩, ⟨689, true, (199921/500000)⟩, ⟨679, true, (181889/1000000)⟩, ⟨678, true, (22723/200000)⟩, ⟨157, true, (27983/100000)⟩, ⟨357, false, (7861/40000)⟩, ⟨37, false, (26001/62500)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,5, true⟩, [71, 28, 95, 97, 75, 6], ⟨356, false, (111053/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [72, 29, 96, 98, 74, 14, 84], ⟨369, false, (398933/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [72, 14, 41, 99, 98, 81, 46], ⟨169, true, (126589/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [73, 39, 32, 21, 99, 82, 47], ⟨179, true, (111933/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [73, 6, 42, 43, 53, 86, 85], ⟨456, true, (248447/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [73, 28, 29, 98, 99, 93, 51], ⟨378, true, (116739/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [72, 29, 89, 32, 38, 53, 96], ⟨267, true, (139947/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [73, 30, 90, 33, 92, 38, 4], ⟨167, true, (7031/62500)⟩⟩]
def state57 : List Endpoint := [⟨167, true, (7031/62500)⟩, ⟨267, true, (139947/1000000)⟩, ⟨378, true, (116739/1000000)⟩, ⟨456, true, (248447/1000000)⟩, ⟨179, true, (111933/500000)⟩, ⟨169, true, (126589/1000000)⟩, ⟨369, false, (398933/1000000)⟩, ⟨356, false, (111053/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [7, 36, 59, 94, 96, 90, 53], ⟨478, true, (134519/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [73, 87, 45, 14, 57, 23, 103], ⟨237, true, (170217/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [74, 88, 46, 15, 19, 95, 18], ⟨367, true, (76859/500000)⟩⟩, ⟨.polynomial 59, [12, 108, 41], ⟨25, true, (202707/500000)⟩⟩, ⟨.polynomial 2, [112, 30, 98], ⟨35, true, (76783/100000)⟩⟩, ⟨.polynomial 3, [112, 110, 8], ⟨45, true, (434447/1000000)⟩⟩, ⟨.polynomial 60, [112, 43, 5], ⟨48, true, (43663/100000)⟩⟩, ⟨.polynomial 94, [112, 54, 27], ⟨58, true, (145747/200000)⟩⟩]
def state58 : List Endpoint := [⟨58, true, (145747/200000)⟩, ⟨48, true, (43663/100000)⟩, ⟨45, true, (434447/1000000)⟩, ⟨35, true, (76783/100000)⟩, ⟨25, true, (202707/500000)⟩, ⟨367, true, (76859/500000)⟩, ⟨237, true, (170217/1000000)⟩, ⟨478, true, (134519/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨58, true, (145747/200000)⟩, ⟨48, true, (43663/100000)⟩, ⟨45, true, (434447/1000000)⟩, ⟨35, true, (76783/100000)⟩, ⟨25, true, (202707/500000)⟩, ⟨367, true, (76859/500000)⟩, ⟨237, true, (170217/1000000)⟩, ⟨478, true, (134519/1000000)⟩, ⟨167, true, (7031/62500)⟩, ⟨267, true, (139947/1000000)⟩, ⟨378, true, (116739/1000000)⟩, ⟨456, true, (248447/1000000)⟩, ⟨179, true, (111933/500000)⟩, ⟨369, false, (398933/1000000)⟩, ⟨356, false, (111053/200000)⟩, ⟨16, true, (101237/1000000)⟩, ⟨689, true, (199921/500000)⟩, ⟨679, true, (181889/1000000)⟩, ⟨678, true, (22723/200000)⟩, ⟨37, false, (26001/62500)⟩, ⟨356, true, (863/2000)⟩, ⟨135, false, (34501/40000)⟩, ⟨569, true, (162439/1000000)⟩, ⟨359, true, (355279/1000000)⟩, ⟨123, true, (350567/1000000)⟩, ⟨57, true, (362339/1000000)⟩, ⟨48, false, (698167/1000000)⟩, ⟨34, true, (271399/500000)⟩, ⟨24, true, (407141/1000000)⟩, ⟨28, true, (37911/250000)⟩, ⟨347, true, (137307/1000000)⟩, ⟨15, true, (189001/1000000)⟩, ⟨567, true, (176339/1000000)⟩, ⟨78, true, (209111/1000000)⟩, ⟨358, true, (7121/62500)⟩, ⟨578, true, (148253/1000000)⟩, ⟨69, true, (122181/1000000)⟩, ⟨68, true, (98831/500000)⟩, ⟨456, false, (183143/500000)⟩, ⟨568, false, (565379/1000000)⟩, ⟨458, false, (256257/1000000)⟩, ⟨45, false, (8647/15625)⟩, ⟨158, false, (81118407993/100000000000)⟩, ⟨457, false, (382978489661/2000000000000)⟩, ⟨349, false, (361868298531/500000000000)⟩, ⟨289, false, (431495601303/500000000000)⟩, ⟨89, false, (437571/500000)⟩, ⟨58, false, (437571/500000)⟩, ⟨57, false, (909835955961/2000000000000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨39, false, (207471852689/250000000000)⟩, ⟨13, false, (128009543153/200000000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨29, false, (630505137/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (453694776927/2000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 23, 25, 26, 27, 29, 30, 34, 35, 36, 38, 41, 42, 43, 44, 45, 49, 52, 54, 55, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 61, [15, 72, 8], ⟨17, true, (306733/1000000)⟩⟩, ⟨.polynomial 62, [73, 37, 18], ⟨79, true, (39707/100000)⟩⟩, ⟨.polynomial 96, [39, 38, 18], ⟨89, true, (143937/200000)⟩⟩, ⟨.polynomial 63, [9, 72, 66], ⟨235, true, (356217/1000000)⟩⟩, ⟨.polynomial 65, [74, 13, 61], ⟨246, true, (325947/1000000)⟩⟩, ⟨.polynomial 97, [35, 10, 62], ⟨346, true, (15361/40000)⟩⟩, ⟨.polynomial 68, [16, 66, 60], ⟨389, true, (302739/1000000)⟩⟩, ⟨.polynomial 69, [64, 14, 25], ⟨468, true, (170567/500000)⟩⟩]
def state59 : List Endpoint := [⟨468, true, (170567/500000)⟩, ⟨389, true, (302739/1000000)⟩, ⟨346, true, (15361/40000)⟩, ⟨246, true, (325947/1000000)⟩, ⟨235, true, (356217/1000000)⟩, ⟨89, true, (143937/200000)⟩, ⟨79, true, (39707/100000)⟩, ⟨17, true, (306733/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 88, [40, 43, 26], ⟨568, true, (438207/1000000)⟩⟩, ⟨.polynomial 70, [64, 21, 63], ⟨189, true, (204933/500000)⟩⟩, ⟨.polynomial 6, [38, 84, 14, 86, 51], ⟨26, true, (136549/1000000)⟩⟩, ⟨.polynomial 7, [14, 83, 88, 85, 59], ⟨36, true, (55213/250000)⟩⟩, ⟨.polynomial 73, [43, 84, 86, 11, 60], ⟨16, true, (3167/31250)⟩⟩, ⟨.polynomial 74, [16, 72, 15, 47, 60], ⟨345, true, (138157/1000000)⟩⟩, ⟨.polynomial 12, [17, 70, 45, 37, 35], ⟨59, true, (502/3125)⟩⟩, ⟨.polynomial 89, [91, 6, 89, 7, 53], ⟨68, true, (98937/500000)⟩⟩]
def state60 : List Endpoint := [⟨68, true, (98937/500000)⟩, ⟨59, true, (502/3125)⟩, ⟨345, true, (138157/1000000)⟩, ⟨16, true, (3167/31250)⟩, ⟨36, true, (55213/250000)⟩, ⟨26, true, (136549/1000000)⟩, ⟨189, true, (204933/500000)⟩, ⟨568, true, (438207/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 75, [90, 32, 0, 38, 55], ⟨69, true, (122621/1000000)⟩⟩, ⟨.polynomial 18, [92, 86, 42, 87, 60], ⟨27, true, (221143/1000000)⟩⟩, ⟨.polynomial 76, [43, 28, 51, 81, 37], ⟨578, true, (148423/1000000)⟩⟩, ⟨.polynomial 19, [44, 79, 17, 82, 38], ⟨579, true, (33953/200000)⟩⟩, ⟨.polynomial 23, [49, 13, 17, 91, 65], ⟨38, true, (130753/1000000)⟩⟩, ⟨.polynomial 24, [0, 80, 21, 86, 47], ⟨358, true, (14311/125000)⟩⟩, ⟨.polynomial 26, [46, 98, 84, 50, 90, 49, 71], ⟨236, true, (10291/62500)⟩⟩, ⟨.polynomial 98, [89, 97, 85, 25, 17, 54, 75], ⟨146, true, (97977/500000)⟩⟩]
def state61 : List Endpoint := [⟨146, true, (97977/500000)⟩, ⟨236, true, (10291/62500)⟩, ⟨358, true, (14311/125000)⟩, ⟨38, true, (130753/1000000)⟩, ⟨579, true, (33953/200000)⟩, ⟨578, true, (148423/1000000)⟩, ⟨27, true, (221143/1000000)⟩, ⟨69, true, (122621/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 77, [27, 91, 47, 13, 9, 1, 74], ⟨256, true, (1411/8000)⟩⟩, ⟨.polynomial 78, [97, 3, 43, 28, 9, 88, 39], ⟨78, true, (8377/40000)⟩⟩, ⟨.polynomial 30, [100, 87, 98, 90, 51, 88, 77], ⟨567, true, (8817/50000)⟩⟩, ⟨.polynomial 90, [83, 15, 100, 47, 12, 89, 40], ⟨15, true, (94763/500000)⟩⟩, ⟨.polynomial 79, [30, 38, 87, 105, 29, 91, 75], ⟨347, true, (3439/25000)⟩⟩, ⟨.polynomial 91, [107, 45, 100, 12, 8, 96, 42], ⟨28, true, (76139/500000)⟩⟩, ⟨.polynomial 81, [41, 84, 22, 10, 89, 47, 69], ⟨479, true, (86609/500000)⟩⟩, ⟨.polynomial 34, [13, 106, 101], ⟨24, true, (407143/1000000)⟩⟩]
def state62 : List Endpoint := [⟨24, true, (407143/1000000)⟩, ⟨479, true, (86609/500000)⟩, ⟨28, true, (76139/500000)⟩, ⟨347, true, (3439/25000)⟩, ⟨15, true, (94763/500000)⟩, ⟨567, true, (8817/50000)⟩, ⟨78, true, (8377/40000)⟩, ⟨256, true, (1411/8000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨24, true, (407143/1000000)⟩, ⟨479, true, (86609/500000)⟩, ⟨28, true, (76139/500000)⟩, ⟨347, true, (3439/25000)⟩, ⟨15, true, (94763/500000)⟩, ⟨567, true, (8817/50000)⟩, ⟨78, true, (8377/40000)⟩, ⟨256, true, (1411/8000)⟩, ⟨146, true, (97977/500000)⟩, ⟨236, true, (10291/62500)⟩, ⟨358, true, (14311/125000)⟩, ⟨38, true, (130753/1000000)⟩, ⟨579, true, (33953/200000)⟩, ⟨578, true, (148423/1000000)⟩, ⟨69, true, (122621/1000000)⟩, ⟨68, true, (98937/500000)⟩, ⟨345, true, (138157/1000000)⟩, ⟨16, true, (3167/31250)⟩, ⟨36, true, (55213/250000)⟩, ⟨26, true, (136549/1000000)⟩, ⟨189, true, (204933/500000)⟩, ⟨468, true, (170567/500000)⟩, ⟨389, true, (302739/1000000)⟩, ⟨246, true, (325947/1000000)⟩, ⟨235, true, (356217/1000000)⟩, ⟨45, true, (434447/1000000)⟩, ⟨35, true, (76783/100000)⟩, ⟨367, true, (76859/500000)⟩, ⟨167, true, (7031/62500)⟩, ⟨378, true, (116739/1000000)⟩, ⟨456, true, (248447/1000000)⟩, ⟨179, true, (111933/500000)⟩, ⟨356, false, (111053/200000)⟩, ⟨689, true, (199921/500000)⟩, ⟨679, true, (181889/1000000)⟩, ⟨678, true, (22723/200000)⟩, ⟨456, false, (183143/500000)⟩, ⟨568, false, (565379/1000000)⟩, ⟨458, false, (256257/1000000)⟩, ⟨45, false, (8647/15625)⟩, ⟨158, false, (81118407993/100000000000)⟩, ⟨349, false, (361868298531/500000000000)⟩, ⟨289, false, (431495601303/500000000000)⟩, ⟨89, false, (437571/500000)⟩, ⟨58, false, (437571/500000)⟩, ⟨57, false, (909835955961/2000000000000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨39, false, (207471852689/250000000000)⟩, ⟨13, false, (128009543153/200000000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨29, false, (630505137/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 24, 25, 27, 28, 34, 35, 37, 40, 42, 43, 44, 46, 48, 49, 50, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 35, [19, 70, 7], ⟨25, true, (101481/250000)⟩⟩, ⟨.polynomial 36, [74, 72, 4], ⟨34, true, (543051/1000000)⟩⟩, ⟨.polynomial 82, [27, 46, 40], ⟨48, false, (87119/125000)⟩⟩, ⟨.polynomial 42, [73, 71, 8], ⟨57, true, (18117/50000)⟩⟩, ⟨.polynomial 83, [21, 72, 32], ⟨17, true, (7671/25000)⟩⟩, ⟨.polynomial 43, [73, 19, 39], ⟨79, true, (39751/100000)⟩⟩, ⟨.polynomial 95, [21, 20, 39], ⟨89, true, (720337/1000000)⟩⟩, ⟨.polynomial 45, [16, 71, 65], ⟨123, true, (5479/15625)⟩⟩]
def state63 : List Endpoint := [⟨123, true, (5479/15625)⟩, ⟨89, true, (720337/1000000)⟩, ⟨79, true, (39751/100000)⟩, ⟨17, true, (7671/25000)⟩, ⟨57, true, (18117/50000)⟩, ⟨48, false, (87119/125000)⟩, ⟨34, true, (543051/1000000)⟩, ⟨25, true, (101481/250000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 48, [67, 65, 20], ⟨359, true, (71153/200000)⟩⟩, ⟨.polynomial 49, [14, 22, 44], ⟨568, true, (219189/500000)⟩⟩, ⟨.polynomial 85, [1, 42], ⟨569, true, (81331/500000)⟩⟩, ⟨.polynomial 86, [27], ⟨135, false, (861843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [62, 75, 26, 31, 38, 36, 3], ⟨356, true, (431849/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [63, 76, 27, 32, 24, 80, 35], ⟨368, true, (156739/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [63, 73, 10, 87, 63], ⟨37, false, (83203/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [64, 74, 11, 88, 19, 75], ⟨157, true, (279887/1000000)⟩⟩]
def state64 : List Endpoint := [⟨157, true, (279887/1000000)⟩, ⟨37, false, (83203/200000)⟩, ⟨368, true, (156739/1000000)⟩, ⟨356, true, (431849/1000000)⟩, ⟨135, false, (861843/1000000)⟩, ⟨569, true, (81331/500000)⟩, ⟨568, true, (219189/500000)⟩, ⟨359, true, (71153/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [64, 74, 33, 34, 22, 45, 68], ⟨678, true, (4547/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [65, 75, 34, 35, 11, 74, 48], ⟨679, true, (182401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [66, 76, 35, 36, 11, 40, 38], ⟨689, true, (400381/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [58, 49, 89, 91, 19, 18], ⟨26, true, (27327/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,1, true⟩, [65, 25, 88, 90, 24, 15], ⟨16, true, (101473/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [66, 26, 89, 91, 68, 12, 78], ⟨369, false, (199417/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [66, 12, 37, 92, 91, 75, 42], ⟨169, true, (7917/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [67, 36, 29, 19, 92, 76, 43], ⟨179, true, (224193/1000000)⟩⟩]
def state65 : List Endpoint := [⟨179, true, (224193/1000000)⟩, ⟨169, true, (7917/62500)⟩, ⟨369, false, (199417/500000)⟩, ⟨16, true, (101473/1000000)⟩, ⟨26, true, (27327/200000)⟩, ⟨689, true, (400381/1000000)⟩, ⟨679, true, (182401/1000000)⟩, ⟨678, true, (4547/40000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [67, 5, 38, 39, 49, 80, 79], ⟨456, true, (249213/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [66, 26, 82, 28, 34, 48, 88], ⟨267, true, (140083/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [67, 27, 83, 29, 84, 34, 3], ⟨167, true, (112629/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [59, 32, 54, 86, 88, 83, 48], ⟨478, true, (134559/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [68, 80, 41, 12, 52, 20, 95], ⟨237, true, (2129/12500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [69, 81, 42, 13, 16, 87, 15], ⟨367, true, (1923/12500)⟩⟩, ⟨.polynomial 59, [10, 100, 37], ⟨25, true, (40601/100000)⟩⟩, ⟨.polynomial 2, [104, 27, 90], ⟨35, true, (767831/1000000)⟩⟩]
def state66 : List Endpoint := [⟨35, true, (767831/1000000)⟩, ⟨25, true, (40601/100000)⟩, ⟨367, true, (1923/12500)⟩, ⟨237, true, (2129/12500)⟩, ⟨478, true, (134559/1000000)⟩, ⟨167, true, (112629/1000000)⟩, ⟨267, true, (140083/1000000)⟩, ⟨456, true, (249213/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 3, [104, 102, 7], ⟨45, true, (435213/1000000)⟩⟩, ⟨.polynomial 60, [104, 39, 5], ⟨48, true, (54623/125000)⟩⟩, ⟨.polynomial 94, [104, 49, 24], ⟨58, true, (182313/250000)⟩⟩, ⟨.polynomial 61, [14, 103, 8], ⟨17, true, (153551/500000)⟩⟩, ⟨.polynomial 62, [104, 50, 18], ⟨79, true, (199011/500000)⟩⟩, ⟨.polynomial 96, [52, 51, 18], ⟨89, true, (180219/250000)⟩⟩, ⟨.polynomial 63, [9, 103, 97], ⟨235, true, (2227/6250)⟩⟩, ⟨.polynomial 65, [105, 13, 93], ⟨246, true, (326083/1000000)⟩⟩]
def state67 : List Endpoint := [⟨246, true, (326083/1000000)⟩, ⟨235, true, (2227/6250)⟩, ⟨89, true, (180219/250000)⟩, ⟨79, true, (199011/500000)⟩, ⟨17, true, (153551/500000)⟩, ⟨58, true, (182313/250000)⟩, ⟨48, true, (54623/125000)⟩, ⟨45, true, (435213/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨246, true, (326083/1000000)⟩, ⟨235, true, (2227/6250)⟩, ⟨89, true, (180219/250000)⟩, ⟨79, true, (199011/500000)⟩, ⟨17, true, (153551/500000)⟩, ⟨58, true, (182313/250000)⟩, ⟨48, true, (54623/125000)⟩, ⟨45, true, (435213/1000000)⟩, ⟨35, true, (767831/1000000)⟩, ⟨25, true, (40601/100000)⟩, ⟨367, true, (1923/12500)⟩, ⟨478, true, (134559/1000000)⟩, ⟨167, true, (112629/1000000)⟩, ⟨456, true, (249213/1000000)⟩, ⟨179, true, (224193/1000000)⟩, ⟨369, false, (199417/500000)⟩, ⟨689, true, (400381/1000000)⟩, ⟨679, true, (182401/1000000)⟩, ⟨678, true, (4547/40000)⟩, ⟨37, false, (83203/200000)⟩, ⟨356, true, (431849/1000000)⟩, ⟨135, false, (861843/1000000)⟩, ⟨569, true, (81331/500000)⟩, ⟨359, true, (71153/200000)⟩, ⟨123, true, (5479/15625)⟩, ⟨57, true, (18117/50000)⟩, ⟨48, false, (87119/125000)⟩, ⟨34, true, (543051/1000000)⟩, ⟨24, true, (407143/1000000)⟩, ⟨28, true, (76139/500000)⟩, ⟨347, true, (3439/25000)⟩, ⟨15, true, (94763/500000)⟩, ⟨567, true, (8817/50000)⟩, ⟨78, true, (8377/40000)⟩, ⟨358, true, (14311/125000)⟩, ⟨578, true, (148423/1000000)⟩, ⟨389, true, (302739/1000000)⟩, ⟨378, true, (116739/1000000)⟩, ⟨356, false, (111053/200000)⟩, ⟨456, false, (183143/500000)⟩, ⟨568, false, (565379/1000000)⟩, ⟨458, false, (256257/1000000)⟩, ⟨45, false, (8647/15625)⟩, ⟨158, false, (81118407993/100000000000)⟩, ⟨349, false, (361868298531/500000000000)⟩, ⟨289, false, (431495601303/500000000000)⟩, ⟨89, false, (437571/500000)⟩, ⟨58, false, (437571/500000)⟩, ⟨57, false, (909835955961/2000000000000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨39, false, (207471852689/250000000000)⟩, ⟨13, false, (128009543153/200000000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨29, false, (630505137/1250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 21, 22, 23, 25, 27, 28, 29, 31, 32, 36, 37, 38, 40, 42, 43, 44, 45, 46, 50, 53, 62, 69, 72, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 97, [30, 10, 57], ⟨346, true, (961/2500)⟩⟩, ⟨.polynomial 69, [58, 12, 19], ⟨468, true, (170617/500000)⟩⟩, ⟨.polynomial 88, [34, 37, 20], ⟨568, true, (219219/500000)⟩⟩, ⟨.polynomial 70, [58, 17, 57], ⟨189, true, (410193/1000000)⟩⟩, ⟨.polynomial 6, [32, 76, 13, 78, 46], ⟨26, true, (2733/20000)⟩⟩, ⟨.polynomial 7, [13, 75, 80, 77, 53], ⟨36, true, (220853/1000000)⟩⟩, ⟨.polynomial 73, [37, 76, 78, 10, 54], ⟨16, true, (50763/500000)⟩⟩, ⟨.polynomial 74, [15, 66, 14, 41, 54], ⟨345, true, (138531/1000000)⟩⟩]
def state68 : List Endpoint := [⟨345, true, (138531/1000000)⟩, ⟨16, true, (50763/500000)⟩, ⟨36, true, (220853/1000000)⟩, ⟨26, true, (2733/20000)⟩, ⟨189, true, (410193/1000000)⟩, ⟨568, true, (219219/500000)⟩, ⟨468, true, (170617/500000)⟩, ⟨346, true, (961/2500)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 12, [16, 64, 39, 31, 29], ⟨59, true, (16109/100000)⟩⟩, ⟨.polynomial 89, [83, 6, 81, 7, 48], ⟨68, true, (98979/500000)⟩⟩, ⟨.polynomial 75, [82, 26, 0, 32, 50], ⟨69, true, (30703/250000)⟩⟩, ⟨.polynomial 76, [36, 48, 44, 73, 30], ⟨578, true, (74247/500000)⟩⟩, ⟨.polynomial 19, [37, 72, 15, 74, 31], ⟨579, true, (84989/500000)⟩⟩, ⟨.polynomial 23, [42, 49, 15, 82, 58], ⟨38, true, (4097/31250)⟩⟩, ⟨.polynomial 24, [0, 73, 19, 78, 40], ⟨358, true, (28701/250000)⟩⟩, ⟨.polynomial 26, [39, 89, 76, 43, 82, 42, 64], ⟨236, true, (164699/1000000)⟩⟩]
def state69 : List Endpoint := [⟨236, true, (164699/1000000)⟩, ⟨358, true, (28701/250000)⟩, ⟨38, true, (4097/31250)⟩, ⟨579, true, (84989/500000)⟩, ⟨578, true, (74247/500000)⟩, ⟨69, true, (30703/250000)⟩, ⟨68, true, (98979/500000)⟩, ⟨59, true, (16109/100000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 98, [81, 88, 77, 23, 15, 47, 68], ⟨146, true, (196349/1000000)⟩⟩, ⟨.polynomial 77, [25, 83, 40, 12, 8, 1, 67], ⟨256, true, (44149/250000)⟩⟩, ⟨.polynomial 78, [88, 3, 36, 26, 8, 80, 56], ⟨78, true, (8383/40000)⟩⟩, ⟨.polynomial 90, [75, 13, 90, 39, 10, 80, 34], ⟨15, true, (189759/1000000)⟩⟩, ⟨.polynomial 79, [27, 57, 79, 95, 26, 82, 67], ⟨347, true, (1377/10000)⟩⟩, ⟨.polynomial 91, [97, 37, 90, 10, 7, 87, 36], ⟨28, true, (19071/125000)⟩⟩, ⟨.polynomial 81, [35, 76, 20, 9, 81, 39, 62], ⟨479, true, (86793/500000)⟩⟩, ⟨.polynomial 35, [18, 95, 5], ⟨25, true, (203123/500000)⟩⟩]
def state70 : List Endpoint := [⟨25, true, (203123/500000)⟩, ⟨479, true, (86793/500000)⟩, ⟨28, true, (19071/125000)⟩, ⟨347, true, (1377/10000)⟩, ⟨15, true, (189759/1000000)⟩, ⟨78, true, (8383/40000)⟩, ⟨256, true, (44149/250000)⟩, ⟨146, true, (196349/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 36, [99, 97, 3], ⟨34, true, (543191/1000000)⟩⟩, ⟨.polynomial 82, [32, 72, 66], ⟨48, false, (348093/500000)⟩⟩, ⟨.polynomial 83, [19, 96, 38], ⟨17, true, (61431/200000)⟩⟩, ⟨.polynomial 43, [97, 16, 44], ⟨79, true, (398213/1000000)⟩⟩, ⟨.polynomial 95, [18, 17, 44], ⟨89, true, (721151/1000000)⟩⟩, ⟨.polynomial 45, [13, 96, 90], ⟨123, true, (350699/1000000)⟩⟩, ⟨.polynomial 48, [92, 90, 17], ⟨359, true, (177989/500000)⟩⟩, ⟨.polynomial 49, [63, 19, 49], ⟨568, true, (438509/1000000)⟩⟩]
def state71 : List Endpoint := [⟨568, true, (438509/1000000)⟩, ⟨359, true, (177989/500000)⟩, ⟨123, true, (350699/1000000)⟩, ⟨89, true, (721151/1000000)⟩, ⟨79, true, (398213/1000000)⟩, ⟨17, true, (61431/200000)⟩, ⟨48, false, (348093/500000)⟩, ⟨34, true, (543191/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 85, [1, 70], ⟨569, true, (162759/1000000)⟩⟩, ⟨.polynomial 86, [25], ⟨135, false, (861469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [87, 100, 23, 29, 42, 35, 3], ⟨356, true, (431997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,8, false⟩, [88, 101, 24, 30, 21, 104, 71], ⟨368, true, (78423/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [88, 98, 61, 111, 16, 99], ⟨157, true, (34989/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [88, 98, 30, 31, 18, 74, 92], ⟨678, true, (14213/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [89, 99, 31, 32, 10, 98, 52], ⟨679, true, (182617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [90, 100, 32, 33, 10, 75, 35], ⟨689, true, (100153/250000)⟩⟩]
def state72 : List Endpoint := [⟨689, true, (100153/250000)⟩, ⟨679, true, (182617/1000000)⟩, ⟨678, true, (14213/125000)⟩, ⟨157, true, (34989/125000)⟩, ⟨368, true, (78423/500000)⟩, ⟨356, true, (431997/1000000)⟩, ⟨135, false, (861469/1000000)⟩, ⟨569, true, (162759/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨689, true, (100153/250000)⟩, ⟨679, true, (182617/1000000)⟩, ⟨678, true, (14213/125000)⟩, ⟨157, true, (34989/125000)⟩, ⟨368, true, (78423/500000)⟩, ⟨356, true, (431997/1000000)⟩, ⟨135, false, (861469/1000000)⟩, ⟨569, true, (162759/1000000)⟩, ⟨568, true, (438509/1000000)⟩, ⟨359, true, (177989/500000)⟩, ⟨123, true, (350699/1000000)⟩, ⟨17, true, (61431/200000)⟩, ⟨48, false, (348093/500000)⟩, ⟨34, true, (543191/1000000)⟩, ⟨25, true, (203123/500000)⟩, ⟨479, true, (86793/500000)⟩, ⟨28, true, (19071/125000)⟩, ⟨347, true, (1377/10000)⟩, ⟨15, true, (189759/1000000)⟩, ⟨78, true, (8383/40000)⟩, ⟨256, true, (44149/250000)⟩, ⟨146, true, (196349/1000000)⟩, ⟨236, true, (164699/1000000)⟩, ⟨358, true, (28701/250000)⟩, ⟨578, true, (74247/500000)⟩, ⟨69, true, (30703/250000)⟩, ⟨68, true, (98979/500000)⟩, ⟨345, true, (138531/1000000)⟩, ⟨36, true, (220853/1000000)⟩, ⟨189, true, (410193/1000000)⟩, ⟨468, true, (170617/500000)⟩, ⟨246, true, (326083/1000000)⟩, ⟨45, true, (435213/1000000)⟩, ⟨35, true, (767831/1000000)⟩, ⟨367, true, (1923/12500)⟩, ⟨456, true, (249213/1000000)⟩, ⟨37, false, (83203/200000)⟩, ⟨57, true, (18117/50000)⟩, ⟨24, true, (407143/1000000)⟩, ⟨567, true, (8817/50000)⟩, ⟨389, true, (302739/1000000)⟩, ⟨378, true, (116739/1000000)⟩, ⟨456, false, (183143/500000)⟩, ⟨568, false, (565379/1000000)⟩, ⟨45, false, (8647/15625)⟩, ⟨158, false, (81118407993/100000000000)⟩, ⟨349, false, (361868298531/500000000000)⟩, ⟨289, false, (431495601303/500000000000)⟩, ⟨89, false, (437571/500000)⟩, ⟨58, false, (437571/500000)⟩, ⟨57, false, (909835955961/2000000000000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨39, false, (207471852689/250000000000)⟩, ⟨13, false, (128009543153/200000000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 32, 34, 36, 38, 40, 47, 48, 50, 53, 59, 65, 68, 72, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [44, 35, 73, 75, 38, 14], ⟨26, true, (136689/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [45, 36, 74, 76, 55, 28], ⟨356, false, (277607/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,1, true⟩, [52, 41, 73, 75, 20, 13], ⟨16, true, (20317/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [52, 11, 29, 76, 75, 60, 32], ⟨169, true, (126707/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [53, 28, 23, 41, 76, 61, 33], ⟨179, true, (224329/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [53, 5, 30, 31, 37, 65, 64], ⟨456, true, (124827/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [52, 21, 67, 23, 28, 37, 73], ⟨267, true, (140147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [53, 22, 68, 24, 69, 28, 3], ⟨167, true, (112693/1000000)⟩⟩]
def state73 : List Endpoint := [⟨167, true, (112693/1000000)⟩, ⟨267, true, (140147/1000000)⟩, ⟨456, true, (124827/500000)⟩, ⟨179, true, (224329/1000000)⟩, ⟨169, true, (126707/1000000)⟩, ⟨16, true, (20317/200000)⟩, ⟨356, false, (277607/500000)⟩, ⟨26, true, (136689/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [6, 47, 42, 71, 73, 68, 38], ⟨478, true, (134579/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [54, 65, 33, 12, 14, 71, 13], ⟨367, true, (19237/125000)⟩⟩, ⟨.polynomial 59, [9, 83, 30], ⟨25, true, (81257/200000)⟩⟩, ⟨.polynomial 3, [86, 84, 5], ⟨45, true, (217827/500000)⟩⟩, ⟨.polynomial 60, [86, 31, 3], ⟨48, true, (218577/500000)⟩⟩, ⟨.polynomial 94, [86, 39, 21], ⟨58, true, (729467/1000000)⟩⟩, ⟨.polynomial 61, [11, 85, 6], ⟨17, true, (153639/500000)⟩⟩, ⟨.polynomial 62, [86, 40, 16], ⟨79, true, (398429/1000000)⟩⟩]
def state74 : List Endpoint := [⟨79, true, (398429/1000000)⟩, ⟨17, true, (153639/500000)⟩, ⟨58, true, (729467/1000000)⟩, ⟨48, true, (218577/500000)⟩, ⟨45, true, (217827/500000)⟩, ⟨25, true, (81257/200000)⟩, ⟨367, true, (19237/125000)⟩, ⟨478, true, (134579/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 96, [42, 41, 16], ⟨89, true, (360691/500000)⟩⟩, ⟨.polynomial 65, [86, 10, 75], ⟨246, true, (326147/1000000)⟩⟩, ⟨.polynomial 97, [35, 8, 76], ⟨346, true, (96149/250000)⟩⟩, ⟨.polynomial 69, [77, 10, 21], ⟨468, true, (341283/1000000)⟩⟩, ⟨.polynomial 88, [59, 44, 22], ⟨568, true, (219269/500000)⟩⟩, ⟨.polynomial 70, [77, 16, 76], ⟨189, true, (410329/1000000)⟩⟩, ⟨.polynomial 6, [60, 95, 11, 97, 66], ⟨26, true, (17087/125000)⟩⟩, ⟨.polynomial 73, [41, 94, 96, 8, 73], ⟨16, true, (10161/100000)⟩⟩]
def state75 : List Endpoint := [⟨16, true, (10161/100000)⟩, ⟨26, true, (17087/125000)⟩, ⟨189, true, (410329/1000000)⟩, ⟨568, true, (219269/500000)⟩, ⟨468, true, (341283/1000000)⟩, ⟨346, true, (96149/250000)⟩, ⟨246, true, (326147/1000000)⟩, ⟨89, true, (360691/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 74, [57, 84, 12, 47, 73], ⟨345, true, (69373/500000)⟩⟩, ⟨.polynomial 12, [58, 82, 43, 34, 31], ⟨59, true, (161303/1000000)⟩⟩, ⟨.polynomial 89, [101, 5, 99, 6, 68], ⟨68, true, (49499/250000)⟩⟩, ⟨.polynomial 75, [100, 27, 0, 34, 70], ⟨69, true, (24579/200000)⟩⟩, ⟨.polynomial 76, [65, 69, 47, 91, 64], ⟨578, true, (148527/1000000)⟩⟩, ⟨.polynomial 19, [66, 90, 13, 92, 65], ⟨579, true, (170069/1000000)⟩⟩, ⟨.polynomial 23, [46, 70, 13, 100, 77], ⟨38, true, (6563/50000)⟩⟩, ⟨.polynomial 24, [0, 91, 17, 96, 43], ⟨358, true, (5749/50000)⟩⟩]
def state76 : List Endpoint := [⟨358, true, (5749/50000)⟩, ⟨38, true, (6563/50000)⟩, ⟨579, true, (170069/1000000)⟩, ⟨578, true, (148527/1000000)⟩, ⟨69, true, (24579/200000)⟩, ⟨68, true, (49499/250000)⟩, ⟨59, true, (161303/1000000)⟩, ⟨345, true, (69373/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨358, true, (5749/50000)⟩, ⟨579, true, (170069/1000000)⟩, ⟨578, true, (148527/1000000)⟩, ⟨69, true, (24579/200000)⟩, ⟨68, true, (49499/250000)⟩, ⟨59, true, (161303/1000000)⟩, ⟨345, true, (69373/500000)⟩, ⟨16, true, (10161/100000)⟩, ⟨26, true, (17087/125000)⟩, ⟨189, true, (410329/1000000)⟩, ⟨468, true, (341283/1000000)⟩, ⟨346, true, (96149/250000)⟩, ⟨246, true, (326147/1000000)⟩, ⟨48, true, (218577/500000)⟩, ⟨45, true, (217827/500000)⟩, ⟨367, true, (19237/125000)⟩, ⟨456, true, (124827/500000)⟩, ⟨179, true, (224329/1000000)⟩, ⟨356, false, (277607/500000)⟩, ⟨689, true, (100153/250000)⟩, ⟨679, true, (182617/1000000)⟩, ⟨678, true, (14213/125000)⟩, ⟨359, true, (177989/500000)⟩, ⟨123, true, (350699/1000000)⟩, ⟨34, true, (543191/1000000)⟩, ⟨15, true, (189759/1000000)⟩, ⟨36, true, (220853/1000000)⟩, ⟨35, true, (767831/1000000)⟩, ⟨37, false, (83203/200000)⟩, ⟨57, true, (18117/50000)⟩, ⟨24, true, (407143/1000000)⟩, ⟨567, true, (8817/50000)⟩, ⟨389, true, (302739/1000000)⟩, ⟨378, true, (116739/1000000)⟩, ⟨456, false, (183143/500000)⟩, ⟨568, false, (565379/1000000)⟩, ⟨45, false, (8647/15625)⟩, ⟨349, false, (361868298531/500000000000)⟩, ⟨89, false, (437571/500000)⟩, ⟨58, false, (437571/500000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨39, false, (207471852689/250000000000)⟩, ⟨13, false, (128009543153/200000000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 19, 20, 22, 26, 27, 30, 32, 33, 34, 41, 42, 45, 50, 60, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 26, [23, 64, 51, 30, 57, 24, 40], ⟨236, true, (82361/500000)⟩⟩, ⟨.polynomial 98, [56, 63, 52, 15, 12, 26, 44], ⟨146, true, (196541/1000000)⟩⟩, ⟨.polynomial 77, [29, 58, 24, 10, 7, 1, 43], ⟨256, true, (176697/1000000)⟩⟩, ⟨.polynomial 78, [63, 3, 24, 30, 7, 55, 21], ⟨78, true, (20967/100000)⟩⟩, ⟨.polynomial 79, [18, 37, 53, 69, 17, 56, 43], ⟨347, true, (137777/1000000)⟩⟩, ⟨.polynomial 81, [21, 49, 15, 6, 54, 25, 40], ⟨479, true, (43441/250000)⟩⟩, ⟨.polynomial 35, [14, 68, 3], ⟨25, true, (406393/1000000)⟩⟩, ⟨.polynomial 36, [72, 70, 2], ⟨34, true, (135817/250000)⟩⟩]
def state77 : List Endpoint := [⟨34, true, (135817/250000)⟩, ⟨25, true, (406393/1000000)⟩, ⟨479, true, (43441/250000)⟩, ⟨347, true, (137777/1000000)⟩, ⟨78, true, (20967/100000)⟩, ⟨256, true, (176697/1000000)⟩, ⟨146, true, (196541/1000000)⟩, ⟨236, true, (82361/500000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 43, [68, 11, 28], ⟨79, true, (24907/62500)⟩⟩, ⟨.polynomial 95, [13, 12, 28], ⟨89, true, (721503/1000000)⟩⟩, ⟨.polynomial 45, [9, 67, 61], ⟨123, true, (175361/500000)⟩⟩, ⟨.polynomial 48, [63, 61, 12], ⟨359, true, (356069/1000000)⟩⟩, ⟨.polynomial 49, [43, 14, 33], ⟨568, true, (438571/1000000)⟩⟩, ⟨.polynomial 85, [1, 31], ⟨569, true, (162819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [56, 65, 21, 40, 10, 47, 59], ⟨678, true, (113721/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [57, 66, 22, 41, 6, 65, 32], ⟨679, true, (182707/1000000)⟩⟩]
def state78 : List Endpoint := [⟨679, true, (182707/1000000)⟩, ⟨678, true, (113721/1000000)⟩, ⟨569, true, (162819/1000000)⟩, ⟨568, true, (438571/1000000)⟩, ⟨359, true, (356069/1000000)⟩, ⟨123, true, (175361/500000)⟩, ⟨89, true, (721503/1000000)⟩, ⟨79, true, (24907/62500)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [58, 67, 23, 42, 6, 48, 25], ⟨689, true, (40071/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [53, 33, 79, 81, 47, 10], ⟨26, true, (68357/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [54, 34, 80, 82, 61, 24], ⟨356, false, (277589/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [58, 6, 23, 81, 80, 65, 28], ⟨169, true, (63361/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [58, 3, 23, 24, 34, 69, 68], ⟨456, true, (124947/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [58, 15, 71, 16, 20, 33, 77], ⟨267, true, (140179/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 16, 72, 17, 73, 20, 2], ⟨167, true, (28181/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [4, 54, 38, 75, 77, 72, 33], ⟨478, true, (13459/100000)⟩⟩]
def state79 : List Endpoint := [⟨478, true, (13459/100000)⟩, ⟨167, true, (28181/250000)⟩, ⟨267, true, (140179/1000000)⟩, ⟨456, true, (124947/500000)⟩, ⟨169, true, (63361/500000)⟩, ⟨356, false, (277589/500000)⟩, ⟨26, true, (68357/500000)⟩, ⟨689, true, (40071/100000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨478, true, (13459/100000)⟩, ⟨167, true, (28181/250000)⟩, ⟨267, true, (140179/1000000)⟩, ⟨456, true, (124947/500000)⟩, ⟨169, true, (63361/500000)⟩, ⟨26, true, (68357/500000)⟩, ⟨689, true, (40071/100000)⟩, ⟨679, true, (182707/1000000)⟩, ⟨678, true, (113721/1000000)⟩, ⟨569, true, (162819/1000000)⟩, ⟨123, true, (175361/500000)⟩, ⟨34, true, (135817/250000)⟩, ⟨78, true, (20967/100000)⟩, ⟨256, true, (176697/1000000)⟩, ⟨358, true, (5749/50000)⟩, ⟨578, true, (148527/1000000)⟩, ⟨69, true, (24579/200000)⟩, ⟨35, true, (767831/1000000)⟩, ⟨37, false, (83203/200000)⟩, ⟨57, true, (18117/50000)⟩, ⟨24, true, (407143/1000000)⟩, ⟨567, true, (8817/50000)⟩, ⟨378, true, (116739/1000000)⟩, ⟨456, false, (183143/500000)⟩, ⟨568, false, (565379/1000000)⟩, ⟨45, false, (8647/15625)⟩, ⟨58, false, (437571/500000)⟩, ⟨14, false, (734543/1000000)⟩, ⟨35, false, (174271/200000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (624428403453/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (4968698347/8000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (78122900657/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 16, 20, 21, 24, 26, 27, 51, 52, 53, 54, 55, 57, 58, 59, 60, 63, 64, 67, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 58, [31, 1], ⟨124, true, (356287/500000)⟩⟩, ⟨.polynomial 59, [6, 45, 14], ⟨25, true, (406411/1000000)⟩⟩, ⟨.polynomial 3, [48, 46, 5], ⟨45, true, (217947/500000)⟩⟩, ⟨.polynomial 62, [46, 19, 10], ⟨79, true, (199301/500000)⟩⟩, ⟨.polynomial 65, [45, 6, 35], ⟨246, true, (326179/1000000)⟩⟩, ⟨.polynomial 66, [45, 44, 9], ⟨129, true, (156361/500000)⟩⟩, ⟨.polynomial 69, [37, 6, 14], ⟨468, true, (341311/1000000)⟩⟩, ⟨.polynomial 88, [28, 22, 15], ⟨568, true, (109647/250000)⟩⟩]
def state80 : List Endpoint := [⟨568, true, (109647/250000)⟩, ⟨468, true, (341311/1000000)⟩, ⟨129, true, (156361/500000)⟩, ⟨246, true, (326179/1000000)⟩, ⟨79, true, (199301/500000)⟩, ⟨45, true, (217947/500000)⟩, ⟨25, true, (406411/1000000)⟩, ⟨124, true, (356287/500000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 6, [28, 52, 6, 54, 33], ⟨26, true, (136717/1000000)⟩⟩, ⟨.polynomial 74, [26, 41, 6, 23, 35], ⟨345, true, (27773/200000)⟩⟩, ⟨.polynomial 89, [56, 2, 54, 3, 33], ⟨68, true, (3094/15625)⟩⟩, ⟨.polynomial 75, [55, 17, 0, 20, 35], ⟨69, true, (61469/500000)⟩⟩, ⟨.polynomial 76, [31, 34, 24, 47, 30], ⟨578, true, (37137/250000)⟩⟩, ⟨.polynomial 19, [32, 46, 9, 48, 31], ⟨579, true, (42527/250000)⟩⟩, ⟨.polynomial 26, [24, 60, 48, 34, 54, 25, 41], ⟨236, true, (32947/200000)⟩⟩, ⟨.polynomial 28, [12, 49, 59, 53, 61, 51, 38], ⟨13, true, (426909/1000000)⟩⟩]
def state81 : List Endpoint := [⟨13, true, (426909/1000000)⟩, ⟨236, true, (32947/200000)⟩, ⟨579, true, (42527/250000)⟩, ⟨578, true, (37137/250000)⟩, ⟨69, true, (61469/500000)⟩, ⟨68, true, (3094/15625)⟩, ⟨345, true, (27773/200000)⟩, ⟨26, true, (136717/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 99, [7, 4, 55], ⟨29, true, (70531/200000)⟩⟩, ⟨.polynomial 100, [61, 6, 9], ⟨58, true, (182401/250000)⟩⟩, ⟨.polynomial 95, [7, 6, 24], ⟨89, true, (11276/15625)⟩⟩, ⟨.polynomial 45, [4, 59, 53], ⟨123, true, (70147/200000)⟩⟩, ⟨.polynomial 48, [55, 53, 6], ⟨359, true, (89027/250000)⟩⟩, ⟨.polynomial 86, [11], ⟨135, false, (172227/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [50, 57, 41, 69, 6, 0], ⟨137, false, (91393/250000)⟩⟩]
def state82 : List Endpoint := [⟨137, false, (91393/250000)⟩, ⟨135, false, (172227/200000)⟩, ⟨359, true, (89027/250000)⟩, ⟨123, true, (70147/200000)⟩, ⟨89, true, (11276/15625)⟩, ⟨58, true, (182401/250000)⟩, ⟨29, true, (70531/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-70531/200000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-767831/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-426909/1000000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-182401/250000),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-11276/15625),[])]
def factor6 : Polynomial := [((282053/500000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor7 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-70147/200000),[])]
def factor9 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-156361/500000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-89027/250000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-3094/15625),[])]
def factor15 : Polynomial := [(-1,[2, 9]), (-1,[5, 8]), (1,[2, 5]), ((91393/250000),[])]
def factor16 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8]), ((83203/200000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-18117/50000),[])]
def factor21 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-61469/500000),[])]
def factor22 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5]),(-1,[3])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [((26650381441/34854200000),[]), (-1,[6]), (-1,[7])]
def factor31 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation32
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (1,[(2,6,7)]), (-1,[(5,6,7)])]
end CoordinateRelation32
def factor32 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[1, 9]), (1,[1, 7]), (1,[6]), (1,[4, 9]), (-1,[4, 7]), (-1,[8])]
def factor33 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-356287/500000),[])]
def factor37 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-341311/1000000),[])]
def factor38 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-116739/1000000),[])]
def factor39 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-326179/1000000),[])]
def factor42 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-37137/250000),[])]
def factor43 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (70531/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((70531/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (767831/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((767831/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (426909/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((426909/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (182401/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((182401/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (11276/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((11276/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨45, true, (217947/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((217947/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (70147/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((70147/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (156361/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((156361/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (89027/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((89027/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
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
  · have he := hb (⟨68, true, (3094/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((3094/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, false, (91393/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,1,7)) ≤ (((91393/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, false, (83203/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,7)) ≤ (((83203/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (18117/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((18117/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (61469/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((61469/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hh : h ≤ ((174271/200000) : ℝ) := by
      have hbnd := (hbox 5).2
      norm_num [Box.upper,Stage0.terminalBox,coords,physical] at hbnd
      linarith only [hbnd]
    have hc : c ≤ ((174271/200000) : ℝ) := by
      have hbnd := (hbox 2).2
      norm_num [Box.upper,Stage0.terminalBox,coords,physical] at hbnd
      linarith only [hbnd]
    have he := (p.sum_separation hh hc).1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    linarith only [he]
  · have he := p.contact_order
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation32.terms (by
      have hSpread := p.quad_spread (i := 0) (j := 1) (k := 4) (l := 5) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 0) (b := 2)
          (c := 4) (d := 5) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 2) (c := 4) (d := 5) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 2) (c := 4) (d := 5) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (2,5,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (2,5,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (0,4,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := false) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := le_abs_self (sarea (W 5) (W 6) (W 7)-sarea (W 2) (W 6) (W 7))
      norm_num [CoordinateRelation32.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (356287/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((356287/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (341311/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((341311/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (116739/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((116739/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (326179/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((326179/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (37137/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((37137/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((41017/250000),(244439/1000000)), ((279889/1000000),(440041/1000000)), ((743163/1000000),(839021/1000000)), ((353089/500000),(767171/1000000)), ((89373/125000),(767171/1000000)), ((353089/500000),(393339/500000)), ((135083/500000),(175223/500000)), ((12511/31250),(91907/200000)), ((5667/8000),(181269/250000)), ((972471/2000000),(505137/1000000)), ((192741/200000),1), ((47709/250000),(150447/500000)), ((331211/1000000),(450653/1000000)), ((920237/1000000),1)]

def box0 : Box := [((62437/500000),(73893/200000)), ((209277/1000000),(477637/1000000)), ((344139/500000),(174271/200000)), ((620949/1000000),(83223/100000)), ((620949/1000000),(174271/200000)), ((77753/125000),(859401/1000000)), ((14493/100000),(105553/250000)), ((15593/50000),(609983/1000000)), ((160579/250000),(388117/500000)), ((972471/2000000),(132453/200000)), ((210329/250000),1), ((70233/500000),(359229/1000000)), ((104951/500000),(539237/1000000)), ((846529/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(62437/500000)⟩, ⟨1,1,true,(209277/1000000)⟩, ⟨2,2,true,(344139/500000)⟩, ⟨3,0,false,(73893/200000)⟩, ⟨4,11,false,(359229/1000000)⟩, ⟨5,13,true,(846529/1000000)⟩, ⟨6,3,false,(83223/100000)⟩, ⟨7,11,true,(70233/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((62437/500000),(73893/200000)), ((209277/1000000),(11581/25000)), ((344139/500000),(432781/500000)), ((620949/1000000),(83223/100000)), ((620949/1000000),(174271/200000)), ((77753/125000),(171389/200000)), ((14493/100000),(105553/250000)), ((325149/1000000),(303007/500000)), ((160579/250000),(388117/500000)), ((972471/2000000),(132453/200000)), ((852639/1000000),1), ((70233/500000),(359229/1000000)), ((110629/500000),(515247/1000000)), ((846529/1000000),1)]
def cutGroup1 : List Cut := [⟨8,1,false,(11581/25000)⟩, ⟨9,12,true,(110629/500000)⟩, ⟨10,2,false,(432781/500000)⟩, ⟨10,10,true,(852639/1000000)⟩, ⟨11,12,false,(515247/1000000)⟩, ⟨12,5,false,(171389/200000)⟩, ⟨13,7,false,(303007/500000)⟩, ⟨14,7,true,(325149/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62437/500000),(73893/200000)), ((209277/1000000),(11581/25000)), ((344139/500000),(432781/500000)), ((620949/1000000),(83223/100000)), ((620949/1000000),(174271/200000)), ((77753/125000),(171389/200000)), ((77449/500000),(401757/1000000)), ((325149/1000000),(303007/500000)), ((41903/62500),(37939/50000)), ((972471/2000000),(629101/1000000)), ((170949/200000),1), ((70233/500000),(359229/1000000)), ((110629/500000),(515247/1000000)), ((846529/1000000),1)]
def cutGroup2 : List Cut := [⟨15,9,false,(40211/62500)⟩, ⟨16,6,true,(77449/500000)⟩, ⟨17,6,false,(401757/1000000)⟩, ⟨18,8,false,(37939/50000)⟩, ⟨18,9,false,(80023/125000)⟩, ⟨18,10,true,(170949/200000)⟩, ⟨19,9,false,(629101/1000000)⟩, ⟨20,8,true,(41903/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((70853/500000),(73893/200000)), ((209277/1000000),(11581/25000)), ((344139/500000),(21633/25000)), ((322961/500000),(83223/100000)), ((620949/1000000),(432781/500000)), ((322961/500000),(171389/200000)), ((3969/25000),(401757/1000000)), ((325149/1000000),(303007/500000)), ((41903/62500),(37939/50000)), ((972471/2000000),(24429/40000)), ((170949/200000),1), ((70853/500000),(359229/1000000)), ((110629/500000),(515247/1000000)), ((846529/1000000),1)]
def cutGroup3 : List Cut := [⟨20,9,false,(24429/40000)⟩, ⟨21,6,true,(3969/25000)⟩, ⟨22,3,true,(322961/500000)⟩, ⟨23,5,true,(322961/500000)⟩, ⟨24,4,false,(432781/500000)⟩, ⟨25,0,true,(70853/500000)⟩, ⟨26,11,true,(70853/500000)⟩, ⟨27,2,false,(21633/25000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((141759/1000000),(73893/200000)), ((257383/1000000),(11581/25000)), ((355353/500000),(21633/25000)), ((322961/500000),(83223/100000)), ((322961/500000),(21633/25000)), ((322961/500000),(213901/250000)), ((44493/200000),(401757/1000000)), ((325149/1000000),(121173/200000)), ((41903/62500),(37939/50000)), ((972471/2000000),(24429/40000)), ((170949/200000),1), ((70853/500000),(359229/1000000)), ((110629/500000),(515247/1000000)), ((846529/1000000),1)]
def cutGroup4 : List Cut := [⟨28,4,false,(21633/25000)⟩, ⟨29,5,false,(213901/250000)⟩, ⟨30,7,false,(121173/200000)⟩, ⟨31,4,true,(322961/500000)⟩, ⟨32,6,true,(44493/200000)⟩, ⟨0,0,true,(141759/1000000)⟩, ⟨1,1,true,(257383/1000000)⟩, ⟨2,2,true,(355353/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((141759/1000000),(362251/1000000)), ((257383/1000000),(227697/500000)), ((355353/500000),(21633/25000)), ((322961/500000),(397813/500000)), ((322961/500000),(20943/25000)), ((322961/500000),(213901/250000)), ((44493/200000),(401757/1000000)), ((325149/1000000),(121173/200000)), ((41903/62500),(37939/50000)), ((972471/2000000),(24429/40000)), ((170949/200000),1), ((9561/62500),(21307/62500)), ((14657/62500),(515247/1000000)), ((172679/200000),1)]
def cutGroup5 : List Cut := [⟨3,0,false,(362251/1000000)⟩, ⟨4,11,false,(21307/62500)⟩, ⟨5,13,true,(172679/200000)⟩, ⟨6,3,false,(397813/500000)⟩, ⟨6,4,false,(20943/25000)⟩, ⟨7,11,true,(9561/62500)⟩, ⟨8,1,false,(227697/500000)⟩, ⟨9,12,true,(14657/62500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((141759/1000000),(178239/500000)), ((257383/1000000),(227697/500000)), ((355353/500000),(855287/1000000)), ((322961/500000),(397813/500000)), ((322961/500000),(20943/25000)), ((322961/500000),(33833/40000)), ((44493/200000),(401757/1000000)), ((34227/100000),(258543/500000)), ((41903/62500),(37939/50000)), ((972471/2000000),(610221/1000000)), ((441609/500000),1), ((9561/62500),(21307/62500)), ((14657/62500),(121003/250000)), ((172679/200000),1)]
def cutGroup6 : List Cut := [⟨10,2,false,(855287/1000000)⟩, ⟨10,10,true,(441609/500000)⟩, ⟨11,12,false,(121003/250000)⟩, ⟨12,5,false,(33833/40000)⟩, ⟨13,7,false,(258543/500000)⟩, ⟨14,7,true,(34227/100000)⟩, ⟨15,9,false,(610221/1000000)⟩, ⟨33,0,false,(178239/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((141759/1000000),(178239/500000)), ((257383/1000000),(227697/500000)), ((355353/500000),(855287/1000000)), ((322961/500000),(397813/500000)), ((666409/1000000),(20943/25000)), ((322961/500000),(33833/40000)), ((44493/200000),(47149/125000)), ((9133/25000),(258543/500000)), ((41903/62500),(5961/8000)), ((972471/2000000),(581623/1000000)), ((4521/5000),1), ((9561/62500),(21307/62500)), ((14657/62500),(121003/250000)), ((172679/200000),1)]
def cutGroup7 : List Cut := [⟨33,7,true,(9133/25000)⟩, ⟨34,9,false,(147401/250000)⟩, ⟨17,6,false,(47149/125000)⟩, ⟨35,4,true,(666409/1000000)⟩, ⟨35,8,false,(376873/500000)⟩, ⟨18,8,false,(5961/8000)⟩, ⟨18,9,false,(581623/1000000)⟩, ⟨18,10,true,(4521/5000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((155543/1000000),(178239/500000)), ((257383/1000000),(227697/500000)), ((355353/500000),(854707/1000000)), ((655431/1000000),(397813/500000)), ((666409/1000000),(20943/25000)), ((655431/1000000),(33833/40000)), ((135083/500000),(47149/125000)), ((9133/25000),(258543/500000)), ((689669/1000000),(5961/8000)), ((972471/2000000),(111531/200000)), ((4521/5000),1), ((155543/1000000),(21307/62500)), ((14657/62500),(121003/250000)), ((172679/200000),1)]
def cutGroup8 : List Cut := [⟨20,8,true,(689669/1000000)⟩, ⟨20,9,false,(111531/200000)⟩, ⟨22,3,true,(655431/1000000)⟩, ⟨23,5,true,(655431/1000000)⟩, ⟨25,0,true,(155543/1000000)⟩, ⟨26,11,true,(155543/1000000)⟩, ⟨27,2,false,(854707/1000000)⟩, ⟨32,6,true,(135083/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((77847/500000),(173173/500000)), ((279889/1000000),(227697/500000)), ((182279/250000),(854707/1000000)), ((655431/1000000),(768549/1000000)), ((666409/1000000),(408627/500000)), ((655431/1000000),(33833/40000)), ((135083/500000),(47149/125000)), ((9133/25000),(258543/500000)), ((689669/1000000),(5961/8000)), ((972471/2000000),(111531/200000)), ((4521/5000),1), ((155543/1000000),(163907/500000)), ((14657/62500),(121003/250000)), ((219321/250000),1)]
def cutGroup9 : List Cut := [⟨0,0,true,(77847/500000)⟩, ⟨1,1,true,(279889/1000000)⟩, ⟨2,2,true,(182279/250000)⟩, ⟨3,0,false,(173173/500000)⟩, ⟨4,11,false,(163907/500000)⟩, ⟨5,13,true,(219321/250000)⟩, ⟨6,3,false,(768549/1000000)⟩, ⟨6,4,false,(408627/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((77847/500000),(173173/500000)), ((279889/1000000),(440041/1000000)), ((182279/250000),(846727/1000000)), ((655431/1000000),(768549/1000000)), ((666409/1000000),(408627/500000)), ((334293/500000),(167233/200000)), ((135083/500000),(47149/125000)), ((9133/25000),(258543/500000)), ((689669/1000000),(5961/8000)), ((972471/2000000),(111531/200000)), ((226787/250000),1), ((16179/100000),(163907/500000)), ((24961/100000),(464763/1000000)), ((219321/250000),1)]
def cutGroup10 : List Cut := [⟨7,11,true,(16179/100000)⟩, ⟨8,1,false,(440041/1000000)⟩, ⟨36,5,true,(334293/500000)⟩, ⟨9,12,true,(24961/100000)⟩, ⟨10,2,false,(846727/1000000)⟩, ⟨10,10,true,(226787/250000)⟩, ⟨11,12,false,(464763/1000000)⟩, ⟨12,5,false,(167233/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((77847/500000),(248541/1000000)), ((279889/1000000),(440041/1000000)), ((182279/250000),(846727/1000000)), ((655431/1000000),(768549/1000000)), ((666409/1000000),(408627/500000)), ((697803/1000000),(167233/200000)), ((135083/500000),(365571/1000000)), ((9133/25000),(91907/200000)), ((689669/1000000),(5961/8000)), ((972471/2000000),(111531/200000)), ((91717/100000),1), ((16179/100000),(150447/500000)), ((24961/100000),(464763/1000000)), ((883603/1000000),1)]
def cutGroup11 : List Cut := [⟨12,13,true,(883603/1000000)⟩, ⟨37,11,false,(150447/500000)⟩, ⟨13,5,true,(697803/1000000)⟩, ⟨13,6,false,(365571/1000000)⟩, ⟨13,7,false,(91907/200000)⟩, ⟨14,0,false,(63797/200000)⟩, ⟨38,10,true,(91717/100000)⟩, ⟨33,0,false,(248541/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((77847/500000),(244439/1000000)), ((279889/1000000),(440041/1000000)), ((743163/1000000),(846727/1000000)), ((69637/100000),(768549/1000000)), ((89373/125000),(408627/500000)), ((697803/1000000),(167233/200000)), ((135083/500000),(179201/500000)), ((12511/31250),(91907/200000)), ((689669/1000000),(2941/4000)), ((972471/2000000),(66651/125000)), ((91717/100000),1), ((16179/100000),(150447/500000)), ((24961/100000),(464763/1000000)), ((883603/1000000),1)]
def cutGroup12 : List Cut := [⟨33,7,true,(12511/31250)⟩, ⟨34,3,true,(69637/100000)⟩, ⟨34,9,false,(66651/125000)⟩, ⟨39,0,false,(244439/1000000)⟩, ⟨40,8,false,(2941/4000)⟩, ⟨17,6,false,(179201/500000)⟩, ⟨35,2,true,(743163/1000000)⟩, ⟨35,4,true,(89373/125000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((77847/500000),(244439/1000000)), ((279889/1000000),(440041/1000000)), ((743163/1000000),(846727/1000000)), ((69637/100000),(768549/1000000)), ((89373/125000),(767171/1000000)), ((697803/1000000),(167233/200000)), ((135083/500000),(179201/500000)), ((12511/31250),(91907/200000)), ((5667/8000),(181269/250000)), ((972471/2000000),(266241/500000)), ((951821/1000000),1), ((47709/250000),(150447/500000)), ((331211/1000000),(464763/1000000)), ((920237/1000000),1)]
def cutGroup13 : List Cut := [⟨18,8,false,(181269/250000)⟩, ⟨18,9,false,(266241/500000)⟩, ⟨18,10,true,(951821/1000000)⟩, ⟨18,11,true,(47709/250000)⟩, ⟨18,12,true,(331211/1000000)⟩, ⟨18,13,true,(920237/1000000)⟩, ⟨20,4,false,(767171/1000000)⟩, ⟨20,8,true,(5667/8000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((41017/250000),(244439/1000000)), ((279889/1000000),(440041/1000000)), ((743163/1000000),(839021/1000000)), ((353089/500000),(768549/1000000)), ((89373/125000),(767171/1000000)), ((353089/500000),(167233/200000)), ((135083/500000),(175223/500000)), ((12511/31250),(91907/200000)), ((5667/8000),(181269/250000)), ((972471/2000000),(505137/1000000)), ((192741/200000),1), ((47709/250000),(150447/500000)), ((331211/1000000),(450653/1000000)), ((920237/1000000),1)]
def cutGroup14 : List Cut := [⟨20,9,false,(505137/1000000)⟩, ⟨41,6,false,(175223/500000)⟩, ⟨42,10,true,(192741/200000)⟩, ⟨22,3,true,(353089/500000)⟩, ⟨23,5,true,(353089/500000)⟩, ⟨25,0,true,(41017/250000)⟩, ⟨27,2,false,(839021/1000000)⟩, ⟨43,12,false,(450653/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨29,5,false,(393339/500000)⟩, ⟨31,3,false,(767171/1000000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hbox hs hb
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
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hbox hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor32.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor32 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  exact coordinate_false p hbox hs hstate82


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨9,(972471/2000000),false⟩)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmpppmmppmp.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS
  exact Stage1.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmmppmph
