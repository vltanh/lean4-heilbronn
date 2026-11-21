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

/-! The scalar contradiction of the HA/RE route BoundsRmpppmmppmpl. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpppmmppmpl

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

def splitBox : Box := [((124391/1000000),(457739/1000000)), ((63097/500000),(30463/62500)), ((316429/500000),(436903/500000)), ((257153/500000),(17227/20000)), ((257153/500000),(436903/500000)), ((620279/1000000),(17227/20000)), ((28883/200000),(214561/500000)), ((3433/12500),(153147/250000)), ((56341/125000),(390403/500000)), ((29259/100000),(972471/2000000)), ((807501/1000000),1), ((124391/1000000),(22607/50000)), ((203097/1000000),(21763/40000)), ((831447/1000000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-31003798449/500000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-15695919637/200000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-243638780861/2000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1387704859/12500000000))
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
  have hf6 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((128467014157/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-4097264607/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-17566451319/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-164626894133/2000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-8012808379/50000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((33086646369/400000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((6883269341/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb17 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (2,7,8) false) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht13 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (1623803159/2500000000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨148, false, (736959/1000000)⟩, ⟨139, false, (669280785051/1000000000000)⟩, ⟨359, false, (670709/1000000)⟩, ⟨135, false, (436903/500000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨134, false, (17227/20000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨129, false, (10724362409/20000000000)⟩, ⟨127, false, (625210048887/1000000000000)⟩, ⟨125, false, (8202319173/10000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨124, false, (17227/20000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨235, false, (186903/250000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨78, false, (723689/2000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨14, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨37, false, (413307134313/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨25, false, (332138717061/500000000000)⟩, ⟨24, false, (40903889393/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240090263199/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (3454515829/31250000000)⟩, ⟨145, true, (2773/20000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨345, true, (63097/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (329469515147/1000000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (37115182707/100000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (5,1,8) true (25407215929/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25407215929/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (736959/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((736959/1000000))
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
    cap_seed hs (2,1,7) false (625210048887/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((625210048887/1000000000000))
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
    cap_seed hs (0,7,8) false (723689/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((723689/2000000))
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
    cap_seed hs (0,3,7) true (413307134313/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((413307134313/1000000000000))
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
    floor_seed hs (5,1,7) true (240090263199/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-240090263199/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (4,5,1) true (2773/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-2773/20000))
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
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (329469515147/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-329469515147/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (37115182707/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-37115182707/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 3 5 1 7 8
def clause : Clause := [[(-1,[157, 238]), (-1,[178, 235]), (-1,[578, 123]), (1,[158, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 1 0 3 8 9
def clause : Clause := [[(-1,[38, 129]), (-1,[389, 12]), (-1,[89, 123]), (1,[39, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 8 0 3 5 7
def clause : Clause := [[(-1,[35, 178]), (-1,[357, 18]), (-1,[57, 138]), (1,[37, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (1,[35, 279]), (-1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.supportPent (3,8,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C80

namespace C81
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    signed_clause hs C80.terms (by
      have h := p.upper_area.2
      norm_num [C80.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [81, 78, 43], ⟨45, true, (9267/31250)⟩⟩, ⟨.polynomial 1, [92, 68, 88, 84, 24], ⟨28, true, (108657/1000000)⟩⟩, ⟨.polynomial 2, [88, 80, 87, 83, 24], ⟨36, true, (73369/500000)⟩⟩, ⟨.polynomial 3, [88, 74, 87, 78, 26], ⟨15, true, (108657/1000000)⟩⟩, ⟨.polynomial 4, [85, 80, 83, 82, 26], ⟨68, true, (134043/1000000)⟩⟩, ⟨.polynomial 5, [96, 56, 90, 69, 20], ⟨38, true, (97899/1000000)⟩⟩, ⟨.polynomial 6, [91, 60, 0, 63, 33], ⟨358, true, (23721/250000)⟩⟩, ⟨.polynomial 7, [92, 43, 3, 57, 12], ⟨59, true, (27139/250000)⟩⟩]
def state0 : List Endpoint := [⟨59, true, (27139/250000)⟩, ⟨358, true, (23721/250000)⟩, ⟨38, true, (97899/1000000)⟩, ⟨68, true, (134043/1000000)⟩, ⟨15, true, (108657/1000000)⟩, ⟨36, true, (73369/500000)⟩, ⟨28, true, (108657/1000000)⟩, ⟨45, true, (9267/31250)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [85, 1, 84, 60, 34], ⟨578, true, (52079/500000)⟩⟩, ⟨.polynomial 9, [85, 50, 1, 51, 31], ⟨589, true, (55281/500000)⟩⟩, ⟨.polynomial 10, [94, 46, 81, 63, 13], ⟨15, true, (112517/1000000)⟩⟩, ⟨.polynomial 11, [74, 60, 71, 67, 25], ⟨146, true, (88217/500000)⟩⟩, ⟨.polynomial 12, [89, 58, 80, 64, 36], ⟨579, true, (125557/1000000)⟩⟩, ⟨.polynomial 13, [86, 44, 81, 47, 30], ⟨179, true, (28683/200000)⟩⟩, ⟨.polynomial 14, [84, 45, 82, 46, 31], ⟨679, true, (9561/100000)⟩⟩, ⟨.polynomial 15, [13, 60, 82, 79, 23], ⟨38, true, (54879/500000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (54879/500000)⟩, ⟨679, true, (9561/100000)⟩, ⟨179, true, (28683/200000)⟩, ⟨579, true, (125557/1000000)⟩, ⟨146, true, (88217/500000)⟩, ⟨15, true, (112517/1000000)⟩, ⟨589, true, (55281/500000)⟩, ⟨578, true, (52079/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [0, 58, 92, 70, 36], ⟨358, true, (101429/1000000)⟩⟩, ⟨.polynomial 17, [1, 50, 89, 62, 33], ⟨138, true, (3871/31250)⟩⟩, ⟨.polynomial 18, [90, 49, 85, 52, 18], ⟨78, true, (34829/250000)⟩⟩, ⟨.polynomial 19, [90, 9, 86, 55, 19], ⟨59, true, (115199/1000000)⟩⟩, ⟨.polynomial 20, [85, 101, 69, 110, 80, 106, 41], ⟨236, true, (117253/1000000)⟩⟩, ⟨.polynomial 21, [55, 106, 68, 10, 3, 98, 40], ⟨137, true, (125131/1000000)⟩⟩, ⟨.polynomial 22, [59, 86, 56, 88, 13, 87, 23], ⟨237, true, (95119/1000000)⟩⟩, ⟨.polynomial 23, [7, 82, 68, 112, 90, 88, 46], ⟨128, true, (30043/100000)⟩⟩]
def state2 : List Endpoint := [⟨128, true, (30043/100000)⟩, ⟨237, true, (95119/1000000)⟩, ⟨137, true, (125131/1000000)⟩, ⟨236, true, (117253/1000000)⟩, ⟨59, true, (115199/1000000)⟩, ⟨78, true, (34829/250000)⟩, ⟨138, true, (3871/31250)⟩, ⟨358, true, (101429/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [77, 82, 60, 3, 74, 84, 27], ⟨256, true, (12881/100000)⟩⟩, ⟨.polynomial 25, [24, 74, 103, 81, 106, 78, 50], ⟨456, true, (195683/1000000)⟩⟩, ⟨.polynomial 26, [104, 4, 96, 79, 103, 75, 51], ⟨567, true, (135013/1000000)⟩⟩, ⟨.polynomial 27, [60, 24, 94, 76, 98, 75, 45], ⟨369, true, (154867/1000000)⟩⟩, ⟨.polynomial 28, [12, 63, 73, 102, 95, 77, 51], ⟨168, true, (60457/500000)⟩⟩, ⟨.polynomial 29, [13, 15, 74, 102, 111, 63, 45], ⟨137, true, (141869/1000000)⟩⟩, ⟨.polynomial 30, [120, 64, 92, 102, 110, 6, 32], ⟨27, true, (13541/125000)⟩⟩, ⟨.polynomial 31, [116, 65, 83, 103, 108, 13, 32], ⟨37, true, (76903/500000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (76903/500000)⟩, ⟨27, true, (13541/125000)⟩, ⟨137, true, (141869/1000000)⟩, ⟨168, true, (60457/500000)⟩, ⟨369, true, (154867/1000000)⟩, ⟨567, true, (135013/1000000)⟩, ⟨456, true, (195683/1000000)⟩, ⟨256, true, (12881/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨37, true, (76903/500000)⟩, ⟨27, true, (13541/125000)⟩, ⟨137, true, (141869/1000000)⟩, ⟨168, true, (60457/500000)⟩, ⟨369, true, (154867/1000000)⟩, ⟨567, true, (135013/1000000)⟩, ⟨456, true, (195683/1000000)⟩, ⟨256, true, (12881/100000)⟩, ⟨237, true, (95119/1000000)⟩, ⟨236, true, (117253/1000000)⟩, ⟨59, true, (115199/1000000)⟩, ⟨78, true, (34829/250000)⟩, ⟨138, true, (3871/31250)⟩, ⟨358, true, (101429/1000000)⟩, ⟨38, true, (54879/500000)⟩, ⟨679, true, (9561/100000)⟩, ⟨179, true, (28683/200000)⟩, ⟨579, true, (125557/1000000)⟩, ⟨146, true, (88217/500000)⟩, ⟨68, true, (134043/1000000)⟩, ⟨36, true, (73369/500000)⟩, ⟨45, true, (9267/31250)⟩, ⟨189, false, (1623803159/2500000000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨359, false, (670709/1000000)⟩, ⟨135, false, (436903/500000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨134, false, (17227/20000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨129, false, (10724362409/20000000000)⟩, ⟨127, false, (625210048887/1000000000000)⟩, ⟨125, false, (8202319173/10000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨124, false, (17227/20000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨37, false, (413307134313/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨25, false, (332138717061/500000000000)⟩, ⟨24, false, (40903889393/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240090263199/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (2773/20000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨345, true, (63097/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 27, 29, 31, 32, 33, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 99, 100, 101, 102, 103, 106, 108, 110, 111, 112, 113, 117, 119, 120, 123] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [21, 48, 56, 75, 82, 17, 37], ⟨479, true, (6321/62500)⟩⟩, ⟨.polynomial 33, [88, 82, 8], ⟨25, true, (31481/100000)⟩⟩, ⟨.polynomial 34, [22, 81, 62], ⟨13, true, (166369/500000)⟩⟩, ⟨.polynomial 35, [23, 79, 7], ⟨39, true, (78921/200000)⟩⟩, ⟨.polynomial 36, [88, 85, 10], ⟨45, true, (381683/1000000)⟩⟩, ⟨.polynomial 37, [89, 84, 23], ⟨14, true, (181217/500000)⟩⟩, ⟨.polynomial 38, [89, 17, 58], ⟨48, true, (81329/250000)⟩⟩, ⟨.polynomial 39, [88, 84, 12], ⟨57, true, (321013/1000000)⟩⟩]
def state4 : List Endpoint := [⟨57, true, (321013/1000000)⟩, ⟨48, true, (81329/250000)⟩, ⟨14, true, (181217/500000)⟩, ⟨45, true, (381683/1000000)⟩, ⟨39, true, (78921/200000)⟩, ⟨13, true, (166369/500000)⟩, ⟨25, true, (31481/100000)⟩, ⟨479, true, (6321/62500)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [87, 27, 11], ⟨18, true, (347957/1000000)⟩⟩, ⟨.polynomial 41, [86, 85, 24], ⟨79, true, (28161/100000)⟩⟩, ⟨.polynomial 42, [18, 80, 71], ⟨235, true, (281119/1000000)⟩⟩, ⟨.polynomial 43, [20, 80, 71], ⟨123, true, (303253/1000000)⟩⟩, ⟨.polynomial 44, [73, 71, 29], ⟨359, true, (311557/1000000)⟩⟩, ⟨.polynomial 45, [62, 29, 61], ⟨189, true, (65883/200000)⟩⟩, ⟨.polynomial 46, [4, 59], ⟨279, true, (17537/125000)⟩⟩, ⟨.polynomial 47, [3, 45], ⟨237, true, (58959/500000)⟩⟩]
def state5 : List Endpoint := [⟨237, true, (58959/500000)⟩, ⟨279, true, (17537/125000)⟩, ⟨189, true, (65883/200000)⟩, ⟨359, true, (311557/1000000)⟩, ⟨123, true, (303253/1000000)⟩, ⟨235, true, (281119/1000000)⟩, ⟨79, true, (28161/100000)⟩, ⟨18, true, (347957/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [63, 87, 99, 17, 30, 89, 79], ⟨378, true, (95381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [64, 88, 100, 18, 11, 89], ⟨147, true, (3753/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [64, 25, 99, 105, 96, 86, 68], ⟨169, true, (372/3125)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [64, 86, 95, 106, 104, 8, 6], ⟨356, true, (45179/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [65, 87, 96, 107, 20, 4, 79], ⟨367, true, (10853/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [66, 88, 97, 108, 13, 91, 38], ⟨567, true, (28041/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [65, 83, 14, 22, 102, 35], ⟨578, true, (889/8000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [65, 83, 102, 43, 34, 6, 72], ⟨678, true, (1563/15625)⟩⟩]
def state6 : List Endpoint := [⟨678, true, (1563/15625)⟩, ⟨578, true, (889/8000)⟩, ⟨567, true, (28041/200000)⟩, ⟨367, true, (10853/100000)⟩, ⟨356, true, (45179/125000)⟩, ⟨169, true, (372/3125)⟩, ⟨147, true, (3753/25000)⟩, ⟨378, true, (95381/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [66, 84, 103, 44, 14, 83, 40], ⟨679, true, (65863/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [67, 85, 104, 45, 99, 83, 11], ⟨689, true, (350421/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [65, 32, 107, 110, 19, 106], ⟨68, true, (140423/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [66, 33, 108, 111, 70, 93], ⟨356, false, (307833/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [67, 34, 109, 112, 65, 84], ⟨568, false, (124309/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [66, 6, 40, 21, 107, 79, 15], ⟨179, true, (179673/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [66, 33, 3, 109, 118, 18, 103], ⟨236, true, (66531/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [66, 5, 107, 4, 26, 87, 86], ⟨456, true, (208531/1000000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (208531/1000000)⟩, ⟨236, true, (66531/500000)⟩, ⟨179, true, (179673/1000000)⟩, ⟨568, false, (124309/200000)⟩, ⟨356, false, (307833/500000)⟩, ⟨68, true, (140423/1000000)⟩, ⟨689, true, (350421/1000000)⟩, ⟨679, true, (65863/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨456, true, (208531/1000000)⟩, ⟨236, true, (66531/500000)⟩, ⟨179, true, (179673/1000000)⟩, ⟨568, false, (124309/200000)⟩, ⟨356, false, (307833/500000)⟩, ⟨68, true, (140423/1000000)⟩, ⟨679, true, (65863/500000)⟩, ⟨678, true, (1563/15625)⟩, ⟨578, true, (889/8000)⟩, ⟨567, true, (28041/200000)⟩, ⟨367, true, (10853/100000)⟩, ⟨356, true, (45179/125000)⟩, ⟨169, true, (372/3125)⟩, ⟨147, true, (3753/25000)⟩, ⟨279, true, (17537/125000)⟩, ⟨359, true, (311557/1000000)⟩, ⟨123, true, (303253/1000000)⟩, ⟨235, true, (281119/1000000)⟩, ⟨18, true, (347957/1000000)⟩, ⟨39, true, (78921/200000)⟩, ⟨13, true, (166369/500000)⟩, ⟨25, true, (31481/100000)⟩, ⟨479, true, (6321/62500)⟩, ⟨137, true, (141869/1000000)⟩, ⟨168, true, (60457/500000)⟩, ⟨59, true, (115199/1000000)⟩, ⟨138, true, (3871/31250)⟩, ⟨38, true, (54879/500000)⟩, ⟨146, true, (88217/500000)⟩, ⟨36, true, (73369/500000)⟩, ⟨189, false, (1623803159/2500000000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨359, false, (670709/1000000)⟩, ⟨135, false, (436903/500000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨134, false, (17227/20000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨129, false, (10724362409/20000000000)⟩, ⟨125, false, (8202319173/10000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨124, false, (17227/20000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨37, false, (413307134313/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨25, false, (332138717061/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240090263199/1000000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (2773/20000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 23, 28, 29, 30, 31, 34, 35, 42, 44, 46, 50, 52, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101, 102, 103, 105, 106, 108, 109, 110, 111, 113, 115, 116, 117, 118, 119, 120] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [39, 22, 14, 74, 75, 68, 63], ⟨378, true, (56867/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [38, 13, 72, 73, 76, 27, 64], ⟨368, true, (130613/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [37, 15, 25, 71, 17, 62, 58], ⟨579, true, (131091/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [37, 25, 67, 72, 68, 31, 15], ⟨167, true, (13351/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [8, 13, 14, 70, 72, 65, 62], ⟨478, true, (15137/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [36, 60, 13, 62, 22, 21, 80], ⟨237, true, (28651/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [37, 61, 14, 63, 17, 71, 4], ⟨367, true, (33703/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [10, 14, 15, 16, 91, 36, 34], ⟨37, true, (105199/500000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (105199/500000)⟩, ⟨367, true, (33703/250000)⟩, ⟨237, true, (28651/200000)⟩, ⟨478, true, (15137/125000)⟩, ⟨167, true, (13351/125000)⟩, ⟨579, true, (131091/1000000)⟩, ⟨368, true, (130613/1000000)⟩, ⟨378, true, (56867/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [38, 62, 10, 63, 26, 84], ⟨78, true, (149189/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,9, false⟩, [39, 63, 11, 64, 88, 51], ⟨79, false, (12231/20000)⟩⟩, ⟨.polynomial 48, [88, 3], ⟨35, true, (367331/500000)⟩⟩, ⟨.polynomial 49, [89, 18], ⟨58, true, (349941/500000)⟩⟩, ⟨.polynomial 50, [90, 19], ⟨89, true, (349941/500000)⟩⟩, ⟨.polynomial 51, [72, 9], ⟨124, true, (353329/500000)⟩⟩, ⟨.polynomial 52, [6, 96, 83], ⟨34, true, (198199/500000)⟩⟩, ⟨.polynomial 53, [65, 7, 81], ⟨57, false, (71301/125000)⟩⟩]
def state9 : List Endpoint := [⟨57, false, (71301/125000)⟩, ⟨34, true, (198199/500000)⟩, ⟨124, true, (353329/500000)⟩, ⟨89, true, (349941/500000)⟩, ⟨58, true, (349941/500000)⟩, ⟨35, true, (367331/500000)⟩, ⟨79, false, (12231/20000)⟩, ⟨78, true, (149189/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 0, [99, 97, 16], ⟨45, true, (394531/1000000)⟩⟩, ⟨.polynomial 54, [99, 8, 12], ⟨48, true, (72657/200000)⟩⟩, ⟨.polynomial 55, [99, 96, 27], ⟨57, true, (65241/200000)⟩⟩, ⟨.polynomial 56, [99, 97, 15], ⟨17, true, (36601/125000)⟩⟩, ⟨.polynomial 57, [100, 25, 44], ⟨18, true, (354337/1000000)⟩⟩, ⟨.polynomial 58, [99, 98, 27], ⟨79, true, (158863/500000)⟩⟩, ⟨.polynomial 59, [16, 95, 88], ⟨235, true, (65851/200000)⟩⟩, ⟨.polynomial 60, [24, 95, 88], ⟨123, true, (159531/500000)⟩⟩]
def state10 : List Endpoint := [⟨123, true, (159531/500000)⟩, ⟨235, true, (65851/200000)⟩, ⟨79, true, (158863/500000)⟩, ⟨18, true, (354337/1000000)⟩, ⟨17, true, (36601/125000)⟩, ⟨57, true, (65241/200000)⟩, ⟨48, true, (72657/200000)⟩, ⟨45, true, (394531/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [96, 95, 36], ⟨129, true, (3813/12500)⟩⟩, ⟨.polynomial 62, [91, 89, 22], ⟨359, true, (317091/1000000)⟩⟩, ⟨.polynomial 63, [25, 90, 80], ⟨389, true, (149867/500000)⟩⟩, ⟨.polynomial 64, [86, 22, 34], ⟨468, true, (19633/62500)⟩⟩, ⟨.polynomial 65, [83, 30, 82], ⟨189, true, (365673/1000000)⟩⟩, ⟨.polynomial 1, [116, 16, 114, 56, 76], ⟨28, true, (7183/62500)⟩⟩, ⟨.polynomial 2, [15, 111, 19, 113, 76], ⟨36, true, (155817/1000000)⟩⟩, ⟨.polynomial 3, [20, 110, 51, 56, 78], ⟨15, true, (128069/1000000)⟩⟩]
def state11 : List Endpoint := [⟨15, true, (128069/1000000)⟩, ⟨36, true, (155817/1000000)⟩, ⟨28, true, (7183/62500)⟩, ⟨189, true, (365673/1000000)⟩, ⟨468, true, (19633/62500)⟩, ⟨389, true, (149867/500000)⟩, ⟨359, true, (317091/1000000)⟩, ⟨129, true, (3813/12500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨15, true, (128069/1000000)⟩, ⟨36, true, (155817/1000000)⟩, ⟨28, true, (7183/62500)⟩, ⟨189, true, (365673/1000000)⟩, ⟨468, true, (19633/62500)⟩, ⟨389, true, (149867/500000)⟩, ⟨359, true, (317091/1000000)⟩, ⟨129, true, (3813/12500)⟩, ⟨123, true, (159531/500000)⟩, ⟨235, true, (65851/200000)⟩, ⟨79, true, (158863/500000)⟩, ⟨18, true, (354337/1000000)⟩, ⟨17, true, (36601/125000)⟩, ⟨57, true, (65241/200000)⟩, ⟨48, true, (72657/200000)⟩, ⟨45, true, (394531/1000000)⟩, ⟨57, false, (71301/125000)⟩, ⟨124, true, (353329/500000)⟩, ⟨89, true, (349941/500000)⟩, ⟨58, true, (349941/500000)⟩, ⟨35, true, (367331/500000)⟩, ⟨79, false, (12231/20000)⟩, ⟨78, true, (149189/1000000)⟩, ⟨37, true, (105199/500000)⟩, ⟨367, true, (33703/250000)⟩, ⟨237, true, (28651/200000)⟩, ⟨478, true, (15137/125000)⟩, ⟨368, true, (130613/1000000)⟩, ⟨378, true, (56867/500000)⟩, ⟨236, true, (66531/500000)⟩, ⟨179, true, (179673/1000000)⟩, ⟨568, false, (124309/200000)⟩, ⟨356, false, (307833/500000)⟩, ⟨679, true, (65863/500000)⟩, ⟨678, true, (1563/15625)⟩, ⟨39, true, (78921/200000)⟩, ⟨25, true, (31481/100000)⟩, ⟨59, true, (115199/1000000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨359, false, (670709/1000000)⟩, ⟨135, false, (436903/500000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨125, false, (8202319173/10000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨124, false, (17227/20000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨37, false, (413307134313/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨25, false, (332138717061/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240090263199/1000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (2773/20000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 38, 39, 51, 53, 57, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 110, 111, 112, 113, 114, 115, 118, 119] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 4, [83, 19, 14, 81, 51], ⟨68, true, (4577/31250)⟩⟩, ⟨.polynomial 66, [82, 19, 38, 0, 50], ⟨69, true, (18721/200000)⟩⟩, ⟨.polynomial 7, [22, 63, 2, 8, 42], ⟨59, true, (24933/200000)⟩⟩, ⟨.polynomial 11, [20, 71, 77, 75, 49], ⟨146, true, (89131/500000)⟩⟩, ⟨.polynomial 67, [17, 32, 26, 73, 57], ⟨578, true, (61667/500000)⟩⟩, ⟨.polynomial 12, [18, 72, 15, 74, 58], ⟨579, true, (144893/1000000)⟩⟩, ⟨.polynomial 15, [8, 11, 24, 83, 48], ⟨38, true, (28793/250000)⟩⟩, ⟨.polynomial 16, [0, 72, 26, 78, 57], ⟨358, true, (20571/200000)⟩⟩]
def state12 : List Endpoint := [⟨358, true, (20571/200000)⟩, ⟨38, true, (28793/250000)⟩, ⟨579, true, (144893/1000000)⟩, ⟨578, true, (61667/500000)⟩, ⟨146, true, (89131/500000)⟩, ⟨59, true, (24933/200000)⟩, ⟨69, true, (18721/200000)⟩, ⟨68, true, (4577/31250)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 17, [1, 11, 19, 13, 55], ⟨138, true, (169393/1000000)⟩⟩, ⟨.polynomial 21, [69, 29, 37, 9, 0, 22, 58], ⟨137, true, (157771/1000000)⟩⟩, ⟨.polynomial 68, [30, 83, 16, 94, 7, 39, 62], ⟨256, true, (13737/100000)⟩⟩, ⟨.polynomial 69, [89, 3, 45, 31, 10, 80, 43], ⟨78, true, (157027/1000000)⟩⟩, ⟨.polynomial 25, [27, 80, 93, 84, 95, 82, 66], ⟨456, true, (104917/500000)⟩⟩, ⟨.polynomial 26, [94, 3, 91, 83, 26, 81, 67], ⟨567, true, (9159/62500)⟩⟩, ⟨.polynomial 27, [17, 15, 32, 82, 93, 41, 62], ⟨369, true, (91059/500000)⟩⟩, ⟨.polynomial 70, [30, 43, 80, 38, 29, 84, 64], ⟨347, true, (56089/500000)⟩⟩]
def state13 : List Endpoint := [⟨347, true, (56089/500000)⟩, ⟨369, true, (91059/500000)⟩, ⟨567, true, (9159/62500)⟩, ⟨456, true, (104917/500000)⟩, ⟨78, true, (157027/1000000)⟩, ⟨256, true, (13737/100000)⟩, ⟨137, true, (157771/1000000)⟩, ⟨138, true, (169393/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 29, [9, 46, 21, 28, 51, 76, 63], ⟨137, true, (165777/1000000)⟩⟩, ⟨.polynomial 71, [102, 11, 26, 27, 53, 84, 72], ⟨279, true, (168647/1000000)⟩⟩, ⟨.polynomial 32, [33, 77, 83, 28, 32, 12, 67], ⟨479, true, (27153/200000)⟩⟩, ⟨.polynomial 33, [103, 100, 8], ⟨25, true, (32337/100000)⟩⟩, ⟨.polynomial 72, [43, 102, 4], ⟨34, true, (51947/125000)⟩⟩, ⟨.polynomial 36, [104, 102, 8], ⟨45, true, (197917/500000)⟩⟩, ⟨.polynomial 38, [104, 10, 48], ⟨48, true, (371123/1000000)⟩⟩, ⟨.polynomial 39, [104, 101, 9], ⟨57, true, (5196/15625)⟩⟩]
def state14 : List Endpoint := [⟨57, true, (5196/15625)⟩, ⟨48, true, (371123/1000000)⟩, ⟨45, true, (197917/500000)⟩, ⟨34, true, (51947/125000)⟩, ⟨25, true, (32337/100000)⟩, ⟨479, true, (27153/200000)⟩, ⟨279, true, (168647/1000000)⟩, ⟨137, true, (165777/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [102, 22, 57], ⟨79, true, (318331/1000000)⟩⟩, ⟨.polynomial 44, [94, 92, 19], ⟨359, true, (330893/1000000)⟩⟩, ⟨.polynomial 73, [12, 21, 60], ⟨568, true, (36991/100000)⟩⟩, ⟨.polynomial 74, [32, 66], ⟨358, true, (103219/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [86, 17, 109, 112, 107, 35, 89], ⟨169, true, (24537/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [86, 102, 27, 113, 49, 38, 3], ⟨356, true, (100749/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [84, 98, 110, 31, 18, 58, 90], ⟨678, true, (105241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [85, 99, 111, 32, 6, 98, 61], ⟨679, true, (73257/500000)⟩⟩]
def state15 : List Endpoint := [⟨679, true, (73257/500000)⟩, ⟨678, true, (105241/1000000)⟩, ⟨356, true, (100749/250000)⟩, ⟨169, true, (24537/200000)⟩, ⟨358, true, (103219/1000000)⟩, ⟨568, true, (36991/100000)⟩, ⟨359, true, (330893/1000000)⟩, ⟨79, true, (318331/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [86, 100, 112, 33, 50, 37, 35], ⟨689, true, (186739/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [84, 20, 114, 116, 12, 53], ⟨36, true, (7923/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [85, 21, 115, 117, 11, 53], ⟨68, true, (18443/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [51, 21, 113, 116, 120, 44, 60], ⟨236, true, (2183/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [85, 9, 1, 117, 33, 54], ⟨69, true, (47671/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [86, 32, 25, 13, 116, 98, 40], ⟨179, true, (196557/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [59, 6, 1, 116, 31, 66, 43], ⟨368, true, (35591/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [86, 6, 2, 4, 17, 104, 103], ⟨456, true, (222169/1000000)⟩⟩]
def state16 : List Endpoint := [⟨456, true, (222169/1000000)⟩, ⟨368, true, (35591/250000)⟩, ⟨179, true, (196557/1000000)⟩, ⟨69, true, (47671/500000)⟩, ⟨236, true, (2183/15625)⟩, ⟨68, true, (18443/125000)⟩, ⟨36, true, (7923/50000)⟩, ⟨689, true, (186739/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨456, true, (222169/1000000)⟩, ⟨368, true, (35591/250000)⟩, ⟨179, true, (196557/1000000)⟩, ⟨69, true, (47671/500000)⟩, ⟨236, true, (2183/15625)⟩, ⟨36, true, (7923/50000)⟩, ⟨679, true, (73257/500000)⟩, ⟨678, true, (105241/1000000)⟩, ⟨356, true, (100749/250000)⟩, ⟨169, true, (24537/200000)⟩, ⟨358, true, (103219/1000000)⟩, ⟨359, true, (330893/1000000)⟩, ⟨57, true, (5196/15625)⟩, ⟨25, true, (32337/100000)⟩, ⟨479, true, (27153/200000)⟩, ⟨279, true, (168647/1000000)⟩, ⟨137, true, (165777/1000000)⟩, ⟨347, true, (56089/500000)⟩, ⟨369, true, (91059/500000)⟩, ⟨567, true, (9159/62500)⟩, ⟨78, true, (157027/1000000)⟩, ⟨38, true, (28793/250000)⟩, ⟨578, true, (61667/500000)⟩, ⟨146, true, (89131/500000)⟩, ⟨59, true, (24933/200000)⟩, ⟨468, true, (19633/62500)⟩, ⟨389, true, (149867/500000)⟩, ⟨123, true, (159531/500000)⟩, ⟨235, true, (65851/200000)⟩, ⟨35, true, (367331/500000)⟩, ⟨79, false, (12231/20000)⟩, ⟨367, true, (33703/250000)⟩, ⟨568, false, (124309/200000)⟩, ⟨356, false, (307833/500000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨359, false, (670709/1000000)⟩, ⟨135, false, (436903/500000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨125, false, (8202319173/10000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨124, false, (17227/20000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨37, false, (413307134313/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240090263199/1000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (2773/20000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 14, 16, 20, 21, 22, 23, 24, 25, 26, 28, 33, 35, 36, 37, 44, 45, 48, 49, 60, 61, 64, 71, 72, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [40, 14, 15, 71, 72, 66, 26], ⟨378, true, (58023/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [38, 15, 63, 18, 64, 24, 10], ⟨167, true, (10827/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [35, 21, 33, 66, 68, 62, 27], ⟨478, true, (63201/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [37, 58, 25, 60, 31, 30, 75], ⟨237, true, (154317/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [38, 59, 26, 61, 12, 67, 5], ⟨367, true, (35759/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [37, 12, 27, 24, 34, 10, 26], ⟨37, true, (114327/500000)⟩⟩, ⟨.polynomial 48, [79, 1], ⟨35, true, (371443/500000)⟩⟩, ⟨.polynomial 49, [80, 14], ⟨58, true, (705091/1000000)⟩⟩]
def state17 : List Endpoint := [⟨58, true, (705091/1000000)⟩, ⟨35, true, (371443/500000)⟩, ⟨37, true, (114327/500000)⟩, ⟨367, true, (35759/250000)⟩, ⟨237, true, (154317/1000000)⟩, ⟨478, true, (63201/500000)⟩, ⟨167, true, (10827/100000)⟩, ⟨378, true, (58023/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 50, [81, 15], ⟨89, true, (705091/1000000)⟩⟩, ⟨.polynomial 51, [67, 7], ⟨124, true, (17703/25000)⟩⟩, ⟨.polynomial 53, [61, 4, 74], ⟨57, false, (69019/125000)⟩⟩, ⟨.polynomial 75, [16, 86, 74], ⟨13, true, (17223/50000)⟩⟩, ⟨.polynomial 76, [17, 15, 30], ⟨39, true, (5449/12500)⟩⟩, ⟨.polynomial 0, [91, 89, 13], ⟨45, true, (408169/1000000)⟩⟩, ⟨.polynomial 54, [91, 34, 11], ⟨48, true, (376429/1000000)⟩⟩, ⟨.polynomial 56, [90, 88, 13], ⟨17, true, (29427/100000)⟩⟩]
def state18 : List Endpoint := [⟨17, true, (29427/100000)⟩, ⟨48, true, (376429/1000000)⟩, ⟨45, true, (408169/1000000)⟩, ⟨39, true, (5449/12500)⟩, ⟨13, true, (17223/50000)⟩, ⟨57, false, (69019/125000)⟩, ⟨124, true, (17703/25000)⟩, ⟨89, true, (705091/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 58, [89, 19, 22], ⟨79, true, (41857/125000)⟩⟩, ⟨.polynomial 59, [13, 87, 81], ⟨235, true, (340317/1000000)⟩⟩, ⟨.polynomial 60, [22, 87, 81], ⟨123, true, (20357/62500)⟩⟩, ⟨.polynomial 63, [18, 81, 73], ⟨389, true, (151023/500000)⟩⟩, ⟨.polynomial 64, [78, 17, 27], ⟨468, true, (324643/1000000)⟩⟩, ⟨.polynomial 65, [76, 23, 75], ⟨189, true, (382557/1000000)⟩⟩, ⟨.polynomial 77, [102, 14, 35, 43, 73], ⟨28, true, (23533/200000)⟩⟩, ⟨.polynomial 3, [16, 97, 11, 47, 71], ⟨15, true, (33631/250000)⟩⟩]
def state19 : List Endpoint := [⟨15, true, (33631/250000)⟩, ⟨28, true, (23533/200000)⟩, ⟨189, true, (382557/1000000)⟩, ⟨468, true, (324643/1000000)⟩, ⟨389, true, (151023/500000)⟩, ⟨123, true, (20357/62500)⟩, ⟨235, true, (340317/1000000)⟩, ⟨79, true, (41857/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 78, [17, 97, 18, 100, 13], ⟨36, true, (81819/500000)⟩⟩, ⟨.polynomial 4, [103, 17, 10, 101, 72], ⟨68, true, (148993/1000000)⟩⟩, ⟨.polynomial 66, [102, 17, 50, 0, 71], ⟨69, true, (96101/1000000)⟩⟩, ⟨.polynomial 79, [20, 87, 13, 37, 72], ⟨345, true, (127019/1000000)⟩⟩, ⟨.polynomial 7, [21, 84, 4, 39, 64], ⟨59, true, (130007/1000000)⟩⟩, ⟨.polynomial 11, [19, 92, 98, 96, 71], ⟨146, true, (178473/1000000)⟩⟩, ⟨.polynomial 67, [42, 29, 50, 94, 79], ⟨578, true, (128703/1000000)⟩⟩, ⟨.polynomial 12, [43, 93, 14, 95, 80], ⟨579, true, (75087/500000)⟩⟩]
def state20 : List Endpoint := [⟨579, true, (75087/500000)⟩, ⟨578, true, (128703/1000000)⟩, ⟨146, true, (178473/1000000)⟩, ⟨59, true, (130007/1000000)⟩, ⟨345, true, (127019/1000000)⟩, ⟨69, true, (96101/1000000)⟩, ⟨68, true, (148993/1000000)⟩, ⟨36, true, (81819/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 15, [9, 12, 23, 104, 70], ⟨38, true, (116997/1000000)⟩⟩, ⟨.polynomial 16, [0, 93, 25, 99, 79], ⟨358, true, (51871/500000)⟩⟩, ⟨.polynomial 68, [27, 102, 45, 113, 5, 38, 82], ⟨256, true, (70861/500000)⟩⟩, ⟨.polynomial 69, [108, 1, 42, 28, 9, 99, 68], ⟨78, true, (41291/250000)⟩⟩, ⟨.polynomial 26, [112, 52, 109, 101, 48, 99, 86], ⟨567, true, (18577/125000)⟩⟩, ⟨.polynomial 27, [15, 12, 28, 100, 111, 38, 81], ⟨369, true, (11993/62500)⟩⟩, ⟨.polynomial 70, [24, 37, 98, 32, 23, 102, 83], ⟨347, true, (59181/500000)⟩⟩, ⟨.polynomial 29, [6, 41, 19, 23, 26, 94, 82], ⟨137, true, (174073/1000000)⟩⟩]
def state21 : List Endpoint := [⟨137, true, (174073/1000000)⟩, ⟨347, true, (59181/500000)⟩, ⟨369, true, (11993/62500)⟩, ⟨567, true, (18577/125000)⟩, ⟨78, true, (41291/250000)⟩, ⟨256, true, (70861/500000)⟩, ⟨358, true, (51871/500000)⟩, ⟨38, true, (116997/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨137, true, (174073/1000000)⟩, ⟨347, true, (59181/500000)⟩, ⟨369, true, (11993/62500)⟩, ⟨567, true, (18577/125000)⟩, ⟨78, true, (41291/250000)⟩, ⟨256, true, (70861/500000)⟩, ⟨38, true, (116997/1000000)⟩, ⟨579, true, (75087/500000)⟩, ⟨578, true, (128703/1000000)⟩, ⟨146, true, (178473/1000000)⟩, ⟨59, true, (130007/1000000)⟩, ⟨345, true, (127019/1000000)⟩, ⟨69, true, (96101/1000000)⟩, ⟨36, true, (81819/500000)⟩, ⟨189, true, (382557/1000000)⟩, ⟨468, true, (324643/1000000)⟩, ⟨389, true, (151023/500000)⟩, ⟨123, true, (20357/62500)⟩, ⟨235, true, (340317/1000000)⟩, ⟨79, true, (41857/125000)⟩, ⟨48, true, (376429/1000000)⟩, ⟨45, true, (408169/1000000)⟩, ⟨57, false, (69019/125000)⟩, ⟨89, true, (705091/1000000)⟩, ⟨58, true, (705091/1000000)⟩, ⟨35, true, (371443/500000)⟩, ⟨367, true, (35759/250000)⟩, ⟨237, true, (154317/1000000)⟩, ⟨478, true, (63201/500000)⟩, ⟨378, true, (58023/500000)⟩, ⟨456, true, (222169/1000000)⟩, ⟨179, true, (196557/1000000)⟩, ⟨679, true, (73257/500000)⟩, ⟨678, true, (105241/1000000)⟩, ⟨25, true, (32337/100000)⟩, ⟨79, false, (12231/20000)⟩, ⟨568, false, (124309/200000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨359, false, (670709/1000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨125, false, (8202319173/10000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨124, false, (17227/20000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨37, false, (413307134313/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240090263199/1000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (2773/20000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 20, 21, 22, 23, 25, 26, 29, 31, 32, 33, 35, 36, 37, 39, 40, 42, 46, 47, 53, 70, 72, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 71, [82, 7, 18, 19, 34, 64, 53], ⟨279, true, (90407/500000)⟩⟩, ⟨.polynomial 32, [22, 57, 63, 20, 21, 8, 48], ⟨479, true, (71739/500000)⟩⟩, ⟨.polynomial 33, [83, 80, 7], ⟨25, true, (163861/500000)⟩⟩, ⟨.polynomial 34, [16, 80, 68], ⟨13, true, (174819/500000)⟩⟩, ⟨.polynomial 38, [83, 8, 32], ⟨48, true, (192283/500000)⟩⟩, ⟨.polynomial 39, [83, 80, 8], ⟨57, true, (41827/125000)⟩⟩, ⟨.polynomial 41, [81, 18, 38], ⟨79, true, (67123/200000)⟩⟩, ⟨.polynomial 44, [73, 71, 14], ⟨359, true, (168087/500000)⟩⟩]
def state22 : List Endpoint := [⟨359, true, (168087/500000)⟩, ⟨79, true, (67123/200000)⟩, ⟨57, true, (41827/125000)⟩, ⟨48, true, (192283/500000)⟩, ⟨13, true, (174819/500000)⟩, ⟨25, true, (163861/500000)⟩, ⟨479, true, (71739/500000)⟩, ⟨279, true, (90407/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 73, [11, 16, 41], ⟨568, true, (2391/6250)⟩⟩, ⟨.polynomial 74, [25, 47], ⟨358, true, (20803/200000)⟩⟩, ⟨.polynomial 80, [21], ⟨135, false, (872981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 81, 23, 92, 36, 29, 3], ⟨356, true, (410631/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [64, 77, 89, 25, 16, 41, 69], ⟨678, true, (427/4000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [65, 78, 90, 26, 6, 77, 44], ⟨679, true, (154353/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [66, 79, 91, 27, 37, 30, 28], ⟨689, true, (47589/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [64, 45, 93, 95, 10, 39], ⟨68, true, (75057/500000)⟩⟩]
def state23 : List Endpoint := [⟨68, true, (75057/500000)⟩, ⟨689, true, (47589/125000)⟩, ⟨679, true, (154353/1000000)⟩, ⟨678, true, (427/4000)⟩, ⟨356, true, (410631/1000000)⟩, ⟨135, false, (872981/1000000)⟩, ⟨358, true, (20803/200000)⟩, ⟨568, true, (2391/6250)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [65, 46, 94, 96, 69, 27], ⟨356, false, (9618/15625)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [39, 20, 92, 95, 99, 35, 44], ⟨236, true, (144983/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [65, 9, 2, 96, 28, 41], ⟨69, true, (97177/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [66, 10, 3, 97, 95, 77, 33], ⟨169, true, (61877/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [67, 28, 24, 14, 96, 78, 34], ⟨179, true, (101827/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [56, 7, 2, 96, 27, 50, 37], ⟨368, true, (144571/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [67, 7, 3, 6, 43, 84, 83], ⟨456, true, (115017/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [65, 21, 22, 96, 97, 91, 39], ⟨378, true, (116303/1000000)⟩⟩]
def state24 : List Endpoint := [⟨378, true, (116303/1000000)⟩, ⟨456, true, (115017/500000)⟩, ⟨368, true, (144571/1000000)⟩, ⟨179, true, (101827/500000)⟩, ⟨169, true, (61877/500000)⟩, ⟨69, true, (97177/1000000)⟩, ⟨236, true, (144983/1000000)⟩, ⟨356, false, (9618/15625)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [63, 22, 88, 25, 89, 33, 4], ⟨167, true, (108717/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [8, 28, 51, 91, 93, 87, 40], ⟨478, true, (127997/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [63, 83, 34, 85, 44, 43, 100], ⟨237, true, (9883/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [64, 84, 35, 86, 15, 92, 5], ⟨367, true, (144561/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [64, 15, 36, 31, 53, 41, 34], ⟨37, true, (234151/1000000)⟩⟩, ⟨.polynomial 48, [104, 1], ⟨35, true, (744411/1000000)⟩⟩, ⟨.polynomial 49, [105, 17], ⟨58, true, (3533/5000)⟩⟩, ⟨.polynomial 50, [106, 18], ⟨89, true, (3533/5000)⟩⟩]
def state25 : List Endpoint := [⟨89, true, (3533/5000)⟩, ⟨58, true, (3533/5000)⟩, ⟨35, true, (744411/1000000)⟩, ⟨37, true, (234151/1000000)⟩, ⟨367, true, (144561/1000000)⟩, ⟨237, true, (9883/62500)⟩, ⟨478, true, (127997/1000000)⟩, ⟨167, true, (108717/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨89, true, (3533/5000)⟩, ⟨58, true, (3533/5000)⟩, ⟨35, true, (744411/1000000)⟩, ⟨37, true, (234151/1000000)⟩, ⟨367, true, (144561/1000000)⟩, ⟨237, true, (9883/62500)⟩, ⟨478, true, (127997/1000000)⟩, ⟨167, true, (108717/1000000)⟩, ⟨378, true, (116303/1000000)⟩, ⟨456, true, (115017/500000)⟩, ⟨368, true, (144571/1000000)⟩, ⟨179, true, (101827/500000)⟩, ⟨69, true, (97177/1000000)⟩, ⟨236, true, (144983/1000000)⟩, ⟨356, false, (9618/15625)⟩, ⟨679, true, (154353/1000000)⟩, ⟨678, true, (427/4000)⟩, ⟨135, false, (872981/1000000)⟩, ⟨358, true, (20803/200000)⟩, ⟨359, true, (168087/500000)⟩, ⟨57, true, (41827/125000)⟩, ⟨13, true, (174819/500000)⟩, ⟨25, true, (163861/500000)⟩, ⟨137, true, (174073/1000000)⟩, ⟨369, true, (11993/62500)⟩, ⟨78, true, (41291/250000)⟩, ⟨38, true, (116997/1000000)⟩, ⟨59, true, (130007/1000000)⟩, ⟨36, true, (81819/500000)⟩, ⟨79, false, (12231/20000)⟩, ⟨568, false, (124309/200000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨125, false, (8202319173/10000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨124, false, (17227/20000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨18, false, (736959/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨48, false, (736959/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨37, false, (413307134313/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240090263199/1000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (2773/20000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 21, 22, 24, 26, 28, 29, 32, 34, 36, 38, 42, 45, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 51, [53, 7], ⟨124, true, (708567/1000000)⟩⟩, ⟨.polynomial 53, [47, 4, 60], ⟨57, false, (109331/200000)⟩⟩, ⟨.polynomial 76, [30, 14, 26], ⟨39, true, (452703/1000000)⟩⟩, ⟨.polynomial 0, [76, 74, 12], ⟨45, true, (208017/500000)⟩⟩, ⟨.polynomial 54, [76, 29, 10], ⟨48, true, (386161/1000000)⟩⟩, ⟨.polynomial 56, [75, 73, 12], ⟨17, true, (294717/1000000)⟩⟩, ⟨.polynomial 58, [74, 18, 21], ⟨79, true, (34453/100000)⟩⟩, ⟨.polynomial 59, [12, 72, 66], ⟨235, true, (5377/15625)⟩⟩]
def state26 : List Endpoint := [⟨235, true, (5377/15625)⟩, ⟨79, true, (34453/100000)⟩, ⟨17, true, (294717/1000000)⟩, ⟨48, true, (386161/1000000)⟩, ⟨45, true, (208017/500000)⟩, ⟨39, true, (452703/1000000)⟩, ⟨57, false, (109331/200000)⟩, ⟨124, true, (708567/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 60, [21, 72, 66], ⟨123, true, (330983/1000000)⟩⟩, ⟨.polynomial 63, [17, 66, 58], ⟨389, true, (302303/1000000)⟩⟩, ⟨.polynomial 64, [63, 16, 26], ⟨468, true, (327747/1000000)⟩⟩, ⟨.polynomial 65, [61, 22, 60], ⟨189, true, (194827/500000)⟩⟩, ⟨.polynomial 77, [87, 13, 34, 38, 58], ⟨28, true, (119083/1000000)⟩⟩, ⟨.polynomial 3, [15, 82, 34, 40, 56], ⟨15, true, (8607/62500)⟩⟩, ⟨.polynomial 78, [16, 82, 17, 85, 12], ⟨36, true, (83239/500000)⟩⟩, ⟨.polynomial 4, [88, 16, 10, 86, 57], ⟨68, true, (150541/1000000)⟩⟩]
def state27 : List Endpoint := [⟨68, true, (150541/1000000)⟩, ⟨36, true, (83239/500000)⟩, ⟨15, true, (8607/62500)⟩, ⟨28, true, (119083/1000000)⟩, ⟨189, true, (194827/500000)⟩, ⟨468, true, (327747/1000000)⟩, ⟨389, true, (302303/1000000)⟩, ⟨123, true, (330983/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 66, [87, 16, 43, 0, 56], ⟨69, true, (487/5000)⟩⟩, ⟨.polynomial 79, [19, 72, 13, 35, 57], ⟨345, true, (64243/500000)⟩⟩, ⟨.polynomial 7, [20, 69, 4, 37, 35], ⟨59, true, (66167/500000)⟩⟩, ⟨.polynomial 11, [18, 77, 83, 81, 56], ⟨146, true, (89269/500000)⟩⟩, ⟨.polynomial 67, [40, 28, 45, 79, 64], ⟨578, true, (131323/1000000)⟩⟩, ⟨.polynomial 12, [41, 78, 14, 80, 65], ⟨579, true, (152817/1000000)⟩⟩, ⟨.polynomial 15, [9, 12, 22, 89, 55], ⟨38, true, (11769/100000)⟩⟩, ⟨.polynomial 16, [0, 78, 24, 84, 64], ⟨358, true, (5201/50000)⟩⟩]
def state28 : List Endpoint := [⟨358, true, (5201/50000)⟩, ⟨38, true, (11769/100000)⟩, ⟨579, true, (152817/1000000)⟩, ⟨578, true, (131323/1000000)⟩, ⟨146, true, (89269/500000)⟩, ⟨59, true, (66167/500000)⟩, ⟨345, true, (64243/500000)⟩, ⟨69, true, (487/5000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 68, [26, 87, 43, 98, 5, 37, 67], ⟨256, true, (14371/100000)⟩⟩, ⟨.polynomial 69, [93, 1, 41, 27, 9, 84, 39], ⟨78, true, (167557/1000000)⟩⟩, ⟨.polynomial 26, [97, 49, 94, 86, 46, 84, 71], ⟨567, true, (150113/1000000)⟩⟩, ⟨.polynomial 27, [15, 12, 27, 85, 96, 37, 66], ⟨369, true, (39087/200000)⟩⟩, ⟨.polynomial 70, [24, 36, 83, 31, 23, 87, 68], ⟨347, true, (15143/125000)⟩⟩, ⟨.polynomial 29, [6, 40, 19, 23, 26, 79, 67], ⟨137, true, (88603/500000)⟩⟩, ⟨.polynomial 71, [105, 8, 22, 23, 52, 87, 76], ⟨279, true, (186829/1000000)⟩⟩, ⟨.polynomial 32, [27, 80, 86, 24, 26, 9, 71], ⟨479, true, (9261/62500)⟩⟩]
def state29 : List Endpoint := [⟨479, true, (9261/62500)⟩, ⟨279, true, (186829/1000000)⟩, ⟨137, true, (88603/500000)⟩, ⟨347, true, (15143/125000)⟩, ⟨369, true, (39087/200000)⟩, ⟨567, true, (150113/1000000)⟩, ⟨78, true, (167557/1000000)⟩, ⟨256, true, (14371/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 33, [106, 103, 7], ⟨25, true, (32971/100000)⟩⟩, ⟨.polynomial 81, [79, 18, 104], ⟨356, false, (76791/125000)⟩⟩, ⟨.polynomial 34, [19, 104, 92], ⟨13, true, (176239/500000)⟩⟩, ⟨.polynomial 38, [107, 9, 41], ⟨48, true, (194277/500000)⟩⟩, ⟨.polynomial 39, [107, 104, 9], ⟨57, true, (336113/1000000)⟩⟩, ⟨.polynomial 41, [105, 20, 52], ⟨79, true, (344753/1000000)⟩⟩, ⟨.polynomial 82, [104, 7, 6], ⟨249, true, (85601/200000)⟩⟩, ⟨.polynomial 44, [98, 96, 17], ⟨359, true, (338817/1000000)⟩⟩]
def state30 : List Endpoint := [⟨359, true, (338817/1000000)⟩, ⟨249, true, (85601/200000)⟩, ⟨79, true, (344753/1000000)⟩, ⟨57, true, (336113/1000000)⟩, ⟨48, true, (194277/500000)⟩, ⟨13, true, (176239/500000)⟩, ⟨356, false, (76791/125000)⟩, ⟨25, true, (32971/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨359, true, (338817/1000000)⟩, ⟨249, true, (85601/200000)⟩, ⟨79, true, (344753/1000000)⟩, ⟨57, true, (336113/1000000)⟩, ⟨48, true, (194277/500000)⟩, ⟨13, true, (176239/500000)⟩, ⟨356, false, (76791/125000)⟩, ⟨25, true, (32971/100000)⟩, ⟨479, true, (9261/62500)⟩, ⟨279, true, (186829/1000000)⟩, ⟨137, true, (88603/500000)⟩, ⟨347, true, (15143/125000)⟩, ⟨369, true, (39087/200000)⟩, ⟨567, true, (150113/1000000)⟩, ⟨78, true, (167557/1000000)⟩, ⟨38, true, (11769/100000)⟩, ⟨578, true, (131323/1000000)⟩, ⟨146, true, (89269/500000)⟩, ⟨59, true, (66167/500000)⟩, ⟨345, true, (64243/500000)⟩, ⟨69, true, (487/5000)⟩, ⟨36, true, (83239/500000)⟩, ⟨189, true, (194827/500000)⟩, ⟨468, true, (327747/1000000)⟩, ⟨389, true, (302303/1000000)⟩, ⟨123, true, (330983/1000000)⟩, ⟨235, true, (5377/15625)⟩, ⟨45, true, (208017/500000)⟩, ⟨57, false, (109331/200000)⟩, ⟨89, true, (3533/5000)⟩, ⟨58, true, (3533/5000)⟩, ⟨35, true, (744411/1000000)⟩, ⟨367, true, (144561/1000000)⟩, ⟨237, true, (9883/62500)⟩, ⟨378, true, (116303/1000000)⟩, ⟨456, true, (115017/500000)⟩, ⟨179, true, (101827/500000)⟩, ⟨678, true, (427/4000)⟩, ⟨79, false, (12231/20000)⟩, ⟨568, false, (124309/200000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨125, false, (8202319173/10000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨124, false, (17227/20000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨37, false, (413307134313/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240090263199/1000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (2773/20000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 22, 23, 25, 28, 29, 30, 31, 32, 36, 38, 40, 41, 42, 44, 45, 48, 49, 51, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 73, [13, 16, 37], ⟨568, true, (194093/500000)⟩⟩, ⟨.polynomial 80, [20], ⟨135, false, (435757/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [57, 72, 22, 83, 33, 28, 2], ⟨356, true, (413303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [55, 68, 80, 24, 17, 37, 60], ⟨678, true, (26783/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [56, 69, 81, 25, 6, 68, 40], ⟨679, true, (39491/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [57, 70, 82, 26, 34, 29, 27], ⟨689, true, (383273/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [55, 41, 84, 86, 10, 36], ⟨68, true, (150871/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [35, 20, 82, 85, 89, 33, 40], ⟨236, true, (146803/1000000)⟩⟩]
def state31 : List Endpoint := [⟨236, true, (146803/1000000)⟩, ⟨68, true, (150871/1000000)⟩, ⟨689, true, (383273/1000000)⟩, ⟨679, true, (39491/250000)⟩, ⟨678, true, (26783/250000)⟩, ⟨356, true, (413303/1000000)⟩, ⟨135, false, (435757/500000)⟩, ⟨568, true, (194093/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [56, 7, 1, 86, 26, 37], ⟨69, true, (1957/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [57, 8, 2, 87, 85, 67, 31], ⟨169, true, (31127/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [58, 26, 24, 13, 86, 68, 32], ⟨179, true, (103437/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [49, 6, 2, 86, 26, 45, 35], ⟨368, true, (72473/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [59, 6, 3, 5, 39, 74, 73], ⟨456, true, (117199/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [57, 21, 22, 86, 87, 81, 37], ⟨378, true, (29083/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [55, 22, 78, 25, 79, 31, 4], ⟨167, true, (54483/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [21, 28, 47, 81, 83, 77, 38], ⟨478, true, (128537/1000000)⟩⟩]
def state32 : List Endpoint := [⟨478, true, (128537/1000000)⟩, ⟨167, true, (54483/500000)⟩, ⟨378, true, (29083/250000)⟩, ⟨456, true, (117199/500000)⟩, ⟨368, true, (72473/500000)⟩, ⟨179, true, (103437/500000)⟩, ⟨169, true, (31127/250000)⟩, ⟨69, true, (1957/20000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [56, 73, 32, 75, 42, 41, 90], ⟨237, true, (32033/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [57, 74, 33, 76, 14, 82, 5], ⟨367, true, (72489/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [57, 14, 34, 31, 49, 39, 33], ⟨37, true, (118011/500000)⟩⟩, ⟨.polynomial 48, [94, 1], ⟨35, true, (186207/250000)⟩⟩, ⟨.polynomial 49, [95, 16], ⟨58, true, (353491/500000)⟩⟩, ⟨.polynomial 50, [96, 17], ⟨89, true, (353491/500000)⟩⟩, ⟨.polynomial 51, [82, 7], ⟨124, true, (44301/62500)⟩⟩, ⟨.polynomial 53, [76, 4, 89], ⟨57, false, (34049/62500)⟩⟩]
def state33 : List Endpoint := [⟨57, false, (34049/62500)⟩, ⟨124, true, (44301/62500)⟩, ⟨89, true, (353491/500000)⟩, ⟨58, true, (353491/500000)⟩, ⟨35, true, (186207/250000)⟩, ⟨37, true, (118011/500000)⟩, ⟨367, true, (72489/500000)⟩, ⟨237, true, (32033/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 76, [45, 15, 36], ⟨39, true, (459763/1000000)⟩⟩, ⟨.polynomial 0, [105, 103, 12], ⟨45, true, (210199/500000)⟩⟩, ⟨.polynomial 54, [105, 40, 10], ⟨48, true, (194547/500000)⟩⟩, ⟨.polynomial 56, [104, 102, 12], ⟨17, true, (147483/500000)⟩⟩, ⟨.polynomial 58, [103, 19, 23], ⟨79, true, (174407/500000)⟩⟩, ⟨.polynomial 59, [12, 101, 95], ⟨235, true, (69233/200000)⟩⟩, ⟨.polynomial 60, [22, 101, 95], ⟨123, true, (332803/1000000)⟩⟩, ⟨.polynomial 61, [102, 101, 21], ⟨129, true, (77627/250000)⟩⟩]
def state34 : List Endpoint := [⟨129, true, (77627/250000)⟩, ⟨123, true, (332803/1000000)⟩, ⟨235, true, (69233/200000)⟩, ⟨79, true, (174407/500000)⟩, ⟨17, true, (147483/500000)⟩, ⟨48, true, (194547/500000)⟩, ⟨45, true, (210199/500000)⟩, ⟨39, true, (459763/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨129, true, (77627/250000)⟩, ⟨123, true, (332803/1000000)⟩, ⟨235, true, (69233/200000)⟩, ⟨79, true, (174407/500000)⟩, ⟨17, true, (147483/500000)⟩, ⟨48, true, (194547/500000)⟩, ⟨45, true, (210199/500000)⟩, ⟨39, true, (459763/1000000)⟩, ⟨57, false, (34049/62500)⟩, ⟨124, true, (44301/62500)⟩, ⟨89, true, (353491/500000)⟩, ⟨58, true, (353491/500000)⟩, ⟨35, true, (186207/250000)⟩, ⟨37, true, (118011/500000)⟩, ⟨367, true, (72489/500000)⟩, ⟨237, true, (32033/200000)⟩, ⟨478, true, (128537/1000000)⟩, ⟨378, true, (29083/250000)⟩, ⟨456, true, (117199/500000)⟩, ⟨179, true, (103437/500000)⟩, ⟨236, true, (146803/1000000)⟩, ⟨679, true, (39491/250000)⟩, ⟨678, true, (26783/250000)⟩, ⟨135, false, (435757/500000)⟩, ⟨359, true, (338817/1000000)⟩, ⟨249, true, (85601/200000)⟩, ⟨57, true, (336113/1000000)⟩, ⟨13, true, (176239/500000)⟩, ⟨356, false, (76791/125000)⟩, ⟨25, true, (32971/100000)⟩, ⟨137, true, (88603/500000)⟩, ⟨347, true, (15143/125000)⟩, ⟨78, true, (167557/1000000)⟩, ⟨38, true, (11769/100000)⟩, ⟨59, true, (66167/500000)⟩, ⟨345, true, (64243/500000)⟩, ⟨79, false, (12231/20000)⟩, ⟨568, false, (124309/200000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨125, false, (8202319173/10000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨124, false, (17227/20000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨37, false, (413307134313/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240090263199/1000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (2773/20000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 24, 27, 28, 30, 32, 33, 35, 37, 38, 39, 42, 43, 46, 47, 50, 51, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 83, [31, 14, 58], ⟨346, true, (179561/500000)⟩⟩, ⟨.polynomial 63, [18, 63, 55], ⟨389, true, (75583/250000)⟩⟩, ⟨.polynomial 64, [60, 18, 24], ⟨468, true, (328669/1000000)⟩⟩, ⟨.polynomial 65, [58, 22, 57], ⟨189, true, (196437/500000)⟩⟩, ⟨.polynomial 77, [84, 15, 33, 37, 55], ⟨28, true, (29913/250000)⟩⟩, ⟨.polynomial 3, [17, 79, 32, 39, 53], ⟨15, true, (139187/1000000)⟩⟩, ⟨.polynomial 78, [18, 79, 19, 82, 14], ⟨36, true, (2093/12500)⟩⟩, ⟨.polynomial 4, [85, 18, 12, 83, 54], ⟨68, true, (75499/500000)⟩⟩]
def state35 : List Endpoint := [⟨68, true, (75499/500000)⟩, ⟨36, true, (2093/12500)⟩, ⟨15, true, (139187/1000000)⟩, ⟨28, true, (29913/250000)⟩, ⟨189, true, (196437/500000)⟩, ⟨468, true, (328669/1000000)⟩, ⟨389, true, (75583/250000)⟩, ⟨346, true, (179561/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 66, [84, 18, 42, 0, 54], ⟨69, true, (9791/100000)⟩⟩, ⟨.polynomial 6, [21, 75, 42, 44, 61], ⟨358, true, (26033/250000)⟩⟩, ⟨.polynomial 79, [22, 70, 16, 0, 56], ⟨345, true, (25821/200000)⟩⟩, ⟨.polynomial 7, [23, 67, 5, 35, 34], ⟨59, true, (16699/125000)⟩⟩, ⟨.polynomial 11, [21, 75, 81, 79, 56], ⟨146, true, (89287/500000)⟩⟩, ⟨.polynomial 84, [22, 69, 13, 74, 54], ⟨149, true, (66427/500000)⟩⟩, ⟨.polynomial 67, [40, 31, 46, 78, 63], ⟨578, true, (132307/1000000)⟩⟩, ⟨.polynomial 12, [41, 77, 18, 79, 64], ⟨579, true, (77059/500000)⟩⟩]
def state36 : List Endpoint := [⟨579, true, (77059/500000)⟩, ⟨578, true, (132307/1000000)⟩, ⟨149, true, (66427/500000)⟩, ⟨146, true, (89287/500000)⟩, ⟨59, true, (16699/125000)⟩, ⟨345, true, (25821/200000)⟩, ⟨358, true, (26033/250000)⟩, ⟨69, true, (9791/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 15, [11, 14, 26, 88, 56], ⟨38, true, (58967/500000)⟩⟩, ⟨.polynomial 68, [29, 85, 41, 96, 5, 37, 65], ⟨256, true, (144563/1000000)⟩⟩, ⟨.polynomial 69, [91, 8, 40, 30, 10, 82, 46], ⟨78, true, (2633/15625)⟩⟩, ⟨.polynomial 26, [95, 49, 92, 84, 45, 82, 69], ⟨567, true, (75391/500000)⟩⟩, ⟨.polynomial 85, [6, 40, 20, 19, 45, 83, 63], ⟨369, true, (99157/500000)⟩⟩, ⟨.polynomial 70, [27, 38, 81, 34, 26, 85, 67], ⟨347, true, (15281/125000)⟩⟩, ⟨.polynomial 29, [5, 41, 20, 26, 29, 77, 67], ⟨137, true, (89271/500000)⟩⟩, ⟨.polynomial 71, [103, 7, 25, 26, 52, 85, 74], ⟨279, true, (189679/1000000)⟩⟩]
def state37 : List Endpoint := [⟨279, true, (189679/1000000)⟩, ⟨137, true, (89271/500000)⟩, ⟨347, true, (15281/125000)⟩, ⟨369, true, (99157/500000)⟩, ⟨567, true, (75391/500000)⟩, ⟨78, true, (2633/15625)⟩, ⟨256, true, (144563/1000000)⟩, ⟨38, true, (58967/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 32, [30, 78, 84, 27, 29, 8, 70], ⟨479, true, (18773/125000)⟩⟩, ⟨.polynomial 33, [104, 101, 7], ⟨25, true, (330563/1000000)⟩⟩, ⟨.polynomial 81, [77, 19, 102], ⟨356, false, (306683/500000)⟩⟩, ⟨.polynomial 34, [20, 102, 90], ⟨13, true, (2209/6250)⟩⟩, ⟨.polynomial 38, [105, 9, 44], ⟨48, true, (390049/1000000)⟩⟩, ⟨.polynomial 39, [105, 102, 9], ⟨57, true, (168391/500000)⟩⟩, ⟨.polynomial 41, [103, 21, 51], ⟨79, true, (174437/500000)⟩⟩, ⟨.polynomial 82, [102, 7, 6], ⟨249, true, (432863/1000000)⟩⟩]
def state38 : List Endpoint := [⟨249, true, (432863/1000000)⟩, ⟨79, true, (174437/500000)⟩, ⟨57, true, (168391/500000)⟩, ⟨48, true, (390049/1000000)⟩, ⟨13, true, (2209/6250)⟩, ⟨356, false, (306683/500000)⟩, ⟨25, true, (330563/1000000)⟩, ⟨479, true, (18773/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 44, [96, 94, 16], ⟨359, true, (170059/500000)⟩⟩, ⟨.polynomial 73, [13, 18, 55], ⟨568, true, (390221/1000000)⟩⟩, ⟨.polynomial 80, [23], ⟨135, false, (174179/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [88, 103, 26, 114, 47, 37, 2], ⟨356, true, (41459/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [86, 99, 111, 29, 17, 53, 91], ⟨678, true, (53637/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [87, 100, 112, 30, 6, 99, 56], ⟨679, true, (79781/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [88, 101, 113, 31, 48, 36, 34], ⟨689, true, (384313/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [86, 57, 115, 117, 10, 50], ⟨68, true, (15113/100000)⟩⟩]
def state39 : List Endpoint := [⟨68, true, (15113/100000)⟩, ⟨689, true, (384313/1000000)⟩, ⟨679, true, (79781/500000)⟩, ⟨678, true, (53637/500000)⟩, ⟨356, true, (41459/100000)⟩, ⟨135, false, (174179/200000)⟩, ⟨568, true, (390221/1000000)⟩, ⟨359, true, (170059/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨68, true, (15113/100000)⟩, ⟨689, true, (384313/1000000)⟩, ⟨679, true, (79781/500000)⟩, ⟨678, true, (53637/500000)⟩, ⟨356, true, (41459/100000)⟩, ⟨135, false, (174179/200000)⟩, ⟨568, true, (390221/1000000)⟩, ⟨359, true, (170059/500000)⟩, ⟨249, true, (432863/1000000)⟩, ⟨57, true, (168391/500000)⟩, ⟨13, true, (2209/6250)⟩, ⟨356, false, (306683/500000)⟩, ⟨25, true, (330563/1000000)⟩, ⟨479, true, (18773/125000)⟩, ⟨279, true, (189679/1000000)⟩, ⟨137, true, (89271/500000)⟩, ⟨347, true, (15281/125000)⟩, ⟨369, true, (99157/500000)⟩, ⟨567, true, (75391/500000)⟩, ⟨78, true, (2633/15625)⟩, ⟨38, true, (58967/500000)⟩, ⟨578, true, (132307/1000000)⟩, ⟨146, true, (89287/500000)⟩, ⟨59, true, (16699/125000)⟩, ⟨345, true, (25821/200000)⟩, ⟨36, true, (2093/12500)⟩, ⟨189, true, (196437/500000)⟩, ⟨468, true, (328669/1000000)⟩, ⟨389, true, (75583/250000)⟩, ⟨123, true, (332803/1000000)⟩, ⟨235, true, (69233/200000)⟩, ⟨45, true, (210199/500000)⟩, ⟨57, false, (34049/62500)⟩, ⟨89, true, (353491/500000)⟩, ⟨35, true, (186207/250000)⟩, ⟨367, true, (72489/500000)⟩, ⟨237, true, (32033/200000)⟩, ⟨378, true, (29083/250000)⟩, ⟨79, false, (12231/20000)⟩, ⟨568, false, (124309/200000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨125, false, (8202319173/10000000000)⟩, ⟨249, false, (417127162841/500000000000)⟩, ⟨124, false, (17227/20000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨37, false, (413307134313/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240090263199/1000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (2773/20000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 27, 28, 29, 33, 36, 37, 38, 41, 42, 46, 48, 50, 52, 54, 55, 57, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [32, 18, 75, 78, 82, 30, 36], ⟨236, true, (147683/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [33, 19, 76, 79, 51, 8, 65], ⟨369, false, (237261/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [50, 8, 2, 80, 25, 35], ⟨69, true, (98147/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [51, 9, 3, 81, 79, 61, 29], ⟨169, true, (2497/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [52, 25, 23, 13, 80, 62, 30], ⟨179, true, (208339/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [43, 7, 2, 80, 25, 42, 33], ⟨368, true, (29007/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [53, 7, 3, 6, 37, 68, 67], ⟨456, true, (118349/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [51, 20, 21, 80, 81, 75, 35], ⟨378, true, (23267/200000)⟩⟩]
def state40 : List Endpoint := [⟨378, true, (23267/200000)⟩, ⟨456, true, (118349/500000)⟩, ⟨368, true, (29007/200000)⟩, ⟨179, true, (208339/1000000)⟩, ⟨169, true, (2497/20000)⟩, ⟨69, true, (98147/1000000)⟩, ⟨369, false, (237261/500000)⟩, ⟨236, true, (147683/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 21, 72, 24, 73, 30, 4], ⟨167, true, (54537/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [20, 27, 44, 75, 77, 71, 36], ⟨478, true, (32183/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [50, 67, 31, 69, 40, 39, 84], ⟨237, true, (80491/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [51, 68, 32, 70, 15, 76, 5], ⟨367, true, (145151/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [51, 15, 33, 30, 46, 37, 32], ⟨37, true, (236669/1000000)⟩⟩, ⟨.polynomial 48, [88, 1], ⟨35, true, (745001/1000000)⟩⟩, ⟨.polynomial 49, [89, 17], ⟨58, true, (176781/250000)⟩⟩, ⟨.polynomial 50, [90, 18], ⟨89, true, (176781/250000)⟩⟩]
def state41 : List Endpoint := [⟨89, true, (176781/250000)⟩, ⟨58, true, (176781/250000)⟩, ⟨35, true, (745001/1000000)⟩, ⟨37, true, (236669/1000000)⟩, ⟨367, true, (145151/1000000)⟩, ⟨237, true, (80491/500000)⟩, ⟨478, true, (32183/250000)⟩, ⟨167, true, (54537/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 51, [76, 7], ⟨124, true, (177231/250000)⟩⟩, ⟨.polynomial 53, [70, 4, 83], ⟨57, false, (544137/1000000)⟩⟩, ⟨.polynomial 76, [43, 15, 35], ⟨39, true, (463901/1000000)⟩⟩, ⟨.polynomial 0, [99, 97, 12], ⟨45, true, (211349/500000)⟩⟩, ⟨.polynomial 54, [99, 39, 10], ⟨48, true, (97561/250000)⟩⟩, ⟨.polynomial 56, [98, 96, 12], ⟨17, true, (147537/500000)⟩⟩, ⟨.polynomial 58, [97, 19, 24], ⟨79, true, (350709/1000000)⟩⟩, ⟨.polynomial 59, [12, 95, 89], ⟨235, true, (173491/500000)⟩⟩]
def state42 : List Endpoint := [⟨235, true, (173491/500000)⟩, ⟨79, true, (350709/1000000)⟩, ⟨17, true, (147537/500000)⟩, ⟨48, true, (97561/250000)⟩, ⟨45, true, (211349/500000)⟩, ⟨39, true, (463901/1000000)⟩, ⟨57, false, (544137/1000000)⟩, ⟨124, true, (177231/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 60, [23, 95, 89], ⟨123, true, (333683/1000000)⟩⟩, ⟨.polynomial 61, [96, 95, 21], ⟨129, true, (6217/20000)⟩⟩, ⟨.polynomial 83, [42, 14, 86], ⟨346, true, (360399/1000000)⟩⟩, ⟨.polynomial 63, [19, 91, 83], ⟨389, true, (60467/200000)⟩⟩, ⟨.polynomial 64, [88, 18, 31], ⟨468, true, (164503/500000)⟩⟩, ⟨.polynomial 65, [86, 24, 85], ⟨189, true, (394339/1000000)⟩⟩, ⟨.polynomial 77, [112, 15, 42, 50, 83], ⟨28, true, (59937/500000)⟩⟩, ⟨.polynomial 3, [17, 107, 41, 54, 81], ⟨15, true, (139893/1000000)⟩⟩]
def state43 : List Endpoint := [⟨15, true, (139893/1000000)⟩, ⟨28, true, (59937/500000)⟩, ⟨189, true, (394339/1000000)⟩, ⟨468, true, (164503/500000)⟩, ⟨389, true, (60467/200000)⟩, ⟨346, true, (360399/1000000)⟩, ⟨129, true, (6217/20000)⟩, ⟨123, true, (333683/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 78, [18, 107, 19, 110, 14], ⟨36, true, (8389/50000)⟩⟩, ⟨.polynomial 4, [113, 18, 12, 111, 82], ⟨68, true, (18897/125000)⟩⟩, ⟨.polynomial 66, [112, 18, 57, 0, 82], ⟨69, true, (98169/1000000)⟩⟩, ⟨.polynomial 6, [21, 103, 55, 59, 89], ⟨358, true, (2607/25000)⟩⟩, ⟨.polynomial 79, [22, 98, 16, 0, 84], ⟨345, true, (32367/250000)⟩⟩, ⟨.polynomial 7, [23, 95, 5, 44, 42], ⟨59, true, (134189/1000000)⟩⟩, ⟨.polynomial 11, [21, 103, 109, 107, 84], ⟨146, true, (17859/100000)⟩⟩, ⟨.polynomial 84, [22, 97, 13, 102, 82], ⟨149, true, (33231/250000)⟩⟩]
def state44 : List Endpoint := [⟨149, true, (33231/250000)⟩, ⟨146, true, (17859/100000)⟩, ⟨59, true, (134189/1000000)⟩, ⟨345, true, (32367/250000)⟩, ⟨358, true, (2607/25000)⟩, ⟨69, true, (98169/1000000)⟩, ⟨68, true, (18897/125000)⟩, ⟨36, true, (8389/50000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨149, true, (33231/250000)⟩, ⟨146, true, (17859/100000)⟩, ⟨59, true, (134189/1000000)⟩, ⟨345, true, (32367/250000)⟩, ⟨358, true, (2607/25000)⟩, ⟨69, true, (98169/1000000)⟩, ⟨68, true, (18897/125000)⟩, ⟨36, true, (8389/50000)⟩, ⟨28, true, (59937/500000)⟩, ⟨189, true, (394339/1000000)⟩, ⟨468, true, (164503/500000)⟩, ⟨389, true, (60467/200000)⟩, ⟨346, true, (360399/1000000)⟩, ⟨129, true, (6217/20000)⟩, ⟨123, true, (333683/1000000)⟩, ⟨235, true, (173491/500000)⟩, ⟨79, true, (350709/1000000)⟩, ⟨17, true, (147537/500000)⟩, ⟨48, true, (97561/250000)⟩, ⟨45, true, (211349/500000)⟩, ⟨39, true, (463901/1000000)⟩, ⟨57, false, (544137/1000000)⟩, ⟨89, true, (176781/250000)⟩, ⟨58, true, (176781/250000)⟩, ⟨35, true, (745001/1000000)⟩, ⟨37, true, (236669/1000000)⟩, ⟨367, true, (145151/1000000)⟩, ⟨237, true, (80491/500000)⟩, ⟨478, true, (32183/250000)⟩, ⟨378, true, (23267/200000)⟩, ⟨456, true, (118349/500000)⟩, ⟨179, true, (208339/1000000)⟩, ⟨369, false, (237261/500000)⟩, ⟨236, true, (147683/1000000)⟩, ⟨679, true, (79781/500000)⟩, ⟨678, true, (53637/500000)⟩, ⟨356, true, (41459/100000)⟩, ⟨359, true, (170059/500000)⟩, ⟨249, true, (432863/1000000)⟩, ⟨57, true, (168391/500000)⟩, ⟨356, false, (306683/500000)⟩, ⟨25, true, (330563/1000000)⟩, ⟨137, true, (89271/500000)⟩, ⟨78, true, (2633/15625)⟩, ⟨79, false, (12231/20000)⟩, ⟨568, false, (124309/200000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨125, false, (8202319173/10000000000)⟩, ⟨124, false, (17227/20000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨37, false, (413307134313/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240090263199/1000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (2773/20000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33, 35, 38, 39, 42, 43, 44, 47, 48, 49, 51, 52, 55, 59, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 67, [39, 29, 43, 71, 56], ⟨578, true, (16589/125000)⟩⟩, ⟨.polynomial 12, [40, 70, 17, 72, 57], ⟨579, true, (30939/200000)⟩⟩, ⟨.polynomial 15, [10, 13, 24, 81, 50], ⟨38, true, (29507/250000)⟩⟩, ⟨.polynomial 68, [27, 78, 40, 89, 5, 36, 58], ⟨256, true, (72487/500000)⟩⟩, ⟨.polynomial 69, [84, 8, 39, 28, 10, 75, 44], ⟨78, true, (169029/1000000)⟩⟩, ⟨.polynomial 26, [88, 47, 85, 77, 44, 75, 62], ⟨567, true, (4721/31250)⟩⟩, ⟨.polynomial 86, [69, 13, 87, 42, 8, 76, 38], ⟨15, true, (35109/250000)⟩⟩, ⟨.polynomial 85, [7, 40, 20, 19, 45, 77, 57], ⟨369, true, (19959/100000)⟩⟩]
def state45 : List Endpoint := [⟨369, true, (19959/100000)⟩, ⟨15, true, (35109/250000)⟩, ⟨567, true, (4721/31250)⟩, ⟨78, true, (169029/1000000)⟩, ⟨256, true, (72487/500000)⟩, ⟨38, true, (29507/250000)⟩, ⟨579, true, (30939/200000)⟩, ⟨578, true, (16589/125000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 70, [27, 37, 75, 33, 26, 79, 61], ⟨347, true, (24549/200000)⟩⟩, ⟨.polynomial 29, [6, 40, 20, 26, 29, 71, 61], ⟨137, true, (179239/1000000)⟩⟩, ⟨.polynomial 71, [97, 8, 25, 26, 51, 79, 68], ⟨279, true, (19091/100000)⟩⟩, ⟨.polynomial 32, [30, 72, 78, 27, 29, 9, 64], ⟨479, true, (151089/1000000)⟩⟩, ⟨.polynomial 33, [98, 95, 8], ⟨25, true, (165487/500000)⟩⟩, ⟨.polynomial 81, [71, 20, 96], ⟨356, false, (306513/500000)⟩⟩, ⟨.polynomial 38, [98, 9, 42], ⟨48, true, (390761/1000000)⟩⟩, ⟨.polynomial 39, [98, 95, 9], ⟨57, true, (21067/62500)⟩⟩]
def state46 : List Endpoint := [⟨57, true, (21067/62500)⟩, ⟨48, true, (390761/1000000)⟩, ⟨356, false, (306513/500000)⟩, ⟨25, true, (165487/500000)⟩, ⟨479, true, (151089/1000000)⟩, ⟨279, true, (19091/100000)⟩, ⟨137, true, (179239/1000000)⟩, ⟨347, true, (24549/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 41, [96, 21, 50], ⟨79, true, (350731/1000000)⟩⟩, ⟨.polynomial 82, [95, 6, 5], ⟨249, true, (434999/1000000)⟩⟩, ⟨.polynomial 44, [89, 87, 16], ⟨359, true, (68139/200000)⟩⟩, ⟨.polynomial 73, [13, 18, 54], ⟨568, true, (195529/500000)⟩⟩, ⟨.polynomial 80, [23], ⟨135, false, (217633/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [81, 96, 26, 107, 45, 36, 2], ⟨356, true, (415143/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [79, 92, 104, 29, 17, 51, 84], ⟨678, true, (2147/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [80, 93, 105, 30, 6, 92, 54], ⟨679, true, (10017/62500)⟩⟩]
def state47 : List Endpoint := [⟨679, true, (10017/62500)⟩, ⟨678, true, (2147/20000)⟩, ⟨356, true, (415143/1000000)⟩, ⟨135, false, (217633/250000)⟩, ⟨568, true, (195529/500000)⟩, ⟨359, true, (68139/200000)⟩, ⟨249, true, (434999/1000000)⟩, ⟨79, true, (350731/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [81, 94, 106, 31, 46, 35, 33], ⟨689, true, (76953/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [79, 55, 108, 110, 10, 48], ⟨68, true, (151247/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [47, 20, 106, 109, 113, 41, 53], ⟨236, true, (148027/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [48, 21, 107, 110, 82, 8, 96], ⟨369, false, (236999/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [81, 8, 2, 111, 30, 50], ⟨69, true, (98283/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [82, 9, 3, 112, 110, 92, 38], ⟨169, true, (25001/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [83, 29, 25, 14, 111, 93, 39], ⟨179, true, (104501/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [75, 7, 2, 111, 28, 60, 42], ⟨368, true, (18133/125000)⟩⟩]
def state48 : List Endpoint := [⟨368, true, (18133/125000)⟩, ⟨179, true, (104501/500000)⟩, ⟨169, true, (25001/200000)⟩, ⟨69, true, (98283/1000000)⟩, ⟨369, false, (236999/500000)⟩, ⟨236, true, (148027/1000000)⟩, ⟨68, true, (151247/1000000)⟩, ⟨689, true, (76953/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨368, true, (18133/125000)⟩, ⟨179, true, (104501/500000)⟩, ⟨169, true, (25001/200000)⟩, ⟨69, true, (98283/1000000)⟩, ⟨369, false, (236999/500000)⟩, ⟨236, true, (148027/1000000)⟩, ⟨68, true, (151247/1000000)⟩, ⟨689, true, (76953/200000)⟩, ⟨679, true, (10017/62500)⟩, ⟨678, true, (2147/20000)⟩, ⟨356, true, (415143/1000000)⟩, ⟨135, false, (217633/250000)⟩, ⟨359, true, (68139/200000)⟩, ⟨249, true, (434999/1000000)⟩, ⟨57, true, (21067/62500)⟩, ⟨356, false, (306513/500000)⟩, ⟨25, true, (165487/500000)⟩, ⟨479, true, (151089/1000000)⟩, ⟨137, true, (179239/1000000)⟩, ⟨347, true, (24549/200000)⟩, ⟨369, true, (19959/100000)⟩, ⟨15, true, (35109/250000)⟩, ⟨567, true, (4721/31250)⟩, ⟨78, true, (169029/1000000)⟩, ⟨38, true, (29507/250000)⟩, ⟨578, true, (16589/125000)⟩, ⟨146, true, (17859/100000)⟩, ⟨59, true, (134189/1000000)⟩, ⟨345, true, (32367/250000)⟩, ⟨36, true, (8389/50000)⟩, ⟨468, true, (164503/500000)⟩, ⟨389, true, (60467/200000)⟩, ⟨123, true, (333683/1000000)⟩, ⟨235, true, (173491/500000)⟩, ⟨45, true, (211349/500000)⟩, ⟨35, true, (745001/1000000)⟩, ⟨367, true, (145151/1000000)⟩, ⟨378, true, (23267/200000)⟩, ⟨79, false, (12231/20000)⟩, ⟨568, false, (124309/200000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨125, false, (8202319173/10000000000)⟩, ⟨124, false, (17227/20000)⟩, ⟨123, false, (3219777981/5000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨37, false, (413307134313/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240090263199/1000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (2773/20000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (263839578381/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 31, 33, 34, 35, 39, 42, 43, 46, 47, 51, 56, 58, 61, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [46, 7, 3, 6, 34, 61, 60], ⟨456, true, (237877/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [42, 18, 64, 20, 65, 27, 3], ⟨167, true, (109123/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [17, 24, 38, 67, 69, 63, 32], ⟨478, true, (128803/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [43, 59, 28, 61, 36, 35, 75], ⟨237, true, (161339/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [44, 60, 29, 62, 14, 68, 4], ⟨367, true, (145223/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [44, 14, 30, 27, 40, 34, 29], ⟨37, true, (118469/500000)⟩⟩, ⟨.polynomial 48, [79, 1], ⟨35, true, (745073/1000000)⟩⟩, ⟨.polynomial 49, [80, 16], ⟨58, true, (442/625)⟩⟩]
def state49 : List Endpoint := [⟨58, true, (442/625)⟩, ⟨35, true, (745073/1000000)⟩, ⟨37, true, (118469/500000)⟩, ⟨367, true, (145223/1000000)⟩, ⟨237, true, (161339/1000000)⟩, ⟨478, true, (128803/1000000)⟩, ⟨167, true, (109123/1000000)⟩, ⟨456, true, (237877/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 50, [81, 17], ⟨89, true, (442/625)⟩⟩, ⟨.polynomial 51, [68, 7], ⟨124, true, (708973/1000000)⟩⟩, ⟨.polynomial 53, [62, 4, 75], ⟨57, false, (135967/250000)⟩⟩, ⟨.polynomial 76, [40, 14, 31], ⟨39, true, (465653/1000000)⟩⟩, ⟨.polynomial 0, [90, 88, 11], ⟨45, true, (423877/1000000)⟩⟩, ⟨.polynomial 54, [90, 36, 10], ⟨48, true, (24427/62500)⟩⟩, ⟨.polynomial 56, [89, 87, 12], ⟨17, true, (295123/1000000)⟩⟩, ⟨.polynomial 58, [88, 18, 23], ⟨79, true, (70311/200000)⟩⟩]
def state50 : List Endpoint := [⟨79, true, (70311/200000)⟩, ⟨17, true, (295123/1000000)⟩, ⟨48, true, (24427/62500)⟩, ⟨45, true, (423877/1000000)⟩, ⟨39, true, (465653/1000000)⟩, ⟨57, false, (135967/250000)⟩, ⟨124, true, (708973/1000000)⟩, ⟨89, true, (442/625)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 59, [12, 87, 81], ⟨235, true, (347339/1000000)⟩⟩, ⟨.polynomial 60, [22, 87, 81], ⟨123, true, (334027/1000000)⟩⟩, ⟨.polynomial 61, [88, 87, 20], ⟨129, true, (62201/200000)⟩⟩, ⟨.polynomial 83, [38, 14, 78], ⟨346, true, (45121/125000)⟩⟩, ⟨.polynomial 64, [79, 17, 29], ⟨468, true, (329153/1000000)⟩⟩, ⟨.polynomial 65, [77, 22, 76], ⟨189, true, (197501/500000)⟩⟩, ⟨.polynomial 77, [102, 14, 38, 46, 74], ⟨28, true, (119973/1000000)⟩⟩, ⟨.polynomial 78, [16, 96, 17, 99, 12], ⟨36, true, (167921/1000000)⟩⟩]
def state51 : List Endpoint := [⟨36, true, (167921/1000000)⟩, ⟨28, true, (119973/1000000)⟩, ⟨189, true, (197501/500000)⟩, ⟨468, true, (329153/1000000)⟩, ⟨346, true, (45121/125000)⟩, ⟨129, true, (62201/200000)⟩, ⟨123, true, (334027/1000000)⟩, ⟨235, true, (347339/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 4, [102, 16, 10, 100, 72], ⟨68, true, (151267/1000000)⟩⟩, ⟨.polynomial 66, [101, 16, 52, 0, 72], ⟨69, true, (49147/500000)⟩⟩, ⟨.polynomial 6, [19, 93, 50, 54, 79], ⟨358, true, (26089/250000)⟩⟩, ⟨.polynomial 79, [20, 88, 14, 0, 74], ⟨345, true, (129653/1000000)⟩⟩, ⟨.polynomial 7, [21, 85, 49, 40, 39], ⟨59, true, (67279/500000)⟩⟩, ⟨.polynomial 11, [19, 93, 99, 97, 74], ⟨146, true, (178597/1000000)⟩⟩, ⟨.polynomial 84, [20, 87, 11, 92, 73], ⟨149, true, (33239/250000)⟩⟩, ⟨.polynomial 67, [45, 68, 54, 96, 81], ⟨578, true, (13291/100000)⟩⟩]
def state52 : List Endpoint := [⟨578, true, (13291/100000)⟩, ⟨149, true, (33239/250000)⟩, ⟨146, true, (178597/1000000)⟩, ⟨59, true, (67279/500000)⟩, ⟨345, true, (129653/1000000)⟩, ⟨358, true, (26089/250000)⟩, ⟨69, true, (49147/500000)⟩, ⟨68, true, (151267/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 12, [46, 95, 16, 97, 82], ⟨579, true, (3099/20000)⟩⟩, ⟨.polynomial 15, [10, 64, 24, 105, 75], ⟨38, true, (11807/100000)⟩⟩, ⟨.polynomial 68, [27, 103, 46, 113, 5, 39, 83], ⟨256, true, (9073/62500)⟩⟩, ⟨.polynomial 69, [108, 8, 44, 28, 10, 100, 50], ⟨78, true, (169253/1000000)⟩⟩, ⟨.polynomial 26, [112, 54, 109, 102, 50, 100, 87], ⟨567, true, (75607/500000)⟩⟩, ⟨.polynomial 86, [94, 13, 111, 47, 8, 101, 41], ⟨15, true, (140799/1000000)⟩⟩, ⟨.polynomial 85, [7, 43, 19, 18, 51, 102, 82], ⟨369, true, (200149/1000000)⟩⟩, ⟨.polynomial 70, [26, 76, 100, 33, 25, 104, 86], ⟨347, true, (122993/1000000)⟩⟩]
def state53 : List Endpoint := [⟨347, true, (122993/1000000)⟩, ⟨369, true, (200149/1000000)⟩, ⟨15, true, (140799/1000000)⟩, ⟨567, true, (75607/500000)⟩, ⟨78, true, (169253/1000000)⟩, ⟨256, true, (9073/62500)⟩, ⟨38, true, (11807/100000)⟩, ⟨579, true, (3099/20000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨347, true, (122993/1000000)⟩, ⟨369, true, (200149/1000000)⟩, ⟨15, true, (140799/1000000)⟩, ⟨567, true, (75607/500000)⟩, ⟨78, true, (169253/1000000)⟩, ⟨256, true, (9073/62500)⟩, ⟨38, true, (11807/100000)⟩, ⟨579, true, (3099/20000)⟩, ⟨578, true, (13291/100000)⟩, ⟨146, true, (178597/1000000)⟩, ⟨59, true, (67279/500000)⟩, ⟨345, true, (129653/1000000)⟩, ⟨69, true, (49147/500000)⟩, ⟨36, true, (167921/1000000)⟩, ⟨189, true, (197501/500000)⟩, ⟨468, true, (329153/1000000)⟩, ⟨123, true, (334027/1000000)⟩, ⟨235, true, (347339/1000000)⟩, ⟨79, true, (70311/200000)⟩, ⟨17, true, (295123/1000000)⟩, ⟨48, true, (24427/62500)⟩, ⟨45, true, (423877/1000000)⟩, ⟨39, true, (465653/1000000)⟩, ⟨57, false, (135967/250000)⟩, ⟨89, true, (442/625)⟩, ⟨58, true, (442/625)⟩, ⟨35, true, (745073/1000000)⟩, ⟨367, true, (145223/1000000)⟩, ⟨237, true, (161339/1000000)⟩, ⟨478, true, (128803/1000000)⟩, ⟨456, true, (237877/1000000)⟩, ⟨179, true, (104501/500000)⟩, ⟨679, true, (10017/62500)⟩, ⟨678, true, (2147/20000)⟩, ⟨389, true, (60467/200000)⟩, ⟨378, true, (23267/200000)⟩, ⟨79, false, (12231/20000)⟩, ⟨568, false, (124309/200000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨349, false, (14746332747/20000000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨37, false, (413307134313/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240090263199/1000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 35, 36, 37, 39, 41, 48, 49, 71, 77, 78, 79, 80, 81, 82, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 29, [6, 31, 34, 19, 22, 51, 41], ⟨137, true, (89771/500000)⟩⟩, ⟨.polynomial 32, [22, 51, 57, 19, 21, 8, 43], ⟨479, true, (75761/500000)⟩⟩, ⟨.polynomial 33, [74, 71, 7], ⟨25, true, (10349/31250)⟩⟩, ⟨.polynomial 81, [50, 16, 72], ⟨356, false, (122577/200000)⟩⟩, ⟨.polynomial 38, [74, 8, 33], ⟨48, true, (24441/62500)⟩⟩, ⟨.polynomial 39, [74, 71, 8], ⟨57, true, (168607/500000)⟩⟩, ⟨.polynomial 41, [72, 18, 38], ⟨79, true, (175783/500000)⟩⟩, ⟨.polynomial 44, [66, 64, 14], ⟨359, true, (6819/20000)⟩⟩]
def state54 : List Endpoint := [⟨359, true, (6819/20000)⟩, ⟨79, true, (175783/500000)⟩, ⟨57, true, (168607/500000)⟩, ⟨48, true, (24441/62500)⟩, ⟨356, false, (122577/200000)⟩, ⟨25, true, (10349/31250)⟩, ⟨479, true, (75761/500000)⟩, ⟨137, true, (89771/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 73, [11, 16, 41], ⟨568, true, (195737/500000)⟩⟩, ⟨.polynomial 80, [20], ⟨135, false, (870347/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [59, 72, 22, 82, 36, 27, 2], ⟨356, true, (83077/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [57, 69, 79, 24, 15, 46, 62], ⟨678, true, (53691/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [58, 70, 80, 25, 5, 69, 43], ⟨679, true, (16059/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [59, 71, 81, 26, 37, 47, 27], ⟨689, true, (384969/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [57, 44, 83, 85, 9, 39], ⟨68, true, (75649/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [38, 18, 81, 84, 88, 32, 43], ⟨236, true, (148177/1000000)⟩⟩]
def state55 : List Endpoint := [⟨236, true, (148177/1000000)⟩, ⟨68, true, (75649/500000)⟩, ⟨689, true, (384969/1000000)⟩, ⟨679, true, (16059/100000)⟩, ⟨678, true, (53691/500000)⟩, ⟨356, true, (83077/200000)⟩, ⟨135, false, (870347/1000000)⟩, ⟨568, true, (195737/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [39, 19, 82, 85, 60, 8, 73], ⟨369, false, (473777/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [59, 8, 2, 86, 27, 41], ⟨69, true, (98363/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [60, 9, 3, 87, 85, 70, 32], ⟨169, true, (31269/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [61, 27, 23, 13, 86, 71, 33], ⟨179, true, (104653/500000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [56, 7, 2, 86, 26, 55, 54], ⟨368, true, (36269/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [62, 7, 3, 6, 42, 77, 76], ⟨456, true, (29809/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [61, 20, 79, 22, 80, 31, 3], ⟨167, true, (109147/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [19, 26, 50, 82, 84, 79, 38], ⟨478, true, (64417/500000)⟩⟩]
def state56 : List Endpoint := [⟨478, true, (64417/500000)⟩, ⟨167, true, (109147/1000000)⟩, ⟨456, true, (29809/125000)⟩, ⟨368, true, (36269/250000)⟩, ⟨179, true, (104653/500000)⟩, ⟨169, true, (31269/250000)⟩, ⟨69, true, (98363/1000000)⟩, ⟨369, false, (473777/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [62, 75, 32, 77, 41, 40, 89], ⟨237, true, (80747/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [63, 76, 33, 78, 14, 83, 4], ⟨367, true, (72627/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [63, 14, 34, 29, 52, 39, 32], ⟨37, true, (47411/200000)⟩⟩, ⟨.polynomial 48, [93, 1], ⟨35, true, (46569/62500)⟩⟩, ⟨.polynomial 49, [94, 16], ⟨58, true, (22101/31250)⟩⟩, ⟨.polynomial 50, [95, 17], ⟨89, true, (22101/31250)⟩⟩, ⟨.polynomial 53, [77, 3, 89], ⟨57, false, (543751/1000000)⟩⟩, ⟨.polynomial 76, [44, 13, 32], ⟨39, true, (466433/1000000)⟩⟩]
def state57 : List Endpoint := [⟨39, true, (466433/1000000)⟩, ⟨57, false, (543751/1000000)⟩, ⟨89, true, (22101/31250)⟩, ⟨58, true, (22101/31250)⟩, ⟨35, true, (46569/62500)⟩, ⟨37, true, (47411/200000)⟩, ⟨367, true, (72627/500000)⟩, ⟨237, true, (80747/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨39, true, (466433/1000000)⟩, ⟨57, false, (543751/1000000)⟩, ⟨89, true, (22101/31250)⟩, ⟨58, true, (22101/31250)⟩, ⟨35, true, (46569/62500)⟩, ⟨37, true, (47411/200000)⟩, ⟨367, true, (72627/500000)⟩, ⟨237, true, (80747/500000)⟩, ⟨478, true, (64417/500000)⟩, ⟨167, true, (109147/1000000)⟩, ⟨456, true, (29809/125000)⟩, ⟨179, true, (104653/500000)⟩, ⟨69, true, (98363/1000000)⟩, ⟨369, false, (473777/1000000)⟩, ⟨236, true, (148177/1000000)⟩, ⟨679, true, (16059/100000)⟩, ⟨678, true, (53691/500000)⟩, ⟨356, true, (83077/200000)⟩, ⟨135, false, (870347/1000000)⟩, ⟨359, true, (6819/20000)⟩, ⟨57, true, (168607/500000)⟩, ⟨356, false, (122577/200000)⟩, ⟨25, true, (10349/31250)⟩, ⟨137, true, (89771/500000)⟩, ⟨15, true, (140799/1000000)⟩, ⟨78, true, (169253/1000000)⟩, ⟨38, true, (11807/100000)⟩, ⟨59, true, (67279/500000)⟩, ⟨345, true, (129653/1000000)⟩, ⟨389, true, (60467/200000)⟩, ⟨378, true, (23267/200000)⟩, ⟨79, false, (12231/20000)⟩, ⟨568, false, (124309/200000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨39, false, (832790431179/1000000000000)⟩, ⟨37, false, (413307134313/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240090263199/1000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 19, 20, 21, 22, 24, 26, 28, 29, 31, 34, 36, 38, 42, 43, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 0, [65, 63, 10], ⟨45, true, (53059/125000)⟩⟩, ⟨.polynomial 54, [65, 26, 9], ⟨48, true, (391087/1000000)⟩⟩, ⟨.polynomial 56, [64, 62, 11], ⟨17, true, (295147/1000000)⟩⟩, ⟨.polynomial 58, [63, 15, 18], ⟨79, true, (351953/1000000)⟩⟩, ⟨.polynomial 59, [11, 62, 57], ⟨235, true, (173747/500000)⟩⟩, ⟨.polynomial 60, [19, 62, 57], ⟨123, true, (334177/1000000)⟩⟩, ⟨.polynomial 64, [54, 14, 22], ⟨468, true, (5144/15625)⟩⟩, ⟨.polynomial 65, [52, 18, 51], ⟨189, true, (197653/500000)⟩⟩]
def state58 : List Endpoint := [⟨189, true, (197653/500000)⟩, ⟨468, true, (5144/15625)⟩, ⟨123, true, (334177/1000000)⟩, ⟨235, true, (173747/500000)⟩, ⟨79, true, (351953/1000000)⟩, ⟨17, true, (295147/1000000)⟩, ⟨48, true, (391087/1000000)⟩, ⟨45, true, (53059/125000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 77, [75, 11, 30, 34, 49], ⟨28, true, (120019/1000000)⟩⟩, ⟨.polynomial 78, [13, 69, 14, 72, 10], ⟨36, true, (83991/500000)⟩⟩, ⟨.polynomial 4, [75, 13, 8, 73, 47], ⟨68, true, (151307/1000000)⟩⟩, ⟨.polynomial 66, [74, 13, 38, 0, 47], ⟨69, true, (1537/15625)⟩⟩, ⟨.polynomial 6, [16, 67, 38, 40, 54], ⟨358, true, (52197/500000)⟩⟩, ⟨.polynomial 79, [17, 63, 12, 0, 49], ⟨345, true, (64873/500000)⟩⟩, ⟨.polynomial 7, [18, 60, 38, 33, 32], ⟨59, true, (134773/1000000)⟩⟩, ⟨.polynomial 67, [35, 45, 40, 68, 54], ⟨578, true, (133001/1000000)⟩⟩]
def state59 : List Endpoint := [⟨578, true, (133001/1000000)⟩, ⟨59, true, (134773/1000000)⟩, ⟨345, true, (64873/500000)⟩, ⟨358, true, (52197/500000)⟩, ⟨69, true, (1537/15625)⟩, ⟨68, true, (151307/1000000)⟩, ⟨36, true, (83991/500000)⟩, ⟨28, true, (120019/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 12, [36, 67, 12, 69, 55], ⟨579, true, (2423/15625)⟩⟩, ⟨.polynomial 15, [8, 46, 19, 76, 51], ⟨38, true, (11809/100000)⟩⟩, ⟨.polynomial 68, [22, 74, 37, 84, 3, 32, 56], ⟨256, true, (72631/500000)⟩⟩, ⟨.polynomial 69, [79, 6, 35, 23, 8, 72, 40], ⟨78, true, (42337/250000)⟩⟩, ⟨.polynomial 26, [83, 43, 80, 74, 40, 72, 60], ⟨567, true, (75639/500000)⟩⟩, ⟨.polynomial 86, [67, 11, 82, 38, 6, 73, 34], ⟨15, true, (140967/1000000)⟩⟩, ⟨.polynomial 29, [4, 33, 51, 19, 22, 67, 57], ⟨137, true, (89839/500000)⟩⟩, ⟨.polynomial 33, [89, 86, 4], ⟨25, true, (165631/500000)⟩⟩]
def state60 : List Endpoint := [⟨25, true, (165631/500000)⟩, ⟨137, true, (89839/500000)⟩, ⟨15, true, (140967/1000000)⟩, ⟨567, true, (75639/500000)⟩, ⟨78, true, (42337/250000)⟩, ⟨256, true, (72631/500000)⟩, ⟨38, true, (11809/100000)⟩, ⟨579, true, (2423/15625)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 81, [65, 14, 87], ⟨356, false, (76603/125000)⟩⟩, ⟨.polynomial 38, [89, 5, 33], ⟨48, true, (195591/500000)⟩⟩, ⟨.polynomial 39, [89, 86, 5], ⟨57, true, (168639/500000)⟩⟩, ⟨.polynomial 41, [87, 15, 42], ⟨79, true, (175979/500000)⟩⟩, ⟨.polynomial 44, [81, 79, 11], ⟨359, true, (21317/62500)⟩⟩, ⟨.polynomial 73, [8, 13, 45], ⟨568, true, (391661/1000000)⟩⟩, ⟨.polynomial 80, [16], ⟨135, false, (435127/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [74, 87, 19, 97, 35, 26, 2], ⟨356, true, (207749/500000)⟩⟩]
def state61 : List Endpoint := [⟨356, true, (207749/500000)⟩, ⟨135, false, (435127/500000)⟩, ⟨568, true, (391661/1000000)⟩, ⟨359, true, (21317/62500)⟩, ⟨79, true, (175979/500000)⟩, ⟨57, true, (168639/500000)⟩, ⟨48, true, (195591/500000)⟩, ⟨356, false, (76603/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨356, true, (207749/500000)⟩, ⟨135, false, (435127/500000)⟩, ⟨568, true, (391661/1000000)⟩, ⟨359, true, (21317/62500)⟩, ⟨79, true, (175979/500000)⟩, ⟨57, true, (168639/500000)⟩, ⟨48, true, (195591/500000)⟩, ⟨356, false, (76603/125000)⟩, ⟨25, true, (165631/500000)⟩, ⟨137, true, (89839/500000)⟩, ⟨15, true, (140967/1000000)⟩, ⟨567, true, (75639/500000)⟩, ⟨78, true, (42337/250000)⟩, ⟨38, true, (11809/100000)⟩, ⟨578, true, (133001/1000000)⟩, ⟨59, true, (134773/1000000)⟩, ⟨345, true, (64873/500000)⟩, ⟨36, true, (83991/500000)⟩, ⟨189, true, (197653/500000)⟩, ⟨468, true, (5144/15625)⟩, ⟨123, true, (334177/1000000)⟩, ⟨235, true, (173747/500000)⟩, ⟨45, true, (53059/125000)⟩, ⟨89, true, (22101/31250)⟩, ⟨58, true, (22101/31250)⟩, ⟨35, true, (46569/62500)⟩, ⟨367, true, (72627/500000)⟩, ⟨456, true, (29809/125000)⟩, ⟨179, true, (104653/500000)⟩, ⟨389, true, (60467/200000)⟩, ⟨378, true, (23267/200000)⟩, ⟨79, false, (12231/20000)⟩, ⟨568, false, (124309/200000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨289, false, (864239958927/1000000000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨37, false, (413307134313/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240090263199/1000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 22, 24, 25, 26, 27, 31, 34, 35, 36, 38, 42, 43, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [39, 51, 61, 17, 12, 30, 44], ⟨678, true, (26849/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [40, 52, 62, 18, 5, 51, 29], ⟨679, true, (160737/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [41, 53, 63, 19, 25, 31, 20], ⟨689, true, (192531/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [40, 30, 65, 67, 9, 27], ⟨68, true, (3783/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [40, 6, 0, 66, 19, 27], ⟨69, true, (98407/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [41, 19, 17, 10, 65, 50, 23], ⟨179, true, (41889/200000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [37, 4, 1, 65, 19, 36, 35], ⟨368, true, (145081/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [42, 4, 2, 3, 29, 56, 55], ⟨456, true, (238769/1000000)⟩⟩]
def state62 : List Endpoint := [⟨456, true, (238769/1000000)⟩, ⟨368, true, (145081/1000000)⟩, ⟨179, true, (41889/200000)⟩, ⟨69, true, (98407/1000000)⟩, ⟨68, true, (3783/25000)⟩, ⟨689, true, (192531/500000)⟩, ⟨679, true, (160737/1000000)⟩, ⟨678, true, (26849/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [15, 19, 34, 60, 62, 57, 27], ⟨478, true, (128847/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [42, 53, 23, 55, 30, 29, 67], ⟨237, true, (40391/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [43, 54, 24, 56, 10, 61, 3], ⟨367, true, (145269/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [43, 10, 25, 22, 36, 28, 24], ⟨37, true, (237107/1000000)⟩⟩, ⟨.polynomial 48, [71, 1], ⟨35, true, (745119/1000000)⟩⟩, ⟨.polynomial 49, [72, 12], ⟨58, true, (353623/500000)⟩⟩, ⟨.polynomial 50, [73, 13], ⟨89, true, (353623/500000)⟩⟩, ⟨.polynomial 53, [55, 3, 67], ⟨57, false, (543699/1000000)⟩⟩]
def state63 : List Endpoint := [⟨57, false, (543699/1000000)⟩, ⟨89, true, (353623/500000)⟩, ⟨58, true, (353623/500000)⟩, ⟨35, true, (745119/1000000)⟩, ⟨37, true, (237107/1000000)⟩, ⟨367, true, (145269/1000000)⟩, ⟨237, true, (40391/250000)⟩, ⟨478, true, (128847/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 0, [80, 78, 8], ⟨45, true, (424769/1000000)⟩⟩, ⟨.polynomial 54, [80, 29, 8], ⟨48, true, (78239/200000)⟩⟩, ⟨.polynomial 58, [77, 13, 16], ⟨79, true, (22009/62500)⟩⟩, ⟨.polynomial 59, [9, 76, 71], ⟨235, true, (86891/250000)⟩⟩, ⟨.polynomial 64, [67, 11, 19], ⟨468, true, (329243/1000000)⟩⟩, ⟨.polynomial 65, [65, 15, 64], ⟨189, true, (79089/200000)⟩⟩, ⟨.polynomial 77, [88, 8, 30, 35, 62], ⟨28, true, (120041/1000000)⟩⟩, ⟨.polynomial 78, [10, 82, 11, 85, 7], ⟨36, true, (16801/100000)⟩⟩]
def state64 : List Endpoint := [⟨36, true, (16801/100000)⟩, ⟨28, true, (120041/1000000)⟩, ⟨189, true, (79089/200000)⟩, ⟨468, true, (329243/1000000)⟩, ⟨235, true, (86891/250000)⟩, ⟨79, true, (22009/62500)⟩, ⟨48, true, (78239/200000)⟩, ⟨45, true, (424769/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 4, [88, 10, 6, 86, 61], ⟨68, true, (37831/250000)⟩⟩, ⟨.polynomial 66, [87, 10, 40, 0, 61], ⟨69, true, (98409/1000000)⟩⟩, ⟨.polynomial 6, [13, 80, 39, 42, 67], ⟨358, true, (26103/250000)⟩⟩, ⟨.polynomial 79, [14, 76, 10, 0, 63], ⟨345, true, (2028/15625)⟩⟩, ⟨.polynomial 7, [15, 73, 38, 31, 29], ⟨59, true, (1079/8000)⟩⟩, ⟨.polynomial 67, [34, 59, 41, 81, 67], ⟨578, true, (1663/12500)⟩⟩, ⟨.polynomial 12, [35, 80, 11, 82, 68], ⟨579, true, (155129/1000000)⟩⟩, ⟨.polynomial 15, [8, 60, 16, 89, 65], ⟨38, true, (118099/1000000)⟩⟩]
def state65 : List Endpoint := [⟨38, true, (118099/1000000)⟩, ⟨579, true, (155129/1000000)⟩, ⟨578, true, (1663/12500)⟩, ⟨59, true, (1079/8000)⟩, ⟨345, true, (2028/15625)⟩, ⟨358, true, (26103/250000)⟩, ⟨69, true, (98409/1000000)⟩, ⟨68, true, (37831/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨38, true, (118099/1000000)⟩, ⟨579, true, (155129/1000000)⟩, ⟨578, true, (1663/12500)⟩, ⟨59, true, (1079/8000)⟩, ⟨345, true, (2028/15625)⟩, ⟨358, true, (26103/250000)⟩, ⟨69, true, (98409/1000000)⟩, ⟨68, true, (37831/250000)⟩, ⟨36, true, (16801/100000)⟩, ⟨189, true, (79089/200000)⟩, ⟨468, true, (329243/1000000)⟩, ⟨235, true, (86891/250000)⟩, ⟨45, true, (424769/1000000)⟩, ⟨57, false, (543699/1000000)⟩, ⟨89, true, (353623/500000)⟩, ⟨58, true, (353623/500000)⟩, ⟨35, true, (745119/1000000)⟩, ⟨367, true, (145269/1000000)⟩, ⟨237, true, (40391/250000)⟩, ⟨478, true, (128847/1000000)⟩, ⟨456, true, (238769/1000000)⟩, ⟨179, true, (41889/200000)⟩, ⟨679, true, (160737/1000000)⟩, ⟨678, true, (26849/250000)⟩, ⟨57, true, (168639/500000)⟩, ⟨356, false, (76603/125000)⟩, ⟨137, true, (89839/500000)⟩, ⟨389, true, (60467/200000)⟩, ⟨378, true, (23267/200000)⟩, ⟨79, false, (12231/20000)⟩, ⟨568, false, (124309/200000)⟩, ⟨158, false, (25407215929/31250000000)⟩, ⟨89, false, (875609/1000000)⟩, ⟨58, false, (875609/1000000)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨37, false, (413307134313/1000000000000)⟩, ⟨13, false, (321979597977/500000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨29, false, (513346695913/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240090263199/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (1326858087/2500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 30, 31, 37, 39, 41, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 69, [53, 5, 23, 16, 7, 47, 25], ⟨78, true, (169389/1000000)⟩⟩, ⟨.polynomial 26, [57, 27, 54, 49, 25, 47, 37], ⟨567, true, (151307/1000000)⟩⟩, ⟨.polynomial 81, [39, 10, 58], ⟨356, false, (153199/250000)⟩⟩, ⟨.polynomial 38, [60, 2, 22], ⟨48, true, (97809/250000)⟩⟩, ⟨.polynomial 39, [60, 57, 2], ⟨57, true, (337307/1000000)⟩⟩, ⟨.polynomial 41, [58, 11, 27], ⟨79, true, (176073/500000)⟩⟩, ⟨.polynomial 44, [53, 51, 7], ⟨359, true, (341129/1000000)⟩⟩, ⟨.polynomial 73, [5, 9, 30], ⟨568, true, (391743/1000000)⟩⟩]
def state66 : List Endpoint := [⟨568, true, (391743/1000000)⟩, ⟨359, true, (341129/1000000)⟩, ⟨79, true, (176073/500000)⟩, ⟨57, true, (337307/1000000)⟩, ⟨48, true, (97809/250000)⟩, ⟨356, false, (153199/250000)⟩, ⟨567, true, (151307/1000000)⟩, ⟨78, true, (169389/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [47, 58, 14, 67, 24, 19, 1], ⟨356, true, (415551/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [45, 55, 64, 17, 8, 37, 49], ⟨678, true, (53701/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [46, 56, 65, 18, 4, 55, 31], ⟨679, true, (80403/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [47, 57, 66, 19, 25, 38, 20], ⟨689, true, (24069/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [46, 32, 68, 70, 8, 27], ⟨68, true, (151329/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [26, 11, 66, 69, 73, 24, 31], ⟨236, true, (148271/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [47, 6, 1, 70, 17, 28], ⟨69, true, (98427/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [48, 7, 2, 71, 69, 56, 24], ⟨169, true, (125123/1000000)⟩⟩]
def state67 : List Endpoint := [⟨169, true, (125123/1000000)⟩, ⟨69, true, (98427/1000000)⟩, ⟨236, true, (148271/1000000)⟩, ⟨68, true, (151329/1000000)⟩, ⟨689, true, (24069/62500)⟩, ⟨679, true, (80403/500000)⟩, ⟨678, true, (53701/500000)⟩, ⟨356, true, (415551/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 3,8, false⟩, [45, 5, 1, 69, 16, 44, 43], ⟨368, true, (36271/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [49, 5, 2, 4, 29, 61, 60], ⟨456, true, (59729/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [15, 16, 35, 65, 67, 62, 28], ⟨478, true, (128853/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [50, 59, 21, 61, 10, 65, 2], ⟨367, true, (36319/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [50, 10, 22, 18, 36, 28, 20], ⟨37, true, (23713/100000)⟩⟩, ⟨.polynomial 48, [74, 1], ⟨35, true, (372563/500000)⟩⟩, ⟨.polynomial 49, [75, 12], ⟨58, true, (176813/250000)⟩⟩, ⟨.polynomial 50, [76, 13], ⟨89, true, (176813/250000)⟩⟩]
def state68 : List Endpoint := [⟨89, true, (176813/250000)⟩, ⟨58, true, (176813/250000)⟩, ⟨35, true, (372563/500000)⟩, ⟨37, true, (23713/100000)⟩, ⟨367, true, (36319/250000)⟩, ⟨478, true, (128853/1000000)⟩, ⟨456, true, (59729/250000)⟩, ⟨368, true, (36271/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨89, true, (176813/250000)⟩, ⟨58, true, (176813/250000)⟩, ⟨35, true, (372563/500000)⟩, ⟨37, true, (23713/100000)⟩, ⟨478, true, (128853/1000000)⟩, ⟨456, true, (59729/250000)⟩, ⟨169, true, (125123/1000000)⟩, ⟨69, true, (98427/1000000)⟩, ⟨236, true, (148271/1000000)⟩, ⟨679, true, (80403/500000)⟩, ⟨678, true, (53701/500000)⟩, ⟨57, true, (337307/1000000)⟩, ⟨356, false, (153199/250000)⟩, ⟨78, true, (169389/1000000)⟩, ⟨38, true, (118099/1000000)⟩, ⟨345, true, (2028/15625)⟩, ⟨45, false, (67507337601/100000000000)⟩, ⟨37, false, (413307134313/1000000000000)⟩, ⟨35, false, (436903/500000)⟩, ⟨34, false, (405208356733/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 5, 6, 8, 9, 10, 13, 14, 19, 21, 23, 24, 28, 58, 59, 61, 62, 64, 65, 69, 70, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82, 84] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 53, [18, 3, 24], ⟨57, false, (135919/250000)⟩⟩, ⟨.polynomial 54, [33, 14, 5], ⟨48, true, (195621/500000)⟩⟩, ⟨.polynomial 58, [31, 9, 11], ⟨79, true, (352233/1000000)⟩⟩, ⟨.polynomial 60, [11, 30, 26], ⟨123, true, (334271/1000000)⟩⟩, ⟨.polynomial 61, [31, 30, 10], ⟨129, true, (311123/1000000)⟩⟩, ⟨.polynomial 78, [7, 34, 8, 36, 4], ⟨36, true, (84011/500000)⟩⟩, ⟨.polynomial 4, [39, 7, 4, 37, 22], ⟨68, true, (151331/1000000)⟩⟩, ⟨.polynomial 6, [9, 32, 21, 22, 26], ⟨358, true, (104421/1000000)⟩⟩]
def state69 : List Endpoint := [⟨358, true, (104421/1000000)⟩, ⟨68, true, (151331/1000000)⟩, ⟨36, true, (84011/500000)⟩, ⟨129, true, (311123/1000000)⟩, ⟨123, true, (334271/1000000)⟩, ⟨79, true, (352233/1000000)⟩, ⟨48, true, (195621/500000)⟩, ⟨57, false, (135919/250000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 12, [19, 30, 5, 32, 25], ⟨579, true, (38789/250000)⟩⟩, ⟨.polynomial 69, [38, 1, 19, 11, 2, 33, 21], ⟨78, true, (2647/15625)⟩⟩, ⟨.polynomial 34, [4, 40, 33], ⟨13, true, (177011/500000)⟩⟩, ⟨.polynomial 38, [43, 1, 15], ⟨48, true, (391261/1000000)⟩⟩, ⟨.polynomial 44, [36, 34, 3], ⟨359, true, (85289/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [29, 18, 44, 46, 1, 14], ⟨68, true, (75667/500000)⟩⟩]
def state70 : List Endpoint := [⟨68, true, (75667/500000)⟩, ⟨359, true, (85289/250000)⟩, ⟨48, true, (391261/1000000)⟩, ⟨13, true, (177011/500000)⟩, ⟨78, true, (2647/15625)⟩, ⟨579, true, (38789/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-372563/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-177011/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-391261/1000000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-176813/250000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-176813/250000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-334271/1000000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-311123/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-85289/250000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-75667/500000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-2647/15625),[])]
def factor12 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
def factor22 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (372563/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((372563/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (177011/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((177011/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (391261/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((391261/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (176813/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((176813/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (176813/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((176813/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (334271/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((334271/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (311123/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((311123/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (85289/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((85289/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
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
  · have he := hb (⟨68, true, (75667/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((75667/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (2647/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((2647/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((12441/100000),(455907/1000000)), ((31559/250000),(485563/1000000)), ((159331/250000),(218441/250000)), ((515671/1000000),(34443/40000)), ((515671/1000000),(218441/250000)), ((620309/1000000),(34443/40000)), ((72239/500000),(210687/500000)), ((8617/31250),(30613/50000)), ((496001/1000000),(195191/250000)), ((146909/500000),(972471/2000000)), ((807743/1000000),1), ((12441/100000),(90623/250000)), ((204339/1000000),(8322/15625)), ((415831/500000),1)]

def box0 : Box := [((124391/1000000),(456201/1000000)), ((63097/500000),(15179/31250)), ((636503/1000000),(436903/500000)), ((128913/250000),(17227/20000)), ((257153/500000),(436903/500000)), ((620279/1000000),(17227/20000)), ((28883/200000),(214561/500000)), ((3433/12500),(153147/250000)), ((56341/125000),(390403/500000)), ((29259/100000),(972471/2000000)), ((32309/40000),1), ((124391/1000000),(451739/1000000)), ((204233/1000000),(21763/40000)), ((831643/1000000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(636503/1000000)⟩, ⟨1,0,false,(456201/1000000)⟩, ⟨2,3,true,(128913/250000)⟩, ⟨3,11,false,(451739/1000000)⟩, ⟨4,10,true,(32309/40000)⟩, ⟨4,13,true,(831643/1000000)⟩, ⟨5,1,false,(15179/31250)⟩, ⟨6,12,true,(204233/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124391/1000000),(456201/1000000)), ((63097/500000),(15179/31250)), ((636503/1000000),(436903/500000)), ((128913/250000),(17227/20000)), ((257153/500000),(436903/500000)), ((620279/1000000),(430553/500000)), ((72227/500000),(210731/500000)), ((11029/40000),(612359/1000000)), ((99119/200000),(390403/500000)), ((293799/1000000),(972471/2000000)), ((32309/40000),1), ((124391/1000000),(451739/1000000)), ((204233/1000000),(10653/20000)), ((831643/1000000),1)]
def cutGroup1 : List Cut := [⟨7,12,false,(10653/20000)⟩, ⟨8,5,false,(430553/500000)⟩, ⟨9,7,false,(612359/1000000)⟩, ⟨10,7,true,(11029/40000)⟩, ⟨11,9,true,(293799/1000000)⟩, ⟨12,6,true,(72227/500000)⟩, ⟨13,6,false,(210731/500000)⟩, ⟨14,8,true,(99119/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((12441/100000),(456201/1000000)), ((31559/250000),(15179/31250)), ((636503/1000000),(218441/250000)), ((128913/250000),(430553/500000)), ((128913/250000),(218441/250000)), ((620309/1000000),(430553/500000)), ((72227/500000),(210731/500000)), ((11029/40000),(612359/1000000)), ((99119/200000),(390403/500000)), ((293799/1000000),(972471/2000000)), ((32309/40000),1), ((124391/1000000),(362507/1000000)), ((204233/1000000),(10653/20000)), ((831643/1000000),1)]
def cutGroup2 : List Cut := [⟨15,11,false,(362507/1000000)⟩, ⟨16,3,false,(430553/500000)⟩, ⟨17,2,false,(218441/250000)⟩, ⟨18,4,false,(218441/250000)⟩, ⟨19,1,true,(31559/250000)⟩, ⟨20,5,true,(620309/1000000)⟩, ⟨21,4,true,(128913/250000)⟩, ⟨22,0,true,(12441/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((12441/100000),(227969/500000)), ((31559/250000),(485577/1000000)), ((637209/1000000),(218441/250000)), ((128913/250000),(430553/500000)), ((128913/250000),(218441/250000)), ((620309/1000000),(34443/40000)), ((72227/500000),(210731/500000)), ((11029/40000),(612283/1000000)), ((99119/200000),(390403/500000)), ((293799/1000000),(972471/2000000)), ((32309/40000),1), ((12441/100000),(362507/1000000)), ((204339/1000000),(8322/15625)), ((831643/1000000),1)]
def cutGroup3 : List Cut := [⟨0,2,true,(637209/1000000)⟩, ⟨1,0,false,(227969/500000)⟩, ⟨23,11,true,(12441/100000)⟩, ⟨5,1,false,(485577/1000000)⟩, ⟨6,12,true,(204339/1000000)⟩, ⟨7,12,false,(8322/15625)⟩, ⟨8,5,false,(34443/40000)⟩, ⟨9,7,false,(612283/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((12441/100000),(227969/500000)), ((31559/250000),(485577/1000000)), ((637209/1000000),(218441/250000)), ((128913/250000),(34443/40000)), ((128913/250000),(218441/250000)), ((620309/1000000),(34443/40000)), ((72239/500000),(210687/500000)), ((8617/31250),(612283/1000000)), ((9919/20000),(195191/250000)), ((146909/500000),(972471/2000000)), ((32309/40000),1), ((12441/100000),(90623/250000)), ((204339/1000000),(8322/15625)), ((831643/1000000),1)]
def cutGroup4 : List Cut := [⟨10,7,true,(8617/31250)⟩, ⟨11,9,true,(146909/500000)⟩, ⟨12,6,true,(72239/500000)⟩, ⟨13,6,false,(210687/500000)⟩, ⟨24,8,false,(195191/250000)⟩, ⟨14,8,true,(9919/20000)⟩, ⟨15,11,false,(90623/250000)⟩, ⟨16,3,false,(34443/40000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12441/100000),(455907/1000000)), ((31559/250000),(485563/1000000)), ((159331/250000),(218441/250000)), ((515671/1000000),(34443/40000)), ((128913/250000),(218441/250000)), ((620309/1000000),(34443/40000)), ((72239/500000),(210687/500000)), ((8617/31250),(30613/50000)), ((496001/1000000),(195191/250000)), ((146909/500000),(972471/2000000)), ((807743/1000000),1), ((12441/100000),(90623/250000)), ((204339/1000000),(8322/15625)), ((415831/500000),1)]
def cutGroup5 : List Cut := [⟨0,2,true,(159331/250000)⟩, ⟨1,0,false,(455907/1000000)⟩, ⟨2,3,true,(515671/1000000)⟩, ⟨4,10,true,(807743/1000000)⟩, ⟨4,13,true,(415831/500000)⟩, ⟨5,1,false,(485563/1000000)⟩, ⟨9,7,false,(30613/50000)⟩, ⟨14,8,true,(496001/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨21,4,true,(515671/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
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
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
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
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  exact coordinate_bounds p hbox hs hstate70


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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-84502794911/1000000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-7383963713/62500000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-39521635837/250000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((6600386467/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-37285483719/250000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-10117037789/125000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((740442801/20000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((28388122283/2000000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-7073336711/50000000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((26719371/312500000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-45565335947/500000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-20758630023/250000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-43340772289/250000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((41028277413/500000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((5277598353/250000000000))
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
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((662546553307/1000000000000))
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
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((673828048869/1000000000000))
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

def seeds : List Endpoint := [⟨189, false, (10059543353/15625000000)⟩, ⟨158, false, (203247423459/250000000000)⟩, ⟨148, false, (147333/200000)⟩, ⟨389, false, (25981479931/50000000000)⟩, ⟨139, false, (165535465699/250000000000)⟩, ⟨359, false, (26777/40000)⟩, ⟨135, false, (218441/250000)⟩, ⟨349, false, (5884068471/8000000000)⟩, ⟨134, false, (34443/40000)⟩, ⟨289, false, (86404720577/100000000000)⟩, ⟨129, false, (4208578187/8000000000)⟩, ⟨127, false, (312489061089/500000000000)⟩, ⟨125, false, (32793327043/40000000000)⟩, ⟨249, false, (833488547887/1000000000000)⟩, ⟨124, false, (34443/40000)⟩, ⟨123, false, (3218388363/5000000000)⟩, ⟨235, false, (93441/125000)⟩, ⟨89, false, (87559/100000)⟩, ⟨78, false, (723651/2000000)⟩, ⟨18, false, (147333/200000)⟩, ⟨58, false, (87559/100000)⟩, ⟨48, false, (147333/200000)⟩, ⟨14, false, (147333/200000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨39, false, (20783019551/25000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨13, false, (32183567853/50000000000)⟩, ⟨35, false, (218441/250000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨29, false, (101402228963/200000000000)⟩, ⟨25, false, (662546553307/1000000000000)⟩, ⟨24, false, (40790099349/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (514929863019/2000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (11179502739/100000000000)⟩, ⟨145, true, (5557/40000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (21302865721/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66110010321/125000000000)⟩, ⟨345, true, (31559/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (332637260093/1000000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (93442506391/250000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (10059543353/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((10059543353/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (203247423459/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((203247423459/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (147333/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((147333/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (25981479931/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((25981479931/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (165535465699/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((165535465699/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (26777/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((26777/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (218441/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((218441/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (5884068471/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((5884068471/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (34443/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((34443/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (86404720577/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((86404720577/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (4208578187/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((4208578187/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (312489061089/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((312489061089/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (32793327043/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((32793327043/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (833488547887/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((833488547887/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (34443/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((34443/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (3218388363/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((3218388363/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (93441/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((93441/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (87559/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((87559/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (723651/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((723651/2000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (147333/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((147333/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (87559/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((87559/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (147333/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((147333/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (147333/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((147333/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (673828048869/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((673828048869/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (20783019551/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((20783019551/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (206642472711/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((206642472711/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (32183567853/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((32183567853/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (218441/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((218441/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (6327564159/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((6327564159/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (101402228963/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((101402228963/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (662546553307/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((662546553307/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (40790099349/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((40790099349/62500000000))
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
    floor_seed hs (5,1,7) true (514929863019/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-514929863019/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (11179502739/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-11179502739/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (5557/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-5557/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (21302865721/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-21302865721/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (66110010321/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-66110010321/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31559/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31559/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (332637260093/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-332637260093/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (93442506391/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-93442506391/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 3 5 1 7 8
def clause : Clause := [[(-1,[157, 238]), (-1,[178, 235]), (-1,[578, 123]), (1,[158, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 1 0 3 8 9
def clause : Clause := [[(-1,[38, 129]), (-1,[389, 12]), (-1,[89, 123]), (1,[39, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 8 0 3 5 7
def clause : Clause := [[(-1,[35, 178]), (-1,[357, 18]), (-1,[57, 138]), (1,[37, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (2,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (9,0,2,3,8) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (1,[35, 279]), (-1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.supportPent (3,8,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C82

namespace C83
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨0,2,4,5,6⟩
def clause : Clause := [[(-1,[24, 56]), (-1,[25, 46]), (1,[26, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 0 2 3 8 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,0,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,2,3) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,8) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    signed_clause hs C82.terms (by
      have h := p.upper_area.2
      norm_num [C82.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [81, 78, 44], ⟨45, true, (59559/200000)⟩⟩, ⟨.polynomial 1, [92, 68, 88, 84, 25], ⟨28, true, (108849/1000000)⟩⟩, ⟨.polynomial 2, [88, 80, 87, 83, 25], ⟨36, true, (14737/100000)⟩⟩, ⟨.polynomial 3, [88, 74, 87, 78, 27], ⟨15, true, (108849/1000000)⟩⟩, ⟨.polynomial 4, [85, 80, 83, 82, 27], ⟨68, true, (13429/100000)⟩⟩, ⟨.polynomial 5, [96, 56, 90, 69, 21], ⟨38, true, (9791/100000)⟩⟩, ⟨.polynomial 6, [91, 60, 0, 63, 34], ⟨358, true, (23737/250000)⟩⟩, ⟨.polynomial 7, [92, 44, 3, 57, 13], ⟨59, true, (108623/1000000)⟩⟩]
def state0 : List Endpoint := [⟨59, true, (108623/1000000)⟩, ⟨358, true, (23737/250000)⟩, ⟨38, true, (9791/100000)⟩, ⟨68, true, (13429/100000)⟩, ⟨15, true, (108849/1000000)⟩, ⟨36, true, (14737/100000)⟩, ⟨28, true, (108849/1000000)⟩, ⟨45, true, (59559/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [85, 1, 84, 60, 35], ⟨578, true, (13023/125000)⟩⟩, ⟨.polynomial 9, [85, 51, 1, 52, 32], ⟨589, true, (4431/40000)⟩⟩, ⟨.polynomial 10, [94, 47, 81, 63, 14], ⟨15, true, (113987/1000000)⟩⟩, ⟨.polynomial 11, [74, 60, 71, 67, 26], ⟨146, true, (44171/250000)⟩⟩, ⟨.polynomial 12, [89, 59, 80, 64, 37], ⟨579, true, (31391/250000)⟩⟩, ⟨.polynomial 13, [86, 45, 81, 48, 31], ⟨179, true, (71711/500000)⟩⟩, ⟨.polynomial 14, [84, 46, 82, 47, 32], ⟨679, true, (19123/200000)⟩⟩, ⟨.polynomial 15, [13, 61, 82, 79, 24], ⟨38, true, (27461/250000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (27461/250000)⟩, ⟨679, true, (19123/200000)⟩, ⟨179, true, (71711/500000)⟩, ⟨579, true, (31391/250000)⟩, ⟨146, true, (44171/250000)⟩, ⟨15, true, (113987/1000000)⟩, ⟨589, true, (4431/40000)⟩, ⟨578, true, (13023/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [0, 59, 92, 70, 37], ⟨358, true, (2537/25000)⟩⟩, ⟨.polynomial 17, [1, 51, 89, 63, 34], ⟨138, true, (61951/500000)⟩⟩, ⟨.polynomial 18, [90, 50, 85, 53, 18], ⟨78, true, (17569/125000)⟩⟩, ⟨.polynomial 19, [90, 9, 86, 56, 19], ⟨59, true, (116251/1000000)⟩⟩, ⟨.polynomial 20, [85, 101, 69, 110, 80, 106, 42], ⟨236, true, (11763/100000)⟩⟩, ⟨.polynomial 21, [56, 106, 69, 10, 3, 98, 41], ⟨137, true, (1253/10000)⟩⟩, ⟨.polynomial 22, [60, 86, 57, 88, 13, 87, 23], ⟨237, true, (97121/1000000)⟩⟩, ⟨.polynomial 23, [7, 82, 69, 112, 90, 88, 47], ⟨128, true, (30099/100000)⟩⟩]
def state2 : List Endpoint := [⟨128, true, (30099/100000)⟩, ⟨237, true, (97121/1000000)⟩, ⟨137, true, (1253/10000)⟩, ⟨236, true, (11763/100000)⟩, ⟨59, true, (116251/1000000)⟩, ⟨78, true, (17569/125000)⟩, ⟨138, true, (61951/500000)⟩, ⟨358, true, (2537/25000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [77, 82, 61, 3, 74, 84, 28], ⟨256, true, (130509/1000000)⟩⟩, ⟨.polynomial 25, [24, 74, 103, 81, 106, 78, 51], ⟨456, true, (49097/250000)⟩⟩, ⟨.polynomial 26, [104, 4, 96, 79, 103, 75, 52], ⟨567, true, (67681/500000)⟩⟩, ⟨.polynomial 27, [11, 63, 73, 101, 94, 76, 51], ⟨168, true, (121137/1000000)⟩⟩, ⟨.polynomial 28, [12, 14, 74, 101, 110, 63, 45], ⟨137, true, (8889/62500)⟩⟩, ⟨.polynomial 29, [119, 64, 91, 101, 109, 5, 31], ⟨27, true, (54221/500000)⟩⟩, ⟨.polynomial 30, [115, 65, 82, 102, 107, 12, 31], ⟨37, true, (4807/31250)⟩⟩, ⟨.polynomial 31, [30, 63, 74, 99, 110, 18, 51], ⟨479, true, (101273/1000000)⟩⟩]
def state3 : List Endpoint := [⟨479, true, (101273/1000000)⟩, ⟨37, true, (4807/31250)⟩, ⟨27, true, (54221/500000)⟩, ⟨137, true, (8889/62500)⟩, ⟨168, true, (121137/1000000)⟩, ⟨567, true, (67681/500000)⟩, ⟨456, true, (49097/250000)⟩, ⟨256, true, (130509/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨479, true, (101273/1000000)⟩, ⟨37, true, (4807/31250)⟩, ⟨27, true, (54221/500000)⟩, ⟨137, true, (8889/62500)⟩, ⟨168, true, (121137/1000000)⟩, ⟨567, true, (67681/500000)⟩, ⟨456, true, (49097/250000)⟩, ⟨256, true, (130509/1000000)⟩, ⟨237, true, (97121/1000000)⟩, ⟨236, true, (11763/100000)⟩, ⟨59, true, (116251/1000000)⟩, ⟨78, true, (17569/125000)⟩, ⟨138, true, (61951/500000)⟩, ⟨358, true, (2537/25000)⟩, ⟨38, true, (27461/250000)⟩, ⟨679, true, (19123/200000)⟩, ⟨179, true, (71711/500000)⟩, ⟨579, true, (31391/250000)⟩, ⟨146, true, (44171/250000)⟩, ⟨68, true, (13429/100000)⟩, ⟨36, true, (14737/100000)⟩, ⟨189, false, (10059543353/15625000000)⟩, ⟨158, false, (203247423459/250000000000)⟩, ⟨389, false, (25981479931/50000000000)⟩, ⟨139, false, (165535465699/250000000000)⟩, ⟨359, false, (26777/40000)⟩, ⟨135, false, (218441/250000)⟩, ⟨349, false, (5884068471/8000000000)⟩, ⟨134, false, (34443/40000)⟩, ⟨289, false, (86404720577/100000000000)⟩, ⟨129, false, (4208578187/8000000000)⟩, ⟨127, false, (312489061089/500000000000)⟩, ⟨125, false, (32793327043/40000000000)⟩, ⟨249, false, (833488547887/1000000000000)⟩, ⟨124, false, (34443/40000)⟩, ⟨123, false, (3218388363/5000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨18, false, (147333/200000)⟩, ⟨58, false, (87559/100000)⟩, ⟨48, false, (147333/200000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨39, false, (20783019551/25000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨13, false, (32183567853/50000000000)⟩, ⟨35, false, (218441/250000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨29, false, (101402228963/200000000000)⟩, ⟨25, false, (662546553307/1000000000000)⟩, ⟨24, false, (40790099349/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (514929863019/2000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (5557/40000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (21302865721/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66110010321/125000000000)⟩, ⟨345, true, (31559/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 27, 29, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 99, 101, 102, 103, 106, 108, 110, 112, 113, 117, 119, 120, 123] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [86, 81, 7], ⟨25, true, (316509/1000000)⟩⟩, ⟨.polynomial 33, [21, 80, 62], ⟨13, true, (33337/100000)⟩⟩, ⟨.polynomial 34, [85, 83, 8], ⟨45, true, (95597/250000)⟩⟩, ⟨.polynomial 35, [86, 82, 21], ⟨14, true, (90671/250000)⟩⟩, ⟨.polynomial 36, [86, 15, 57], ⟨48, true, (40819/125000)⟩⟩, ⟨.polynomial 37, [86, 82, 10], ⟨57, true, (160681/500000)⟩⟩, ⟨.polynomial 38, [85, 25, 10], ⟨18, true, (348427/1000000)⟩⟩, ⟨.polynomial 39, [84, 83, 22], ⟨79, true, (56323/200000)⟩⟩]
def state4 : List Endpoint := [⟨79, true, (56323/200000)⟩, ⟨18, true, (348427/1000000)⟩, ⟨57, true, (160681/500000)⟩, ⟨48, true, (40819/125000)⟩, ⟨14, true, (90671/250000)⟩, ⟨45, true, (95597/250000)⟩, ⟨13, true, (33337/100000)⟩, ⟨25, true, (316509/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [16, 79, 70], ⟨235, true, (283121/1000000)⟩⟩, ⟨.polynomial 41, [18, 79, 70], ⟨123, true, (30363/100000)⟩⟩, ⟨.polynomial 42, [72, 70, 27], ⟨359, true, (77891/250000)⟩⟩, ⟨.polynomial 43, [61, 27, 60], ⟨189, true, (164711/500000)⟩⟩, ⟨.polynomial 44, [4, 58], ⟨279, true, (142043/1000000)⟩⟩, ⟨.polynomial 45, [3, 44], ⟨237, true, (59067/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [62, 86, 96, 16, 28, 88, 78], ⟨378, true, (477/5000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [63, 87, 97, 17, 11, 88], ⟨147, true, (6023/40000)⟩⟩]
def state5 : List Endpoint := [⟨147, true, (6023/40000)⟩, ⟨378, true, (477/5000)⟩, ⟨237, true, (59067/500000)⟩, ⟨279, true, (142043/1000000)⟩, ⟨189, true, (164711/500000)⟩, ⟨359, true, (77891/250000)⟩, ⟨123, true, (30363/100000)⟩, ⟨235, true, (283121/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [63, 23, 97, 102, 94, 85, 67], ⟨169, true, (29777/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [63, 85, 93, 103, 101, 8, 6], ⟨356, true, (45463/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [64, 86, 94, 104, 19, 4, 78], ⟨367, true, (108767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [65, 87, 95, 105, 13, 90, 36], ⟨567, true, (140861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [64, 82, 14, 21, 100, 33], ⟨578, true, (111189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [64, 82, 100, 41, 32, 6, 71], ⟨678, true, (100217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [65, 83, 101, 42, 14, 82, 38], ⟨679, true, (32949/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [66, 84, 102, 43, 98, 82, 11], ⟨689, true, (43813/125000)⟩⟩]
def state6 : List Endpoint := [⟨689, true, (43813/125000)⟩, ⟨679, true, (32949/250000)⟩, ⟨678, true, (100217/1000000)⟩, ⟨578, true, (111189/1000000)⟩, ⟨567, true, (140861/1000000)⟩, ⟨367, true, (108767/1000000)⟩, ⟨356, true, (45463/125000)⟩, ⟨169, true, (29777/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [64, 30, 105, 107, 19, 104], ⟨68, true, (140853/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [65, 31, 106, 108, 69, 92], ⟨356, false, (38447/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [66, 32, 107, 109, 64, 83], ⟨568, false, (310531/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [65, 6, 38, 21, 105, 78, 15], ⟨179, true, (44943/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [65, 32, 3, 107, 115, 18, 102], ⟨236, true, (133273/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [65, 5, 105, 4, 26, 86, 85], ⟨456, true, (208843/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [63, 30, 17, 102, 104, 94, 89], ⟨378, true, (113753/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [61, 14, 99, 101, 105, 43, 90], ⟨368, true, (8209/62500)⟩⟩]
def state7 : List Endpoint := [⟨368, true, (8209/62500)⟩, ⟨378, true, (113753/1000000)⟩, ⟨456, true, (208843/1000000)⟩, ⟨236, true, (133273/1000000)⟩, ⟨179, true, (44943/250000)⟩, ⟨568, false, (310531/500000)⟩, ⟨356, false, (38447/62500)⟩, ⟨68, true, (140853/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨368, true, (8209/62500)⟩, ⟨378, true, (113753/1000000)⟩, ⟨456, true, (208843/1000000)⟩, ⟨236, true, (133273/1000000)⟩, ⟨179, true, (44943/250000)⟩, ⟨568, false, (310531/500000)⟩, ⟨356, false, (38447/62500)⟩, ⟨68, true, (140853/1000000)⟩, ⟨679, true, (32949/250000)⟩, ⟨678, true, (100217/1000000)⟩, ⟨578, true, (111189/1000000)⟩, ⟨567, true, (140861/1000000)⟩, ⟨367, true, (108767/1000000)⟩, ⟨356, true, (45463/125000)⟩, ⟨169, true, (29777/250000)⟩, ⟨147, true, (6023/40000)⟩, ⟨359, true, (77891/250000)⟩, ⟨123, true, (30363/100000)⟩, ⟨235, true, (283121/1000000)⟩, ⟨18, true, (348427/1000000)⟩, ⟨13, true, (33337/100000)⟩, ⟨25, true, (316509/1000000)⟩, ⟨479, true, (101273/1000000)⟩, ⟨137, true, (8889/62500)⟩, ⟨168, true, (121137/1000000)⟩, ⟨59, true, (116251/1000000)⟩, ⟨38, true, (27461/250000)⟩, ⟨146, true, (44171/250000)⟩, ⟨36, true, (14737/100000)⟩, ⟨189, false, (10059543353/15625000000)⟩, ⟨158, false, (203247423459/250000000000)⟩, ⟨389, false, (25981479931/50000000000)⟩, ⟨139, false, (165535465699/250000000000)⟩, ⟨359, false, (26777/40000)⟩, ⟨135, false, (218441/250000)⟩, ⟨349, false, (5884068471/8000000000)⟩, ⟨134, false, (34443/40000)⟩, ⟨289, false, (86404720577/100000000000)⟩, ⟨129, false, (4208578187/8000000000)⟩, ⟨125, false, (32793327043/40000000000)⟩, ⟨249, false, (833488547887/1000000000000)⟩, ⟨124, false, (34443/40000)⟩, ⟨123, false, (3218388363/5000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨18, false, (147333/200000)⟩, ⟨58, false, (87559/100000)⟩, ⟨48, false, (147333/200000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨39, false, (20783019551/25000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨13, false, (32183567853/50000000000)⟩, ⟨35, false, (218441/250000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨29, false, (101402228963/200000000000)⟩, ⟨25, false, (662546553307/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (514929863019/2000000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (5557/40000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (21302865721/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (66110010321/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 23, 25, 30, 31, 32, 35, 36, 42, 46, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 100, 102, 103, 104, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [36, 15, 23, 69, 16, 61, 57], ⟨579, true, (131219/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [36, 23, 65, 70, 66, 28, 15], ⟨167, true, (53441/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [8, 13, 14, 68, 70, 64, 61], ⟨478, true, (121119/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [36, 2, 67, 69, 90, 24, 88], ⟨27, true, (149891/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [34, 60, 14, 62, 22, 21, 79], ⟨237, true, (28711/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [35, 61, 15, 63, 18, 70, 5], ⟨367, true, (136109/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [11, 15, 16, 17, 90, 34, 32], ⟨37, true, (210823/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [36, 62, 11, 63, 26, 83], ⟨78, true, (150581/1000000)⟩⟩]
def state8 : List Endpoint := [⟨78, true, (150581/1000000)⟩, ⟨37, true, (210823/1000000)⟩, ⟨367, true, (136109/1000000)⟩, ⟨237, true, (28711/200000)⟩, ⟨27, true, (149891/1000000)⟩, ⟨478, true, (121119/1000000)⟩, ⟨167, true, (53441/500000)⟩, ⟨579, true, (131219/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [84, 39], ⟨39, true, (207277/500000)⟩⟩, ⟨.polynomial 47, [87, 3], ⟨35, true, (735959/1000000)⟩⟩, ⟨.polynomial 48, [88, 19], ⟨58, true, (700067/1000000)⟩⟩, ⟨.polynomial 49, [89, 20], ⟨89, true, (700067/1000000)⟩⟩, ⟨.polynomial 50, [72, 10], ⟨124, true, (176683/250000)⟩⟩, ⟨.polynomial 51, [9, 95, 87], ⟨24, true, (335891/1000000)⟩⟩, ⟨.polynomial 52, [7, 96, 83], ⟨34, true, (396823/1000000)⟩⟩, ⟨.polynomial 53, [66, 8, 81], ⟨57, false, (569941/1000000)⟩⟩]
def state9 : List Endpoint := [⟨57, false, (569941/1000000)⟩, ⟨34, true, (396823/1000000)⟩, ⟨24, true, (335891/1000000)⟩, ⟨124, true, (176683/250000)⟩, ⟨89, true, (700067/1000000)⟩, ⟨58, true, (700067/1000000)⟩, ⟨35, true, (735959/1000000)⟩, ⟨39, true, (207277/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 0, [99, 97, 18], ⟨45, true, (394843/1000000)⟩⟩, ⟨.polynomial 54, [99, 9, 14], ⟨48, true, (3647/10000)⟩⟩, ⟨.polynomial 55, [99, 96, 29], ⟨57, true, (326861/1000000)⟩⟩, ⟨.polynomial 56, [99, 97, 17], ⟨17, true, (146441/500000)⟩⟩, ⟨.polynomial 57, [100, 27, 44], ⟨18, true, (35499/100000)⟩⟩, ⟨.polynomial 58, [99, 98, 29], ⟨79, true, (79449/250000)⟩⟩, ⟨.polynomial 59, [17, 95, 88], ⟨235, true, (65911/200000)⟩⟩, ⟨.polynomial 60, [26, 95, 88], ⟨123, true, (319273/1000000)⟩⟩]
def state10 : List Endpoint := [⟨123, true, (319273/1000000)⟩, ⟨235, true, (65911/200000)⟩, ⟨79, true, (79449/250000)⟩, ⟨18, true, (35499/100000)⟩, ⟨17, true, (146441/500000)⟩, ⟨57, true, (326861/1000000)⟩, ⟨48, true, (3647/10000)⟩, ⟨45, true, (394843/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [96, 95, 38], ⟨129, true, (76277/250000)⟩⟩, ⟨.polynomial 62, [91, 89, 24], ⟨359, true, (317219/1000000)⟩⟩, ⟨.polynomial 63, [27, 90, 81], ⟨389, true, (299753/1000000)⟩⟩, ⟨.polynomial 64, [87, 24, 36], ⟨468, true, (9823/31250)⟩⟩, ⟨.polynomial 65, [84, 32, 83], ⟨189, true, (91443/250000)⟩⟩, ⟨.polynomial 1, [116, 17, 114, 55, 77], ⟨28, true, (115181/1000000)⟩⟩, ⟨.polynomial 2, [15, 111, 20, 113, 77], ⟨36, true, (156343/1000000)⟩⟩, ⟨.polynomial 3, [21, 110, 51, 56, 79], ⟨15, true, (128949/1000000)⟩⟩]
def state11 : List Endpoint := [⟨15, true, (128949/1000000)⟩, ⟨36, true, (156343/1000000)⟩, ⟨28, true, (115181/1000000)⟩, ⟨189, true, (91443/250000)⟩, ⟨468, true, (9823/31250)⟩, ⟨389, true, (299753/1000000)⟩, ⟨359, true, (317219/1000000)⟩, ⟨129, true, (76277/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 4, [115, 21, 14, 113, 79], ⟨68, true, (36739/250000)⟩⟩, ⟨.polynomial 66, [114, 21, 58, 0, 78], ⟨69, true, (23467/250000)⟩⟩, ⟨.polynomial 7, [24, 91, 2, 8, 68], ⟨59, true, (125147/1000000)⟩⟩, ⟨.polynomial 11, [22, 100, 107, 105, 77], ⟨146, true, (44631/250000)⟩⟩, ⟨.polynomial 67, [17, 37, 28, 102, 85], ⟨578, true, (2477/20000)⟩⟩, ⟨.polynomial 12, [18, 101, 15, 103, 86], ⟨579, true, (18133/125000)⟩⟩, ⟨.polynomial 15, [8, 11, 26, 113, 75], ⟨38, true, (28827/250000)⟩⟩, ⟨.polynomial 16, [0, 101, 28, 107, 85], ⟨358, true, (12867/125000)⟩⟩]
def state12 : List Endpoint := [⟨358, true, (12867/125000)⟩, ⟨38, true, (28827/250000)⟩, ⟨579, true, (18133/125000)⟩, ⟨578, true, (2477/20000)⟩, ⟨146, true, (44631/250000)⟩, ⟨59, true, (125147/1000000)⟩, ⟨69, true, (23467/250000)⟩, ⟨68, true, (36739/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨358, true, (12867/125000)⟩, ⟨38, true, (28827/250000)⟩, ⟨579, true, (18133/125000)⟩, ⟨578, true, (2477/20000)⟩, ⟨146, true, (44631/250000)⟩, ⟨59, true, (125147/1000000)⟩, ⟨69, true, (23467/250000)⟩, ⟨68, true, (36739/250000)⟩, ⟨15, true, (128949/1000000)⟩, ⟨36, true, (156343/1000000)⟩, ⟨189, true, (91443/250000)⟩, ⟨468, true, (9823/31250)⟩, ⟨389, true, (299753/1000000)⟩, ⟨359, true, (317219/1000000)⟩, ⟨129, true, (76277/250000)⟩, ⟨123, true, (319273/1000000)⟩, ⟨235, true, (65911/200000)⟩, ⟨79, true, (79449/250000)⟩, ⟨18, true, (35499/100000)⟩, ⟨17, true, (146441/500000)⟩, ⟨57, true, (326861/1000000)⟩, ⟨48, true, (3647/10000)⟩, ⟨45, true, (394843/1000000)⟩, ⟨57, false, (569941/1000000)⟩, ⟨24, true, (335891/1000000)⟩, ⟨89, true, (700067/1000000)⟩, ⟨58, true, (700067/1000000)⟩, ⟨35, true, (735959/1000000)⟩, ⟨39, true, (207277/500000)⟩, ⟨37, true, (210823/1000000)⟩, ⟨367, true, (136109/1000000)⟩, ⟨237, true, (28711/200000)⟩, ⟨478, true, (121119/1000000)⟩, ⟨368, true, (8209/62500)⟩, ⟨378, true, (113753/1000000)⟩, ⟨236, true, (133273/1000000)⟩, ⟨179, true, (44943/250000)⟩, ⟨568, false, (310531/500000)⟩, ⟨356, false, (38447/62500)⟩, ⟨679, true, (32949/250000)⟩, ⟨678, true, (100217/1000000)⟩, ⟨169, true, (29777/250000)⟩, ⟨25, true, (316509/1000000)⟩, ⟨158, false, (203247423459/250000000000)⟩, ⟨139, false, (165535465699/250000000000)⟩, ⟨359, false, (26777/40000)⟩, ⟨135, false, (218441/250000)⟩, ⟨349, false, (5884068471/8000000000)⟩, ⟨289, false, (86404720577/100000000000)⟩, ⟨129, false, (4208578187/8000000000)⟩, ⟨125, false, (32793327043/40000000000)⟩, ⟨249, false, (833488547887/1000000000000)⟩, ⟨124, false, (34443/40000)⟩, ⟨123, false, (3218388363/5000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨18, false, (147333/200000)⟩, ⟨58, false, (87559/100000)⟩, ⟨48, false, (147333/200000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨39, false, (20783019551/25000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨13, false, (32183567853/50000000000)⟩, ⟨35, false, (218441/250000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨29, false, (101402228963/200000000000)⟩, ⟨25, false, (662546553307/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (514929863019/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (5557/40000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (21302865721/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66110010321/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 33, 34, 35, 37, 40, 41, 43, 44, 45, 46, 48, 49, 54, 61, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 118, 119, 120, 121, 122, 123, 126, 127] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 17, [1, 10, 18, 12, 54], ⟨138, true, (169697/1000000)⟩⟩, ⟨.polynomial 21, [68, 28, 35, 9, 0, 21, 57], ⟨137, true, (15827/100000)⟩⟩, ⟨.polynomial 24, [79, 82, 70, 37, 15, 83, 46], ⟨256, true, (69037/500000)⟩⟩, ⟨.polynomial 68, [88, 3, 43, 30, 10, 79, 41], ⟨78, true, (157677/1000000)⟩⟩, ⟨.polynomial 25, [26, 79, 92, 83, 94, 81, 65], ⟨456, true, (21041/100000)⟩⟩, ⟨.polynomial 26, [93, 3, 90, 82, 25, 80, 66], ⟨567, true, (147041/1000000)⟩⟩, ⟨.polynomial 69, [16, 15, 31, 81, 92, 39, 61], ⟨369, true, (182589/1000000)⟩⟩, ⟨.polynomial 70, [29, 41, 79, 36, 28, 83, 63], ⟨347, true, (4497/40000)⟩⟩]
def state13 : List Endpoint := [⟨347, true, (4497/40000)⟩, ⟨369, true, (182589/1000000)⟩, ⟨567, true, (147041/1000000)⟩, ⟨456, true, (21041/100000)⟩, ⟨78, true, (157677/1000000)⟩, ⟨256, true, (69037/500000)⟩, ⟨137, true, (15827/100000)⟩, ⟨138, true, (169697/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 27, [9, 49, 20, 95, 33, 83, 67], ⟨168, true, (12837/100000)⟩⟩, ⟨.polynomial 28, [10, 45, 21, 28, 37, 76, 63], ⟨137, true, (41993/250000)⟩⟩, ⟨.polynomial 71, [102, 12, 26, 27, 52, 84, 72], ⟨279, true, (16899/100000)⟩⟩, ⟨.polynomial 31, [33, 77, 83, 28, 32, 13, 67], ⟨479, true, (68057/500000)⟩⟩, ⟨.polynomial 32, [103, 100, 9], ⟨25, true, (162037/500000)⟩⟩, ⟨.polynomial 72, [104, 19, 93], ⟨29, true, (69967/250000)⟩⟩, ⟨.polynomial 73, [43, 103, 6], ⟨34, true, (52031/125000)⟩⟩, ⟨.polynomial 34, [105, 103, 10], ⟨45, true, (39641/100000)⟩⟩]
def state14 : List Endpoint := [⟨45, true, (39641/100000)⟩, ⟨34, true, (52031/125000)⟩, ⟨29, true, (69967/250000)⟩, ⟨25, true, (162037/500000)⟩, ⟨479, true, (68057/500000)⟩, ⟨279, true, (16899/100000)⟩, ⟨137, true, (41993/250000)⟩, ⟨168, true, (12837/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 36, [105, 12, 48], ⟨48, true, (92949/250000)⟩⟩, ⟨.polynomial 37, [105, 102, 11], ⟨57, true, (333041/1000000)⟩⟩, ⟨.polynomial 39, [103, 24, 57], ⟨79, true, (39833/125000)⟩⟩, ⟨.polynomial 42, [95, 93, 21], ⟨359, true, (41383/125000)⟩⟩, ⟨.polynomial 74, [14, 23, 60], ⟨568, true, (92777/250000)⟩⟩, ⟨.polynomial 75, [33, 66], ⟨358, true, (51801/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [87, 19, 110, 113, 108, 36, 90], ⟨169, true, (122773/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [87, 103, 29, 114, 50, 39, 3], ⟨356, true, (404377/1000000)⟩⟩]
def state15 : List Endpoint := [⟨356, true, (404377/1000000)⟩, ⟨169, true, (122773/1000000)⟩, ⟨358, true, (51801/500000)⟩, ⟨568, true, (92777/250000)⟩, ⟨359, true, (41383/125000)⟩, ⟨79, true, (39833/125000)⟩, ⟨57, true, (333041/1000000)⟩, ⟨48, true, (92949/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [85, 99, 111, 33, 20, 58, 91], ⟨678, true, (105343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [86, 100, 112, 34, 6, 99, 61], ⟨679, true, (146681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [87, 101, 113, 35, 51, 38, 36], ⟨689, true, (373627/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [85, 22, 115, 117, 12, 54], ⟨36, true, (9939/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [86, 23, 116, 118, 11, 54], ⟨68, true, (29587/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [52, 23, 114, 117, 121, 45, 60], ⟨236, true, (139849/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [86, 9, 1, 118, 35, 55], ⟨69, true, (95501/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [87, 34, 27, 13, 117, 99, 41], ⟨179, true, (12297/62500)⟩⟩]
def state16 : List Endpoint := [⟨179, true, (12297/62500)⟩, ⟨69, true, (95501/1000000)⟩, ⟨236, true, (139849/1000000)⟩, ⟨68, true, (29587/200000)⟩, ⟨36, true, (9939/62500)⟩, ⟨689, true, (373627/1000000)⟩, ⟨679, true, (146681/1000000)⟩, ⟨678, true, (105343/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨179, true, (12297/62500)⟩, ⟨69, true, (95501/1000000)⟩, ⟨236, true, (139849/1000000)⟩, ⟨68, true, (29587/200000)⟩, ⟨36, true, (9939/62500)⟩, ⟨689, true, (373627/1000000)⟩, ⟨679, true, (146681/1000000)⟩, ⟨678, true, (105343/1000000)⟩, ⟨356, true, (404377/1000000)⟩, ⟨169, true, (122773/1000000)⟩, ⟨358, true, (51801/500000)⟩, ⟨359, true, (41383/125000)⟩, ⟨57, true, (333041/1000000)⟩, ⟨45, true, (39641/100000)⟩, ⟨29, true, (69967/250000)⟩, ⟨25, true, (162037/500000)⟩, ⟨479, true, (68057/500000)⟩, ⟨279, true, (16899/100000)⟩, ⟨137, true, (41993/250000)⟩, ⟨168, true, (12837/100000)⟩, ⟨347, true, (4497/40000)⟩, ⟨369, true, (182589/1000000)⟩, ⟨567, true, (147041/1000000)⟩, ⟨78, true, (157677/1000000)⟩, ⟨138, true, (169697/1000000)⟩, ⟨38, true, (28827/250000)⟩, ⟨578, true, (2477/20000)⟩, ⟨146, true, (44631/250000)⟩, ⟨59, true, (125147/1000000)⟩, ⟨468, true, (9823/31250)⟩, ⟨389, true, (299753/1000000)⟩, ⟨123, true, (319273/1000000)⟩, ⟨235, true, (65911/200000)⟩, ⟨24, true, (335891/1000000)⟩, ⟨35, true, (735959/1000000)⟩, ⟨367, true, (136109/1000000)⟩, ⟨568, false, (310531/500000)⟩, ⟨356, false, (38447/62500)⟩, ⟨158, false, (203247423459/250000000000)⟩, ⟨359, false, (26777/40000)⟩, ⟨135, false, (218441/250000)⟩, ⟨349, false, (5884068471/8000000000)⟩, ⟨289, false, (86404720577/100000000000)⟩, ⟨129, false, (4208578187/8000000000)⟩, ⟨125, false, (32793327043/40000000000)⟩, ⟨249, false, (833488547887/1000000000000)⟩, ⟨124, false, (34443/40000)⟩, ⟨123, false, (3218388363/5000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨18, false, (147333/200000)⟩, ⟨58, false, (87559/100000)⟩, ⟨48, false, (147333/200000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨39, false, (20783019551/25000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨13, false, (32183567853/50000000000)⟩, ⟨35, false, (218441/250000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨29, false, (101402228963/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (514929863019/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (5557/40000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (21302865721/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66110010321/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 31, 33, 35, 36, 37, 43, 44, 47, 48, 56, 59, 62, 69, 70, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [48, 5, 1, 3, 13, 65, 64], ⟨456, true, (222469/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [46, 17, 18, 77, 78, 72, 31], ⟨378, true, (116069/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [45, 11, 75, 76, 79, 26, 32], ⟨368, true, (35777/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [44, 19, 70, 23, 88, 36, 17], ⟨27, true, (6091/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [45, 20, 71, 24, 72, 31, 13], ⟨167, true, (27091/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [42, 27, 40, 74, 76, 70, 34], ⟨478, true, (63231/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [44, 66, 32, 68, 38, 37, 83], ⟨237, true, (15453/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [45, 67, 33, 69, 15, 75, 4], ⟨367, true, (144487/1000000)⟩⟩]
def state17 : List Endpoint := [⟨367, true, (144487/1000000)⟩, ⟨237, true, (15453/100000)⟩, ⟨478, true, (63231/500000)⟩, ⟨167, true, (27091/250000)⟩, ⟨27, true, (6091/40000)⟩, ⟨368, true, (35777/250000)⟩, ⟨378, true, (116069/1000000)⟩, ⟨456, true, (222469/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [44, 15, 34, 30, 42, 12, 33], ⟨37, true, (114649/500000)⟩⟩, ⟨.polynomial 47, [87, 1], ⟨35, true, (744337/1000000)⟩⟩, ⟨.polynomial 48, [88, 17], ⟨58, true, (705193/1000000)⟩⟩, ⟨.polynomial 49, [89, 18], ⟨89, true, (705193/1000000)⟩⟩, ⟨.polynomial 50, [75, 7], ⟨124, true, (354107/500000)⟩⟩, ⟨.polynomial 51, [9, 95, 89], ⟨24, true, (13531/40000)⟩⟩, ⟨.polynomial 76, [98, 15, 87], ⟨29, true, (281501/1000000)⟩⟩, ⟨.polynomial 53, [71, 6, 84], ⟨57, false, (275733/500000)⟩⟩]
def state18 : List Endpoint := [⟨57, false, (275733/500000)⟩, ⟨29, true, (281501/1000000)⟩, ⟨24, true, (13531/40000)⟩, ⟨124, true, (354107/500000)⟩, ⟨89, true, (705193/1000000)⟩, ⟨58, true, (705193/1000000)⟩, ⟨35, true, (744337/1000000)⟩, ⟨37, true, (114649/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 77, [20, 96, 84], ⟨13, true, (5391/15625)⟩⟩, ⟨.polynomial 78, [21, 18, 38], ⟨39, true, (218557/500000)⟩⟩, ⟨.polynomial 0, [101, 99, 17], ⟨45, true, (408469/1000000)⟩⟩, ⟨.polynomial 54, [101, 42, 13], ⟨48, true, (377139/1000000)⟩⟩, ⟨.polynomial 56, [100, 98, 15], ⟨17, true, (73591/250000)⟩⟩, ⟨.polynomial 57, [101, 24, 40], ⟨18, true, (73861/200000)⟩⟩, ⟨.polynomial 58, [100, 23, 28], ⟨79, true, (167591/500000)⟩⟩, ⟨.polynomial 59, [16, 98, 92], ⟨235, true, (34053/100000)⟩⟩]
def state19 : List Endpoint := [⟨235, true, (34053/100000)⟩, ⟨79, true, (167591/500000)⟩, ⟨18, true, (73861/200000)⟩, ⟨17, true, (73591/250000)⟩, ⟨48, true, (377139/1000000)⟩, ⟨45, true, (408469/1000000)⟩, ⟨39, true, (218557/500000)⟩, ⟨13, true, (5391/15625)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 60, [26, 98, 92], ⟨123, true, (325849/1000000)⟩⟩, ⟨.polynomial 63, [23, 92, 84], ⟨389, true, (302069/1000000)⟩⟩, ⟨.polynomial 64, [89, 20, 33], ⟨468, true, (64961/200000)⟩⟩, ⟨.polynomial 65, [87, 27, 86], ⟨189, true, (11961/31250)⟩⟩, ⟨.polynomial 1, [113, 16, 13, 53, 81], ⟨28, true, (23587/200000)⟩⟩, ⟨.polynomial 3, [19, 108, 12, 57, 82], ⟨15, true, (135209/1000000)⟩⟩, ⟨.polynomial 79, [20, 108, 21, 111, 14], ⟨36, true, (32839/200000)⟩⟩, ⟨.polynomial 4, [114, 20, 11, 112, 83], ⟨68, true, (7469/50000)⟩⟩]
def state20 : List Endpoint := [⟨68, true, (7469/50000)⟩, ⟨36, true, (32839/200000)⟩, ⟨15, true, (135209/1000000)⟩, ⟨28, true, (23587/200000)⟩, ⟨189, true, (11961/31250)⟩, ⟨468, true, (64961/200000)⟩, ⟨389, true, (302069/1000000)⟩, ⟨123, true, (325849/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 66, [113, 20, 60, 0, 82], ⟨69, true, (24063/250000)⟩⟩, ⟨.polynomial 80, [23, 98, 14, 43, 83], ⟨345, true, (12739/100000)⟩⟩, ⟨.polynomial 7, [24, 95, 4, 45, 74], ⟨59, true, (65227/500000)⟩⟩, ⟨.polynomial 11, [22, 103, 109, 107, 82], ⟨146, true, (89369/500000)⟩⟩, ⟨.polynomial 67, [48, 34, 59, 105, 90], ⟨578, true, (64507/500000)⟩⟩, ⟨.polynomial 12, [49, 104, 14, 106, 91], ⟨579, true, (150367/1000000)⟩⟩, ⟨.polynomial 15, [9, 12, 26, 115, 80], ⟨38, true, (117131/1000000)⟩⟩, ⟨.polynomial 16, [0, 104, 28, 110, 90], ⟨358, true, (103813/1000000)⟩⟩]
def state21 : List Endpoint := [⟨358, true, (103813/1000000)⟩, ⟨38, true, (117131/1000000)⟩, ⟨579, true, (150367/1000000)⟩, ⟨578, true, (64507/500000)⟩, ⟨146, true, (89369/500000)⟩, ⟨59, true, (65227/500000)⟩, ⟨345, true, (12739/100000)⟩, ⟨69, true, (24063/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨358, true, (103813/1000000)⟩, ⟨38, true, (117131/1000000)⟩, ⟨579, true, (150367/1000000)⟩, ⟨578, true, (64507/500000)⟩, ⟨146, true, (89369/500000)⟩, ⟨59, true, (65227/500000)⟩, ⟨345, true, (12739/100000)⟩, ⟨69, true, (24063/250000)⟩, ⟨68, true, (7469/50000)⟩, ⟨36, true, (32839/200000)⟩, ⟨189, true, (11961/31250)⟩, ⟨468, true, (64961/200000)⟩, ⟨389, true, (302069/1000000)⟩, ⟨123, true, (325849/1000000)⟩, ⟨235, true, (34053/100000)⟩, ⟨79, true, (167591/500000)⟩, ⟨18, true, (73861/200000)⟩, ⟨17, true, (73591/250000)⟩, ⟨48, true, (377139/1000000)⟩, ⟨45, true, (408469/1000000)⟩, ⟨39, true, (218557/500000)⟩, ⟨57, false, (275733/500000)⟩, ⟨24, true, (13531/40000)⟩, ⟨124, true, (354107/500000)⟩, ⟨89, true, (705193/1000000)⟩, ⟨58, true, (705193/1000000)⟩, ⟨35, true, (744337/1000000)⟩, ⟨37, true, (114649/500000)⟩, ⟨367, true, (144487/1000000)⟩, ⟨237, true, (15453/100000)⟩, ⟨478, true, (63231/500000)⟩, ⟨368, true, (35777/250000)⟩, ⟨378, true, (116069/1000000)⟩, ⟨456, true, (222469/1000000)⟩, ⟨179, true, (12297/62500)⟩, ⟨236, true, (139849/1000000)⟩, ⟨679, true, (146681/1000000)⟩, ⟨678, true, (105343/1000000)⟩, ⟨169, true, (122773/1000000)⟩, ⟨359, true, (41383/125000)⟩, ⟨57, true, (333041/1000000)⟩, ⟨25, true, (162037/500000)⟩, ⟨137, true, (41993/250000)⟩, ⟨568, false, (310531/500000)⟩, ⟨356, false, (38447/62500)⟩, ⟨158, false, (203247423459/250000000000)⟩, ⟨359, false, (26777/40000)⟩, ⟨349, false, (5884068471/8000000000)⟩, ⟨289, false, (86404720577/100000000000)⟩, ⟨129, false, (4208578187/8000000000)⟩, ⟨125, false, (32793327043/40000000000)⟩, ⟨249, false, (833488547887/1000000000000)⟩, ⟨124, false, (34443/40000)⟩, ⟨123, false, (3218388363/5000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨18, false, (147333/200000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨39, false, (20783019551/25000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨13, false, (32183567853/50000000000)⟩, ⟨35, false, (218441/250000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨29, false, (101402228963/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (514929863019/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (5557/40000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (21302865721/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66110010321/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 38, 39, 40, 42, 46, 47, 49, 51, 52, 55, 58, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 17, [1, 10, 16, 12, 54], ⟨138, true, (11163/62500)⟩⟩, ⟨.polynomial 81, [27, 79, 40, 90, 6, 36, 59], ⟨256, true, (569/4000)⟩⟩, ⟨.polynomial 68, [85, 2, 39, 28, 10, 76, 46], ⟨78, true, (165743/1000000)⟩⟩, ⟨.polynomial 26, [89, 45, 86, 78, 43, 76, 63], ⟨567, true, (18667/125000)⟩⟩, ⟨.polynomial 69, [14, 13, 28, 77, 88, 35, 59], ⟨369, true, (48101/250000)⟩⟩, ⟨.polynomial 70, [24, 37, 75, 32, 23, 79, 61], ⟨347, true, (118559/1000000)⟩⟩, ⟨.polynomial 27, [7, 44, 18, 91, 30, 79, 64], ⟨168, true, (6499/50000)⟩⟩, ⟨.polynomial 28, [8, 41, 19, 24, 27, 72, 61], ⟨137, true, (1743/10000)⟩⟩]
def state22 : List Endpoint := [⟨137, true, (1743/10000)⟩, ⟨168, true, (6499/50000)⟩, ⟨347, true, (118559/1000000)⟩, ⟨369, true, (48101/250000)⟩, ⟨567, true, (18667/125000)⟩, ⟨78, true, (165743/1000000)⟩, ⟨256, true, (569/4000)⟩, ⟨138, true, (11163/62500)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 71, [98, 10, 22, 23, 49, 80, 69], ⟨279, true, (181127/1000000)⟩⟩, ⟨.polynomial 31, [28, 73, 79, 24, 27, 11, 65], ⟨479, true, (143753/1000000)⟩⟩, ⟨.polynomial 32, [99, 96, 8], ⟨25, true, (1313/4000)⟩⟩, ⟨.polynomial 72, [100, 18, 89], ⟨29, true, (70563/250000)⟩⟩, ⟨.polynomial 33, [21, 97, 85], ⟨13, true, (70039/200000)⟩⟩, ⟨.polynomial 36, [100, 10, 43], ⟨48, true, (77041/200000)⟩⟩, ⟨.polynomial 37, [100, 97, 10], ⟨57, true, (41917/125000)⟩⟩, ⟨.polynomial 39, [98, 22, 51], ⟨79, true, (335933/1000000)⟩⟩]
def state23 : List Endpoint := [⟨79, true, (335933/1000000)⟩, ⟨57, true, (41917/125000)⟩, ⟨48, true, (77041/200000)⟩, ⟨13, true, (70039/200000)⟩, ⟨29, true, (70563/250000)⟩, ⟨25, true, (1313/4000)⟩, ⟨479, true, (143753/1000000)⟩, ⟨279, true, (181127/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 42, [90, 88, 18], ⟨359, true, (336367/1000000)⟩⟩, ⟨.polynomial 74, [13, 20, 54], ⟨568, true, (383693/1000000)⟩⟩, ⟨.polynomial 75, [30, 64], ⟨358, true, (52201/500000)⟩⟩, ⟨.polynomial 82, [25], ⟨135, false, (87261/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [83, 98, 27, 109, 46, 34, 3], ⟨356, true, (41199/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [81, 94, 106, 30, 18, 53, 86], ⟨678, true, (106843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [82, 95, 107, 31, 6, 94, 56], ⟨679, true, (77283/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [83, 96, 108, 32, 47, 35, 33], ⟨689, true, (76179/200000)⟩⟩]
def state24 : List Endpoint := [⟨689, true, (76179/200000)⟩, ⟨679, true, (77283/500000)⟩, ⟨678, true, (106843/1000000)⟩, ⟨356, true, (41199/100000)⟩, ⟨135, false, (87261/100000)⟩, ⟨358, true, (52201/500000)⟩, ⟨568, true, (383693/1000000)⟩, ⟨359, true, (336367/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [81, 57, 110, 112, 10, 49], ⟨68, true, (150493/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [82, 58, 111, 113, 86, 31], ⟨356, false, (614993/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [47, 22, 109, 112, 116, 40, 55], ⟨236, true, (907/6250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [83, 9, 2, 113, 32, 51], ⟨69, true, (97323/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [84, 10, 3, 114, 112, 94, 38], ⟨169, true, (4951/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [85, 32, 26, 14, 113, 95, 39], ⟨179, true, (20397/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [84, 6, 2, 5, 49, 100, 99], ⟨456, true, (230233/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [82, 21, 22, 112, 113, 107, 43], ⟨378, true, (116327/1000000)⟩⟩]
def state25 : List Endpoint := [⟨378, true, (116327/1000000)⟩, ⟨456, true, (230233/1000000)⟩, ⟨179, true, (20397/100000)⟩, ⟨169, true, (4951/40000)⟩, ⟨69, true, (97323/1000000)⟩, ⟨236, true, (907/6250)⟩, ⟨356, false, (614993/1000000)⟩, ⟨68, true, (150493/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨378, true, (116327/1000000)⟩, ⟨456, true, (230233/1000000)⟩, ⟨179, true, (20397/100000)⟩, ⟨169, true, (4951/40000)⟩, ⟨69, true, (97323/1000000)⟩, ⟨236, true, (907/6250)⟩, ⟨356, false, (614993/1000000)⟩, ⟨68, true, (150493/1000000)⟩, ⟨679, true, (77283/500000)⟩, ⟨678, true, (106843/1000000)⟩, ⟨356, true, (41199/100000)⟩, ⟨135, false, (87261/100000)⟩, ⟨358, true, (52201/500000)⟩, ⟨359, true, (336367/1000000)⟩, ⟨57, true, (41917/125000)⟩, ⟨13, true, (70039/200000)⟩, ⟨29, true, (70563/250000)⟩, ⟨25, true, (1313/4000)⟩, ⟨479, true, (143753/1000000)⟩, ⟨137, true, (1743/10000)⟩, ⟨168, true, (6499/50000)⟩, ⟨347, true, (118559/1000000)⟩, ⟨369, true, (48101/250000)⟩, ⟨567, true, (18667/125000)⟩, ⟨78, true, (165743/1000000)⟩, ⟨138, true, (11163/62500)⟩, ⟨38, true, (117131/1000000)⟩, ⟨578, true, (64507/500000)⟩, ⟨146, true, (89369/500000)⟩, ⟨59, true, (65227/500000)⟩, ⟨36, true, (32839/200000)⟩, ⟨468, true, (64961/200000)⟩, ⟨389, true, (302069/1000000)⟩, ⟨123, true, (325849/1000000)⟩, ⟨235, true, (34053/100000)⟩, ⟨24, true, (13531/40000)⟩, ⟨124, true, (354107/500000)⟩, ⟨35, true, (744337/1000000)⟩, ⟨367, true, (144487/1000000)⟩, ⟨568, false, (310531/500000)⟩, ⟨158, false, (203247423459/250000000000)⟩, ⟨359, false, (26777/40000)⟩, ⟨349, false, (5884068471/8000000000)⟩, ⟨289, false, (86404720577/100000000000)⟩, ⟨129, false, (4208578187/8000000000)⟩, ⟨125, false, (32793327043/40000000000)⟩, ⟨249, false, (833488547887/1000000000000)⟩, ⟨124, false, (34443/40000)⟩, ⟨123, false, (3218388363/5000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨39, false, (20783019551/25000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨13, false, (32183567853/50000000000)⟩, ⟨35, false, (218441/250000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨29, false, (101402228963/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (514929863019/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (5557/40000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (21302865721/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66110010321/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 33, 35, 36, 37, 41, 43, 44, 45, 46, 54, 55, 58, 60, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [44, 3, 72, 73, 76, 25, 32], ⟨368, true, (145093/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [43, 19, 67, 22, 85, 36, 17], ⟨27, true, (154519/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [44, 20, 68, 23, 69, 30, 5], ⟨167, true, (108801/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [9, 26, 41, 71, 73, 67, 34], ⟨478, true, (128053/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [44, 63, 31, 65, 38, 37, 80], ⟨237, true, (79133/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [45, 64, 32, 66, 15, 72, 4], ⟨367, true, (145987/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [45, 15, 33, 29, 43, 36, 32], ⟨37, true, (234807/1000000)⟩⟩, ⟨.polynomial 83, [43, 51], ⟨249, true, (419509/1000000)⟩⟩]
def state26 : List Endpoint := [⟨249, true, (419509/1000000)⟩, ⟨37, true, (234807/1000000)⟩, ⟨367, true, (145987/1000000)⟩, ⟨237, true, (79133/500000)⟩, ⟨478, true, (128053/1000000)⟩, ⟨167, true, (108801/1000000)⟩, ⟨27, true, (154519/1000000)⟩, ⟨368, true, (145093/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 47, [85, 2], ⟨35, true, (745837/1000000)⟩⟩, ⟨.polynomial 48, [86, 18], ⟨58, true, (706693/1000000)⟩⟩, ⟨.polynomial 49, [87, 19], ⟨89, true, (706693/1000000)⟩⟩, ⟨.polynomial 50, [73, 8], ⟨124, true, (708651/1000000)⟩⟩, ⟨.polynomial 51, [10, 93, 87], ⟨24, true, (340519/1000000)⟩⟩, ⟨.polynomial 53, [68, 6, 81], ⟨57, false, (545957/1000000)⟩⟩, ⟨.polynomial 78, [44, 18, 36], ⟨39, true, (226961/500000)⟩⟩, ⟨.polynomial 0, [97, 95, 16], ⟨45, true, (416233/1000000)⟩⟩]
def state27 : List Endpoint := [⟨45, true, (416233/1000000)⟩, ⟨39, true, (226961/500000)⟩, ⟨57, false, (545957/1000000)⟩, ⟨24, true, (340519/1000000)⟩, ⟨124, true, (708651/1000000)⟩, ⟨89, true, (706693/1000000)⟩, ⟨58, true, (706693/1000000)⟩, ⟨35, true, (745837/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 54, [97, 40, 12], ⟨48, true, (96699/250000)⟩⟩, ⟨.polynomial 56, [96, 94, 14], ⟨17, true, (294801/1000000)⟩⟩, ⟨.polynomial 57, [97, 25, 38], ⟨18, true, (373473/1000000)⟩⟩, ⟨.polynomial 58, [96, 23, 27], ⟨79, true, (344889/1000000)⟩⟩, ⟨.polynomial 59, [15, 94, 88], ⟨235, true, (172133/500000)⟩⟩, ⟨.polynomial 60, [26, 94, 88], ⟨123, true, (4139/12500)⟩⟩, ⟨.polynomial 61, [95, 94, 25], ⟨129, true, (12391/40000)⟩⟩, ⟨.polynomial 84, [44, 17, 85], ⟨346, true, (178773/500000)⟩⟩]
def state28 : List Endpoint := [⟨346, true, (178773/500000)⟩, ⟨129, true, (12391/40000)⟩, ⟨123, true, (4139/12500)⟩, ⟨235, true, (172133/500000)⟩, ⟨79, true, (344889/1000000)⟩, ⟨18, true, (373473/1000000)⟩, ⟨17, true, (294801/1000000)⟩, ⟨48, true, (96699/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 63, [24, 90, 82], ⟨389, true, (302327/1000000)⟩⟩, ⟨.polynomial 64, [87, 21, 34], ⟨468, true, (40987/125000)⟩⟩, ⟨.polynomial 65, [85, 28, 84], ⟨189, true, (38997/100000)⟩⟩, ⟨.polynomial 85, [111, 17, 44, 53, 82], ⟨28, true, (5961/50000)⟩⟩, ⟨.polynomial 3, [19, 106, 43, 57, 80], ⟨15, true, (13839/100000)⟩⟩, ⟨.polynomial 79, [20, 106, 22, 109, 15], ⟨36, true, (33409/200000)⟩⟩, ⟨.polynomial 4, [112, 20, 13, 110, 81], ⟨68, true, (3773/25000)⟩⟩, ⟨.polynomial 66, [111, 20, 60, 0, 81], ⟨69, true, (48773/500000)⟩⟩]
def state29 : List Endpoint := [⟨69, true, (48773/500000)⟩, ⟨68, true, (3773/25000)⟩, ⟨36, true, (33409/200000)⟩, ⟨15, true, (13839/100000)⟩, ⟨28, true, (5961/50000)⟩, ⟨189, true, (38997/100000)⟩, ⟨468, true, (40987/125000)⟩, ⟨389, true, (302327/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 80, [23, 96, 16, 44, 82], ⟨345, true, (8053/62500)⟩⟩, ⟨.polynomial 7, [24, 93, 4, 46, 44], ⟨59, true, (66417/500000)⟩⟩, ⟨.polynomial 11, [22, 101, 107, 105, 82], ⟨146, true, (178801/1000000)⟩⟩, ⟨.polynomial 86, [23, 95, 12, 100, 80], ⟨149, true, (1661/12500)⟩⟩, ⟨.polynomial 67, [50, 36, 60, 104, 89], ⟨578, true, (131683/1000000)⟩⟩, ⟨.polynomial 12, [51, 103, 17, 105, 90], ⟨579, true, (38267/250000)⟩⟩, ⟨.polynomial 15, [10, 13, 27, 114, 81], ⟨38, true, (58889/500000)⟩⟩, ⟨.polynomial 17, [0, 12, 20, 14, 88], ⟨138, true, (18141/100000)⟩⟩]
def state30 : List Endpoint := [⟨138, true, (18141/100000)⟩, ⟨38, true, (58889/500000)⟩, ⟨579, true, (38267/250000)⟩, ⟨578, true, (131683/1000000)⟩, ⟨149, true, (1661/12500)⟩, ⟨146, true, (178801/1000000)⟩, ⟨59, true, (66417/500000)⟩, ⟨345, true, (8053/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨138, true, (18141/100000)⟩, ⟨38, true, (58889/500000)⟩, ⟨579, true, (38267/250000)⟩, ⟨578, true, (131683/1000000)⟩, ⟨149, true, (1661/12500)⟩, ⟨146, true, (178801/1000000)⟩, ⟨59, true, (66417/500000)⟩, ⟨345, true, (8053/62500)⟩, ⟨69, true, (48773/500000)⟩, ⟨68, true, (3773/25000)⟩, ⟨36, true, (33409/200000)⟩, ⟨189, true, (38997/100000)⟩, ⟨468, true, (40987/125000)⟩, ⟨389, true, (302327/1000000)⟩, ⟨346, true, (178773/500000)⟩, ⟨129, true, (12391/40000)⟩, ⟨123, true, (4139/12500)⟩, ⟨235, true, (172133/500000)⟩, ⟨79, true, (344889/1000000)⟩, ⟨17, true, (294801/1000000)⟩, ⟨48, true, (96699/250000)⟩, ⟨45, true, (416233/1000000)⟩, ⟨39, true, (226961/500000)⟩, ⟨57, false, (545957/1000000)⟩, ⟨24, true, (340519/1000000)⟩, ⟨89, true, (706693/1000000)⟩, ⟨58, true, (706693/1000000)⟩, ⟨35, true, (745837/1000000)⟩, ⟨249, true, (419509/1000000)⟩, ⟨37, true, (234807/1000000)⟩, ⟨367, true, (145987/1000000)⟩, ⟨237, true, (79133/500000)⟩, ⟨478, true, (128053/1000000)⟩, ⟨378, true, (116327/1000000)⟩, ⟨456, true, (230233/1000000)⟩, ⟨179, true, (20397/100000)⟩, ⟨169, true, (4951/40000)⟩, ⟨236, true, (907/6250)⟩, ⟨356, false, (614993/1000000)⟩, ⟨679, true, (77283/500000)⟩, ⟨678, true, (106843/1000000)⟩, ⟨358, true, (52201/500000)⟩, ⟨359, true, (336367/1000000)⟩, ⟨57, true, (41917/125000)⟩, ⟨25, true, (1313/4000)⟩, ⟨137, true, (1743/10000)⟩, ⟨568, false, (310531/500000)⟩, ⟨158, false, (203247423459/250000000000)⟩, ⟨359, false, (26777/40000)⟩, ⟨349, false, (5884068471/8000000000)⟩, ⟨289, false, (86404720577/100000000000)⟩, ⟨129, false, (4208578187/8000000000)⟩, ⟨125, false, (32793327043/40000000000)⟩, ⟨249, false, (833488547887/1000000000000)⟩, ⟨124, false, (34443/40000)⟩, ⟨123, false, (3218388363/5000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨39, false, (20783019551/25000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨13, false, (32183567853/50000000000)⟩, ⟨35, false, (218441/250000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨29, false, (101402228963/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (514929863019/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (5557/40000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (21302865721/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66110010321/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 40, 41, 42, 43, 45, 46, 48, 49, 52, 53, 54, 57, 59, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 81, [27, 79, 42, 90, 6, 37, 59], ⟨256, true, (72127/500000)⟩⟩, ⟨.polynomial 68, [85, 42, 41, 28, 10, 76, 39], ⟨78, true, (21023/125000)⟩⟩, ⟨.polynomial 26, [89, 47, 86, 78, 45, 76, 63], ⟨567, true, (150581/1000000)⟩⟩, ⟨.polynomial 87, [7, 40, 18, 17, 31, 77, 57], ⟨369, true, (49083/250000)⟩⟩, ⟨.polynomial 70, [25, 37, 75, 33, 24, 79, 61], ⟨347, true, (121321/1000000)⟩⟩, ⟨.polynomial 27, [6, 41, 18, 91, 30, 79, 64], ⟨168, true, (26083/200000)⟩⟩, ⟨.polynomial 28, [7, 41, 19, 25, 28, 72, 62], ⟨137, true, (177439/1000000)⟩⟩, ⟨.polynomial 71, [98, 9, 24, 25, 51, 80, 69], ⟨279, true, (187117/1000000)⟩⟩]
def state31 : List Endpoint := [⟨279, true, (187117/1000000)⟩, ⟨137, true, (177439/1000000)⟩, ⟨168, true, (26083/200000)⟩, ⟨347, true, (121321/1000000)⟩, ⟨369, true, (49083/250000)⟩, ⟨567, true, (150581/1000000)⟩, ⟨78, true, (21023/125000)⟩, ⟨256, true, (72127/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 31, [29, 73, 79, 26, 28, 10, 65], ⟨479, true, (7423/50000)⟩⟩, ⟨.polynomial 32, [99, 96, 8], ⟨25, true, (165127/500000)⟩⟩, ⟨.polynomial 72, [100, 18, 89], ⟨29, true, (141773/500000)⟩⟩, ⟨.polynomial 88, [73, 21, 98], ⟨356, false, (613719/1000000)⟩⟩, ⟨.polynomial 33, [22, 98, 86], ⟨13, true, (70609/200000)⟩⟩, ⟨.polynomial 36, [101, 11, 45], ⟨48, true, (389237/1000000)⟩⟩, ⟨.polynomial 37, [101, 98, 11], ⟨57, true, (336581/1000000)⟩⟩, ⟨.polynomial 39, [99, 23, 54], ⟨79, true, (43139/125000)⟩⟩]
def state32 : List Endpoint := [⟨79, true, (43139/125000)⟩, ⟨57, true, (336581/1000000)⟩, ⟨48, true, (389237/1000000)⟩, ⟨13, true, (70609/200000)⟩, ⟨356, false, (613719/1000000)⟩, ⟨29, true, (141773/500000)⟩, ⟨25, true, (165127/500000)⟩, ⟨479, true, (7423/50000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 89, [98, 8, 7], ⟨249, true, (428577/1000000)⟩⟩, ⟨.polynomial 42, [92, 90, 19], ⟨359, true, (84767/250000)⟩⟩, ⟨.polynomial 74, [15, 21, 58], ⟨568, true, (389107/1000000)⟩⟩, ⟨.polynomial 75, [32, 67], ⟨358, true, (104491/1000000)⟩⟩, ⟨.polynomial 82, [27], ⟨135, false, (54447/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [85, 100, 29, 111, 48, 38, 3], ⟨356, true, (10367/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [83, 96, 108, 32, 20, 55, 88], ⟨678, true, (107233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [84, 97, 109, 33, 7, 96, 58], ⟨679, true, (9889/62500)⟩⟩]
def state33 : List Endpoint := [⟨679, true, (9889/62500)⟩, ⟨678, true, (107233/1000000)⟩, ⟨356, true, (10367/25000)⟩, ⟨135, false, (54447/62500)⟩, ⟨358, true, (104491/1000000)⟩, ⟨568, true, (389107/1000000)⟩, ⟨359, true, (84767/250000)⟩, ⟨249, true, (428577/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [85, 98, 110, 34, 49, 37, 35], ⟨689, true, (47937/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [83, 59, 112, 114, 11, 51], ⟨68, true, (151257/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [49, 23, 110, 113, 117, 43, 57], ⟨236, true, (146919/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [84, 8, 1, 114, 33, 52], ⟨69, true, (98007/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [85, 9, 2, 115, 113, 95, 39], ⟨169, true, (62271/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [86, 32, 27, 14, 114, 96, 40], ⟨179, true, (51789/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [86, 5, 2, 4, 51, 101, 100], ⟨456, true, (234571/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [84, 22, 23, 113, 114, 108, 44], ⟨378, true, (29089/250000)⟩⟩]
def state34 : List Endpoint := [⟨378, true, (29089/250000)⟩, ⟨456, true, (234571/1000000)⟩, ⟨179, true, (51789/250000)⟩, ⟨169, true, (62271/500000)⟩, ⟨69, true, (98007/1000000)⟩, ⟨236, true, (146919/1000000)⟩, ⟨68, true, (151257/1000000)⟩, ⟨689, true, (47937/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨378, true, (29089/250000)⟩, ⟨456, true, (234571/1000000)⟩, ⟨179, true, (51789/250000)⟩, ⟨169, true, (62271/500000)⟩, ⟨69, true, (98007/1000000)⟩, ⟨236, true, (146919/1000000)⟩, ⟨68, true, (151257/1000000)⟩, ⟨679, true, (9889/62500)⟩, ⟨678, true, (107233/1000000)⟩, ⟨356, true, (10367/25000)⟩, ⟨135, false, (54447/62500)⟩, ⟨358, true, (104491/1000000)⟩, ⟨359, true, (84767/250000)⟩, ⟨249, true, (428577/1000000)⟩, ⟨57, true, (336581/1000000)⟩, ⟨13, true, (70609/200000)⟩, ⟨356, false, (613719/1000000)⟩, ⟨29, true, (141773/500000)⟩, ⟨25, true, (165127/500000)⟩, ⟨479, true, (7423/50000)⟩, ⟨137, true, (177439/1000000)⟩, ⟨168, true, (26083/200000)⟩, ⟨347, true, (121321/1000000)⟩, ⟨369, true, (49083/250000)⟩, ⟨567, true, (150581/1000000)⟩, ⟨78, true, (21023/125000)⟩, ⟨138, true, (18141/100000)⟩, ⟨38, true, (58889/500000)⟩, ⟨578, true, (131683/1000000)⟩, ⟨146, true, (178801/1000000)⟩, ⟨59, true, (66417/500000)⟩, ⟨36, true, (33409/200000)⟩, ⟨468, true, (40987/125000)⟩, ⟨389, true, (302327/1000000)⟩, ⟨123, true, (4139/12500)⟩, ⟨235, true, (172133/500000)⟩, ⟨24, true, (340519/1000000)⟩, ⟨35, true, (745837/1000000)⟩, ⟨367, true, (145987/1000000)⟩, ⟨568, false, (310531/500000)⟩, ⟨158, false, (203247423459/250000000000)⟩, ⟨349, false, (5884068471/8000000000)⟩, ⟨289, false, (86404720577/100000000000)⟩, ⟨129, false, (4208578187/8000000000)⟩, ⟨125, false, (32793327043/40000000000)⟩, ⟨249, false, (833488547887/1000000000000)⟩, ⟨124, false, (34443/40000)⟩, ⟨123, false, (3218388363/5000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨39, false, (20783019551/25000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨13, false, (32183567853/50000000000)⟩, ⟨35, false, (218441/250000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨29, false, (101402228963/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (514929863019/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (5557/40000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (21302865721/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66110010321/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 35, 37, 38, 42, 44, 45, 48, 49, 56, 59, 62, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [43, 3, 71, 72, 75, 26, 33], ⟨368, true, (72817/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [42, 20, 66, 23, 84, 37, 18], ⟨27, true, (155727/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 21, 67, 24, 68, 31, 5], ⟨167, true, (109051/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [19, 27, 41, 70, 72, 66, 35], ⟨478, true, (25719/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [44, 62, 32, 64, 39, 38, 79], ⟨237, true, (20039/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [45, 63, 33, 65, 14, 71, 4], ⟨367, true, (73233/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [45, 14, 34, 30, 43, 37, 33], ⟨37, true, (47333/200000)⟩⟩, ⟨.polynomial 47, [83, 1], ⟨35, true, (186579/250000)⟩⟩]
def state35 : List Endpoint := [⟨35, true, (186579/250000)⟩, ⟨37, true, (47333/200000)⟩, ⟨367, true, (73233/500000)⟩, ⟨237, true, (20039/125000)⟩, ⟨478, true, (25719/200000)⟩, ⟨167, true, (109051/1000000)⟩, ⟨27, true, (155727/1000000)⟩, ⟨368, true, (72817/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 48, [84, 16], ⟨58, true, (707083/1000000)⟩⟩, ⟨.polynomial 49, [85, 17], ⟨89, true, (707083/1000000)⟩⟩, ⟨.polynomial 50, [71, 7], ⟨124, true, (708901/1000000)⟩⟩, ⟨.polynomial 51, [9, 91, 85], ⟨24, true, (341727/1000000)⟩⟩, ⟨.polynomial 53, [66, 5, 79], ⟨57, false, (544099/1000000)⟩⟩, ⟨.polynomial 78, [44, 17, 36], ⟨39, true, (57673/125000)⟩⟩, ⟨.polynomial 0, [95, 93, 15], ⟨45, true, (420571/1000000)⟩⟩, ⟨.polynomial 54, [95, 40, 11], ⟨48, true, (389779/1000000)⟩⟩]
def state36 : List Endpoint := [⟨48, true, (389779/1000000)⟩, ⟨45, true, (420571/1000000)⟩, ⟨39, true, (57673/125000)⟩, ⟨57, false, (544099/1000000)⟩, ⟨24, true, (341727/1000000)⟩, ⟨124, true, (708901/1000000)⟩, ⟨89, true, (707083/1000000)⟩, ⟨58, true, (707083/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 56, [94, 92, 13], ⟨17, true, (295051/1000000)⟩⟩, ⟨.polynomial 57, [95, 23, 38], ⟨18, true, (23417/62500)⟩⟩, ⟨.polynomial 58, [94, 22, 25], ⟨79, true, (349231/1000000)⟩⟩, ⟨.polynomial 59, [14, 92, 86], ⟨235, true, (43289/125000)⟩⟩, ⟨.polynomial 60, [25, 92, 86], ⟨123, true, (332919/1000000)⟩⟩, ⟨.polynomial 61, [93, 92, 24], ⟨129, true, (155271/500000)⟩⟩, ⟨.polynomial 84, [44, 16, 83], ⟨346, true, (360787/1000000)⟩⟩, ⟨.polynomial 63, [23, 88, 80], ⟨389, true, (75589/250000)⟩⟩]
def state37 : List Endpoint := [⟨389, true, (75589/250000)⟩, ⟨346, true, (360787/1000000)⟩, ⟨129, true, (155271/500000)⟩, ⟨123, true, (332919/1000000)⟩, ⟨235, true, (43289/125000)⟩, ⟨79, true, (349231/1000000)⟩, ⟨18, true, (23417/62500)⟩, ⟨17, true, (295051/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 64, [85, 20, 32], ⟨468, true, (82207/250000)⟩⟩, ⟨.polynomial 65, [83, 27, 82], ⟨189, true, (98289/250000)⟩⟩, ⟨.polynomial 85, [109, 17, 44, 53, 80], ⟨28, true, (4791/40000)⟩⟩, ⟨.polynomial 3, [19, 104, 42, 57, 78], ⟨15, true, (69951/500000)⟩⟩, ⟨.polynomial 79, [20, 104, 21, 107, 15], ⟨36, true, (33603/200000)⟩⟩, ⟨.polynomial 4, [110, 20, 13, 108, 79], ⟨68, true, (75693/500000)⟩⟩, ⟨.polynomial 66, [109, 20, 60, 0, 79], ⟨69, true, (24517/250000)⟩⟩, ⟨.polynomial 80, [23, 94, 16, 42, 80], ⟨345, true, (129459/1000000)⟩⟩]
def state38 : List Endpoint := [⟨345, true, (129459/1000000)⟩, ⟨69, true, (24517/250000)⟩, ⟨68, true, (75693/500000)⟩, ⟨36, true, (33603/200000)⟩, ⟨15, true, (69951/500000)⟩, ⟨28, true, (4791/40000)⟩, ⟨189, true, (98289/250000)⟩, ⟨468, true, (82207/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 7, [24, 91, 4, 44, 42], ⟨59, true, (1073/8000)⟩⟩, ⟨.polynomial 11, [22, 99, 105, 103, 80], ⟨146, true, (178837/1000000)⟩⟩, ⟨.polynomial 86, [23, 93, 12, 98, 78], ⟨149, true, (133039/1000000)⟩⟩, ⟨.polynomial 67, [49, 35, 60, 102, 87], ⟨578, true, (66303/500000)⟩⟩, ⟨.polynomial 12, [50, 101, 17, 103, 88], ⟨579, true, (6173/40000)⟩⟩, ⟨.polynomial 15, [10, 13, 27, 112, 79], ⟨38, true, (59009/500000)⟩⟩, ⟨.polynomial 17, [0, 12, 20, 14, 86], ⟨138, true, (45593/250000)⟩⟩, ⟨.polynomial 81, [31, 110, 51, 121, 6, 44, 90], ⟨256, true, (1161/8000)⟩⟩]
def state39 : List Endpoint := [⟨256, true, (1161/8000)⟩, ⟨138, true, (45593/250000)⟩, ⟨38, true, (59009/500000)⟩, ⟨579, true, (6173/40000)⟩, ⟨578, true, (66303/500000)⟩, ⟨149, true, (133039/1000000)⟩, ⟨146, true, (178837/1000000)⟩, ⟨59, true, (1073/8000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨256, true, (1161/8000)⟩, ⟨138, true, (45593/250000)⟩, ⟨38, true, (59009/500000)⟩, ⟨579, true, (6173/40000)⟩, ⟨578, true, (66303/500000)⟩, ⟨149, true, (133039/1000000)⟩, ⟨146, true, (178837/1000000)⟩, ⟨59, true, (1073/8000)⟩, ⟨345, true, (129459/1000000)⟩, ⟨69, true, (24517/250000)⟩, ⟨68, true, (75693/500000)⟩, ⟨36, true, (33603/200000)⟩, ⟨189, true, (98289/250000)⟩, ⟨468, true, (82207/250000)⟩, ⟨389, true, (75589/250000)⟩, ⟨346, true, (360787/1000000)⟩, ⟨129, true, (155271/500000)⟩, ⟨123, true, (332919/1000000)⟩, ⟨235, true, (43289/125000)⟩, ⟨79, true, (349231/1000000)⟩, ⟨17, true, (295051/1000000)⟩, ⟨48, true, (389779/1000000)⟩, ⟨45, true, (420571/1000000)⟩, ⟨39, true, (57673/125000)⟩, ⟨57, false, (544099/1000000)⟩, ⟨24, true, (341727/1000000)⟩, ⟨89, true, (707083/1000000)⟩, ⟨58, true, (707083/1000000)⟩, ⟨35, true, (186579/250000)⟩, ⟨37, true, (47333/200000)⟩, ⟨367, true, (73233/500000)⟩, ⟨237, true, (20039/125000)⟩, ⟨478, true, (25719/200000)⟩, ⟨378, true, (29089/250000)⟩, ⟨456, true, (234571/1000000)⟩, ⟨179, true, (51789/250000)⟩, ⟨169, true, (62271/500000)⟩, ⟨236, true, (146919/1000000)⟩, ⟨679, true, (9889/62500)⟩, ⟨678, true, (107233/1000000)⟩, ⟨358, true, (104491/1000000)⟩, ⟨249, true, (428577/1000000)⟩, ⟨57, true, (336581/1000000)⟩, ⟨356, false, (613719/1000000)⟩, ⟨25, true, (165127/500000)⟩, ⟨137, true, (177439/1000000)⟩, ⟨568, false, (310531/500000)⟩, ⟨158, false, (203247423459/250000000000)⟩, ⟨349, false, (5884068471/8000000000)⟩, ⟨289, false, (86404720577/100000000000)⟩, ⟨129, false, (4208578187/8000000000)⟩, ⟨125, false, (32793327043/40000000000)⟩, ⟨249, false, (833488547887/1000000000000)⟩, ⟨124, false, (34443/40000)⟩, ⟨123, false, (3218388363/5000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨39, false, (20783019551/25000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨13, false, (32183567853/50000000000)⟩, ⟨35, false, (218441/250000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨29, false, (101402228963/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (514929863019/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (5557/40000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (21302865721/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66110010321/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 40, 41, 42, 43, 45, 47, 48, 51, 53, 54, 56, 58, 60, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 68, [83, 40, 39, 28, 10, 74, 43], ⟨78, true, (6767/40000)⟩⟩, ⟨.polynomial 26, [87, 46, 84, 76, 43, 74, 61], ⟨567, true, (30243/200000)⟩⟩, ⟨.polynomial 87, [7, 39, 18, 17, 43, 75, 55], ⟨369, true, (199103/1000000)⟩⟩, ⟨.polynomial 70, [25, 36, 73, 32, 24, 77, 59], ⟨347, true, (61213/500000)⟩⟩, ⟨.polynomial 27, [6, 40, 18, 89, 30, 77, 62], ⟨168, true, (65303/500000)⟩⟩, ⟨.polynomial 28, [7, 40, 19, 25, 28, 70, 60], ⟨137, true, (178813/1000000)⟩⟩, ⟨.polynomial 71, [96, 9, 24, 25, 50, 78, 67], ⟨279, true, (23749/125000)⟩⟩, ⟨.polynomial 31, [29, 71, 77, 26, 28, 10, 63], ⟨479, true, (150463/1000000)⟩⟩]
def state40 : List Endpoint := [⟨479, true, (150463/1000000)⟩, ⟨279, true, (23749/125000)⟩, ⟨137, true, (178813/1000000)⟩, ⟨168, true, (65303/500000)⟩, ⟨347, true, (61213/500000)⟩, ⟨369, true, (199103/1000000)⟩, ⟨567, true, (30243/200000)⟩, ⟨78, true, (6767/40000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 32, [97, 94, 8], ⟨25, true, (2649/8000)⟩⟩, ⟨.polynomial 72, [98, 18, 87], ⟨29, true, (71017/250000)⟩⟩, ⟨.polynomial 88, [71, 21, 96], ⟨356, false, (612749/1000000)⟩⟩, ⟨.polynomial 33, [22, 96, 84], ⟨13, true, (70803/200000)⟩⟩, ⟨.polynomial 36, [99, 11, 44], ⟨48, true, (39077/100000)⟩⟩, ⟨.polynomial 37, [99, 96, 11], ⟨57, true, (67443/200000)⟩⟩, ⟨.polynomial 39, [97, 23, 52], ⟨79, true, (87323/250000)⟩⟩, ⟨.polynomial 89, [96, 8, 7], ⟨249, true, (86691/200000)⟩⟩]
def state41 : List Endpoint := [⟨249, true, (86691/200000)⟩, ⟨79, true, (87323/250000)⟩, ⟨57, true, (67443/200000)⟩, ⟨48, true, (39077/100000)⟩, ⟨13, true, (70803/200000)⟩, ⟨356, false, (612749/1000000)⟩, ⟨29, true, (71017/250000)⟩, ⟨25, true, (2649/8000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 42, [90, 88, 19], ⟨359, true, (13613/40000)⟩⟩, ⟨.polynomial 74, [15, 21, 56], ⟨568, true, (195527/500000)⟩⟩, ⟨.polynomial 82, [26], ⟨135, false, (870541/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [82, 97, 28, 108, 47, 37, 2], ⟨356, true, (415953/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 93, 105, 31, 19, 53, 85], ⟨678, true, (5369/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [81, 94, 106, 32, 6, 93, 56], ⟨679, true, (159827/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [82, 95, 107, 33, 48, 36, 34], ⟨689, true, (384533/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [80, 57, 109, 111, 10, 50], ⟨68, true, (75761/500000)⟩⟩]
def state42 : List Endpoint := [⟨68, true, (75761/500000)⟩, ⟨689, true, (384533/1000000)⟩, ⟨679, true, (159827/1000000)⟩, ⟨678, true, (5369/50000)⟩, ⟨356, true, (415953/1000000)⟩, ⟨135, false, (870541/1000000)⟩, ⟨568, true, (195527/500000)⟩, ⟨359, true, (13613/40000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [48, 22, 107, 110, 114, 42, 55], ⟨236, true, (73901/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [49, 23, 108, 111, 83, 8, 97], ⟨369, false, (473069/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [82, 8, 2, 112, 33, 52], ⟨69, true, (12289/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [83, 9, 3, 113, 111, 93, 39], ⟨169, true, (1561/12500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [84, 32, 27, 14, 112, 94, 40], ⟨179, true, (104299/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [84, 6, 2, 5, 51, 99, 98], ⟨456, true, (236859/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [82, 22, 23, 111, 112, 106, 44], ⟨378, true, (116359/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [81, 3, 109, 110, 113, 32, 45], ⟨368, true, (145809/1000000)⟩⟩]
def state43 : List Endpoint := [⟨368, true, (145809/1000000)⟩, ⟨378, true, (116359/1000000)⟩, ⟨456, true, (236859/1000000)⟩, ⟨179, true, (104299/500000)⟩, ⟨169, true, (1561/12500)⟩, ⟨69, true, (12289/125000)⟩, ⟨369, false, (473069/1000000)⟩, ⟨236, true, (73901/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨368, true, (145809/1000000)⟩, ⟨378, true, (116359/1000000)⟩, ⟨456, true, (236859/1000000)⟩, ⟨179, true, (104299/500000)⟩, ⟨169, true, (1561/12500)⟩, ⟨69, true, (12289/125000)⟩, ⟨369, false, (473069/1000000)⟩, ⟨236, true, (73901/500000)⟩, ⟨68, true, (75761/500000)⟩, ⟨679, true, (159827/1000000)⟩, ⟨678, true, (5369/50000)⟩, ⟨356, true, (415953/1000000)⟩, ⟨135, false, (870541/1000000)⟩, ⟨359, true, (13613/40000)⟩, ⟨249, true, (86691/200000)⟩, ⟨57, true, (67443/200000)⟩, ⟨13, true, (70803/200000)⟩, ⟨356, false, (612749/1000000)⟩, ⟨29, true, (71017/250000)⟩, ⟨25, true, (2649/8000)⟩, ⟨479, true, (150463/1000000)⟩, ⟨137, true, (178813/1000000)⟩, ⟨168, true, (65303/500000)⟩, ⟨347, true, (61213/500000)⟩, ⟨369, true, (199103/1000000)⟩, ⟨567, true, (30243/200000)⟩, ⟨78, true, (6767/40000)⟩, ⟨38, true, (59009/500000)⟩, ⟨578, true, (66303/500000)⟩, ⟨146, true, (178837/1000000)⟩, ⟨59, true, (1073/8000)⟩, ⟨345, true, (129459/1000000)⟩, ⟨36, true, (33603/200000)⟩, ⟨468, true, (82207/250000)⟩, ⟨123, true, (332919/1000000)⟩, ⟨235, true, (43289/125000)⟩, ⟨24, true, (341727/1000000)⟩, ⟨35, true, (186579/250000)⟩, ⟨367, true, (73233/500000)⟩, ⟨568, false, (310531/500000)⟩, ⟨158, false, (203247423459/250000000000)⟩, ⟨349, false, (5884068471/8000000000)⟩, ⟨289, false, (86404720577/100000000000)⟩, ⟨129, false, (4208578187/8000000000)⟩, ⟨125, false, (32793327043/40000000000)⟩, ⟨249, false, (833488547887/1000000000000)⟩, ⟨124, false, (34443/40000)⟩, ⟨123, false, (3218388363/5000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨39, false, (20783019551/25000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨13, false, (32183567853/50000000000)⟩, ⟨35, false, (218441/250000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨29, false, (101402228963/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (514929863019/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (5557/40000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (21302865721/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66110010321/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 34, 36, 38, 39, 40, 43, 45, 49, 50, 57, 60, 62, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [41, 20, 65, 23, 83, 36, 18], ⟨27, true, (156253/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [42, 21, 66, 24, 67, 30, 5], ⟨167, true, (109159/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [19, 27, 40, 69, 71, 65, 35], ⟨478, true, (16099/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [43, 61, 31, 63, 38, 37, 78], ⟨237, true, (161109/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [44, 62, 32, 64, 15, 70, 4], ⟨367, true, (146667/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [44, 15, 33, 30, 42, 37, 32], ⟨37, true, (59331/250000)⟩⟩, ⟨.polynomial 47, [82, 1], ⟨35, true, (746517/1000000)⟩⟩, ⟨.polynomial 48, [83, 17], ⟨58, true, (70723/100000)⟩⟩]
def state44 : List Endpoint := [⟨58, true, (70723/100000)⟩, ⟨35, true, (746517/1000000)⟩, ⟨37, true, (59331/250000)⟩, ⟨367, true, (146667/1000000)⟩, ⟨237, true, (161109/1000000)⟩, ⟨478, true, (16099/125000)⟩, ⟨167, true, (109159/1000000)⟩, ⟨27, true, (156253/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 49, [84, 18], ⟨89, true, (70723/100000)⟩⟩, ⟨.polynomial 50, [70, 7], ⟨124, true, (709009/1000000)⟩⟩, ⟨.polynomial 51, [9, 90, 84], ⟨24, true, (342253/1000000)⟩⟩, ⟨.polynomial 53, [65, 5, 78], ⟨57, false, (6793/12500)⟩⟩, ⟨.polynomial 78, [44, 17, 36], ⟨39, true, (46543/100000)⟩⟩, ⟨.polynomial 0, [94, 92, 15], ⟨45, true, (422859/1000000)⟩⟩, ⟨.polynomial 54, [94, 40, 11], ⟨48, true, (390967/1000000)⟩⟩, ⟨.polynomial 56, [93, 91, 13], ⟨17, true, (295159/1000000)⟩⟩]
def state45 : List Endpoint := [⟨17, true, (295159/1000000)⟩, ⟨48, true, (390967/1000000)⟩, ⟨45, true, (422859/1000000)⟩, ⟨39, true, (46543/100000)⟩, ⟨57, false, (6793/12500)⟩, ⟨24, true, (342253/1000000)⟩, ⟨124, true, (709009/1000000)⟩, ⟨89, true, (70723/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 57, [94, 24, 38], ⟨18, true, (46891/125000)⟩⟩, ⟨.polynomial 58, [93, 22, 26], ⟨79, true, (351139/1000000)⟩⟩, ⟨.polynomial 59, [14, 91, 85], ⟨235, true, (347109/1000000)⟩⟩, ⟨.polynomial 60, [26, 91, 85], ⟨123, true, (166901/500000)⟩⟩, ⟨.polynomial 61, [92, 91, 24], ⟨129, true, (1943/6250)⟩⟩, ⟨.polynomial 84, [44, 16, 82], ⟨346, true, (362093/1000000)⟩⟩, ⟨.polynomial 63, [23, 87, 79], ⟨389, true, (302359/1000000)⟩⟩, ⟨.polynomial 64, [84, 20, 33], ⟨468, true, (82293/250000)⟩⟩]
def state46 : List Endpoint := [⟨468, true, (82293/250000)⟩, ⟨389, true, (302359/1000000)⟩, ⟨346, true, (362093/1000000)⟩, ⟨129, true, (1943/6250)⟩, ⟨123, true, (166901/500000)⟩, ⟨235, true, (347109/1000000)⟩, ⟨79, true, (351139/1000000)⟩, ⟨18, true, (46891/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 65, [82, 27, 81], ⟨189, true, (197299/500000)⟩⟩, ⟨.polynomial 85, [108, 17, 44, 52, 79], ⟨28, true, (119999/1000000)⟩⟩, ⟨.polynomial 3, [19, 103, 42, 56, 77], ⟨15, true, (140629/1000000)⟩⟩, ⟨.polynomial 79, [20, 103, 21, 106, 15], ⟨36, true, (84183/500000)⟩⟩, ⟨.polynomial 4, [109, 20, 13, 107, 78], ⟨68, true, (15157/100000)⟩⟩, ⟨.polynomial 66, [108, 20, 59, 0, 78], ⟨69, true, (19667/200000)⟩⟩, ⟨.polynomial 6, [23, 99, 57, 61, 85], ⟨358, true, (52291/500000)⟩⟩, ⟨.polynomial 80, [24, 94, 17, 0, 80], ⟨345, true, (129797/1000000)⟩⟩]
def state47 : List Endpoint := [⟨345, true, (129797/1000000)⟩, ⟨358, true, (52291/500000)⟩, ⟨69, true, (19667/200000)⟩, ⟨68, true, (15157/100000)⟩, ⟨36, true, (84183/500000)⟩, ⟨15, true, (140629/1000000)⟩, ⟨28, true, (119999/1000000)⟩, ⟨189, true, (197299/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 7, [25, 91, 5, 45, 44], ⟨59, true, (134727/1000000)⟩⟩, ⟨.polynomial 11, [23, 99, 105, 103, 80], ⟨146, true, (178853/1000000)⟩⟩, ⟨.polynomial 86, [24, 93, 13, 98, 78], ⟨149, true, (33277/250000)⟩⟩, ⟨.polynomial 67, [50, 36, 61, 102, 87], ⟨578, true, (13301/100000)⟩⟩, ⟨.polynomial 12, [51, 101, 18, 103, 88], ⟨579, true, (154897/1000000)⟩⟩, ⟨.polynomial 15, [11, 14, 28, 112, 79], ⟨38, true, (3691/31250)⟩⟩, ⟨.polynomial 17, [0, 13, 21, 15, 86], ⟨138, true, (11423/62500)⟩⟩, ⟨.polynomial 81, [32, 110, 52, 121, 6, 46, 90], ⟨256, true, (72769/500000)⟩⟩]
def state48 : List Endpoint := [⟨256, true, (72769/500000)⟩, ⟨138, true, (11423/62500)⟩, ⟨38, true, (3691/31250)⟩, ⟨579, true, (154897/1000000)⟩, ⟨578, true, (13301/100000)⟩, ⟨149, true, (33277/250000)⟩, ⟨146, true, (178853/1000000)⟩, ⟨59, true, (134727/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 68, [116, 9, 50, 33, 11, 107, 57], ⟨78, true, (169699/1000000)⟩⟩, ⟨.polynomial 26, [120, 62, 117, 109, 56, 107, 94], ⟨567, true, (30301/200000)⟩⟩, ⟨.polynomial 90, [101, 14, 119, 53, 9, 108, 48], ⟨15, true, (35339/250000)⟩⟩, ⟨.polynomial 87, [8, 50, 22, 21, 57, 109, 89], ⟨369, true, (200391/1000000)⟩⟩, ⟨.polynomial 70, [30, 45, 107, 38, 29, 111, 93], ⟨347, true, (122927/1000000)⟩⟩, ⟨.polynomial 27, [7, 49, 22, 123, 36, 111, 96], ⟨168, true, (26137/200000)⟩⟩, ⟨.polynomial 28, [8, 49, 23, 30, 33, 104, 94], ⟨137, true, (89749/500000)⟩⟩, ⟨.polynomial 71, [130, 10, 28, 29, 66, 112, 101], ⟨279, true, (95611/500000)⟩⟩]
def state49 : List Endpoint := [⟨279, true, (95611/500000)⟩, ⟨137, true, (89749/500000)⟩, ⟨168, true, (26137/200000)⟩, ⟨347, true, (122927/1000000)⟩, ⟨369, true, (200391/1000000)⟩, ⟨15, true, (35339/250000)⟩, ⟨567, true, (30301/200000)⟩, ⟨78, true, (169699/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨279, true, (95611/500000)⟩, ⟨137, true, (89749/500000)⟩, ⟨168, true, (26137/200000)⟩, ⟨347, true, (122927/1000000)⟩, ⟨369, true, (200391/1000000)⟩, ⟨15, true, (35339/250000)⟩, ⟨567, true, (30301/200000)⟩, ⟨78, true, (169699/1000000)⟩, ⟨256, true, (72769/500000)⟩, ⟨138, true, (11423/62500)⟩, ⟨38, true, (3691/31250)⟩, ⟨579, true, (154897/1000000)⟩, ⟨578, true, (13301/100000)⟩, ⟨146, true, (178853/1000000)⟩, ⟨59, true, (134727/1000000)⟩, ⟨345, true, (129797/1000000)⟩, ⟨69, true, (19667/200000)⟩, ⟨36, true, (84183/500000)⟩, ⟨189, true, (197299/500000)⟩, ⟨468, true, (82293/250000)⟩, ⟨389, true, (302359/1000000)⟩, ⟨123, true, (166901/500000)⟩, ⟨235, true, (347109/1000000)⟩, ⟨79, true, (351139/1000000)⟩, ⟨48, true, (390967/1000000)⟩, ⟨45, true, (422859/1000000)⟩, ⟨57, false, (6793/12500)⟩, ⟨24, true, (342253/1000000)⟩, ⟨89, true, (70723/100000)⟩, ⟨58, true, (70723/100000)⟩, ⟨35, true, (746517/1000000)⟩, ⟨367, true, (146667/1000000)⟩, ⟨237, true, (161109/1000000)⟩, ⟨478, true, (16099/125000)⟩, ⟨378, true, (116359/1000000)⟩, ⟨456, true, (236859/1000000)⟩, ⟨179, true, (104299/500000)⟩, ⟨679, true, (159827/1000000)⟩, ⟨678, true, (5369/50000)⟩, ⟨568, false, (310531/500000)⟩, ⟨158, false, (203247423459/250000000000)⟩, ⟨349, false, (5884068471/8000000000)⟩, ⟨289, false, (86404720577/100000000000)⟩, ⟨129, false, (4208578187/8000000000)⟩, ⟨125, false, (32793327043/40000000000)⟩, ⟨249, false, (833488547887/1000000000000)⟩, ⟨124, false, (34443/40000)⟩, ⟨123, false, (3218388363/5000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨39, false, (20783019551/25000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨13, false, (32183567853/50000000000)⟩, ⟨35, false, (218441/250000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨29, false, (101402228963/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (514929863019/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (5557/40000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (21302865721/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66110010321/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 23, 24, 25, 28, 29, 30, 33, 34, 36, 37, 39, 40, 41, 43, 44, 45, 49, 50, 51, 57, 58, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 31, [25, 57, 63, 23, 24, 11, 49], ⟨479, true, (151373/1000000)⟩⟩, ⟨.polynomial 32, [83, 80, 9], ⟨25, true, (165769/500000)⟩⟩, ⟨.polynomial 72, [84, 18, 73], ⟨29, true, (56867/200000)⟩⟩, ⟨.polynomial 88, [57, 20, 82], ⟨356, false, (306199/500000)⟩⟩, ⟨.polynomial 36, [84, 11, 37], ⟨48, true, (391491/1000000)⟩⟩, ⟨.polynomial 37, [84, 81, 11], ⟨57, true, (67501/200000)⟩⟩, ⟨.polynomial 39, [82, 22, 43], ⟨79, true, (175581/500000)⟩⟩, ⟨.polynomial 89, [81, 7, 6], ⟨249, true, (87119/200000)⟩⟩]
def state50 : List Endpoint := [⟨249, true, (87119/200000)⟩, ⟨79, true, (175581/500000)⟩, ⟨57, true, (67501/200000)⟩, ⟨48, true, (391491/1000000)⟩, ⟨356, false, (306199/500000)⟩, ⟨29, true, (56867/200000)⟩, ⟨25, true, (165769/500000)⟩, ⟨479, true, (151373/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 42, [75, 73, 19], ⟨359, true, (340897/1000000)⟩⟩, ⟨.polynomial 74, [15, 21, 47], ⟨568, true, (78379/200000)⟩⟩, ⟨.polynomial 82, [25], ⟨135, false, (870203/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [67, 82, 27, 93, 41, 33, 2], ⟨356, true, (416503/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [65, 78, 90, 29, 19, 46, 70], ⟨678, true, (1679/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [66, 79, 91, 30, 6, 78, 49], ⟨679, true, (160537/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [67, 80, 92, 31, 42, 34, 32], ⟨689, true, (384983/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [65, 50, 94, 96, 10, 44], ⟨68, true, (75821/500000)⟩⟩]
def state51 : List Endpoint := [⟨68, true, (75821/500000)⟩, ⟨689, true, (384983/1000000)⟩, ⟨679, true, (160537/1000000)⟩, ⟨678, true, (1679/15625)⟩, ⟨356, true, (416503/1000000)⟩, ⟨135, false, (870203/1000000)⟩, ⟨568, true, (78379/200000)⟩, ⟨359, true, (340897/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [42, 22, 92, 95, 99, 38, 48], ⟨236, true, (148141/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [43, 23, 93, 96, 68, 8, 82], ⟨369, false, (59067/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [67, 8, 2, 97, 32, 46], ⟨69, true, (1969/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [68, 9, 3, 98, 96, 78, 37], ⟨169, true, (125033/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [69, 32, 27, 14, 97, 79, 38], ⟨179, true, (209253/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [69, 6, 2, 5, 46, 84, 83], ⟨456, true, (238033/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [67, 21, 22, 96, 97, 91, 42], ⟨378, true, (2909/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [66, 3, 94, 95, 98, 32, 43], ⟨368, true, (3647/25000)⟩⟩]
def state52 : List Endpoint := [⟨368, true, (3647/25000)⟩, ⟨378, true, (2909/25000)⟩, ⟨456, true, (238033/1000000)⟩, ⟨179, true, (209253/1000000)⟩, ⟨169, true, (125033/1000000)⟩, ⟨69, true, (1969/20000)⟩, ⟨369, false, (59067/125000)⟩, ⟨236, true, (148141/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [65, 23, 89, 27, 107, 51, 21], ⟨27, true, (78247/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [66, 24, 90, 28, 91, 38, 5], ⟨167, true, (109209/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [22, 32, 57, 93, 95, 89, 45], ⟨478, true, (25773/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [67, 85, 39, 87, 49, 48, 102], ⟨237, true, (20183/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [68, 86, 40, 88, 16, 94, 4], ⟨367, true, (2293/15625)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [68, 16, 41, 35, 59, 46, 39], ⟨37, true, (237601/1000000)⟩⟩, ⟨.polynomial 47, [106, 1], ⟨35, true, (373301/500000)⟩⟩, ⟨.polynomial 48, [107, 18], ⟨58, true, (353653/500000)⟩⟩]
def state53 : List Endpoint := [⟨58, true, (353653/500000)⟩, ⟨35, true, (373301/500000)⟩, ⟨37, true, (237601/1000000)⟩, ⟨367, true, (2293/15625)⟩, ⟨237, true, (20183/125000)⟩, ⟨478, true, (25773/200000)⟩, ⟨167, true, (109209/1000000)⟩, ⟨27, true, (78247/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨58, true, (353653/500000)⟩, ⟨35, true, (373301/500000)⟩, ⟨37, true, (237601/1000000)⟩, ⟨367, true, (2293/15625)⟩, ⟨237, true, (20183/125000)⟩, ⟨478, true, (25773/200000)⟩, ⟨167, true, (109209/1000000)⟩, ⟨27, true, (78247/500000)⟩, ⟨378, true, (2909/25000)⟩, ⟨456, true, (238033/1000000)⟩, ⟨179, true, (209253/1000000)⟩, ⟨169, true, (125033/1000000)⟩, ⟨69, true, (1969/20000)⟩, ⟨369, false, (59067/125000)⟩, ⟨236, true, (148141/1000000)⟩, ⟨68, true, (75821/500000)⟩, ⟨679, true, (160537/1000000)⟩, ⟨678, true, (1679/15625)⟩, ⟨356, true, (416503/1000000)⟩, ⟨135, false, (870203/1000000)⟩, ⟨359, true, (340897/1000000)⟩, ⟨249, true, (87119/200000)⟩, ⟨57, true, (67501/200000)⟩, ⟨356, false, (306199/500000)⟩, ⟨25, true, (165769/500000)⟩, ⟨137, true, (89749/500000)⟩, ⟨168, true, (26137/200000)⟩, ⟨347, true, (122927/1000000)⟩, ⟨369, true, (200391/1000000)⟩, ⟨15, true, (35339/250000)⟩, ⟨78, true, (169699/1000000)⟩, ⟨38, true, (3691/31250)⟩, ⟨59, true, (134727/1000000)⟩, ⟨345, true, (129797/1000000)⟩, ⟨36, true, (84183/500000)⟩, ⟨568, false, (310531/500000)⟩, ⟨158, false, (203247423459/250000000000)⟩, ⟨349, false, (5884068471/8000000000)⟩, ⟨289, false, (86404720577/100000000000)⟩, ⟨129, false, (4208578187/8000000000)⟩, ⟨125, false, (32793327043/40000000000)⟩, ⟨124, false, (34443/40000)⟩, ⟨123, false, (3218388363/5000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨39, false, (20783019551/25000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨13, false, (32183567853/50000000000)⟩, ⟨35, false, (218441/250000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨29, false, (101402228963/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (514929863019/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (5557/40000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (21302865721/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (66110010321/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 26, 28, 30, 33, 34, 35, 36, 37, 39, 42, 46, 47, 49, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 49, [71, 17], ⟨89, true, (353653/500000)⟩⟩, ⟨.polynomial 50, [57, 7], ⟨124, true, (709059/1000000)⟩⟩, ⟨.polynomial 51, [9, 77, 71], ⟨24, true, (171247/500000)⟩⟩, ⟨.polynomial 53, [52, 5, 65], ⟨57, false, (543163/1000000)⟩⟩, ⟨.polynomial 78, [38, 16, 32], ⟨39, true, (467207/1000000)⟩⟩, ⟨.polynomial 0, [81, 79, 14], ⟨45, true, (424033/1000000)⟩⟩, ⟨.polynomial 54, [81, 36, 11], ⟨48, true, (97891/250000)⟩⟩, ⟨.polynomial 56, [80, 78, 13], ⟨17, true, (295209/1000000)⟩⟩]
def state54 : List Endpoint := [⟨17, true, (295209/1000000)⟩, ⟨48, true, (97891/250000)⟩, ⟨45, true, (424033/1000000)⟩, ⟨39, true, (467207/1000000)⟩, ⟨57, false, (543163/1000000)⟩, ⟨24, true, (171247/500000)⟩, ⟨124, true, (709059/1000000)⟩, ⟨89, true, (353653/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 57, [81, 23, 34], ⟨18, true, (375327/1000000)⟩⟩, ⟨.polynomial 58, [80, 21, 25], ⟨79, true, (351987/1000000)⟩⟩, ⟨.polynomial 59, [14, 78, 72], ⟨235, true, (43433/125000)⟩⟩, ⟨.polynomial 60, [25, 78, 72], ⟨123, true, (334141/1000000)⟩⟩, ⟨.polynomial 61, [79, 78, 23], ⟨129, true, (311033/1000000)⟩⟩, ⟨.polynomial 84, [40, 16, 69], ⟨346, true, (362679/1000000)⟩⟩, ⟨.polynomial 63, [22, 74, 66], ⟨389, true, (7559/25000)⟩⟩, ⟨.polynomial 64, [71, 20, 32], ⟨468, true, (329321/1000000)⟩⟩]
def state55 : List Endpoint := [⟨468, true, (329321/1000000)⟩, ⟨389, true, (7559/25000)⟩, ⟨346, true, (362679/1000000)⟩, ⟨129, true, (311033/1000000)⟩, ⟨123, true, (334141/1000000)⟩, ⟨235, true, (43433/125000)⟩, ⟨79, true, (351987/1000000)⟩, ⟨18, true, (375327/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 65, [69, 26, 68], ⟨189, true, (395253/1000000)⟩⟩, ⟨.polynomial 85, [94, 17, 41, 48, 66], ⟨28, true, (60049/500000)⟩⟩, ⟨.polynomial 91, [15, 92, 42, 94, 63], ⟨26, true, (23257/250000)⟩⟩, ⟨.polynomial 79, [20, 90, 21, 93, 15], ⟨36, true, (84257/500000)⟩⟩, ⟨.polynomial 4, [96, 20, 13, 94, 65], ⟨68, true, (151663/1000000)⟩⟩, ⟨.polynomial 66, [95, 20, 53, 0, 65], ⟨69, true, (49231/500000)⟩⟩, ⟨.polynomial 6, [23, 86, 53, 55, 72], ⟨358, true, (6541/62500)⟩⟩, ⟨.polynomial 80, [24, 81, 17, 0, 67], ⟨345, true, (64991/500000)⟩⟩]
def state56 : List Endpoint := [⟨345, true, (64991/500000)⟩, ⟨358, true, (6541/62500)⟩, ⟨69, true, (49231/500000)⟩, ⟨68, true, (151663/1000000)⟩, ⟨36, true, (84257/500000)⟩, ⟨26, true, (23257/250000)⟩, ⟨28, true, (60049/500000)⟩, ⟨189, true, (395253/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 7, [25, 78, 53, 44, 43], ⟨59, true, (27033/200000)⟩⟩, ⟨.polynomial 11, [23, 86, 92, 90, 67], ⟨146, true, (8943/50000)⟩⟩, ⟨.polynomial 86, [24, 80, 13, 85, 66], ⟨149, true, (6657/50000)⟩⟩, ⟨.polynomial 67, [49, 35, 57, 89, 74], ⟨578, true, (13321/100000)⟩⟩, ⟨.polynomial 12, [50, 88, 18, 90, 75], ⟨579, true, (155153/1000000)⟩⟩, ⟨.polynomial 15, [11, 14, 28, 99, 67], ⟨38, true, (23631/200000)⟩⟩, ⟨.polynomial 17, [0, 13, 21, 15, 73], ⟨138, true, (36589/200000)⟩⟩, ⟨.polynomial 81, [32, 97, 51, 12, 6, 45, 77], ⟨256, true, (36439/250000)⟩⟩]
def state57 : List Endpoint := [⟨256, true, (36439/250000)⟩, ⟨138, true, (36589/200000)⟩, ⟨38, true, (23631/200000)⟩, ⟨579, true, (155153/1000000)⟩, ⟨578, true, (13321/100000)⟩, ⟨149, true, (6657/50000)⟩, ⟨146, true, (8943/50000)⟩, ⟨59, true, (27033/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 68, [103, 9, 49, 33, 11, 94, 55], ⟨78, true, (169929/1000000)⟩⟩, ⟨.polynomial 26, [107, 58, 104, 96, 55, 94, 81], ⟨567, true, (75823/500000)⟩⟩, ⟨.polynomial 90, [88, 14, 106, 52, 9, 95, 47], ⟨15, true, (141739/1000000)⟩⟩, ⟨.polynomial 87, [8, 49, 22, 21, 56, 96, 76], ⟨369, true, (50239/250000)⟩⟩, ⟨.polynomial 70, [30, 44, 94, 38, 29, 98, 80], ⟨347, true, (123177/1000000)⟩⟩, ⟨.polynomial 27, [7, 48, 22, 110, 36, 98, 83], ⟨168, true, (65361/500000)⟩⟩, ⟨.polynomial 28, [8, 48, 23, 30, 33, 91, 81], ⟨137, true, (179803/1000000)⟩⟩, ⟨.polynomial 31, [33, 91, 97, 29, 32, 10, 83], ⟨479, true, (2372/15625)⟩⟩]
def state58 : List Endpoint := [⟨479, true, (2372/15625)⟩, ⟨137, true, (179803/1000000)⟩, ⟨168, true, (65361/500000)⟩, ⟨347, true, (123177/1000000)⟩, ⟨369, true, (50239/250000)⟩, ⟨15, true, (141739/1000000)⟩, ⟨567, true, (75823/500000)⟩, ⟨78, true, (169929/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨479, true, (2372/15625)⟩, ⟨137, true, (179803/1000000)⟩, ⟨168, true, (65361/500000)⟩, ⟨347, true, (123177/1000000)⟩, ⟨369, true, (50239/250000)⟩, ⟨15, true, (141739/1000000)⟩, ⟨567, true, (75823/500000)⟩, ⟨78, true, (169929/1000000)⟩, ⟨256, true, (36439/250000)⟩, ⟨138, true, (36589/200000)⟩, ⟨38, true, (23631/200000)⟩, ⟨579, true, (155153/1000000)⟩, ⟨578, true, (13321/100000)⟩, ⟨146, true, (8943/50000)⟩, ⟨59, true, (27033/200000)⟩, ⟨345, true, (64991/500000)⟩, ⟨69, true, (49231/500000)⟩, ⟨36, true, (84257/500000)⟩, ⟨26, true, (23257/250000)⟩, ⟨189, true, (395253/1000000)⟩, ⟨468, true, (329321/1000000)⟩, ⟨389, true, (7559/25000)⟩, ⟨123, true, (334141/1000000)⟩, ⟨235, true, (43433/125000)⟩, ⟨45, true, (424033/1000000)⟩, ⟨57, false, (543163/1000000)⟩, ⟨24, true, (171247/500000)⟩, ⟨89, true, (353653/500000)⟩, ⟨58, true, (353653/500000)⟩, ⟨35, true, (373301/500000)⟩, ⟨367, true, (2293/15625)⟩, ⟨237, true, (20183/125000)⟩, ⟨478, true, (25773/200000)⟩, ⟨378, true, (2909/25000)⟩, ⟨456, true, (238033/1000000)⟩, ⟨179, true, (209253/1000000)⟩, ⟨679, true, (160537/1000000)⟩, ⟨678, true, (1679/15625)⟩, ⟨568, false, (310531/500000)⟩, ⟨158, false, (203247423459/250000000000)⟩, ⟨349, false, (5884068471/8000000000)⟩, ⟨289, false, (86404720577/100000000000)⟩, ⟨129, false, (4208578187/8000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨39, false, (20783019551/25000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨13, false, (32183567853/50000000000)⟩, ⟨35, false, (218441/250000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨29, false, (101402228963/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (514929863019/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (21302865721/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 23, 24, 25, 28, 29, 34, 36, 37, 39, 40, 41, 43, 44, 45, 48, 49, 50, 56, 57, 75, 76, 77, 78, 79, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 32, [18, 72, 8], ⟨25, true, (41473/125000)⟩⟩, ⟨.polynomial 72, [19, 17, 65], ⟨29, true, (28449/100000)⟩⟩, ⟨.polynomial 88, [51, 19, 74], ⟨356, false, (2449/4000)⟩⟩, ⟨.polynomial 36, [76, 10, 35], ⟨48, true, (195897/500000)⟩⟩, ⟨.polynomial 37, [76, 73, 10], ⟨57, true, (168823/500000)⟩⟩, ⟨.polynomial 39, [74, 21, 41], ⟨79, true, (351999/1000000)⟩⟩, ⟨.polynomial 42, [67, 65, 17], ⟨359, true, (341153/1000000)⟩⟩, ⟨.polynomial 74, [13, 19, 44], ⟨568, true, (49039/125000)⟩⟩]
def state59 : List Endpoint := [⟨568, true, (49039/125000)⟩, ⟨359, true, (341153/1000000)⟩, ⟨79, true, (351999/1000000)⟩, ⟨57, true, (168823/500000)⟩, ⟨48, true, (195897/500000)⟩, ⟨356, false, (2449/4000)⟩, ⟨29, true, (28449/100000)⟩, ⟨25, true, (41473/125000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 82, [23], ⟨135, false, (435009/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [60, 73, 25, 27, 38, 32, 2], ⟨356, true, (416749/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [58, 70, 81, 27, 17, 43, 63], ⟨678, true, (10749/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [59, 71, 82, 28, 5, 70, 46], ⟨679, true, (20107/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [60, 72, 83, 29, 39, 33, 31], ⟨689, true, (385187/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [58, 47, 85, 87, 39, 12], ⟨26, true, (46531/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [59, 48, 86, 88, 10, 42], ⟨68, true, (75847/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [40, 21, 84, 87, 90, 38, 46], ⟨236, true, (148291/1000000)⟩⟩]
def state60 : List Endpoint := [⟨236, true, (148291/1000000)⟩, ⟨68, true, (75847/500000)⟩, ⟨26, true, (46531/500000)⟩, ⟨689, true, (385187/1000000)⟩, ⟨679, true, (20107/125000)⟩, ⟨678, true, (10749/100000)⟩, ⟨356, true, (416749/1000000)⟩, ⟨135, false, (435009/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 3,9, true⟩, [41, 22, 85, 88, 62, 9, 75], ⟨369, false, (47231/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [61, 9, 2, 89, 31, 44], ⟨69, true, (49271/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [62, 10, 3, 90, 88, 72, 37], ⟨169, true, (125103/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [63, 31, 26, 14, 89, 73, 38], ⟨179, true, (41911/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [63, 7, 2, 5, 44, 78, 77], ⟨456, true, (238627/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [63, 2, 85, 86, 89, 30, 42], ⟨368, true, (145911/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [62, 22, 81, 25, 97, 48, 20], ⟨27, true, (31323/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [63, 23, 82, 26, 83, 36, 4], ⟨167, true, (6827/62500)⟩⟩]
def state61 : List Endpoint := [⟨167, true, (6827/62500)⟩, ⟨27, true, (31323/200000)⟩, ⟨368, true, (145911/1000000)⟩, ⟨456, true, (238627/1000000)⟩, ⟨179, true, (41911/200000)⟩, ⟨169, true, (125103/1000000)⟩, ⟨69, true, (49271/500000)⟩, ⟨369, false, (47231/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [21, 30, 54, 85, 87, 82, 44], ⟨478, true, (2014/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [64, 78, 37, 80, 48, 47, 93], ⟨237, true, (8081/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [65, 79, 38, 81, 16, 86, 4], ⟨367, true, (14679/100000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [65, 16, 39, 33, 56, 44, 37], ⟨37, true, (59431/250000)⟩⟩, ⟨.polynomial 47, [97, 1], ⟨35, true, (9333/12500)⟩⟩, ⟨.polynomial 48, [98, 18], ⟨58, true, (35367/50000)⟩⟩, ⟨.polynomial 49, [99, 19], ⟨89, true, (35367/50000)⟩⟩, ⟨.polynomial 51, [8, 104, 98], ⟨24, true, (68523/200000)⟩⟩]
def state62 : List Endpoint := [⟨24, true, (68523/200000)⟩, ⟨89, true, (35367/50000)⟩, ⟨58, true, (35367/50000)⟩, ⟨35, true, (9333/12500)⟩, ⟨37, true, (59431/250000)⟩, ⟨367, true, (14679/100000)⟩, ⟨237, true, (8081/50000)⟩, ⟨478, true, (2014/15625)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨24, true, (68523/200000)⟩, ⟨89, true, (35367/50000)⟩, ⟨58, true, (35367/50000)⟩, ⟨35, true, (9333/12500)⟩, ⟨37, true, (59431/250000)⟩, ⟨367, true, (14679/100000)⟩, ⟨237, true, (8081/50000)⟩, ⟨478, true, (2014/15625)⟩, ⟨167, true, (6827/62500)⟩, ⟨456, true, (238627/1000000)⟩, ⟨179, true, (41911/200000)⟩, ⟨169, true, (125103/1000000)⟩, ⟨69, true, (49271/500000)⟩, ⟨369, false, (47231/100000)⟩, ⟨236, true, (148291/1000000)⟩, ⟨68, true, (75847/500000)⟩, ⟨26, true, (46531/500000)⟩, ⟨679, true, (20107/125000)⟩, ⟨678, true, (10749/100000)⟩, ⟨356, true, (416749/1000000)⟩, ⟨135, false, (435009/500000)⟩, ⟨359, true, (341153/1000000)⟩, ⟨57, true, (168823/500000)⟩, ⟨356, false, (2449/4000)⟩, ⟨137, true, (179803/1000000)⟩, ⟨168, true, (65361/500000)⟩, ⟨369, true, (50239/250000)⟩, ⟨15, true, (141739/1000000)⟩, ⟨78, true, (169929/1000000)⟩, ⟨256, true, (36439/250000)⟩, ⟨38, true, (23631/200000)⟩, ⟨59, true, (27033/200000)⟩, ⟨345, true, (64991/500000)⟩, ⟨36, true, (84257/500000)⟩, ⟨389, true, (7559/25000)⟩, ⟨378, true, (2909/25000)⟩, ⟨568, false, (310531/500000)⟩, ⟨158, false, (203247423459/250000000000)⟩, ⟨349, false, (5884068471/8000000000)⟩, ⟨289, false, (86404720577/100000000000)⟩, ⟨129, false, (4208578187/8000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨39, false, (20783019551/25000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨13, false, (32183567853/50000000000)⟩, ⟨35, false, (218441/250000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨29, false, (101402228963/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (514929863019/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (21302865721/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 27, 29, 33, 34, 36, 37, 39, 40, 42, 46, 47, 49, 53, 65, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 92, [16, 70, 29], ⟨25, true, (165909/500000)⟩⟩, ⟨.polynomial 53, [48, 5, 60], ⟨57, false, (1697/3125)⟩⟩, ⟨.polynomial 78, [35, 14, 28], ⟨39, true, (117003/250000)⟩⟩, ⟨.polynomial 0, [75, 73, 12], ⟨45, true, (424627/1000000)⟩⟩, ⟨.polynomial 54, [75, 32, 11], ⟨48, true, (15673/40000)⟩⟩, ⟨.polynomial 56, [74, 72, 13], ⟨17, true, (4613/15625)⟩⟩, ⟨.polynomial 57, [75, 21, 31], ⟨18, true, (46927/125000)⟩⟩, ⟨.polynomial 58, [74, 19, 24], ⟨79, true, (176199/500000)⟩⟩]
def state63 : List Endpoint := [⟨79, true, (176199/500000)⟩, ⟨18, true, (46927/125000)⟩, ⟨17, true, (4613/15625)⟩, ⟨48, true, (15673/40000)⟩, ⟨45, true, (424627/1000000)⟩, ⟨39, true, (117003/250000)⟩, ⟨57, false, (1697/3125)⟩, ⟨25, true, (165909/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 59, [14, 72, 67], ⟨235, true, (17381/50000)⟩⟩, ⟨.polynomial 60, [23, 72, 67], ⟨123, true, (334291/1000000)⟩⟩, ⟨.polynomial 64, [64, 17, 28], ⟨468, true, (164693/500000)⟩⟩, ⟨.polynomial 65, [62, 21, 61], ⟨189, true, (79111/200000)⟩⟩, ⟨.polynomial 85, [85, 14, 11, 42, 59], ⟨28, true, (30039/250000)⟩⟩, ⟨.polynomial 91, [13, 83, 12, 85, 56], ⟨26, true, (93083/1000000)⟩⟩, ⟨.polynomial 79, [17, 81, 18, 84, 12], ⟨36, true, (8429/50000)⟩⟩, ⟨.polynomial 4, [87, 17, 10, 85, 58], ⟨68, true, (151703/1000000)⟩⟩]
def state64 : List Endpoint := [⟨68, true, (151703/1000000)⟩, ⟨36, true, (8429/50000)⟩, ⟨26, true, (93083/1000000)⟩, ⟨28, true, (30039/250000)⟩, ⟨189, true, (79111/200000)⟩, ⟨468, true, (164693/500000)⟩, ⟨123, true, (334291/1000000)⟩, ⟨235, true, (17381/50000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 66, [86, 17, 47, 0, 58], ⟨69, true, (98547/1000000)⟩⟩, ⟨.polynomial 6, [20, 78, 47, 49, 65], ⟨358, true, (20939/200000)⟩⟩, ⟨.polynomial 80, [21, 74, 14, 0, 60], ⟨345, true, (32519/250000)⟩⟩, ⟨.polynomial 7, [22, 71, 46, 40, 39], ⟨59, true, (13539/100000)⟩⟩, ⟨.polynomial 67, [42, 55, 48, 79, 65], ⟨578, true, (66651/500000)⟩⟩, ⟨.polynomial 12, [43, 78, 13, 80, 66], ⟨579, true, (77639/500000)⟩⟩, ⟨.polynomial 15, [9, 56, 23, 88, 61], ⟨38, true, (118179/1000000)⟩⟩, ⟨.polynomial 17, [0, 11, 16, 57, 64], ⟨138, true, (183027/1000000)⟩⟩]
def state65 : List Endpoint := [⟨138, true, (183027/1000000)⟩, ⟨38, true, (118179/1000000)⟩, ⟨579, true, (77639/500000)⟩, ⟨578, true, (66651/500000)⟩, ⟨59, true, (13539/100000)⟩, ⟨345, true, (32519/250000)⟩, ⟨358, true, (20939/200000)⟩, ⟨69, true, (98547/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 81, [27, 86, 45, 10, 4, 38, 68], ⟨256, true, (36469/250000)⟩⟩, ⟨.polynomial 68, [92, 7, 43, 28, 9, 84, 48], ⟨78, true, (17003/100000)⟩⟩, ⟨.polynomial 26, [96, 50, 93, 86, 48, 84, 72], ⟨567, true, (15171/100000)⟩⟩, ⟨.polynomial 90, [79, 12, 95, 46, 7, 85, 40], ⟨15, true, (17739/125000)⟩⟩, ⟨.polynomial 70, [24, 63, 84, 32, 23, 87, 70], ⟨347, true, (123297/1000000)⟩⟩, ⟨.polynomial 27, [6, 40, 63, 98, 30, 87, 73], ⟨168, true, (130739/1000000)⟩⟩, ⟨.polynomial 28, [7, 40, 64, 24, 27, 81, 71], ⟨137, true, (179943/1000000)⟩⟩, ⟨.polynomial 31, [27, 81, 87, 23, 26, 9, 73], ⟨479, true, (152017/1000000)⟩⟩]
def state66 : List Endpoint := [⟨479, true, (152017/1000000)⟩, ⟨137, true, (179943/1000000)⟩, ⟨168, true, (130739/1000000)⟩, ⟨347, true, (123297/1000000)⟩, ⟨15, true, (17739/125000)⟩, ⟨567, true, (15171/100000)⟩, ⟨78, true, (17003/100000)⟩, ⟨256, true, (36469/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨479, true, (152017/1000000)⟩, ⟨137, true, (179943/1000000)⟩, ⟨168, true, (130739/1000000)⟩, ⟨347, true, (123297/1000000)⟩, ⟨15, true, (17739/125000)⟩, ⟨567, true, (15171/100000)⟩, ⟨78, true, (17003/100000)⟩, ⟨256, true, (36469/250000)⟩, ⟨138, true, (183027/1000000)⟩, ⟨38, true, (118179/1000000)⟩, ⟨579, true, (77639/500000)⟩, ⟨578, true, (66651/500000)⟩, ⟨59, true, (13539/100000)⟩, ⟨345, true, (32519/250000)⟩, ⟨69, true, (98547/1000000)⟩, ⟨36, true, (8429/50000)⟩, ⟨26, true, (93083/1000000)⟩, ⟨189, true, (79111/200000)⟩, ⟨468, true, (164693/500000)⟩, ⟨123, true, (334291/1000000)⟩, ⟨235, true, (17381/50000)⟩, ⟨45, true, (424627/1000000)⟩, ⟨24, true, (68523/200000)⟩, ⟨89, true, (35367/50000)⟩, ⟨58, true, (35367/50000)⟩, ⟨35, true, (9333/12500)⟩, ⟨367, true, (14679/100000)⟩, ⟨478, true, (2014/15625)⟩, ⟨456, true, (238627/1000000)⟩, ⟨179, true, (41911/200000)⟩, ⟨679, true, (20107/125000)⟩, ⟨678, true, (10749/100000)⟩, ⟨389, true, (7559/25000)⟩, ⟨378, true, (2909/25000)⟩, ⟨568, false, (310531/500000)⟩, ⟨158, false, (203247423459/250000000000)⟩, ⟨349, false, (5884068471/8000000000)⟩, ⟨289, false, (86404720577/100000000000)⟩, ⟨129, false, (4208578187/8000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨13, false, (32183567853/50000000000)⟩, ⟨35, false, (218441/250000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨29, false, (101402228963/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (514929863019/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (21302865721/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 20, 21, 22, 23, 28, 32, 33, 34, 35, 37, 39, 41, 42, 49, 50, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 32, [16, 67, 7], ⟨25, true, (331959/1000000)⟩⟩, ⟨.polynomial 72, [17, 15, 60], ⟨29, true, (28463/100000)⟩⟩, ⟨.polynomial 88, [46, 17, 69], ⟨356, false, (76523/125000)⟩⟩, ⟨.polynomial 36, [71, 9, 30], ⟨48, true, (195963/500000)⟩⟩, ⟨.polynomial 37, [71, 68, 9], ⟨57, true, (33771/100000)⟩⟩, ⟨.polynomial 39, [69, 19, 35], ⟨79, true, (352403/1000000)⟩⟩, ⟨.polynomial 42, [62, 60, 16], ⟨359, true, (170639/500000)⟩⟩, ⟨.polynomial 74, [12, 18, 38], ⟨568, true, (196251/500000)⟩⟩]
def state67 : List Endpoint := [⟨568, true, (196251/500000)⟩, ⟨359, true, (170639/500000)⟩, ⟨79, true, (352403/1000000)⟩, ⟨57, true, (33771/100000)⟩, ⟨48, true, (195963/500000)⟩, ⟨356, false, (76523/125000)⟩, ⟨29, true, (28463/100000)⟩, ⟨25, true, (331959/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 82, [21], ⟨135, false, (217481/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [55, 68, 23, 25, 34, 29, 2], ⟨356, true, (83373/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [53, 65, 76, 25, 16, 43, 58], ⟨678, true, (6719/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [54, 66, 77, 26, 5, 65, 40], ⟨679, true, (32201/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [55, 67, 78, 27, 35, 44, 29], ⟨689, true, (385281/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,2, false⟩, [54, 41, 80, 82, 35, 12], ⟨26, true, (46551/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [55, 42, 81, 83, 10, 38], ⟨68, true, (151717/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [55, 7, 0, 82, 27, 38], ⟨69, true, (98589/1000000)⟩⟩]
def state68 : List Endpoint := [⟨69, true, (98589/1000000)⟩, ⟨68, true, (151717/1000000)⟩, ⟨26, true, (46551/500000)⟩, ⟨689, true, (385281/1000000)⟩, ⟨679, true, (32201/200000)⟩, ⟨678, true, (6719/62500)⟩, ⟨356, true, (83373/200000)⟩, ⟨135, false, (217481/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [56, 8, 1, 83, 81, 65, 33], ⟨169, true, (25027/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [57, 28, 23, 12, 82, 66, 34], ⟨179, true, (209693/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [57, 5, 2, 3, 39, 71, 70], ⟨456, true, (238923/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [57, 2, 78, 79, 82, 27, 51], ⟨368, true, (72963/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [56, 20, 74, 23, 90, 42, 18], ⟨27, true, (78343/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [18, 26, 47, 77, 79, 74, 39], ⟨478, true, (12891/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,3, false⟩, [57, 70, 33, 72, 42, 41, 85], ⟨237, true, (161689/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [58, 71, 34, 73, 13, 78, 3], ⟨367, true, (18351/125000)⟩⟩]
def state69 : List Endpoint := [⟨367, true, (18351/125000)⟩, ⟨237, true, (161689/1000000)⟩, ⟨478, true, (12891/100000)⟩, ⟨27, true, (78343/500000)⟩, ⟨368, true, (72963/500000)⟩, ⟨456, true, (238923/1000000)⟩, ⟨179, true, (209693/1000000)⟩, ⟨169, true, (25027/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [58, 13, 35, 29, 49, 39, 33], ⟨37, true, (237781/1000000)⟩⟩, ⟨.polynomial 47, [89, 1], ⟨35, true, (373329/500000)⟩⟩, ⟨.polynomial 48, [90, 15], ⟨58, true, (353677/500000)⟩⟩, ⟨.polynomial 49, [91, 16], ⟨89, true, (353677/500000)⟩⟩, ⟨.polynomial 51, [7, 96, 90], ⟨24, true, (171343/500000)⟩⟩, ⟨.polynomial 92, [15, 96, 36], ⟨25, true, (165989/500000)⟩⟩, ⟨.polynomial 53, [74, 5, 86], ⟨57, false, (542983/1000000)⟩⟩, ⟨.polynomial 0, [100, 98, 12], ⟨45, true, (424923/1000000)⟩⟩]
def state70 : List Endpoint := [⟨45, true, (424923/1000000)⟩, ⟨57, false, (542983/1000000)⟩, ⟨25, true, (165989/500000)⟩, ⟨24, true, (171343/500000)⟩, ⟨89, true, (353677/500000)⟩, ⟨58, true, (353677/500000)⟩, ⟨35, true, (373329/500000)⟩, ⟨37, true, (237781/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨45, true, (424923/1000000)⟩, ⟨57, false, (542983/1000000)⟩, ⟨25, true, (165989/500000)⟩, ⟨24, true, (171343/500000)⟩, ⟨89, true, (353677/500000)⟩, ⟨58, true, (353677/500000)⟩, ⟨35, true, (373329/500000)⟩, ⟨37, true, (237781/1000000)⟩, ⟨367, true, (18351/125000)⟩, ⟨237, true, (161689/1000000)⟩, ⟨478, true, (12891/100000)⟩, ⟨456, true, (238923/1000000)⟩, ⟨179, true, (209693/1000000)⟩, ⟨69, true, (98589/1000000)⟩, ⟨68, true, (151717/1000000)⟩, ⟨679, true, (32201/200000)⟩, ⟨678, true, (6719/62500)⟩, ⟨135, false, (217481/250000)⟩, ⟨359, true, (170639/500000)⟩, ⟨57, true, (33771/100000)⟩, ⟨356, false, (76523/125000)⟩, ⟨137, true, (179943/1000000)⟩, ⟨168, true, (130739/1000000)⟩, ⟨15, true, (17739/125000)⟩, ⟨78, true, (17003/100000)⟩, ⟨38, true, (118179/1000000)⟩, ⟨59, true, (13539/100000)⟩, ⟨345, true, (32519/250000)⟩, ⟨389, true, (7559/25000)⟩, ⟨378, true, (2909/25000)⟩, ⟨568, false, (310531/500000)⟩, ⟨158, false, (203247423459/250000000000)⟩, ⟨289, false, (86404720577/100000000000)⟩, ⟨129, false, (4208578187/8000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨13, false, (32183567853/50000000000)⟩, ⟨35, false, (218441/250000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨29, false, (101402228963/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (514929863019/2000000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (21302865721/40000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 17, 20, 21, 23, 25, 27, 29, 33, 34, 36, 38, 41, 44, 45, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 54, [62, 24, 10], ⟨48, true, (19597/50000)⟩⟩, ⟨.polynomial 57, [61, 15, 23], ⟨18, true, (11733/31250)⟩⟩, ⟨.polynomial 58, [60, 15, 17], ⟨79, true, (176297/500000)⟩⟩, ⟨.polynomial 59, [12, 59, 54], ⟨235, true, (347689/1000000)⟩⟩, ⟨.polynomial 64, [50, 14, 20], ⟨468, true, (164707/500000)⟩⟩, ⟨.polynomial 65, [48, 17, 47], ⟨189, true, (395693/1000000)⟩⟩, ⟨.polynomial 85, [70, 11, 8, 31, 45], ⟨28, true, (30047/250000)⟩⟩, ⟨.polynomial 91, [10, 68, 9, 70, 43], ⟨26, true, (18623/200000)⟩⟩]
def state71 : List Endpoint := [⟨26, true, (18623/200000)⟩, ⟨28, true, (30047/250000)⟩, ⟨189, true, (395693/1000000)⟩, ⟨468, true, (164707/500000)⟩, ⟨235, true, (347689/1000000)⟩, ⟨79, true, (176297/500000)⟩, ⟨18, true, (11733/31250)⟩, ⟨48, true, (19597/50000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 79, [14, 66, 15, 69, 9], ⟨36, true, (16861/100000)⟩⟩, ⟨.polynomial 4, [72, 14, 8, 70, 45], ⟨68, true, (151721/1000000)⟩⟩, ⟨.polynomial 66, [71, 14, 36, 0, 45], ⟨69, true, (98591/1000000)⟩⟩, ⟨.polynomial 6, [17, 64, 36, 38, 51], ⟨358, true, (52357/500000)⟩⟩, ⟨.polynomial 80, [18, 60, 12, 0, 47], ⟨345, true, (130123/1000000)⟩⟩, ⟨.polynomial 7, [19, 57, 36, 31, 30], ⟨59, true, (27099/200000)⟩⟩, ⟨.polynomial 67, [33, 43, 38, 65, 51], ⟨578, true, (133343/1000000)⟩⟩, ⟨.polynomial 12, [34, 64, 12, 66, 52], ⟨579, true, (19417/125000)⟩⟩]
def state72 : List Endpoint := [⟨579, true, (19417/125000)⟩, ⟨578, true, (133343/1000000)⟩, ⟨59, true, (27099/200000)⟩, ⟨345, true, (130123/1000000)⟩, ⟨358, true, (52357/500000)⟩, ⟨69, true, (98591/1000000)⟩, ⟨68, true, (151721/1000000)⟩, ⟨36, true, (16861/100000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 15, [9, 44, 20, 73, 48], ⟨38, true, (7387/62500)⟩⟩, ⟨.polynomial 17, [0, 11, 15, 45, 51], ⟨138, true, (36613/200000)⟩⟩, ⟨.polynomial 68, [76, 6, 34, 24, 8, 69, 38], ⟨78, true, (85037/500000)⟩⟩, ⟨.polynomial 26, [80, 40, 77, 71, 38, 69, 57], ⟨567, true, (7587/50000)⟩⟩, ⟨.polynomial 88, [59, 11, 81], ⟨356, false, (306077/500000)⟩⟩, ⟨.polynomial 36, [83, 2, 31], ⟨48, true, (24499/62500)⟩⟩, ⟨.polynomial 37, [83, 80, 2], ⟨57, true, (16887/50000)⟩⟩, ⟨.polynomial 39, [81, 12, 38], ⟨79, true, (88149/250000)⟩⟩]
def state73 : List Endpoint := [⟨79, true, (88149/250000)⟩, ⟨57, true, (16887/50000)⟩, ⟨48, true, (24499/62500)⟩, ⟨356, false, (306077/500000)⟩, ⟨567, true, (7587/50000)⟩, ⟨78, true, (85037/500000)⟩, ⟨138, true, (36613/200000)⟩, ⟨38, true, (7387/62500)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 42, [75, 73, 8], ⟨359, true, (42667/125000)⟩⟩, ⟨.polynomial 74, [5, 10, 41], ⟨568, true, (392587/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [67, 80, 15, 18, 32, 22, 1], ⟨356, true, (208459/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [65, 77, 87, 18, 8, 56, 70], ⟨678, true, (107511/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [66, 78, 88, 19, 4, 77, 40], ⟨679, true, (6443/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [67, 79, 89, 20, 33, 57, 23], ⟨689, true, (385323/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [66, 41, 91, 93, 8, 35], ⟨68, true, (151727/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [32, 11, 89, 92, 95, 27, 40], ⟨236, true, (74193/500000)⟩⟩]
def state74 : List Endpoint := [⟨236, true, (74193/500000)⟩, ⟨68, true, (151727/1000000)⟩, ⟨689, true, (385323/1000000)⟩, ⟨679, true, (6443/40000)⟩, ⟨678, true, (107511/1000000)⟩, ⟨356, true, (208459/500000)⟩, ⟨568, true, (392587/1000000)⟩, ⟨359, true, (42667/125000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨236, true, (74193/500000)⟩, ⟨68, true, (151727/1000000)⟩, ⟨689, true, (385323/1000000)⟩, ⟨679, true, (6443/40000)⟩, ⟨678, true, (107511/1000000)⟩, ⟨356, true, (208459/500000)⟩, ⟨568, true, (392587/1000000)⟩, ⟨57, true, (16887/50000)⟩, ⟨356, false, (306077/500000)⟩, ⟨567, true, (7587/50000)⟩, ⟨78, true, (85037/500000)⟩, ⟨138, true, (36613/200000)⟩, ⟨38, true, (7387/62500)⟩, ⟨578, true, (133343/1000000)⟩, ⟨59, true, (27099/200000)⟩, ⟨345, true, (130123/1000000)⟩, ⟨36, true, (16861/100000)⟩, ⟨189, true, (395693/1000000)⟩, ⟨468, true, (164707/500000)⟩, ⟨45, true, (424923/1000000)⟩, ⟨89, true, (353677/500000)⟩, ⟨35, true, (373329/500000)⟩, ⟨367, true, (18351/125000)⟩, ⟨389, true, (7559/25000)⟩, ⟨568, false, (310531/500000)⟩, ⟨158, false, (203247423459/250000000000)⟩, ⟨129, false, (4208578187/8000000000)⟩, ⟨89, false, (87559/100000)⟩, ⟨58, false, (87559/100000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨35, false, (218441/250000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (514929863019/2000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 17, 18, 19, 23, 26, 27, 32, 36, 38, 40, 60, 62, 63, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [28, 6, 1, 48, 14, 20], ⟨69, true, (9861/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [29, 7, 2, 49, 47, 35, 18], ⟨169, true, (2503/20000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [29, 4, 1, 3, 21, 39, 38], ⟨456, true, (23907/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [29, 1, 45, 46, 47, 14, 26], ⟨368, true, (36483/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [12, 13, 26, 44, 45, 41, 22], ⟨478, true, (32229/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [30, 38, 18, 40, 10, 44, 1], ⟨367, true, (2294/15625)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [30, 10, 19, 15, 27, 22, 18], ⟨37, true, (237809/1000000)⟩⟩, ⟨.polynomial 47, [52, 1], ⟨35, true, (373333/500000)⟩⟩]
def state75 : List Endpoint := [⟨35, true, (373333/500000)⟩, ⟨37, true, (237809/1000000)⟩, ⟨367, true, (2294/15625)⟩, ⟨478, true, (32229/250000)⟩, ⟨368, true, (36483/250000)⟩, ⟨456, true, (23907/100000)⟩, ⟨169, true, (2503/20000)⟩, ⟨69, true, (9861/100000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 48, [53, 12], ⟨58, true, (707361/1000000)⟩⟩, ⟨.polynomial 49, [54, 13], ⟨89, true, (707361/1000000)⟩⟩, ⟨.polynomial 53, [41, 3, 50], ⟨57, false, (108591/200000)⟩⟩, ⟨.polynomial 54, [60, 21, 6], ⟨48, true, (39199/100000)⟩⟩, ⟨.polynomial 58, [57, 11, 15], ⟨79, true, (70537/200000)⟩⟩, ⟨.polynomial 60, [13, 56, 52], ⟨123, true, (167193/500000)⟩⟩, ⟨.polynomial 61, [57, 56, 12], ⟨129, true, (6223/20000)⟩⟩, ⟨.polynomial 79, [7, 60, 8, 63, 4], ⟨36, true, (1349/8000)⟩⟩]
def state76 : List Endpoint := [⟨36, true, (1349/8000)⟩, ⟨129, true, (6223/20000)⟩, ⟨123, true, (167193/500000)⟩, ⟨79, true, (70537/200000)⟩, ⟨48, true, (39199/100000)⟩, ⟨57, false, (108591/200000)⟩, ⟨89, true, (707361/1000000)⟩, ⟨58, true, (707361/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨36, true, (1349/8000)⟩, ⟨129, true, (6223/20000)⟩, ⟨123, true, (167193/500000)⟩, ⟨79, true, (70537/200000)⟩, ⟨48, true, (39199/100000)⟩, ⟨89, true, (707361/1000000)⟩, ⟨58, true, (707361/1000000)⟩, ⟨35, true, (373333/500000)⟩, ⟨478, true, (32229/250000)⟩, ⟨456, true, (23907/100000)⟩, ⟨678, true, (107511/1000000)⟩, ⟨57, true, (16887/50000)⟩, ⟨356, false, (306077/500000)⟩, ⟨38, true, (7387/62500)⟩, ⟨345, true, (130123/1000000)⟩, ⟨45, false, (673828048869/1000000000000)⟩, ⟨37, false, (206642472711/500000000000)⟩, ⟨34, false, (6327564159/7812500000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 6, 7, 8, 11, 13, 20, 23, 24, 28, 31, 45, 46, 48, 49, 50, 54, 55, 56, 57, 58, 59, 61, 63, 64, 65, 66] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 4, [30, 6, 4, 28, 15], ⟨68, true, (151729/1000000)⟩⟩, ⟨.polynomial 6, [8, 24, 14, 15, 18], ⟨358, true, (26181/250000)⟩⟩, ⟨.polynomial 12, [13, 22, 5, 24, 18], ⟨579, true, (155363/1000000)⟩⟩, ⟨.polynomial 68, [29, 1, 13, 10, 2, 25, 15], ⟨78, true, (34019/200000)⟩⟩, ⟨.polynomial 33, [4, 31, 25], ⟨13, true, (2837/8000)⟩⟩, ⟨.polynomial 36, [34, 1, 13], ⟨48, true, (392011/1000000)⟩⟩, ⟨.polynomial 42, [28, 26, 3], ⟨359, true, (341363/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [22, 16, 35, 37, 1, 13], ⟨68, true, (37933/250000)⟩⟩]
def state77 : List Endpoint := [⟨68, true, (37933/250000)⟩, ⟨359, true, (341363/1000000)⟩, ⟨48, true, (392011/1000000)⟩, ⟨13, true, (2837/8000)⟩, ⟨78, true, (34019/200000)⟩, ⟨579, true, (155363/1000000)⟩, ⟨358, true, (26181/250000)⟩, ⟨68, true, (151729/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-373333/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-2837/8000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-392011/1000000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-707361/1000000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-167193/500000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-6223/20000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-341363/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-37933/250000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-34019/200000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5]),(-1,[3])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]),(-1,[3])]
def factor19 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (373333/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((373333/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (2837/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((2837/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (392011/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((392011/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (707361/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((707361/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (167193/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((167193/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (6223/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((6223/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (341363/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((341363/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (37933/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((37933/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (34019/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((34019/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((12441/100000),(227591/500000)), ((126249/1000000),(485403/1000000)), ((640489/1000000),(873751/1000000)), ((516421/1000000),(861047/1000000)), ((516421/1000000),(873751/1000000)), ((620309/1000000),(861047/1000000)), ((144489/1000000),(421169/1000000)), ((138071/500000),(306111/500000)), ((62177/125000),(780751/1000000)), ((58901/200000),(972471/2000000)), ((807867/1000000),1), ((12441/100000),(90617/250000)), ((204489/1000000),(133097/250000)), ((831771/1000000),1)]

def box0 : Box := [((12441/100000),(28451/62500)), ((31559/250000),(485429/1000000)), ((640167/1000000),(218441/250000)), ((516421/1000000),(34443/40000)), ((515671/1000000),(218441/250000)), ((620309/1000000),(34443/40000)), ((72239/500000),(210687/500000)), ((8617/31250),(30613/50000)), ((496001/1000000),(195191/250000)), ((146909/500000),(972471/2000000)), ((807867/1000000),1), ((12441/100000),(90623/250000)), ((204473/1000000),(532401/1000000)), ((831771/1000000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(640167/1000000)⟩, ⟨1,0,false,(28451/62500)⟩, ⟨2,3,true,(516421/1000000)⟩, ⟨3,10,true,(807867/1000000)⟩, ⟨3,13,true,(831771/1000000)⟩, ⟨4,1,false,(485429/1000000)⟩, ⟨5,12,true,(204473/1000000)⟩, ⟨6,12,false,(532401/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((12441/100000),(28451/62500)), ((31559/250000),(485429/1000000)), ((640167/1000000),(218441/250000)), ((516421/1000000),(861047/1000000)), ((515671/1000000),(218441/250000)), ((620309/1000000),(861047/1000000)), ((72239/500000),(421187/1000000)), ((138071/500000),(153059/250000)), ((497279/1000000),(195191/250000)), ((58901/200000),(972471/2000000)), ((807867/1000000),1), ((12441/100000),(90617/250000)), ((204473/1000000),(532401/1000000)), ((831771/1000000),1)]
def cutGroup1 : List Cut := [⟨7,5,false,(861047/1000000)⟩, ⟨8,7,false,(153059/250000)⟩, ⟨9,7,true,(138071/500000)⟩, ⟨10,9,true,(58901/200000)⟩, ⟨11,6,false,(421187/1000000)⟩, ⟨12,8,true,(497279/1000000)⟩, ⟨13,11,false,(90617/250000)⟩, ⟨14,3,false,(861047/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((12441/100000),(227591/500000)), ((126249/1000000),(485403/1000000)), ((25619/40000),(873751/1000000)), ((516421/1000000),(861047/1000000)), ((516421/1000000),(873751/1000000)), ((620309/1000000),(861047/1000000)), ((72239/500000),(421187/1000000)), ((138071/500000),(153059/250000)), ((497279/1000000),(195191/250000)), ((58901/200000),(972471/2000000)), ((807867/1000000),1), ((12441/100000),(90617/250000)), ((204489/1000000),(532401/1000000)), ((831771/1000000),1)]
def cutGroup2 : List Cut := [⟨15,2,false,(873751/1000000)⟩, ⟨16,4,false,(873751/1000000)⟩, ⟨17,1,true,(126249/1000000)⟩, ⟨18,4,true,(516421/1000000)⟩, ⟨0,2,true,(25619/40000)⟩, ⟨1,0,false,(227591/500000)⟩, ⟨4,1,false,(485403/1000000)⟩, ⟨5,12,true,(204489/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨6,12,false,(133097/250000)⟩, ⟨19,6,true,(144489/1000000)⟩, ⟨11,6,false,(421169/1000000)⟩, ⟨20,8,false,(780751/1000000)⟩, ⟨12,8,true,(62177/125000)⟩, ⟨0,2,true,(640489/1000000)⟩, ⟨8,7,false,(306111/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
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
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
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
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  exact coordinate_bounds p hbox hs hstate77


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨9,(972471/2000000),true⟩)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmpppmmppmp.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS
  exact Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRmpppmmppmpl
