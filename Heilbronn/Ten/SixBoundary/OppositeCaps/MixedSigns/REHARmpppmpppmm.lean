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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRmpppmpppm

/-! The scalar contradiction of the HA/RE route Rmpppmpppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmpppmm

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

namespace Stage0

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-10909327065417/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((89660747/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((1294409423239/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-81869262119/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((1303676/39375625))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-7174687096247/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-65956227423/1568750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-2313657877/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-3941751799/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-779394300277/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((392692618631/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-70784470539/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((570273027905621/7875125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb17 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (2,7,8) false) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((164475971871539/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((41467976077429/62750000000000))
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

def seeds : List Endpoint := [⟨589, false, (21561976353/31500500000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨139, false, (153264018811341/251000000000000)⟩, ⟨138, false, (77584627185781/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25953938553/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨39, false, (51520328839/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51829950391/63001000000)⟩, ⟨12, false, (90890289/251000000)⟩, ⟨25, false, (164475971871539/251000000000000)⟩, ⟨24, false, (163233181871539/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (779394300277/6275000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (166663967/1575025000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (46472144497607/125500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (21561976353/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((21561976353/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (51829950391/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51829950391/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (21691436631/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((21691436631/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,8) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 4 6 8 true
              [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (153264018811341/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((153264018811341/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (77584627185781/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((77584627185781/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (51459590353/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((51459590353/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (25953938553/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((25953938553/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,6) true (26066985710673/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((26066985710673/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (41467976077429/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((41467976077429/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (51520328839/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51520328839/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (51829950391/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51829950391/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (90890289/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((90890289/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (164475971871539/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((164475971871539/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (163233181871539/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((163233181871539/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (779394300277/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-779394300277/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (166663967/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-166663967/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (135459237/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-135459237/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (133983699/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-133983699/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (46472144497607/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-46472144497607/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(1,[246, 479]), (-1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 5 7 8 9
def clause : Clause := [[(-1,[578, 49]), (-1,[789, 45]), (-1,[589, 47]), (1,[579, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 3 5 7 8 9
def clause : Clause := [[(-1,[578, 239]), (-1,[789, 235]), (1,[589, 237]), (-1,[579, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 0 7 8 9
def clause : Clause := [[(1,[78, 359]), (-1,[789, 35]), (-1,[89, 357]), (-1,[79, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 6 5 7 8 9
def clause : Clause := [[(-1,[578, 469]), (-1,[789, 456]), (-1,[589, 467]), (1,[579, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(-1,[234, 789]), (1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 8 9 0 2 4 7
def clause : Clause := [[(-1,[24, 789]), (-1,[247, 89]), (-1,[47, 289]), (1,[27, 489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 8 9 0 3 5 7
def clause : Clause := [[(-1,[35, 789]), (-1,[357, 89]), (-1,[57, 389]), (1,[37, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (6,3,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (1,[78, 579]), (-1,[79, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 7 9 2 3 4 8
def clause : Clause := [[(-1,[234, 789]), (-1,[348, 279]), (1,[248, 379]), (-1,[238, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 8 9 2 4 6 7
def clause : Clause := [[(-1,[246, 789]), (-1,[467, 289]), (1,[267, 489]), (-1,[247, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (1,[246, 147]), (-1,[247, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨8,0,3,7,9⟩
def clause : Clause := [[(-1,[38, 789]), (1,[78, 389]), (-1,[89, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 1 6 0 3 5 9
def clause : Clause := [[(-1,[35, 169]), (-1,[359, 16]), (-1,[59, 136]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨3,0,1,7,8⟩
def clause : Clause := [[(-1,[13, 378]), (1,[37, 138]), (-1,[38, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(-1,[246, 689]), (1,[268, 469]), (-1,[269, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(1,[236, 469]), (-1,[246, 369]), (-1,[269, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨3,0,7,8,9⟩
def clause : Clause := [[(1,[37, 389]), (-1,[38, 379]), (-1,[39, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C1.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C1.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,3,8,7,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C65.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C66.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    signed_clause hs C117.terms (by
      have h := p.upper_area.2
      norm_num [C117.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [27, 79], ⟨367, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [12, 44], ⟨679, false, (55329/200000)⟩⟩, ⟨.polynomial 2, [90, 87, 49], ⟨45, true, (36477/125000)⟩⟩, ⟨.polynomial 3, [91, 81, 44], ⟨49, true, (155103/500000)⟩⟩, ⟨.polynomial 4, [18, 74, 68], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 5, [102, 88, 100, 94, 32], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [98, 91, 97, 94, 30], ⟨36, true, (149777/1000000)⟩⟩, ⟨.polynomial 7, [98, 87, 97, 89, 32], ⟨15, true, (110653/1000000)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (110653/1000000)⟩, ⟨36, true, (149777/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨146, false, (100899/200000)⟩, ⟨49, true, (155103/500000)⟩, ⟨45, true, (36477/125000)⟩, ⟨679, false, (55329/200000)⟩, ⟨367, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [96, 91, 94, 93, 32], ⟨68, true, (136929/1000000)⟩⟩, ⟨.polynomial 9, [80, 70, 79, 72, 20], ⟨126, true, (103239/1000000)⟩⟩, ⟨.polynomial 10, [107, 61, 101, 83, 27], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 11, [102, 66, 0, 70, 39], ⟨358, true, (18609/200000)⟩⟩, ⟨.polynomial 12, [86, 67, 85, 70, 17], ⟨234, true, (61137/500000)⟩⟩, ⟨.polynomial 12, [87, 68, 86, 71, 31], ⟨138, true, (28633/250000)⟩⟩, ⟨.polynomial 13, [83, 55, 82, 57, 27], ⟨479, true, (7327/50000)⟩⟩, ⟨.polynomial 14, [99, 3, 98, 67, 42], ⟨578, true, (51627/500000)⟩⟩]
def state1 : List Endpoint := [⟨578, true, (51627/500000)⟩, ⟨479, true, (7327/50000)⟩, ⟨138, true, (28633/250000)⟩, ⟨234, true, (61137/500000)⟩, ⟨358, true, (18609/200000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (103239/1000000)⟩, ⟨68, true, (136929/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [8, 54, 99, 55, 17], ⟨59, true, (115979/1000000)⟩⟩, ⟨.polynomial 16, [111, 61, 97, 88, 40], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 17, [108, 57, 98, 72, 22], ⟨15, true, (124689/1000000)⟩⟩, ⟨.polynomial 18, [77, 55, 69, 63, 14], ⟨139, true, (23109/200000)⟩⟩, ⟨.polynomial 19, [9, 66, 103, 75, 42], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 20, [89, 60, 3, 66, 31], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 21, [96, 110, 72, 118, 12, 114, 45], ⟨236, true, (119687/1000000)⟩⟩, ⟨.polynomial 22, [7, 19, 55, 20, 61, 110, 45], ⟨579, true, (113037/1000000)⟩⟩]
def state2 : List Endpoint := [⟨579, true, (113037/1000000)⟩, ⟨236, true, (119687/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨139, true, (23109/200000)⟩, ⟨15, true, (124689/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨59, true, (115979/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [59, 115, 73, 5, 10, 108, 44], ⟨137, true, (123323/1000000)⟩⟩, ⟨.polynomial 24, [9, 97, 57, 100, 1, 98, 25], ⟨237, true, (1907/20000)⟩⟩, ⟨.polynomial 25, [76, 94, 62, 13, 6, 96, 40], ⟨369, true, (123389/1000000)⟩⟩, ⟨.polynomial 26, [85, 88, 77, 95, 84, 9, 42], ⟨146, true, (187657/1000000)⟩⟩, ⟨.polynomial 26, [86, 89, 78, 96, 85, 10, 23], ⟨239, true, (28009/100000)⟩⟩, ⟨.polynomial 27, [83, 90, 79, 94, 82, 11, 44], ⟨156, true, (17141/125000)⟩⟩, ⟨.polynomial 28, [62, 121, 106, 82, 107, 9, 36], ⟨78, true, (7819/50000)⟩⟩, ⟨.polynomial 29, [28, 81, 116, 89, 119, 85, 57], ⟨456, true, (38477/200000)⟩⟩]
def state3 : List Endpoint := [⟨456, true, (38477/200000)⟩, ⟨78, true, (7819/50000)⟩, ⟨156, true, (17141/125000)⟩, ⟨239, true, (28009/100000)⟩, ⟨146, true, (187657/1000000)⟩, ⟨369, true, (123389/1000000)⟩, ⟨237, true, (1907/20000)⟩, ⟨137, true, (123323/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [117, 7, 111, 86, 116, 82, 58], ⟨567, true, (66369/500000)⟩⟩, ⟨.polynomial 31, [103, 13, 94, 91, 101, 83, 49], ⟨469, true, (44371/200000)⟩⟩, ⟨.polynomial 32, [101, 14, 95, 88, 99, 84, 50], ⟨569, true, (65821/500000)⟩⟩, ⟨.polynomial 33, [19, 1, 67, 3, 73, 78, 38], ⟨579, true, (7071/62500)⟩⟩, ⟨.polynomial 34, [15, 117, 119, 86, 25, 6, 63], ⟨168, true, (99211/1000000)⟩⟩, ⟨.polynomial 35, [128, 70, 16, 116, 26, 4, 57], ⟨367, true, (3949/40000)⟩⟩, ⟨.polynomial 36, [16, 100, 20, 81, 106, 75, 52], ⟨679, true, (47159/500000)⟩⟩, ⟨.polynomial 37, [18, 117, 122, 12, 28, 4, 66], ⟨689, true, (24533/200000)⟩⟩]
def state4 : List Endpoint := [⟨689, true, (24533/200000)⟩, ⟨679, true, (47159/500000)⟩, ⟨367, true, (3949/40000)⟩, ⟨168, true, (99211/1000000)⟩, ⟨579, true, (7071/62500)⟩, ⟨569, true, (65821/500000)⟩, ⟨469, true, (44371/200000)⟩, ⟨567, true, (66369/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨689, true, (24533/200000)⟩, ⟨679, true, (47159/500000)⟩, ⟨367, true, (3949/40000)⟩, ⟨168, true, (99211/1000000)⟩, ⟨579, true, (7071/62500)⟩, ⟨569, true, (65821/500000)⟩, ⟨567, true, (66369/500000)⟩, ⟨456, true, (38477/200000)⟩, ⟨78, true, (7819/50000)⟩, ⟨239, true, (28009/100000)⟩, ⟨146, true, (187657/1000000)⟩, ⟨369, true, (123389/1000000)⟩, ⟨237, true, (1907/20000)⟩, ⟨236, true, (119687/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨139, true, (23109/200000)⟩, ⟨129, true, (243/2500)⟩, ⟨59, true, (115979/1000000)⟩, ⟨578, true, (51627/500000)⟩, ⟨479, true, (7327/50000)⟩, ⟨138, true, (28633/250000)⟩, ⟨234, true, (61137/500000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (103239/1000000)⟩, ⟨68, true, (136929/1000000)⟩, ⟨36, true, (149777/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨679, false, (55329/200000)⟩, ⟨367, false, (55329/200000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25953938553/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨39, false, (51520328839/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51829950391/63001000000)⟩, ⟨12, false, (90890289/251000000)⟩, ⟨25, false, (164475971871539/251000000000000)⟩, ⟨24, false, (163233181871539/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 38, 39, 40, 41, 42, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 77, 79, 80, 82, 83, 85, 86, 88, 89, 90, 92, 94, 95, 96, 98, 99, 100, 101, 102, 106, 107, 108, 109, 110, 111, 113, 116, 117, 118, 119, 120, 121, 123, 124, 125, 127, 128, 131, 133, 134, 135, 136, 137] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [22, 60, 83, 70, 9, 64, 35], ⟨278, true, (124829/1000000)⟩⟩, ⟨.polynomial 39, [87, 61, 15, 0, 18, 65, 40], ⟨178, true, (48933/500000)⟩⟩, ⟨.polynomial 40, [101, 62, 17, 91, 25, 6, 50], ⟨379, true, (14661/125000)⟩⟩, ⟨.polynomial 41, [106, 63, 87, 91, 100, 81, 35], ⟨27, true, (113041/1000000)⟩⟩, ⟨.polynomial 42, [103, 64, 76, 92, 99, 73, 34], ⟨37, true, (21263/125000)⟩⟩, ⟨.polynomial 43, [1, 102, 89], ⟨24, true, (299041/1000000)⟩⟩, ⟨.polynomial 44, [32, 99, 77], ⟨13, true, (335777/1000000)⟩⟩, ⟨.polynomial 45, [33, 97, 18], ⟨39, true, (183083/500000)⟩⟩]
def state5 : List Endpoint := [⟨39, true, (183083/500000)⟩, ⟨13, true, (335777/1000000)⟩, ⟨24, true, (299041/1000000)⟩, ⟨37, true, (21263/125000)⟩, ⟨27, true, (113041/1000000)⟩, ⟨379, true, (14661/125000)⟩, ⟨178, true, (48933/500000)⟩, ⟨278, true, (124829/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [106, 104, 15], ⟨45, true, (75677/200000)⟩⟩, ⟨.polynomial 47, [107, 102, 19], ⟨14, true, (373657/1000000)⟩⟩, ⟨.polynomial 48, [107, 18, 74], ⟨48, true, (17119/50000)⟩⟩, ⟨.polynomial 49, [107, 102, 17], ⟨57, true, (159369/500000)⟩⟩, ⟨.polynomial 50, [37, 102, 12], ⟨89, true, (176297/500000)⟩⟩, ⟨.polynomial 51, [25, 94, 85], ⟨235, true, (5627/20000)⟩⟩, ⟨.polynomial 52, [27, 38, 85], ⟨123, true, (157963/500000)⟩⟩, ⟨.polynomial 53, [28, 94, 26], ⟨239, true, (84019/250000)⟩⟩]
def state6 : List Endpoint := [⟨239, true, (84019/250000)⟩, ⟨123, true, (157963/500000)⟩, ⟨235, true, (5627/20000)⟩, ⟨89, true, (176297/500000)⟩, ⟨57, true, (159369/500000)⟩, ⟨48, true, (17119/50000)⟩, ⟨14, true, (373657/1000000)⟩, ⟨45, true, (75677/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [98, 95, 21], ⟨259, true, (158821/500000)⟩⟩, ⟨.polynomial 55, [98, 16, 36], ⟨258, true, (321083/1000000)⟩⟩, ⟨.polynomial 56, [42, 98, 80], ⟨127, true, (289239/1000000)⟩⟩, ⟨.polynomial 57, [99, 98, 20], ⟨279, true, (140159/500000)⟩⟩, ⟨.polynomial 58, [95, 17, 40], ⟨349, true, (89207/250000)⟩⟩, ⟨.polynomial 59, [93, 23, 27], ⟨356, true, (324463/1000000)⟩⟩, ⟨.polynomial 60, [94, 19, 26], ⟨359, true, (10107/31250)⟩⟩, ⟨.polynomial 61, [87, 43, 83], ⟨489, true, (16627/50000)⟩⟩]
def state7 : List Endpoint := [⟨489, true, (16627/50000)⟩, ⟨359, true, (10107/31250)⟩, ⟨356, true, (324463/1000000)⟩, ⟨349, true, (89207/250000)⟩, ⟨279, true, (140159/500000)⟩, ⟨127, true, (289239/1000000)⟩, ⟨258, true, (321083/1000000)⟩, ⟨259, true, (158821/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 62, [14, 76], ⟨15, true, (132279/1000000)⟩⟩, ⟨.polynomial 63, [90, 66], ⟨248, true, (68691/500000)⟩⟩, ⟨.polynomial 64, [55, 54], ⟨369, false, (379187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,5, false⟩, [86, 111, 124, 23, 85, 79], ⟨57, false, (282773/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,1, false⟩, [87, 112, 125, 24, 85, 79], ⟨17, false, (589411/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [88, 113, 126, 25, 52, 116, 103], ⟨378, true, (117/1250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [89, 114, 127, 26, 20, 116], ⟨147, true, (152679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 9, 127, 57, 123, 47, 94], ⟨169, true, (2981/31250)⟩⟩]
def state8 : List Endpoint := [⟨169, true, (2981/31250)⟩, ⟨147, true, (152679/1000000)⟩, ⟨378, true, (117/1250)⟩, ⟨17, false, (589411/1000000)⟩, ⟨57, false, (282773/500000)⟩, ⟨369, false, (379187/1000000)⟩, ⟨248, true, (68691/500000)⟩, ⟨15, true, (132279/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [87, 104, 20, 27, 55, 80], ⟨78, false, (42941/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [88, 105, 21, 28, 25, 67], ⟨379, false, (11263/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [89, 106, 22, 29, 9, 107], ⟨157, true, (210289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [90, 107, 23, 30, 129, 50], ⟨578, true, (27293/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [91, 108, 24, 31, 128, 52, 99], ⟨179, true, (50599/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [91, 108, 130, 63, 45, 7, 35], ⟨678, true, (51707/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [92, 109, 131, 64, 25, 107, 99], ⟨689, true, (129579/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [91, 46, 135, 137, 28, 133], ⟨68, true, (18231/125000)⟩⟩]
def state9 : List Endpoint := [⟨68, true, (18231/125000)⟩, ⟨689, true, (129579/1000000)⟩, ⟨678, true, (51707/500000)⟩, ⟨179, true, (50599/500000)⟩, ⟨578, true, (27293/250000)⟩, ⟨157, true, (210289/1000000)⟩, ⟨379, false, (11263/31250)⟩, ⟨78, false, (42941/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨68, true, (18231/125000)⟩, ⟨689, true, (129579/1000000)⟩, ⟨678, true, (51707/500000)⟩, ⟨179, true, (50599/500000)⟩, ⟨578, true, (27293/250000)⟩, ⟨157, true, (210289/1000000)⟩, ⟨379, false, (11263/31250)⟩, ⟨78, false, (42941/100000)⟩, ⟨169, true, (2981/31250)⟩, ⟨147, true, (152679/1000000)⟩, ⟨17, false, (589411/1000000)⟩, ⟨57, false, (282773/500000)⟩, ⟨369, false, (379187/1000000)⟩, ⟨248, true, (68691/500000)⟩, ⟨489, true, (16627/50000)⟩, ⟨359, true, (10107/31250)⟩, ⟨356, true, (324463/1000000)⟩, ⟨349, true, (89207/250000)⟩, ⟨279, true, (140159/500000)⟩, ⟨127, true, (289239/1000000)⟩, ⟨258, true, (321083/1000000)⟩, ⟨259, true, (158821/500000)⟩, ⟨239, true, (84019/250000)⟩, ⟨123, true, (157963/500000)⟩, ⟨235, true, (5627/20000)⟩, ⟨57, true, (159369/500000)⟩, ⟨45, true, (75677/200000)⟩, ⟨39, true, (183083/500000)⟩, ⟨13, true, (335777/1000000)⟩, ⟨24, true, (299041/1000000)⟩, ⟨379, true, (14661/125000)⟩, ⟨178, true, (48933/500000)⟩, ⟨278, true, (124829/1000000)⟩, ⟨168, true, (99211/1000000)⟩, ⟨567, true, (66369/500000)⟩, ⟨78, true, (7819/50000)⟩, ⟨146, true, (187657/1000000)⟩, ⟨369, true, (123389/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨139, true, (23109/200000)⟩, ⟨129, true, (243/2500)⟩, ⟨59, true, (115979/1000000)⟩, ⟨138, true, (28633/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (103239/1000000)⟩, ⟨36, true, (149777/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25953938553/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨39, false, (51520328839/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51829950391/63001000000)⟩, ⟨24, false, (163233181871539/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 31, 32, 33, 34, 37, 38, 39, 43, 46, 48, 50, 51, 54, 55, 56, 57, 58, 61, 63, 64, 66, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 99, 100, 103, 106, 107, 108, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 130, 131, 132, 133, 136, 137, 138, 139, 140, 141, 142, 144] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [11, 34, 98, 101, 47, 20, 32], ⟨268, true, (35653/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [66, 34, 1, 101, 109, 24, 97], ⟨236, true, (136179/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [64, 83, 47, 0, 94, 19, 40], ⟨469, true, (3473/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [65, 84, 48, 1, 24, 18, 80], ⟨569, true, (80349/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [66, 85, 49, 2, 22, 34, 7], ⟨679, true, (64477/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [66, 42, 93, 3, 111, 33, 104], ⟨16, true, (15373/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 42, 51, 100, 102, 90, 49], ⟨368, true, (99853/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [67, 16, 26, 100, 103, 91, 50], ⟨378, true, (23821/250000)⟩⟩]
def state10 : List Endpoint := [⟨378, true, (23821/250000)⟩, ⟨368, true, (99853/1000000)⟩, ⟨16, true, (15373/125000)⟩, ⟨679, true, (64477/500000)⟩, ⟨569, true, (80349/500000)⟩, ⟨469, true, (3473/15625)⟩, ⟨236, true, (136179/1000000)⟩, ⟨268, true, (35653/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [67, 86, 97, 101, 100, 5], ⟨479, true, (20513/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [68, 87, 98, 102, 30, 88, 5], ⟨579, true, (72679/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [67, 7, 98, 104, 105, 51], ⟨126, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [63, 1, 41, 93, 95, 91, 25], ⟨478, true, (24517/200000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [63, 14, 0, 90, 41, 117, 59], ⟨27, true, (13073/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [63, 89, 4, 1, 49, 46, 21], ⟨167, true, (108763/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [62, 90, 4, 18, 118, 58, 41], ⟨37, true, (221183/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [63, 91, 5, 19, 39, 111, 37], ⟨237, true, (157359/1000000)⟩⟩]
def state11 : List Endpoint := [⟨237, true, (157359/1000000)⟩, ⟨37, true, (221183/1000000)⟩, ⟨167, true, (108763/1000000)⟩, ⟨27, true, (13073/100000)⟩, ⟨478, true, (24517/200000)⟩, ⟨126, true, (1634/15625)⟩, ⟨579, true, (72679/500000)⟩, ⟨479, true, (20513/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [64, 92, 6, 20, 99, 59, 56], ⟨137, true, (21557/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [65, 93, 7, 21, 33, 10, 54], ⟨367, true, (134123/1000000)⟩⟩, ⟨.polynomial 0, [116, 0], ⟨35, true, (733973/1000000)⟩⟩, ⟨.polynomial 65, [117, 21], ⟨58, true, (21977/31250)⟩⟩, ⟨.polynomial 66, [98, 6], ⟨124, true, (708613/1000000)⟩⟩, ⟨.polynomial 1, [99, 16], ⟨249, true, (182201/250000)⟩⟩, ⟨.polynomial 67, [9, 124, 115], ⟨24, true, (31673/100000)⟩⟩, ⟨.polynomial 68, [8, 125, 108], ⟨34, true, (407183/1000000)⟩⟩]
def state12 : List Endpoint := [⟨34, true, (407183/1000000)⟩, ⟨24, true, (31673/100000)⟩, ⟨249, true, (182201/250000)⟩, ⟨124, true, (708613/1000000)⟩, ⟨58, true, (21977/31250)⟩, ⟨35, true, (733973/1000000)⟩, ⟨367, true, (134123/1000000)⟩, ⟨137, true, (21557/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨34, true, (407183/1000000)⟩, ⟨24, true, (31673/100000)⟩, ⟨249, true, (182201/250000)⟩, ⟨124, true, (708613/1000000)⟩, ⟨58, true, (21977/31250)⟩, ⟨35, true, (733973/1000000)⟩, ⟨367, true, (134123/1000000)⟩, ⟨137, true, (21557/125000)⟩, ⟨237, true, (157359/1000000)⟩, ⟨37, true, (221183/1000000)⟩, ⟨167, true, (108763/1000000)⟩, ⟨478, true, (24517/200000)⟩, ⟨126, true, (1634/15625)⟩, ⟨579, true, (72679/500000)⟩, ⟨479, true, (20513/125000)⟩, ⟨378, true, (23821/250000)⟩, ⟨16, true, (15373/125000)⟩, ⟨679, true, (64477/500000)⟩, ⟨569, true, (80349/500000)⟩, ⟨469, true, (3473/15625)⟩, ⟨236, true, (136179/1000000)⟩, ⟨268, true, (35653/250000)⟩, ⟨68, true, (18231/125000)⟩, ⟨689, true, (129579/1000000)⟩, ⟨678, true, (51707/500000)⟩, ⟨578, true, (27293/250000)⟩, ⟨157, true, (210289/1000000)⟩, ⟨379, false, (11263/31250)⟩, ⟨78, false, (42941/100000)⟩, ⟨169, true, (2981/31250)⟩, ⟨17, false, (589411/1000000)⟩, ⟨369, false, (379187/1000000)⟩, ⟨248, true, (68691/500000)⟩, ⟨57, true, (159369/500000)⟩, ⟨45, true, (75677/200000)⟩, ⟨178, true, (48933/500000)⟩, ⟨168, true, (99211/1000000)⟩, ⟨567, true, (66369/500000)⟩, ⟨78, true, (7819/50000)⟩, ⟨146, true, (187657/1000000)⟩, ⟨369, true, (123389/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨59, true, (115979/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (149777/1000000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25953938553/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨39, false, (51520328839/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51829950391/63001000000)⟩, ⟨24, false, (163233181871539/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 34, 36, 37, 49, 50, 55, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 120, 121, 122, 123, 125, 126, 127, 130, 131, 132] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [70, 9, 79], ⟨57, false, (70289/125000)⟩⟩, ⟨.polynomial 70, [47, 17, 79], ⟨13, true, (365761/1000000)⟩⟩, ⟨.polynomial 71, [99, 18, 41], ⟨14, true, (403641/1000000)⟩⟩, ⟨.polynomial 72, [99, 41, 14], ⟨48, true, (74393/200000)⟩⟩, ⟨.polynomial 73, [20, 97, 14], ⟨17, true, (324747/1000000)⟩⟩, ⟨.polynomial 74, [21, 27, 41], ⟨18, true, (368043/1000000)⟩⟩, ⟨.polynomial 75, [99, 98, 23], ⟨79, true, (157477/500000)⟩⟩, ⟨.polynomial 76, [29, 99, 30], ⟨89, true, (368427/1000000)⟩⟩]
def state13 : List Endpoint := [⟨89, true, (368427/1000000)⟩, ⟨79, true, (157477/500000)⟩, ⟨18, true, (368043/1000000)⟩, ⟨17, true, (324747/1000000)⟩, ⟨48, true, (74393/200000)⟩, ⟨14, true, (403641/1000000)⟩, ⟨13, true, (365761/1000000)⟩, ⟨57, false, (70289/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 77, [16, 95, 87], ⟨235, true, (343359/1000000)⟩⟩, ⟨.polynomial 78, [29, 21, 87], ⟨123, true, (66751/200000)⟩⟩, ⟨.polynomial 79, [30, 95, 50], ⟨239, true, (44071/125000)⟩⟩, ⟨.polynomial 80, [99, 96, 29], ⟨259, true, (173349/500000)⟩⟩, ⟨.polynomial 81, [98, 97, 29], ⟨279, true, (157477/500000)⟩⟩, ⟨.polynomial 82, [34, 98, 36], ⟨289, true, (365191/1000000)⟩⟩, ⟨.polynomial 83, [96, 20, 89], ⟨346, true, (320123/1000000)⟩⟩, ⟨.polynomial 84, [94, 21, 52], ⟨356, true, (359861/1000000)⟩⟩]
def state14 : List Endpoint := [⟨356, true, (359861/1000000)⟩, ⟨346, true, (320123/1000000)⟩, ⟨289, true, (365191/1000000)⟩, ⟨279, true, (157477/500000)⟩, ⟨259, true, (173349/500000)⟩, ⟨239, true, (44071/125000)⟩, ⟨123, true, (66751/200000)⟩, ⟨235, true, (343359/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 85, [91, 27, 40], ⟨468, true, (318999/1000000)⟩⟩, ⟨.polynomial 86, [28, 31, 90], ⟨489, true, (379689/1000000)⟩⟩, ⟨.polynomial 87, [44, 43, 53], ⟨158, true, (417327/1000000)⟩⟩, ⟨.polynomial 88, [44, 32, 92], ⟨589, true, (34753/100000)⟩⟩, ⟨.polynomial 5, [120, 24, 119, 65, 90], ⟨28, true, (105559/1000000)⟩⟩, ⟨.polynomial 6, [21, 116, 26, 118, 88], ⟨36, true, (160593/1000000)⟩⟩, ⟨.polynomial 7, [27, 116, 20, 66, 90], ⟨15, true, (135343/1000000)⟩⟩, ⟨.polynomial 8, [120, 27, 19, 118, 90], ⟨68, true, (30263/200000)⟩⟩]
def state15 : List Endpoint := [⟨68, true, (30263/200000)⟩, ⟨15, true, (135343/1000000)⟩, ⟨36, true, (160593/1000000)⟩, ⟨28, true, (105559/1000000)⟩, ⟨589, true, (34753/100000)⟩, ⟨158, true, (417327/1000000)⟩, ⟨489, true, (379689/1000000)⟩, ⟨468, true, (318999/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 89, [25, 67, 122, 26, 82], ⟨29, true, (112453/1000000)⟩⟩, ⟨.polynomial 90, [15, 57, 116, 28, 78], ⟨234, true, (27127/200000)⟩⟩, ⟨.polynomial 9, [29, 111, 116, 69, 81], ⟨126, true, (106127/1000000)⟩⟩, ⟨.polynomial 10, [127, 69, 32, 118, 88], ⟨38, true, (321/3125)⟩⟩, ⟨.polynomial 11, [33, 109, 0, 112, 99], ⟨358, true, (12299/125000)⟩⟩, ⟨.polynomial 12, [19, 110, 120, 112, 91], ⟨138, true, (15281/125000)⟩⟩, ⟨.polynomial 13, [119, 49, 32, 105, 87], ⟨479, true, (170337/1000000)⟩⟩, ⟨.polynomial 14, [64, 2, 35, 110, 101], ⟨578, true, (110399/1000000)⟩⟩]
def state16 : List Endpoint := [⟨578, true, (110399/1000000)⟩, ⟨479, true, (170337/1000000)⟩, ⟨138, true, (15281/125000)⟩, ⟨358, true, (12299/125000)⟩, ⟨38, true, (321/3125)⟩, ⟨126, true, (106127/1000000)⟩, ⟨234, true, (27127/200000)⟩, ⟨29, true, (112453/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 15, [9, 12, 36, 106, 80], ⟨59, true, (136673/1000000)⟩⟩, ⟨.polynomial 16, [131, 74, 127, 36, 99], ⟨129, true, (24897/250000)⟩⟩, ⟨.polynomial 17, [32, 108, 128, 114, 98], ⟨139, true, (63793/500000)⟩⟩, ⟨.polynomial 91, [29, 109, 129, 16, 99], ⟨189, true, (110667/1000000)⟩⟩, ⟨.polynomial 92, [69, 109, 29, 4, 64], ⟨579, true, (37501/250000)⟩⟩, ⟨.polynomial 19, [9, 114, 41, 118, 102], ⟨358, true, (19909/200000)⟩⟩, ⟨.polynomial 93, [129, 20, 24, 119, 94], ⟨389, true, (52481/500000)⟩⟩, ⟨.polynomial 20, [41, 113, 5, 115, 93], ⟨149, true, (12789/125000)⟩⟩]
def state17 : List Endpoint := [⟨149, true, (12789/125000)⟩, ⟨389, true, (52481/500000)⟩, ⟨358, true, (19909/200000)⟩, ⟨579, true, (37501/250000)⟩, ⟨189, true, (110667/1000000)⟩, ⟨139, true, (63793/500000)⟩, ⟨129, true, (24897/250000)⟩, ⟨59, true, (136673/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨149, true, (12789/125000)⟩, ⟨389, true, (52481/500000)⟩, ⟨358, true, (19909/200000)⟩, ⟨579, true, (37501/250000)⟩, ⟨189, true, (110667/1000000)⟩, ⟨139, true, (63793/500000)⟩, ⟨129, true, (24897/250000)⟩, ⟨59, true, (136673/1000000)⟩, ⟨578, true, (110399/1000000)⟩, ⟨479, true, (170337/1000000)⟩, ⟨138, true, (15281/125000)⟩, ⟨38, true, (321/3125)⟩, ⟨126, true, (106127/1000000)⟩, ⟨234, true, (27127/200000)⟩, ⟨29, true, (112453/1000000)⟩, ⟨68, true, (30263/200000)⟩, ⟨36, true, (160593/1000000)⟩, ⟨28, true, (105559/1000000)⟩, ⟨468, true, (318999/1000000)⟩, ⟨356, true, (359861/1000000)⟩, ⟨346, true, (320123/1000000)⟩, ⟨289, true, (365191/1000000)⟩, ⟨279, true, (157477/500000)⟩, ⟨259, true, (173349/500000)⟩, ⟨239, true, (44071/125000)⟩, ⟨123, true, (66751/200000)⟩, ⟨235, true, (343359/1000000)⟩, ⟨89, true, (368427/1000000)⟩, ⟨79, true, (157477/500000)⟩, ⟨17, true, (324747/1000000)⟩, ⟨48, true, (74393/200000)⟩, ⟨14, true, (403641/1000000)⟩, ⟨57, false, (70289/125000)⟩, ⟨34, true, (407183/1000000)⟩, ⟨24, true, (31673/100000)⟩, ⟨249, true, (182201/250000)⟩, ⟨124, true, (708613/1000000)⟩, ⟨58, true, (21977/31250)⟩, ⟨35, true, (733973/1000000)⟩, ⟨367, true, (134123/1000000)⟩, ⟨137, true, (21557/125000)⟩, ⟨237, true, (157359/1000000)⟩, ⟨37, true, (221183/1000000)⟩, ⟨167, true, (108763/1000000)⟩, ⟨478, true, (24517/200000)⟩, ⟨378, true, (23821/250000)⟩, ⟨16, true, (15373/125000)⟩, ⟨679, true, (64477/500000)⟩, ⟨268, true, (35653/250000)⟩, ⟨379, false, (11263/31250)⟩, ⟨169, true, (2981/31250)⟩, ⟨17, false, (589411/1000000)⟩, ⟨369, false, (379187/1000000)⟩, ⟨57, true, (159369/500000)⟩, ⟨45, true, (75677/200000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25953938553/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨39, false, (51520328839/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51829950391/63001000000)⟩, ⟨24, false, (163233181871539/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 55, 56, 57, 61, 67, 69, 70, 71, 73, 74, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 127, 128, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139, 140] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 21, [25, 101, 85, 34, 12, 33, 73], ⟨236, true, (2152/15625)⟩⟩, ⟨.polynomial 25, [86, 36, 51, 14, 6, 96, 66], ⟨369, true, (132703/1000000)⟩⟩, ⟨.polynomial 26, [91, 93, 87, 37, 22, 8, 68], ⟨146, true, (4957/25000)⟩⟩, ⟨.polynomial 27, [90, 94, 88, 26, 22, 9, 69], ⟨156, true, (39267/250000)⟩⟩, ⟨.polynomial 28, [84, 42, 31, 90, 32, 6, 62], ⟨78, true, (2778/15625)⟩⟩, ⟨.polynomial 29, [59, 90, 104, 94, 106, 92, 81], ⟨456, true, (204583/1000000)⟩⟩, ⟨.polynomial 30, [105, 46, 103, 93, 59, 91, 82], ⟨567, true, (145261/1000000)⟩⟩, ⟨.polynomial 31, [102, 12, 98, 96, 42, 92, 74], ⟨469, true, (4637/20000)⟩⟩]
def state18 : List Endpoint := [⟨469, true, (4637/20000)⟩, ⟨567, true, (145261/1000000)⟩, ⟨456, true, (204583/1000000)⟩, ⟨78, true, (2778/15625)⟩, ⟨156, true, (39267/250000)⟩, ⟨146, true, (4957/25000)⟩, ⟨369, true, (132703/1000000)⟩, ⟨236, true, (2152/15625)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 94, [89, 24, 106, 27, 15, 93, 60], ⟨15, true, (10073/62500)⟩⟩, ⟨.polynomial 95, [63, 54, 93, 51, 39, 95, 79], ⟨347, true, (10407/100000)⟩⟩, ⟨.polynomial 34, [12, 56, 47, 95, 21, 6, 87], ⟨168, true, (53497/500000)⟩⟩, ⟨.polynomial 96, [11, 59, 17, 29, 46, 0, 76], ⟨689, true, (141857/1000000)⟩⟩, ⟨.polynomial 97, [46, 62, 43, 103, 114, 4, 77], ⟨69, true, (101899/1000000)⟩⟩, ⟨.polynomial 38, [26, 93, 48, 58, 37, 57, 72], ⟨278, true, (76687/500000)⟩⟩, ⟨.polynomial 39, [50, 94, 14, 0, 20, 58, 77], ⟨178, true, (53509/500000)⟩⟩, ⟨.polynomial 40, [53, 95, 17, 43, 26, 18, 85], ⟨379, true, (131227/1000000)⟩⟩]
def state19 : List Endpoint := [⟨379, true, (131227/1000000)⟩, ⟨178, true, (53509/500000)⟩, ⟨278, true, (76687/500000)⟩, ⟨69, true, (101899/1000000)⟩, ⟨689, true, (141857/1000000)⟩, ⟨168, true, (53497/500000)⟩, ⟨347, true, (10407/100000)⟩, ⟨15, true, (10073/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 98, [29, 96, 104, 38, 112, 25, 65], ⟨248, true, (8011/50000)⟩⟩, ⟨.polynomial 41, [51, 97, 111, 44, 117, 38, 74], ⟨27, true, (28371/200000)⟩⟩, ⟨.polynomial 99, [113, 98, 100, 39, 112, 6, 75], ⟨267, true, (1327/12500)⟩⟩, ⟨.polynomial 43, [1, 119, 113], ⟨24, true, (65571/200000)⟩⟩, ⟨.polynomial 45, [36, 7, 18], ⟨39, true, (79039/200000)⟩⟩, ⟨.polynomial 46, [122, 120, 15], ⟨45, true, (390583/1000000)⟩⟩, ⟨.polynomial 47, [123, 68, 19], ⟨14, true, (51783/125000)⟩⟩, ⟨.polynomial 48, [123, 18, 67], ⟨48, true, (393377/1000000)⟩⟩]
def state20 : List Endpoint := [⟨48, true, (393377/1000000)⟩, ⟨14, true, (51783/125000)⟩, ⟨45, true, (390583/1000000)⟩, ⟨39, true, (79039/200000)⟩, ⟨24, true, (65571/200000)⟩, ⟨267, true, (1327/12500)⟩, ⟨27, true, (28371/200000)⟩, ⟨248, true, (8011/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 49, [123, 121, 17], ⟨57, true, (331261/1000000)⟩⟩, ⟨.polynomial 100, [122, 12, 72], ⟨79, true, (323853/1000000)⟩⟩, ⟨.polynomial 50, [41, 13, 14], ⟨89, true, (395071/1000000)⟩⟩, ⟨.polynomial 53, [26, 118, 25], ⟨239, true, (363431/1000000)⟩⟩, ⟨.polynomial 101, [122, 9, 110], ⟨246, true, (913/3125)⟩⟩, ⟨.polynomial 55, [121, 15, 37], ⟨258, true, (356773/1000000)⟩⟩, ⟨.polynomial 56, [42, 11, 73], ⟨127, true, (6421/20000)⟩⟩, ⟨.polynomial 58, [21, 15, 40], ⟨349, true, (202817/500000)⟩⟩]
def state21 : List Endpoint := [⟨349, true, (202817/500000)⟩, ⟨127, true, (6421/20000)⟩, ⟨258, true, (356773/1000000)⟩, ⟨246, true, (913/3125)⟩, ⟨239, true, (363431/1000000)⟩, ⟨89, true, (395071/1000000)⟩, ⟨79, true, (323853/1000000)⟩, ⟨57, true, (331261/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 59, [118, 71, 25], ⟨356, true, (11637/31250)⟩⟩, ⟨.polynomial 60, [119, 17, 36], ⟨359, true, (374231/1000000)⟩⟩, ⟨.polynomial 61, [78, 43, 114], ⟨489, true, (192961/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [114, 129, 135, 17, 49, 98], ⟨279, false, (609729/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [115, 130, 136, 18, 13, 72], ⟨147, true, (6423/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [114, 4, 136, 53, 135, 42, 118], ⟨169, true, (96669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [115, 124, 13, 80, 49, 108], ⟨78, false, (103353/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [116, 125, 14, 81, 18, 97], ⟨379, false, (173289/500000)⟩⟩]
def state22 : List Endpoint := [⟨379, false, (173289/500000)⟩, ⟨78, false, (103353/250000)⟩, ⟨169, true, (96669/1000000)⟩, ⟨147, true, (6423/40000)⟩, ⟨279, false, (609729/1000000)⟩, ⟨489, true, (192961/500000)⟩, ⟨359, true, (374231/1000000)⟩, ⟨356, true, (11637/31250)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨379, false, (173289/500000)⟩, ⟨78, false, (103353/250000)⟩, ⟨169, true, (96669/1000000)⟩, ⟨147, true, (6423/40000)⟩, ⟨279, false, (609729/1000000)⟩, ⟨489, true, (192961/500000)⟩, ⟨359, true, (374231/1000000)⟩, ⟨356, true, (11637/31250)⟩, ⟨349, true, (202817/500000)⟩, ⟨127, true, (6421/20000)⟩, ⟨258, true, (356773/1000000)⟩, ⟨246, true, (913/3125)⟩, ⟨239, true, (363431/1000000)⟩, ⟨89, true, (395071/1000000)⟩, ⟨79, true, (323853/1000000)⟩, ⟨57, true, (331261/1000000)⟩, ⟨48, true, (393377/1000000)⟩, ⟨45, true, (390583/1000000)⟩, ⟨39, true, (79039/200000)⟩, ⟨24, true, (65571/200000)⟩, ⟨267, true, (1327/12500)⟩, ⟨248, true, (8011/50000)⟩, ⟨379, true, (131227/1000000)⟩, ⟨178, true, (53509/500000)⟩, ⟨278, true, (76687/500000)⟩, ⟨69, true, (101899/1000000)⟩, ⟨168, true, (53497/500000)⟩, ⟨347, true, (10407/100000)⟩, ⟨15, true, (10073/62500)⟩, ⟨567, true, (145261/1000000)⟩, ⟨456, true, (204583/1000000)⟩, ⟨78, true, (2778/15625)⟩, ⟨146, true, (4957/25000)⟩, ⟨369, true, (132703/1000000)⟩, ⟨149, true, (12789/125000)⟩, ⟨389, true, (52481/500000)⟩, ⟨358, true, (19909/200000)⟩, ⟨189, true, (110667/1000000)⟩, ⟨139, true, (63793/500000)⟩, ⟨129, true, (24897/250000)⟩, ⟨59, true, (136673/1000000)⟩, ⟨138, true, (15281/125000)⟩, ⟨38, true, (321/3125)⟩, ⟨126, true, (106127/1000000)⟩, ⟨36, true, (160593/1000000)⟩, ⟨28, true, (105559/1000000)⟩, ⟨259, true, (173349/500000)⟩, ⟨235, true, (343359/1000000)⟩, ⟨17, true, (324747/1000000)⟩, ⟨57, false, (70289/125000)⟩, ⟨249, true, (182201/250000)⟩, ⟨124, true, (708613/1000000)⟩, ⟨58, true, (21977/31250)⟩, ⟨35, true, (733973/1000000)⟩, ⟨237, true, (157359/1000000)⟩, ⟨37, true, (221183/1000000)⟩, ⟨378, true, (23821/250000)⟩, ⟨16, true, (15373/125000)⟩, ⟨17, false, (589411/1000000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25953938553/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨39, false, (51520328839/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51829950391/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 37, 38, 40, 41, 42, 44, 45, 46, 47, 50, 51, 52, 56, 57, 63, 66, 69, 72, 75, 76, 77, 78, 81, 82, 85, 86, 91, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138, 139, 140, 141, 142, 143, 144] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [81, 89, 15, 55, 28, 90], ⟨157, true, (44213/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [82, 90, 16, 56, 53, 37], ⟨578, true, (112241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [83, 91, 17, 57, 42, 8], ⟨579, true, (155937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [84, 92, 18, 58, 103, 41, 87], ⟨179, true, (106071/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [84, 92, 61, 48, 35, 60, 27], ⟨678, true, (21953/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [85, 93, 62, 49, 19, 27, 1], ⟨679, true, (70723/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [86, 94, 63, 50, 19, 41, 43], ⟨689, true, (147229/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [85, 37, 108, 110, 23, 59], ⟨68, true, (154329/1000000)⟩⟩]
def state23 : List Endpoint := [⟨68, true, (154329/1000000)⟩, ⟨689, true, (147229/1000000)⟩, ⟨679, true, (70723/500000)⟩, ⟨678, true, (21953/200000)⟩, ⟨179, true, (106071/1000000)⟩, ⟨579, true, (155937/1000000)⟩, ⟨578, true, (112241/1000000)⟩, ⟨157, true, (44213/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [57, 37, 107, 109, 114, 55, 62], ⟨236, true, (2901/20000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [58, 38, 108, 110, 54, 19, 33], ⟨268, true, (77507/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [81, 98, 53, 1, 60, 18, 44], ⟨469, true, (119683/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [82, 99, 54, 2, 57, 17, 95], ⟨569, true, (173971/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [81, 44, 55, 23, 110, 103, 53], ⟨368, true, (102749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [82, 16, 22, 110, 111, 104, 54], ⟨378, true, (96103/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [82, 99, 34, 111, 64, 3], ⟨479, true, (173399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [82, 4, 109, 26, 66, 54], ⟨126, true, (54191/500000)⟩⟩]
def state24 : List Endpoint := [⟨126, true, (54191/500000)⟩, ⟨479, true, (173399/1000000)⟩, ⟨378, true, (96103/1000000)⟩, ⟨368, true, (102749/1000000)⟩, ⟨569, true, (173971/1000000)⟩, ⟨469, true, (119683/500000)⟩, ⟨268, true, (77507/500000)⟩, ⟨236, true, (2901/20000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [83, 5, 110, 27, 86, 24], ⟨369, false, (379061/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [84, 6, 111, 28, 86, 51], ⟨146, false, (457231/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [22, 12, 112, 38, 122, 66, 118], ⟨16, true, (128347/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [81, 16, 41, 108, 110, 106, 24], ⟨478, true, (64589/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [81, 103, 5, 0, 52, 46, 22], ⟨167, true, (3531/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [80, 104, 18, 19, 74, 63, 39], ⟨37, true, (59111/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [81, 105, 19, 20, 69, 120, 34], ⟨237, true, (171359/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [82, 106, 20, 21, 113, 64, 61], ⟨137, true, (89919/500000)⟩⟩]
def state25 : List Endpoint := [⟨137, true, (89919/500000)⟩, ⟨237, true, (171359/1000000)⟩, ⟨37, true, (59111/250000)⟩, ⟨167, true, (3531/31250)⟩, ⟨478, true, (64589/500000)⟩, ⟨16, true, (128347/1000000)⟩, ⟨146, false, (457231/1000000)⟩, ⟨369, false, (379061/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨137, true, (89919/500000)⟩, ⟨237, true, (171359/1000000)⟩, ⟨37, true, (59111/250000)⟩, ⟨167, true, (3531/31250)⟩, ⟨478, true, (64589/500000)⟩, ⟨16, true, (128347/1000000)⟩, ⟨146, false, (457231/1000000)⟩, ⟨369, false, (379061/1000000)⟩, ⟨126, true, (54191/500000)⟩, ⟨378, true, (96103/1000000)⟩, ⟨368, true, (102749/1000000)⟩, ⟨569, true, (173971/1000000)⟩, ⟨469, true, (119683/500000)⟩, ⟨268, true, (77507/500000)⟩, ⟨236, true, (2901/20000)⟩, ⟨68, true, (154329/1000000)⟩, ⟨689, true, (147229/1000000)⟩, ⟨679, true, (70723/500000)⟩, ⟨678, true, (21953/200000)⟩, ⟨579, true, (155937/1000000)⟩, ⟨578, true, (112241/1000000)⟩, ⟨157, true, (44213/200000)⟩, ⟨379, false, (173289/500000)⟩, ⟨78, false, (103353/250000)⟩, ⟨169, true, (96669/1000000)⟩, ⟨356, true, (11637/31250)⟩, ⟨246, true, (913/3125)⟩, ⟨57, true, (331261/1000000)⟩, ⟨45, true, (390583/1000000)⟩, ⟨24, true, (65571/200000)⟩, ⟨267, true, (1327/12500)⟩, ⟨248, true, (8011/50000)⟩, ⟨379, true, (131227/1000000)⟩, ⟨178, true, (53509/500000)⟩, ⟨69, true, (101899/1000000)⟩, ⟨168, true, (53497/500000)⟩, ⟨347, true, (10407/100000)⟩, ⟨15, true, (10073/62500)⟩, ⟨567, true, (145261/1000000)⟩, ⟨78, true, (2778/15625)⟩, ⟨146, true, (4957/25000)⟩, ⟨369, true, (132703/1000000)⟩, ⟨149, true, (12789/125000)⟩, ⟨358, true, (19909/200000)⟩, ⟨129, true, (24897/250000)⟩, ⟨38, true, (321/3125)⟩, ⟨17, false, (589411/1000000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25953938553/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨39, false, (51520328839/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51829950391/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 31, 35, 39, 41, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 63, 66, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [47, 71, 19, 20, 25, 10, 41], ⟨367, true, (28859/200000)⟩⟩, ⟨.polynomial 0, [88, 0], ⟨35, true, (148829/200000)⟩⟩, ⟨.polynomial 65, [89, 20], ⟨58, true, (141923/200000)⟩⟩, ⟨.polynomial 66, [76, 6], ⟨124, true, (356421/500000)⟩⟩, ⟨.polynomial 1, [77, 21], ⟨249, true, (46331/62500)⟩⟩, ⟨.polynomial 68, [7, 95, 41], ⟨34, true, (216757/500000)⟩⟩, ⟨.polynomial 69, [75, 8, 83], ⟨57, false, (547051/1000000)⟩⟩, ⟨.polynomial 71, [98, 12, 47], ⟨14, true, (419627/1000000)⟩⟩]
def state26 : List Endpoint := [⟨14, true, (419627/1000000)⟩, ⟨57, false, (547051/1000000)⟩, ⟨34, true, (216757/500000)⟩, ⟨249, true, (46331/62500)⟩, ⟨124, true, (356421/500000)⟩, ⟨58, true, (141923/200000)⟩, ⟨35, true, (148829/200000)⟩, ⟨367, true, (28859/200000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 72, [98, 47, 12], ⟨48, true, (39997/100000)⟩⟩, ⟨.polynomial 73, [14, 96, 12], ⟨17, true, (334339/1000000)⟩⟩, ⟨.polynomial 74, [15, 25, 45], ⟨18, true, (38967/100000)⟩⟩, ⟨.polynomial 75, [98, 45, 28], ⟨79, true, (67269/200000)⟩⟩, ⟨.polynomial 76, [27, 46, 28], ⟨89, true, (403457/1000000)⟩⟩, ⟨.polynomial 77, [14, 96, 90], ⟨235, true, (357359/1000000)⟩⟩, ⟨.polynomial 78, [28, 22, 90], ⟨123, true, (5413/15625)⟩⟩, ⟨.polynomial 79, [29, 97, 56], ⟨239, true, (370753/1000000)⟩⟩]
def state27 : List Endpoint := [⟨239, true, (370753/1000000)⟩, ⟨123, true, (5413/15625)⟩, ⟨235, true, (357359/1000000)⟩, ⟨89, true, (403457/1000000)⟩, ⟨79, true, (67269/200000)⟩, ⟨18, true, (38967/100000)⟩, ⟨17, true, (334339/1000000)⟩, ⟨48, true, (39997/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 80, [100, 98, 27], ⟨259, true, (359971/1000000)⟩⟩, ⟨.polynomial 81, [47, 99, 34], ⟨279, true, (170303/500000)⟩⟩, ⟨.polynomial 82, [31, 100, 34], ⟨289, true, (395243/1000000)⟩⟩, ⟨.polynomial 83, [55, 18, 92], ⟨346, true, (68273/200000)⟩⟩, ⟨.polynomial 84, [97, 19, 58], ⟨356, true, (95639/250000)⟩⟩, ⟨.polynomial 102, [98, 53, 40], ⟨359, true, (95041/250000)⟩⟩, ⟨.polynomial 85, [95, 26, 40], ⟨468, true, (331943/1000000)⟩⟩, ⟨.polynomial 87, [44, 43, 56], ⟨158, true, (110081/250000)⟩⟩]
def state28 : List Endpoint := [⟨158, true, (110081/250000)⟩, ⟨468, true, (331943/1000000)⟩, ⟨359, true, (95041/250000)⟩, ⟨356, true, (95639/250000)⟩, ⟨346, true, (68273/200000)⟩, ⟨289, true, (395243/1000000)⟩, ⟨279, true, (170303/500000)⟩, ⟨259, true, (359971/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 88, [44, 43, 95], ⟨589, true, (180589/500000)⟩⟩, ⟨.polynomial 5, [119, 22, 118, 70, 94], ⟨28, true, (10799/100000)⟩⟩, ⟨.polynomial 103, [24, 113, 28, 115, 19], ⟨36, true, (83351/500000)⟩⟩, ⟨.polynomial 8, [118, 24, 18, 116, 93], ⟨68, true, (3123/20000)⟩⟩, ⟨.polynomial 90, [13, 59, 114, 24, 81], ⟨234, true, (147829/1000000)⟩⟩, ⟨.polynomial 9, [25, 111, 55, 73, 84], ⟨126, true, (108831/1000000)⟩⟩, ⟨.polynomial 10, [124, 73, 28, 116, 90], ⟨38, true, (52101/500000)⟩⟩, ⟨.polynomial 11, [29, 110, 0, 112, 101], ⟨358, true, (24941/250000)⟩⟩]
def state29 : List Endpoint := [⟨358, true, (24941/250000)⟩, ⟨38, true, (52101/500000)⟩, ⟨126, true, (108831/1000000)⟩, ⟨234, true, (147829/1000000)⟩, ⟨68, true, (3123/20000)⟩, ⟨36, true, (83351/500000)⟩, ⟨28, true, (10799/100000)⟩, ⟨589, true, (180589/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 12, [17, 111, 118, 112, 93], ⟨138, true, (62017/500000)⟩⟩, ⟨.polynomial 104, [29, 106, 118, 73, 89], ⟨147, true, (81591/500000)⟩⟩, ⟨.polynomial 13, [119, 46, 29, 107, 90], ⟨479, true, (43909/250000)⟩⟩, ⟨.polynomial 14, [62, 3, 32, 112, 104], ⟨578, true, (56499/500000)⟩⟩, ⟨.polynomial 15, [73, 11, 33, 108, 84], ⟨59, true, (75487/500000)⟩⟩, ⟨.polynomial 16, [129, 79, 125, 33, 102], ⟨129, true, (100677/1000000)⟩⟩, ⟨.polynomial 91, [27, 110, 126, 14, 101], ⟨189, true, (23391/200000)⟩⟩, ⟨.polynomial 18, [119, 63, 115, 81, 45], ⟨139, true, (133667/1000000)⟩⟩]
def state30 : List Endpoint := [⟨139, true, (133667/1000000)⟩, ⟨189, true, (23391/200000)⟩, ⟨129, true, (100677/1000000)⟩, ⟨59, true, (75487/500000)⟩, ⟨578, true, (56499/500000)⟩, ⟨479, true, (43909/250000)⟩, ⟨147, true, (81591/500000)⟩, ⟨138, true, (62017/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨139, true, (133667/1000000)⟩, ⟨189, true, (23391/200000)⟩, ⟨129, true, (100677/1000000)⟩, ⟨59, true, (75487/500000)⟩, ⟨578, true, (56499/500000)⟩, ⟨479, true, (43909/250000)⟩, ⟨147, true, (81591/500000)⟩, ⟨138, true, (62017/500000)⟩, ⟨38, true, (52101/500000)⟩, ⟨126, true, (108831/1000000)⟩, ⟨234, true, (147829/1000000)⟩, ⟨68, true, (3123/20000)⟩, ⟨36, true, (83351/500000)⟩, ⟨28, true, (10799/100000)⟩, ⟨468, true, (331943/1000000)⟩, ⟨359, true, (95041/250000)⟩, ⟨356, true, (95639/250000)⟩, ⟨346, true, (68273/200000)⟩, ⟨289, true, (395243/1000000)⟩, ⟨279, true, (170303/500000)⟩, ⟨259, true, (359971/1000000)⟩, ⟨239, true, (370753/1000000)⟩, ⟨123, true, (5413/15625)⟩, ⟨235, true, (357359/1000000)⟩, ⟨89, true, (403457/1000000)⟩, ⟨79, true, (67269/200000)⟩, ⟨17, true, (334339/1000000)⟩, ⟨48, true, (39997/100000)⟩, ⟨14, true, (419627/1000000)⟩, ⟨57, false, (547051/1000000)⟩, ⟨34, true, (216757/500000)⟩, ⟨249, true, (46331/62500)⟩, ⟨124, true, (356421/500000)⟩, ⟨58, true, (141923/200000)⟩, ⟨35, true, (148829/200000)⟩, ⟨367, true, (28859/200000)⟩, ⟨137, true, (89919/500000)⟩, ⟨237, true, (171359/1000000)⟩, ⟨37, true, (59111/250000)⟩, ⟨167, true, (3531/31250)⟩, ⟨478, true, (64589/500000)⟩, ⟨16, true, (128347/1000000)⟩, ⟨369, false, (379061/1000000)⟩, ⟨378, true, (96103/1000000)⟩, ⟨469, true, (119683/500000)⟩, ⟨268, true, (77507/500000)⟩, ⟨679, true, (70723/500000)⟩, ⟨379, false, (173289/500000)⟩, ⟨78, false, (103353/250000)⟩, ⟨169, true, (96669/1000000)⟩, ⟨246, true, (913/3125)⟩, ⟨57, true, (331261/1000000)⟩, ⟨45, true, (390583/1000000)⟩, ⟨24, true, (65571/200000)⟩, ⟨17, false, (589411/1000000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨39, false, (51520328839/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 49, 52, 53, 57, 62, 63, 64, 66, 67, 68, 69, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 92, [51, 76, 25, 4, 48], ⟨579, true, (41613/250000)⟩⟩, ⟨.polynomial 19, [9, 81, 34, 85, 71], ⟨358, true, (3141/31250)⟩⟩, ⟨.polynomial 105, [10, 78, 26, 45, 50], ⟨389, true, (117229/1000000)⟩⟩, ⟨.polynomial 20, [34, 80, 5, 82, 64], ⟨149, true, (10399/100000)⟩⟩, ⟨.polynomial 21, [26, 98, 85, 57, 13, 34, 75], ⟨236, true, (9121/62500)⟩⟩, ⟨.polynomial 106, [48, 8, 81, 39, 2, 56, 73], ⟨379, true, (17477/125000)⟩⟩, ⟨.polynomial 25, [87, 37, 55, 16, 6, 56, 70], ⟨369, true, (139513/1000000)⟩⟩, ⟨.polynomial 26, [92, 93, 88, 38, 24, 9, 72], ⟨146, true, (101563/500000)⟩⟩]
def state31 : List Endpoint := [⟨146, true, (101563/500000)⟩, ⟨369, true, (139513/1000000)⟩, ⟨379, true, (17477/125000)⟩, ⟨236, true, (9121/62500)⟩, ⟨149, true, (10399/100000)⟩, ⟨389, true, (117229/1000000)⟩, ⟨358, true, (3141/31250)⟩, ⟨579, true, (41613/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 27, [91, 94, 89, 28, 24, 10, 73], ⟨156, true, (81131/500000)⟩⟩, ⟨.polynomial 28, [85, 43, 33, 91, 34, 7, 67], ⟨78, true, (93317/500000)⟩⟩, ⟨.polynomial 29, [62, 91, 102, 95, 104, 93, 84], ⟨456, true, (103151/500000)⟩⟩, ⟨.polynomial 30, [103, 47, 101, 94, 62, 92, 85], ⟨567, true, (74033/500000)⟩⟩, ⟨.polynomial 94, [89, 24, 103, 28, 15, 93, 54], ⟨15, true, (171797/1000000)⟩⟩, ⟨.polynomial 95, [65, 56, 93, 51, 40, 95, 81], ⟨347, true, (110351/1000000)⟩⟩, ⟨.polynomial 34, [12, 55, 47, 95, 22, 5, 89], ⟨168, true, (54651/500000)⟩⟩, ⟨.polynomial 107, [49, 64, 30, 56, 18, 96, 88], ⟨156, true, (103/625)⟩⟩]
def state32 : List Endpoint := [⟨156, true, (103/625)⟩, ⟨168, true, (54651/500000)⟩, ⟨347, true, (110351/1000000)⟩, ⟨15, true, (171797/1000000)⟩, ⟨567, true, (74033/500000)⟩, ⟨456, true, (103151/500000)⟩, ⟨78, true, (93317/500000)⟩, ⟨156, true, (81131/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 96, [12, 61, 18, 30, 47, 1, 80], ⟨689, true, (148961/1000000)⟩⟩, ⟨.polynomial 97, [70, 66, 45, 103, 112, 61, 81], ⟨69, true, (106081/1000000)⟩⟩, ⟨.polynomial 38, [28, 94, 49, 61, 39, 58, 77], ⟨278, true, (40671/250000)⟩⟩, ⟨.polynomial 39, [51, 95, 15, 0, 21, 59, 81], ⟨178, true, (54887/500000)⟩⟩, ⟨.polynomial 98, [30, 96, 104, 39, 109, 25, 67], ⟨248, true, (35639/200000)⟩⟩, ⟨.polynomial 41, [74, 97, 109, 45, 114, 39, 78], ⟨27, true, (152147/1000000)⟩⟩, ⟨.polynomial 99, [72, 98, 100, 40, 110, 5, 79], ⟨267, true, (22591/200000)⟩⟩, ⟨.polynomial 43, [1, 116, 111], ⟨24, true, (338147/1000000)⟩⟩]
def state33 : List Endpoint := [⟨24, true, (338147/1000000)⟩, ⟨267, true, (22591/200000)⟩, ⟨27, true, (152147/1000000)⟩, ⟨248, true, (35639/200000)⟩, ⟨178, true, (54887/500000)⟩, ⟨278, true, (40671/250000)⟩, ⟨69, true, (106081/1000000)⟩, ⟨689, true, (148961/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 45, [36, 6, 17], ⟨39, true, (51537/125000)⟩⟩, ⟨.polynomial 46, [119, 117, 14], ⟨45, true, (196151/500000)⟩⟩, ⟨.polynomial 48, [119, 16, 66], ⟨48, true, (102203/250000)⟩⟩, ⟨.polynomial 49, [119, 117, 15], ⟨57, true, (167033/500000)⟩⟩, ⟨.polynomial 50, [39, 10, 11], ⟨89, true, (51399/125000)⟩⟩, ⟨.polynomial 53, [24, 115, 22], ⟨239, true, (378449/1000000)⟩⟩, ⟨.polynomial 101, [118, 7, 108], ⟨246, true, (59791/200000)⟩⟩, ⟨.polynomial 108, [0, 93, 117], ⟨469, false, (24227/50000)⟩⟩]
def state34 : List Endpoint := [⟨469, false, (24227/50000)⟩, ⟨246, true, (59791/200000)⟩, ⟨239, true, (378449/1000000)⟩, ⟨89, true, (51399/125000)⟩, ⟨57, true, (167033/500000)⟩, ⟨48, true, (102203/250000)⟩, ⟨45, true, (196151/500000)⟩, ⟨39, true, (51537/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨469, false, (24227/50000)⟩, ⟨246, true, (59791/200000)⟩, ⟨239, true, (378449/1000000)⟩, ⟨89, true, (51399/125000)⟩, ⟨57, true, (167033/500000)⟩, ⟨48, true, (102203/250000)⟩, ⟨45, true, (196151/500000)⟩, ⟨39, true, (51537/125000)⟩, ⟨24, true, (338147/1000000)⟩, ⟨267, true, (22591/200000)⟩, ⟨248, true, (35639/200000)⟩, ⟨178, true, (54887/500000)⟩, ⟨278, true, (40671/250000)⟩, ⟨69, true, (106081/1000000)⟩, ⟨156, true, (103/625)⟩, ⟨168, true, (54651/500000)⟩, ⟨347, true, (110351/1000000)⟩, ⟨15, true, (171797/1000000)⟩, ⟨567, true, (74033/500000)⟩, ⟨456, true, (103151/500000)⟩, ⟨78, true, (93317/500000)⟩, ⟨146, true, (101563/500000)⟩, ⟨369, true, (139513/1000000)⟩, ⟨379, true, (17477/125000)⟩, ⟨149, true, (10399/100000)⟩, ⟨389, true, (117229/1000000)⟩, ⟨358, true, (3141/31250)⟩, ⟨579, true, (41613/250000)⟩, ⟨139, true, (133667/1000000)⟩, ⟨189, true, (23391/200000)⟩, ⟨129, true, (100677/1000000)⟩, ⟨59, true, (75487/500000)⟩, ⟨479, true, (43909/250000)⟩, ⟨147, true, (81591/500000)⟩, ⟨138, true, (62017/500000)⟩, ⟨38, true, (52101/500000)⟩, ⟨126, true, (108831/1000000)⟩, ⟨36, true, (83351/500000)⟩, ⟨28, true, (10799/100000)⟩, ⟨235, true, (357359/1000000)⟩, ⟨17, true, (334339/1000000)⟩, ⟨57, false, (547051/1000000)⟩, ⟨249, true, (46331/62500)⟩, ⟨58, true, (141923/200000)⟩, ⟨35, true, (148829/200000)⟩, ⟨367, true, (28859/200000)⟩, ⟨237, true, (171359/1000000)⟩, ⟨37, true, (59111/250000)⟩, ⟨167, true, (3531/31250)⟩, ⟨478, true, (64589/500000)⟩, ⟨16, true, (128347/1000000)⟩, ⟨378, true, (96103/1000000)⟩, ⟨268, true, (77507/500000)⟩, ⟨679, true, (70723/500000)⟩, ⟨17, false, (589411/1000000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨39, false, (51520328839/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 44, 45, 55, 58, 61, 63, 65, 66, 67, 69, 70, 71, 72, 73, 75, 77, 78, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 56, [36, 9, 48], ⟨127, true, (167389/500000)⟩⟩, ⟨.polynomial 109, [37, 53, 16], ⟨128, true, (373147/1000000)⟩⟩, ⟨.polynomial 57, [11, 88, 55], ⟨279, true, (347401/1000000)⟩⟩, ⟨.polynomial 58, [19, 26, 35], ⟨349, true, (425803/1000000)⟩⟩, ⟨.polynomial 59, [86, 49, 22], ⟨356, true, (385361/1000000)⟩⟩, ⟨.polynomial 60, [87, 28, 32], ⟨359, true, (99817/250000)⟩⟩, ⟨.polynomial 61, [55, 38, 82], ⟨489, true, (198907/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 2, 99, 44, 98, 35, 84], ⟨169, true, (48657/500000)⟩⟩]
def state35 : List Endpoint := [⟨169, true, (48657/500000)⟩, ⟨489, true, (198907/500000)⟩, ⟨359, true, (99817/250000)⟩, ⟨356, true, (385361/1000000)⟩, ⟨349, true, (425803/1000000)⟩, ⟨279, true, (347401/1000000)⟩, ⟨128, true, (373147/1000000)⟩, ⟨127, true, (167389/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [83, 90, 12, 55, 83], ⟨37, false, (449429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [84, 91, 13, 56, 44, 77], ⟨78, false, (409713/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [85, 92, 14, 57, 17, 68], ⟨379, false, (171177/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [86, 93, 15, 58, 28, 94], ⟨157, true, (2799/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [87, 94, 16, 59, 55, 38], ⟨578, true, (56801/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [88, 95, 17, 60, 44, 7], ⟨579, true, (33639/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [89, 96, 18, 61, 105, 42, 91], ⟨179, true, (108499/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [89, 96, 65, 52, 35, 66, 26], ⟨678, true, (14039/125000)⟩⟩]
def state36 : List Endpoint := [⟨678, true, (14039/125000)⟩, ⟨179, true, (108499/1000000)⟩, ⟨579, true, (33639/200000)⟩, ⟨578, true, (56801/500000)⟩, ⟨157, true, (2799/12500)⟩, ⟨379, false, (171177/500000)⟩, ⟨78, false, (409713/1000000)⟩, ⟨37, false, (449429/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [90, 97, 66, 53, 19, 41, 45], ⟨689, true, (158469/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [89, 36, 109, 111, 22, 60], ⟨68, true, (31479/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [59, 36, 108, 110, 115, 57, 64], ⟨236, true, (75631/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,8, false⟩, [73, 67, 109, 69, 57, 17, 31], ⟨268, true, (161737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [86, 101, 56, 1, 62, 16, 44], ⟨469, true, (246859/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [87, 102, 57, 2, 18, 44, 6], ⟨679, true, (147327/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [86, 43, 58, 23, 111, 106, 56], ⟨368, true, (20717/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [87, 56, 22, 111, 112, 107, 57], ⟨378, true, (24073/250000)⟩⟩]
def state37 : List Endpoint := [⟨378, true, (24073/250000)⟩, ⟨368, true, (20717/200000)⟩, ⟨679, true, (147327/1000000)⟩, ⟨469, true, (246859/1000000)⟩, ⟨268, true, (161737/1000000)⟩, ⟨236, true, (75631/500000)⟩, ⟨68, true, (31479/200000)⟩, ⟨689, true, (158469/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [87, 102, 33, 112, 66, 3], ⟨479, true, (88489/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [87, 4, 111, 26, 90, 21], ⟨369, false, (92771/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [88, 5, 112, 27, 90, 50], ⟨146, false, (449071/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [89, 2, 24, 115, 89], ⟨279, false, (606517/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 6, 114, 37, 123, 68, 119], ⟨16, true, (26001/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [87, 15, 52, 111, 113, 109, 22], ⟨478, true, (65323/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [87, 106, 5, 0, 51, 45, 22], ⟨167, true, (22937/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [86, 107, 17, 18, 75, 66, 38], ⟨37, true, (242281/1000000)⟩⟩]
def state38 : List Endpoint := [⟨37, true, (242281/1000000)⟩, ⟨167, true, (22937/200000)⟩, ⟨478, true, (65323/500000)⟩, ⟨16, true, (26001/200000)⟩, ⟨279, false, (606517/1000000)⟩, ⟨146, false, (449071/1000000)⟩, ⟨369, false, (92771/250000)⟩, ⟨479, true, (88489/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨37, true, (242281/1000000)⟩, ⟨167, true, (22937/200000)⟩, ⟨478, true, (65323/500000)⟩, ⟨16, true, (26001/200000)⟩, ⟨146, false, (449071/1000000)⟩, ⟨369, false, (92771/250000)⟩, ⟨378, true, (24073/250000)⟩, ⟨368, true, (20717/200000)⟩, ⟨679, true, (147327/1000000)⟩, ⟨469, true, (246859/1000000)⟩, ⟨268, true, (161737/1000000)⟩, ⟨236, true, (75631/500000)⟩, ⟨68, true, (31479/200000)⟩, ⟨689, true, (158469/1000000)⟩, ⟨678, true, (14039/125000)⟩, ⟨579, true, (33639/200000)⟩, ⟨578, true, (56801/500000)⟩, ⟨157, true, (2799/12500)⟩, ⟨379, false, (171177/500000)⟩, ⟨78, false, (409713/1000000)⟩, ⟨37, false, (449429/1000000)⟩, ⟨169, true, (48657/500000)⟩, ⟨356, true, (385361/1000000)⟩, ⟨469, false, (24227/50000)⟩, ⟨246, true, (59791/200000)⟩, ⟨239, true, (378449/1000000)⟩, ⟨57, true, (167033/500000)⟩, ⟨45, true, (196151/500000)⟩, ⟨24, true, (338147/1000000)⟩, ⟨267, true, (22591/200000)⟩, ⟨248, true, (35639/200000)⟩, ⟨178, true, (54887/500000)⟩, ⟨69, true, (106081/1000000)⟩, ⟨156, true, (103/625)⟩, ⟨168, true, (54651/500000)⟩, ⟨347, true, (110351/1000000)⟩, ⟨15, true, (171797/1000000)⟩, ⟨567, true, (74033/500000)⟩, ⟨78, true, (93317/500000)⟩, ⟨146, true, (101563/500000)⟩, ⟨369, true, (139513/1000000)⟩, ⟨379, true, (17477/125000)⟩, ⟨149, true, (10399/100000)⟩, ⟨358, true, (3141/31250)⟩, ⟨139, true, (133667/1000000)⟩, ⟨129, true, (100677/1000000)⟩, ⟨138, true, (62017/500000)⟩, ⟨38, true, (52101/500000)⟩, ⟨36, true, (83351/500000)⟩, ⟨235, true, (357359/1000000)⟩, ⟨17, false, (589411/1000000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨39, false, (51520328839/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 27, 32, 33, 34, 36, 38, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 58, 60, 62, 66, 67, 69, 71, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [51, 72, 15, 16, 49, 85, 25], ⟨237, true, (176291/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [52, 73, 16, 17, 80, 47, 45], ⟨137, true, (22763/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [53, 74, 17, 18, 24, 9, 42], ⟨367, true, (147831/1000000)⟩⟩, ⟨.polynomial 0, [89, 0], ⟨35, true, (747681/1000000)⟩⟩, ⟨.polynomial 65, [90, 18], ⟨58, true, (356081/500000)⟩⟩, ⟨.polynomial 66, [79, 6], ⟨124, true, (142907/200000)⟩⟩, ⟨.polynomial 1, [80, 14], ⟨249, true, (747177/1000000)⟩⟩, ⟨.polynomial 69, [78, 7, 85], ⟨57, false, (270607/500000)⟩⟩]
def state39 : List Endpoint := [⟨57, false, (270607/500000)⟩, ⟨249, true, (747177/1000000)⟩, ⟨124, true, (142907/200000)⟩, ⟨58, true, (356081/500000)⟩, ⟨35, true, (747681/1000000)⟩, ⟨367, true, (147831/1000000)⟩, ⟨137, true, (22763/125000)⟩, ⟨237, true, (176291/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 70, [56, 11, 85], ⟨13, true, (389707/1000000)⟩⟩, ⟨.polynomial 71, [99, 12, 48], ⟨14, true, (426131/1000000)⟩⟩, ⟨.polynomial 72, [99, 48, 12], ⟨48, true, (10257/25000)⟩⟩, ⟨.polynomial 73, [14, 97, 12], ⟨17, true, (33769/100000)⟩⟩, ⟨.polynomial 74, [15, 24, 46], ⟨18, true, (198351/500000)⟩⟩, ⟨.polynomial 75, [99, 45, 21], ⟨79, true, (43301/125000)⟩⟩, ⟨.polynomial 76, [26, 46, 27], ⟨89, true, (84389/200000)⟩⟩, ⟨.polynomial 77, [14, 98, 93], ⟨235, true, (362291/1000000)⟩⟩]
def state40 : List Endpoint := [⟨235, true, (362291/1000000)⟩, ⟨89, true, (84389/200000)⟩, ⟨79, true, (43301/125000)⟩, ⟨18, true, (198351/500000)⟩, ⟨17, true, (33769/100000)⟩, ⟨48, true, (10257/25000)⟩, ⟨14, true, (426131/1000000)⟩, ⟨13, true, (389707/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 79, [27, 98, 56], ⟨239, true, (15351/40000)⟩⟩, ⟨.polynomial 81, [46, 99, 25], ⟨279, true, (176641/500000)⟩⟩, ⟨.polynomial 82, [28, 100, 31], ⟨289, true, (206603/500000)⟩⟩, ⟨.polynomial 83, [54, 16, 93], ⟨346, true, (175591/500000)⟩⟩, ⟨.polynomial 84, [98, 17, 57], ⟨356, true, (388897/1000000)⟩⟩, ⟨.polynomial 102, [99, 62, 36], ⟨359, true, (401011/1000000)⟩⟩, ⟨.polynomial 85, [96, 24, 36], ⟨468, true, (167979/500000)⟩⟩, ⟨.polynomial 87, [40, 39, 54], ⟨158, true, (6989/15625)⟩⟩]
def state41 : List Endpoint := [⟨158, true, (6989/15625)⟩, ⟨468, true, (167979/500000)⟩, ⟨359, true, (401011/1000000)⟩, ⟨356, true, (388897/1000000)⟩, ⟨346, true, (175591/500000)⟩, ⟨289, true, (206603/500000)⟩, ⟨279, true, (176641/500000)⟩, ⟨239, true, (15351/40000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 88, [40, 39, 96], ⟨589, true, (374797/1000000)⟩⟩, ⟨.polynomial 5, [118, 20, 117, 72, 96], ⟨28, true, (27183/250000)⟩⟩, ⟨.polynomial 103, [22, 112, 26, 114, 18], ⟨36, true, (170111/1000000)⟩⟩, ⟨.polynomial 8, [117, 22, 16, 115, 95], ⟨68, true, (3949/25000)⟩⟩, ⟨.polynomial 110, [113, 21, 11, 58, 84], ⟨234, true, (157301/1000000)⟩⟩, ⟨.polynomial 9, [23, 111, 53, 74, 87], ⟨126, true, (55077/500000)⟩⟩, ⟨.polynomial 10, [123, 73, 26, 115, 93], ⟨38, true, (52379/500000)⟩⟩, ⟨.polynomial 111, [22, 37, 0, 29, 51], ⟨138, true, (125943/1000000)⟩⟩]
def state42 : List Endpoint := [⟨138, true, (125943/1000000)⟩, ⟨38, true, (52379/500000)⟩, ⟨126, true, (55077/500000)⟩, ⟨234, true, (157301/1000000)⟩, ⟨68, true, (3949/25000)⟩, ⟨36, true, (170111/1000000)⟩, ⟨28, true, (27183/250000)⟩, ⟨589, true, (374797/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 104, [26, 106, 116, 71, 91], ⟨147, true, (164353/1000000)⟩⟩, ⟨.polynomial 13, [117, 42, 26, 107, 92], ⟨479, true, (178031/1000000)⟩⟩, ⟨.polynomial 15, [70, 9, 29, 107, 86], ⟨59, true, (39693/250000)⟩⟩, ⟨.polynomial 16, [126, 77, 122, 29, 102], ⟨129, true, (50547/500000)⟩⟩, ⟨.polynomial 91, [23, 109, 123, 12, 101], ⟨189, true, (7433/62500)⟩⟩, ⟨.polynomial 18, [118, 58, 114, 79, 41], ⟨139, true, (13721/100000)⟩⟩, ⟨.polynomial 112, [62, 51, 120, 15, 61], ⟨268, true, (32451/200000)⟩⟩, ⟨.polynomial 113, [65, 80, 25, 117, 59], ⟨579, true, (21951/125000)⟩⟩]
def state43 : List Endpoint := [⟨579, true, (21951/125000)⟩, ⟨268, true, (32451/200000)⟩, ⟨139, true, (13721/100000)⟩, ⟨189, true, (7433/62500)⟩, ⟨129, true, (50547/500000)⟩, ⟨59, true, (39693/250000)⟩, ⟨479, true, (178031/1000000)⟩, ⟨147, true, (164353/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨579, true, (21951/125000)⟩, ⟨268, true, (32451/200000)⟩, ⟨139, true, (13721/100000)⟩, ⟨189, true, (7433/62500)⟩, ⟨129, true, (50547/500000)⟩, ⟨59, true, (39693/250000)⟩, ⟨479, true, (178031/1000000)⟩, ⟨147, true, (164353/1000000)⟩, ⟨138, true, (125943/1000000)⟩, ⟨38, true, (52379/500000)⟩, ⟨126, true, (55077/500000)⟩, ⟨234, true, (157301/1000000)⟩, ⟨68, true, (3949/25000)⟩, ⟨36, true, (170111/1000000)⟩, ⟨28, true, (27183/250000)⟩, ⟨359, true, (401011/1000000)⟩, ⟨356, true, (388897/1000000)⟩, ⟨346, true, (175591/500000)⟩, ⟨289, true, (206603/500000)⟩, ⟨279, true, (176641/500000)⟩, ⟨239, true, (15351/40000)⟩, ⟨235, true, (362291/1000000)⟩, ⟨89, true, (84389/200000)⟩, ⟨79, true, (43301/125000)⟩, ⟨17, true, (33769/100000)⟩, ⟨48, true, (10257/25000)⟩, ⟨14, true, (426131/1000000)⟩, ⟨57, false, (270607/500000)⟩, ⟨249, true, (747177/1000000)⟩, ⟨124, true, (142907/200000)⟩, ⟨58, true, (356081/500000)⟩, ⟨35, true, (747681/1000000)⟩, ⟨367, true, (147831/1000000)⟩, ⟨137, true, (22763/125000)⟩, ⟨237, true, (176291/1000000)⟩, ⟨37, true, (242281/1000000)⟩, ⟨167, true, (22937/200000)⟩, ⟨478, true, (65323/500000)⟩, ⟨16, true, (26001/200000)⟩, ⟨369, false, (92771/250000)⟩, ⟨378, true, (24073/250000)⟩, ⟨679, true, (147327/1000000)⟩, ⟨469, true, (246859/1000000)⟩, ⟨689, true, (158469/1000000)⟩, ⟨379, false, (171177/500000)⟩, ⟨78, false, (409713/1000000)⟩, ⟨169, true, (48657/500000)⟩, ⟨246, true, (59791/200000)⟩, ⟨57, true, (167033/500000)⟩, ⟨45, true, (196151/500000)⟩, ⟨24, true, (338147/1000000)⟩, ⟨156, true, (103/625)⟩, ⟨17, false, (589411/1000000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨39, false, (51520328839/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 48, 49, 53, 58, 59, 61, 64, 66, 67, 68, 73, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 133] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 19, [9, 78, 30, 82, 68], ⟨358, true, (3153/31250)⟩⟩, ⟨.polynomial 105, [10, 75, 23, 41, 46], ⟨389, true, (24589/200000)⟩⟩, ⟨.polynomial 20, [30, 77, 6, 79, 61], ⟨149, true, (1637/15625)⟩⟩, ⟨.polynomial 106, [43, 8, 77, 34, 1, 51, 69], ⟨379, true, (71817/500000)⟩⟩, ⟨.polynomial 25, [83, 32, 50, 15, 6, 51, 66], ⟨369, true, (143543/1000000)⟩⟩, ⟨.polynomial 26, [88, 89, 84, 33, 22, 9, 68], ⟨146, true, (205359/1000000)⟩⟩, ⟨.polynomial 28, [80, 37, 28, 86, 29, 5, 62], ⟨78, true, (95437/500000)⟩⟩, ⟨.polynomial 29, [56, 86, 96, 90, 98, 88, 79], ⟨456, true, (12909/62500)⟩⟩]
def state44 : List Endpoint := [⟨456, true, (12909/62500)⟩, ⟨78, true, (95437/500000)⟩, ⟨146, true, (205359/1000000)⟩, ⟨369, true, (143543/1000000)⟩, ⟨379, true, (71817/500000)⟩, ⟨149, true, (1637/15625)⟩, ⟨389, true, (24589/200000)⟩, ⟨358, true, (3153/31250)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 30, [97, 41, 95, 89, 56, 87, 80], ⟨567, true, (7439/50000)⟩⟩, ⟨.polynomial 94, [84, 22, 97, 25, 14, 88, 48], ⟨15, true, (179887/1000000)⟩⟩, ⟨.polynomial 95, [59, 50, 88, 45, 35, 90, 76], ⟨347, true, (56169/500000)⟩⟩, ⟨.polynomial 34, [10, 49, 41, 90, 20, 62, 84], ⟨168, true, (4409/40000)⟩⟩, ⟨.polynomial 107, [43, 58, 27, 50, 17, 91, 83], ⟨156, true, (8539/50000)⟩⟩, ⟨.polynomial 97, [63, 59, 39, 97, 105, 55, 75], ⟨69, true, (2179/20000)⟩⟩, ⟨.polynomial 38, [25, 88, 42, 54, 34, 51, 71], ⟨278, true, (167377/1000000)⟩⟩, ⟨.polynomial 39, [44, 89, 12, 0, 19, 52, 75], ⟨178, true, (11089/100000)⟩⟩]
def state45 : List Endpoint := [⟨178, true, (11089/100000)⟩, ⟨278, true, (167377/1000000)⟩, ⟨69, true, (2179/20000)⟩, ⟨156, true, (8539/50000)⟩, ⟨168, true, (4409/40000)⟩, ⟨347, true, (56169/500000)⟩, ⟨15, true, (179887/1000000)⟩, ⟨567, true, (7439/50000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 98, [27, 90, 98, 35, 102, 22, 60], ⟨248, true, (187061/1000000)⟩⟩, ⟨.polynomial 41, [67, 91, 102, 39, 107, 35, 72], ⟨27, true, (7923/50000)⟩⟩, ⟨.polynomial 99, [65, 92, 94, 36, 103, 61, 73], ⟨267, true, (117583/1000000)⟩⟩, ⟨.polynomial 43, [1, 109, 104], ⟨24, true, (17223/50000)⟩⟩, ⟨.polynomial 45, [33, 6, 15], ⟨39, true, (105651/250000)⟩⟩, ⟨.polynomial 46, [112, 110, 13], ⟨45, true, (12267/31250)⟩⟩, ⟨.polynomial 48, [112, 15, 59], ⟨48, true, (10363/25000)⟩⟩, ⟨.polynomial 49, [112, 110, 14], ⟨57, true, (16739/50000)⟩⟩]
def state46 : List Endpoint := [⟨57, true, (16739/50000)⟩, ⟨48, true, (10363/25000)⟩, ⟨45, true, (12267/31250)⟩, ⟨39, true, (105651/250000)⟩, ⟨24, true, (17223/50000)⟩, ⟨267, true, (117583/1000000)⟩, ⟨27, true, (7923/50000)⟩, ⟨248, true, (187061/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 50, [36, 10, 67], ⟨89, true, (425379/1000000)⟩⟩, ⟨.polynomial 101, [110, 6, 101], ⟨246, true, (303583/1000000)⟩⟩, ⟨.polynomial 108, [0, 86, 110], ⟨469, false, (59989/125000)⟩⟩, ⟨.polynomial 56, [37, 8, 63], ⟨127, true, (171211/500000)⟩⟩, ⟨.polynomial 109, [38, 29, 16], ⟨128, true, (191317/500000)⟩⟩, ⟨.polynomial 57, [10, 113, 70], ⟨279, true, (35791/100000)⟩⟩, ⟨.polynomial 58, [19, 26, 36], ⟨349, true, (434003/1000000)⟩⟩, ⟨.polynomial 59, [111, 63, 22], ⟨356, true, (389611/1000000)⟩⟩]
def state47 : List Endpoint := [⟨356, true, (389611/1000000)⟩, ⟨349, true, (434003/1000000)⟩, ⟨279, true, (35791/100000)⟩, ⟨128, true, (191317/500000)⟩, ⟨127, true, (171211/500000)⟩, ⟨469, false, (59989/125000)⟩, ⟨246, true, (303583/1000000)⟩, ⟨89, true, (425379/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 60, [112, 28, 32], ⟨359, true, (206121/500000)⟩⟩, ⟨.polynomial 61, [70, 39, 107], ⟨489, true, (401677/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [107, 2, 123, 47, 122, 36, 109], ⟨169, true, (9769/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [108, 115, 11, 70, 108], ⟨37, false, (89743/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [109, 116, 12, 71, 45, 102], ⟨78, false, (204351/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [110, 117, 13, 72, 16, 93], ⟨379, false, (170323/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [111, 118, 14, 73, 28, 119], ⟨157, true, (112609/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [112, 119, 15, 74, 69, 38], ⟨578, true, (114101/1000000)⟩⟩]
def state48 : List Endpoint := [⟨578, true, (114101/1000000)⟩, ⟨157, true, (112609/500000)⟩, ⟨379, false, (170323/500000)⟩, ⟨78, false, (204351/500000)⟩, ⟨37, false, (89743/200000)⟩, ⟨169, true, (9769/100000)⟩, ⟨489, true, (401677/1000000)⟩, ⟨359, true, (206121/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨578, true, (114101/1000000)⟩, ⟨157, true, (112609/500000)⟩, ⟨379, false, (170323/500000)⟩, ⟨78, false, (204351/500000)⟩, ⟨37, false, (89743/200000)⟩, ⟨169, true, (9769/100000)⟩, ⟨489, true, (401677/1000000)⟩, ⟨359, true, (206121/500000)⟩, ⟨356, true, (389611/1000000)⟩, ⟨349, true, (434003/1000000)⟩, ⟨279, true, (35791/100000)⟩, ⟨128, true, (191317/500000)⟩, ⟨127, true, (171211/500000)⟩, ⟨469, false, (59989/125000)⟩, ⟨246, true, (303583/1000000)⟩, ⟨89, true, (425379/1000000)⟩, ⟨57, true, (16739/50000)⟩, ⟨48, true, (10363/25000)⟩, ⟨45, true, (12267/31250)⟩, ⟨39, true, (105651/250000)⟩, ⟨24, true, (17223/50000)⟩, ⟨267, true, (117583/1000000)⟩, ⟨248, true, (187061/1000000)⟩, ⟨178, true, (11089/100000)⟩, ⟨278, true, (167377/1000000)⟩, ⟨69, true, (2179/20000)⟩, ⟨156, true, (8539/50000)⟩, ⟨168, true, (4409/40000)⟩, ⟨347, true, (56169/500000)⟩, ⟨15, true, (179887/1000000)⟩, ⟨567, true, (7439/50000)⟩, ⟨456, true, (12909/62500)⟩, ⟨78, true, (95437/500000)⟩, ⟨146, true, (205359/1000000)⟩, ⟨369, true, (143543/1000000)⟩, ⟨379, true, (71817/500000)⟩, ⟨149, true, (1637/15625)⟩, ⟨389, true, (24589/200000)⟩, ⟨358, true, (3153/31250)⟩, ⟨579, true, (21951/125000)⟩, ⟨139, true, (13721/100000)⟩, ⟨189, true, (7433/62500)⟩, ⟨129, true, (50547/500000)⟩, ⟨147, true, (164353/1000000)⟩, ⟨138, true, (125943/1000000)⟩, ⟨38, true, (52379/500000)⟩, ⟨126, true, (55077/500000)⟩, ⟨36, true, (170111/1000000)⟩, ⟨28, true, (27183/250000)⟩, ⟨235, true, (362291/1000000)⟩, ⟨17, true, (33769/100000)⟩, ⟨57, false, (270607/500000)⟩, ⟨249, true, (747177/1000000)⟩, ⟨58, true, (356081/500000)⟩, ⟨35, true, (747681/1000000)⟩, ⟨237, true, (176291/1000000)⟩, ⟨37, true, (242281/1000000)⟩, ⟨167, true, (22937/200000)⟩, ⟨16, true, (26001/200000)⟩, ⟨378, true, (24073/250000)⟩, ⟨17, false, (589411/1000000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨39, false, (51520328839/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 47, 48, 49, 50, 53, 54, 61, 64, 67, 68, 70, 71, 74, 75, 76, 78, 80, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [80, 87, 16, 56, 95, 40, 82], ⟨179, true, (54943/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 87, 59, 48, 33, 60, 24], ⟨678, true, (56691/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [81, 88, 60, 49, 17, 39, 43], ⟨689, true, (162901/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [80, 34, 99, 101, 20, 56], ⟨68, true, (39639/250000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [55, 34, 98, 100, 104, 53, 59], ⟨236, true, (76793/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,8, false⟩, [65, 62, 99, 63, 53, 16, 29], ⟨268, true, (41221/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [77, 92, 52, 1, 58, 15, 42], ⟨469, true, (782/3125)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [78, 93, 53, 2, 17, 42, 6], ⟨679, true, (37617/250000)⟩⟩]
def state49 : List Endpoint := [⟨679, true, (37617/250000)⟩, ⟨469, true, (782/3125)⟩, ⟨268, true, (41221/250000)⟩, ⟨236, true, (76793/500000)⟩, ⟨68, true, (39639/250000)⟩, ⟨689, true, (162901/1000000)⟩, ⟨678, true, (56691/500000)⟩, ⟨179, true, (54943/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [77, 41, 54, 22, 101, 97, 52], ⟨368, true, (10441/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [78, 52, 21, 101, 102, 98, 53], ⟨378, true, (19299/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [78, 93, 31, 102, 62, 3], ⟨479, true, (178637/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [78, 4, 102, 25, 81, 20], ⟨369, false, (183119/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [79, 5, 103, 26, 81, 48], ⟨146, false, (55453/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [80, 2, 23, 105, 80], ⟨279, false, (302429/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 6, 105, 35, 113, 64, 109], ⟨16, true, (65311/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [79, 54, 50, 102, 104, 100, 21], ⟨478, true, (32781/250000)⟩⟩]
def state50 : List Endpoint := [⟨478, true, (32781/250000)⟩, ⟨16, true, (65311/500000)⟩, ⟨279, false, (302429/500000)⟩, ⟨146, false, (55453/125000)⟩, ⟨369, false, (183119/500000)⟩, ⟨479, true, (178637/1000000)⟩, ⟨378, true, (19299/200000)⟩, ⟨368, true, (10441/100000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [79, 97, 5, 0, 49, 43, 21], ⟨167, true, (115483/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [78, 98, 56, 17, 71, 62, 36], ⟨37, true, (61273/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [79, 99, 57, 18, 106, 62, 58], ⟨137, true, (184033/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [80, 100, 58, 19, 27, 10, 53], ⟨367, true, (74841/500000)⟩⟩, ⟨.polynomial 0, [114, 0], ⟨35, true, (187383/250000)⟩⟩, ⟨.polynomial 65, [115, 19], ⟨58, true, (44577/62500)⟩⟩, ⟨.polynomial 66, [105, 5], ⟨124, true, (715333/1000000)⟩⟩, ⟨.polynomial 1, [106, 15], ⟨249, true, (375159/500000)⟩⟩]
def state51 : List Endpoint := [⟨249, true, (375159/500000)⟩, ⟨124, true, (715333/1000000)⟩, ⟨58, true, (44577/62500)⟩, ⟨35, true, (187383/250000)⟩, ⟨367, true, (74841/500000)⟩, ⟨137, true, (184033/1000000)⟩, ⟨37, true, (61273/250000)⟩, ⟨167, true, (115483/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨249, true, (375159/500000)⟩, ⟨124, true, (715333/1000000)⟩, ⟨58, true, (44577/62500)⟩, ⟨35, true, (187383/250000)⟩, ⟨367, true, (74841/500000)⟩, ⟨137, true, (184033/1000000)⟩, ⟨37, true, (61273/250000)⟩, ⟨167, true, (115483/1000000)⟩, ⟨478, true, (32781/250000)⟩, ⟨16, true, (65311/500000)⟩, ⟨146, false, (55453/125000)⟩, ⟨369, false, (183119/500000)⟩, ⟨378, true, (19299/200000)⟩, ⟨679, true, (37617/250000)⟩, ⟨469, true, (782/3125)⟩, ⟨268, true, (41221/250000)⟩, ⟨236, true, (76793/500000)⟩, ⟨68, true, (39639/250000)⟩, ⟨689, true, (162901/1000000)⟩, ⟨678, true, (56691/500000)⟩, ⟨179, true, (54943/500000)⟩, ⟨578, true, (114101/1000000)⟩, ⟨157, true, (112609/500000)⟩, ⟨379, false, (170323/500000)⟩, ⟨78, false, (204351/500000)⟩, ⟨37, false, (89743/200000)⟩, ⟨169, true, (9769/100000)⟩, ⟨359, true, (206121/500000)⟩, ⟨469, false, (59989/125000)⟩, ⟨246, true, (303583/1000000)⟩, ⟨57, true, (16739/50000)⟩, ⟨45, true, (12267/31250)⟩, ⟨24, true, (17223/50000)⟩, ⟨267, true, (117583/1000000)⟩, ⟨248, true, (187061/1000000)⟩, ⟨178, true, (11089/100000)⟩, ⟨69, true, (2179/20000)⟩, ⟨156, true, (8539/50000)⟩, ⟨168, true, (4409/40000)⟩, ⟨347, true, (56169/500000)⟩, ⟨15, true, (179887/1000000)⟩, ⟨567, true, (7439/50000)⟩, ⟨78, true, (95437/500000)⟩, ⟨146, true, (205359/1000000)⟩, ⟨369, true, (143543/1000000)⟩, ⟨379, true, (71817/500000)⟩, ⟨149, true, (1637/15625)⟩, ⟨358, true, (3153/31250)⟩, ⟨579, true, (21951/125000)⟩, ⟨129, true, (50547/500000)⟩, ⟨36, true, (170111/1000000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨39, false, (51520328839/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 37, 38, 40, 42, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 62, 63, 66, 71, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 69, [70, 6, 77], ⟨57, false, (538403/1000000)⟩⟩, ⟨.polynomial 70, [51, 10, 77], ⟨13, true, (393733/1000000)⟩⟩, ⟨.polynomial 71, [90, 11, 45], ⟨14, true, (428981/1000000)⟩⟩, ⟨.polynomial 72, [90, 45, 11], ⟨48, true, (207499/500000)⟩⟩, ⟨.polynomial 73, [13, 88, 11], ⟨17, true, (67821/200000)⟩⟩, ⟨.polynomial 74, [14, 22, 43], ⟨18, true, (399403/1000000)⟩⟩, ⟨.polynomial 75, [90, 42, 19], ⟨79, true, (176209/500000)⟩⟩, ⟨.polynomial 76, [24, 43, 25], ⟨89, true, (430407/1000000)⟩⟩]
def state52 : List Endpoint := [⟨89, true, (430407/1000000)⟩, ⟨79, true, (176209/500000)⟩, ⟨18, true, (399403/1000000)⟩, ⟨17, true, (67821/200000)⟩, ⟨48, true, (207499/500000)⟩, ⟨14, true, (428981/1000000)⟩, ⟨13, true, (393733/1000000)⟩, ⟨57, false, (538403/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 79, [24, 89, 52], ⟨239, true, (390129/1000000)⟩⟩, ⟨.polynomial 81, [42, 90, 22], ⟨279, true, (361051/1000000)⟩⟩, ⟨.polynomial 82, [25, 91, 28], ⟨289, true, (84157/200000)⟩⟩, ⟨.polynomial 83, [50, 15, 84], ⟨346, true, (17751/50000)⟩⟩, ⟨.polynomial 84, [89, 16, 53], ⟨356, true, (195731/500000)⟩⟩, ⟨.polynomial 85, [86, 21, 32], ⟨468, true, (168753/500000)⟩⟩, ⟨.polynomial 87, [36, 35, 49], ⟨158, true, (450209/1000000)⟩⟩, ⟨.polynomial 88, [36, 63, 86], ⟨589, true, (382709/1000000)⟩⟩]
def state53 : List Endpoint := [⟨589, true, (382709/1000000)⟩, ⟨158, true, (450209/1000000)⟩, ⟨468, true, (168753/500000)⟩, ⟨356, true, (195731/500000)⟩, ⟨346, true, (17751/50000)⟩, ⟨289, true, (84157/200000)⟩, ⟨279, true, (361051/1000000)⟩, ⟨239, true, (390129/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 103, [19, 100, 22, 102, 15], ⟨36, true, (42951/250000)⟩⟩, ⟨.polynomial 8, [105, 19, 13, 103, 84], ⟨68, true, (79387/500000)⟩⟩, ⟨.polynomial 110, [101, 18, 9, 52, 73], ⟨234, true, (162873/1000000)⟩⟩, ⟨.polynomial 9, [20, 100, 48, 68, 76], ⟨126, true, (22183/200000)⟩⟩, ⟨.polynomial 10, [110, 67, 23, 103, 82], ⟨38, true, (52517/500000)⟩⟩, ⟨.polynomial 111, [19, 33, 0, 26, 46], ⟨138, true, (127749/1000000)⟩⟩, ⟨.polynomial 104, [23, 95, 104, 65, 80], ⟨147, true, (5153/31250)⟩⟩, ⟨.polynomial 13, [105, 37, 23, 96, 81], ⟨479, true, (112/625)⟩⟩]
def state54 : List Endpoint := [⟨479, true, (112/625)⟩, ⟨147, true, (5153/31250)⟩, ⟨138, true, (127749/1000000)⟩, ⟨38, true, (52517/500000)⟩, ⟨126, true, (22183/200000)⟩, ⟨234, true, (162873/1000000)⟩, ⟨68, true, (79387/500000)⟩, ⟨36, true, (42951/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 114, [27, 99, 55, 71, 87], ⟨345, true, (24943/200000)⟩⟩, ⟨.polynomial 15, [65, 9, 27, 97, 77], ⟨59, true, (164309/1000000)⟩⟩, ⟨.polynomial 16, [115, 72, 111, 27, 92], ⟨129, true, (12661/125000)⟩⟩, ⟨.polynomial 91, [21, 99, 112, 12, 91], ⟨189, true, (119719/1000000)⟩⟩, ⟨.polynomial 18, [108, 54, 104, 74, 38], ⟨139, true, (13951/100000)⟩⟩, ⟨.polynomial 115, [58, 73, 110, 17, 57], ⟨236, true, (399/2500)⟩⟩, ⟨.polynomial 112, [59, 48, 111, 16, 58], ⟨268, true, (168451/1000000)⟩⟩, ⟨.polynomial 113, [61, 76, 24, 108, 56], ⟨579, true, (45051/250000)⟩⟩]
def state55 : List Endpoint := [⟨579, true, (45051/250000)⟩, ⟨268, true, (168451/1000000)⟩, ⟨236, true, (399/2500)⟩, ⟨139, true, (13951/100000)⟩, ⟨189, true, (119719/1000000)⟩, ⟨129, true, (12661/125000)⟩, ⟨59, true, (164309/1000000)⟩, ⟨345, true, (24943/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨579, true, (45051/250000)⟩, ⟨268, true, (168451/1000000)⟩, ⟨236, true, (399/2500)⟩, ⟨139, true, (13951/100000)⟩, ⟨189, true, (119719/1000000)⟩, ⟨129, true, (12661/125000)⟩, ⟨59, true, (164309/1000000)⟩, ⟨345, true, (24943/200000)⟩, ⟨479, true, (112/625)⟩, ⟨147, true, (5153/31250)⟩, ⟨138, true, (127749/1000000)⟩, ⟨38, true, (52517/500000)⟩, ⟨126, true, (22183/200000)⟩, ⟨234, true, (162873/1000000)⟩, ⟨68, true, (79387/500000)⟩, ⟨36, true, (42951/250000)⟩, ⟨356, true, (195731/500000)⟩, ⟨346, true, (17751/50000)⟩, ⟨289, true, (84157/200000)⟩, ⟨279, true, (361051/1000000)⟩, ⟨89, true, (430407/1000000)⟩, ⟨79, true, (176209/500000)⟩, ⟨17, true, (67821/200000)⟩, ⟨48, true, (207499/500000)⟩, ⟨14, true, (428981/1000000)⟩, ⟨249, true, (375159/500000)⟩, ⟨124, true, (715333/1000000)⟩, ⟨58, true, (44577/62500)⟩, ⟨35, true, (187383/250000)⟩, ⟨367, true, (74841/500000)⟩, ⟨137, true, (184033/1000000)⟩, ⟨37, true, (61273/250000)⟩, ⟨167, true, (115483/1000000)⟩, ⟨478, true, (32781/250000)⟩, ⟨16, true, (65311/500000)⟩, ⟨369, false, (183119/500000)⟩, ⟨378, true, (19299/200000)⟩, ⟨679, true, (37617/250000)⟩, ⟨469, true, (782/3125)⟩, ⟨689, true, (162901/1000000)⟩, ⟨179, true, (54943/500000)⟩, ⟨379, false, (170323/500000)⟩, ⟨78, false, (204351/500000)⟩, ⟨169, true, (9769/100000)⟩, ⟨359, true, (206121/500000)⟩, ⟨246, true, (303583/1000000)⟩, ⟨57, true, (16739/50000)⟩, ⟨45, true, (12267/31250)⟩, ⟨24, true, (17223/50000)⟩, ⟨248, true, (187061/1000000)⟩, ⟨156, true, (8539/50000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨39, false, (51520328839/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 24, 25, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 50, 52, 55, 56, 58, 59, 61, 62, 63, 64, 66, 69, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 19, [11, 74, 27, 78, 64], ⟨358, true, (50531/500000)⟩⟩, ⟨.polynomial 105, [12, 71, 21, 37, 43], ⟨389, true, (1569/12500)⟩⟩, ⟨.polynomial 20, [27, 73, 7, 75, 57], ⟨149, true, (5259/50000)⟩⟩, ⟨.polynomial 106, [39, 9, 73, 31, 1, 49, 65], ⟨379, true, (3639/25000)⟩⟩, ⟨.polynomial 25, [79, 29, 47, 17, 7, 49, 62], ⟨369, true, (29217/200000)⟩⟩, ⟨.polynomial 116, [75, 31, 9, 86, 45, 54, 61], ⟨178, true, (56027/500000)⟩⟩, ⟨.polynomial 26, [85, 86, 81, 31, 23, 11, 65], ⟨146, true, (103177/500000)⟩⟩, ⟨.polynomial 28, [77, 35, 27, 83, 28, 6, 60], ⟨78, true, (193031/1000000)⟩⟩]
def state56 : List Endpoint := [⟨78, true, (193031/1000000)⟩, ⟨146, true, (103177/500000)⟩, ⟨178, true, (56027/500000)⟩, ⟨369, true, (29217/200000)⟩, ⟨379, true, (3639/25000)⟩, ⟨149, true, (5259/50000)⟩, ⟨389, true, (1569/12500)⟩, ⟨358, true, (50531/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 29, [55, 83, 93, 87, 95, 85, 76], ⟨456, true, (206579/1000000)⟩⟩, ⟨.polynomial 30, [94, 39, 92, 86, 55, 84, 77], ⟨567, true, (149153/1000000)⟩⟩, ⟨.polynomial 94, [81, 25, 94, 26, 16, 85, 45], ⟨15, true, (36951/200000)⟩⟩, ⟨.polynomial 95, [58, 47, 85, 42, 34, 87, 73], ⟨347, true, (56627/500000)⟩⟩, ⟨.polynomial 34, [11, 46, 39, 87, 23, 62, 81], ⟨168, true, (111203/1000000)⟩⟩, ⟨.polynomial 107, [41, 56, 57, 47, 19, 88, 80], ⟨156, true, (174071/1000000)⟩⟩, ⟨.polynomial 97, [62, 57, 38, 94, 102, 52, 72], ⟨69, true, (5523/50000)⟩⟩, ⟨.polynomial 98, [28, 85, 93, 34, 97, 23, 56], ⟨248, true, (4799/25000)⟩⟩]
def state57 : List Endpoint := [⟨248, true, (4799/25000)⟩, ⟨69, true, (5523/50000)⟩, ⟨156, true, (174071/1000000)⟩, ⟨168, true, (111203/1000000)⟩, ⟨347, true, (56627/500000)⟩, ⟨15, true, (36951/200000)⟩, ⟨567, true, (149153/1000000)⟩, ⟨456, true, (206579/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 41, [64, 86, 97, 36, 102, 34, 68], ⟨27, true, (161479/1000000)⟩⟩, ⟨.polynomial 99, [62, 87, 89, 35, 98, 56, 69], ⟨267, true, (11983/100000)⟩⟩, ⟨.polynomial 43, [1, 104, 99], ⟨24, true, (347479/1000000)⟩⟩, ⟨.polynomial 45, [34, 4, 14], ⟨39, true, (428349/1000000)⟩⟩, ⟨.polynomial 46, [107, 105, 11], ⟨45, true, (392579/1000000)⟩⟩, ⟨.polynomial 48, [107, 13, 54], ⟨48, true, (83431/200000)⟩⟩, ⟨.polynomial 49, [107, 105, 12], ⟨57, true, (335153/1000000)⟩⟩, ⟨.polynomial 50, [37, 8, 62], ⟨89, true, (86427/200000)⟩⟩]
def state58 : List Endpoint := [⟨89, true, (86427/200000)⟩, ⟨57, true, (335153/1000000)⟩, ⟨48, true, (83431/200000)⟩, ⟨45, true, (392579/1000000)⟩, ⟨39, true, (428349/1000000)⟩, ⟨24, true, (347479/1000000)⟩, ⟨267, true, (11983/100000)⟩, ⟨27, true, (161479/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 53, [26, 104, 19], ⟨239, true, (79737/200000)⟩⟩, ⟨.polynomial 101, [106, 7, 97], ⟨246, true, (30583/100000)⟩⟩, ⟨.polynomial 108, [0, 82, 106], ⟨469, false, (95533/200000)⟩⟩, ⟨.polynomial 56, [39, 9, 59], ⟨127, true, (86557/250000)⟩⟩, ⟨.polynomial 57, [10, 108, 65], ⟨279, true, (181649/500000)⟩⟩, ⟨.polynomial 58, [17, 25, 37], ⟨349, true, (219007/500000)⟩⟩, ⟨.polynomial 59, [106, 59, 20], ⟨356, true, (78367/200000)⟩⟩, ⟨.polynomial 60, [107, 27, 31], ⟨359, true, (104691/250000)⟩⟩]
def state59 : List Endpoint := [⟨359, true, (104691/250000)⟩, ⟨356, true, (78367/200000)⟩, ⟨349, true, (219007/500000)⟩, ⟨279, true, (181649/500000)⟩, ⟨127, true, (86557/250000)⟩, ⟨469, false, (95533/200000)⟩, ⟨246, true, (30583/100000)⟩, ⟨239, true, (79737/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨359, true, (104691/250000)⟩, ⟨356, true, (78367/200000)⟩, ⟨349, true, (219007/500000)⟩, ⟨279, true, (181649/500000)⟩, ⟨127, true, (86557/250000)⟩, ⟨469, false, (95533/200000)⟩, ⟨246, true, (30583/100000)⟩, ⟨239, true, (79737/200000)⟩, ⟨89, true, (86427/200000)⟩, ⟨57, true, (335153/1000000)⟩, ⟨48, true, (83431/200000)⟩, ⟨45, true, (392579/1000000)⟩, ⟨39, true, (428349/1000000)⟩, ⟨24, true, (347479/1000000)⟩, ⟨267, true, (11983/100000)⟩, ⟨248, true, (4799/25000)⟩, ⟨69, true, (5523/50000)⟩, ⟨156, true, (174071/1000000)⟩, ⟨168, true, (111203/1000000)⟩, ⟨347, true, (56627/500000)⟩, ⟨15, true, (36951/200000)⟩, ⟨567, true, (149153/1000000)⟩, ⟨456, true, (206579/1000000)⟩, ⟨78, true, (193031/1000000)⟩, ⟨146, true, (103177/500000)⟩, ⟨178, true, (56027/500000)⟩, ⟨369, true, (29217/200000)⟩, ⟨379, true, (3639/25000)⟩, ⟨149, true, (5259/50000)⟩, ⟨389, true, (1569/12500)⟩, ⟨358, true, (50531/500000)⟩, ⟨579, true, (45051/250000)⟩, ⟨268, true, (168451/1000000)⟩, ⟨236, true, (399/2500)⟩, ⟨139, true, (13951/100000)⟩, ⟨189, true, (119719/1000000)⟩, ⟨129, true, (12661/125000)⟩, ⟨345, true, (24943/200000)⟩, ⟨479, true, (112/625)⟩, ⟨147, true, (5153/31250)⟩, ⟨138, true, (127749/1000000)⟩, ⟨38, true, (52517/500000)⟩, ⟨126, true, (22183/200000)⟩, ⟨36, true, (42951/250000)⟩, ⟨17, true, (67821/200000)⟩, ⟨249, true, (375159/500000)⟩, ⟨58, true, (44577/62500)⟩, ⟨35, true, (187383/250000)⟩, ⟨37, true, (61273/250000)⟩, ⟨478, true, (32781/250000)⟩, ⟨16, true, (65311/500000)⟩, ⟨378, true, (19299/200000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 47, 54, 57, 59, 60, 63, 65, 66, 68, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 61, [49, 38, 70], ⟨489, true, (100831/250000)⟩⟩, ⟨.polynomial 117, [38], ⟨135, false, (175057/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 3, 87, 45, 86, 36, 73], ⟨169, true, (48967/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [72, 79, 12, 51, 72], ⟨37, false, (224171/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [73, 80, 13, 52, 45, 67], ⟨78, false, (408179/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [74, 81, 14, 53, 17, 59], ⟨379, false, (84929/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [75, 82, 15, 54, 26, 83], ⟨157, true, (45193/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [76, 83, 16, 55, 53, 37], ⟨578, true, (114321/1000000)⟩⟩]
def state60 : List Endpoint := [⟨578, true, (114321/1000000)⟩, ⟨157, true, (45193/200000)⟩, ⟨379, false, (84929/250000)⟩, ⟨78, false, (408179/1000000)⟩, ⟨37, false, (224171/500000)⟩, ⟨169, true, (48967/500000)⟩, ⟨135, false, (175057/200000)⟩, ⟨489, true, (100831/250000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [77, 84, 17, 56, 92, 42, 79], ⟨179, true, (1731/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [77, 84, 59, 52, 32, 60, 34], ⟨678, true, (28537/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [78, 85, 60, 53, 18, 39, 45], ⟨689, true, (16489/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [78, 33, 96, 98, 21, 57], ⟨68, true, (79539/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [73, 87, 54, 45, 57, 14, 40], ⟨469, true, (252021/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 88, 55, 46, 16, 40, 4], ⟨679, true, (15221/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 38, 56, 20, 96, 92, 54], ⟨368, true, (26281/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [74, 54, 19, 96, 97, 93, 55], ⟨378, true, (96687/1000000)⟩⟩]
def state61 : List Endpoint := [⟨378, true, (96687/1000000)⟩, ⟨368, true, (26281/250000)⟩, ⟨679, true, (15221/100000)⟩, ⟨469, true, (252021/1000000)⟩, ⟨68, true, (79539/500000)⟩, ⟨689, true, (16489/100000)⟩, ⟨678, true, (28537/250000)⟩, ⟨179, true, (1731/15625)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [74, 88, 30, 97, 61, 3], ⟨479, true, (179519/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [74, 4, 97, 23, 77, 19], ⟨369, false, (181941/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [75, 5, 98, 24, 77, 46], ⟨146, false, (88193/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [76, 2, 22, 100, 76], ⟨279, false, (75497/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 6, 100, 34, 108, 64, 104], ⟨16, true, (26179/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [75, 52, 48, 97, 99, 95, 20], ⟨478, true, (131327/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [75, 92, 5, 0, 46, 40, 19], ⟨167, true, (23207/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [75, 93, 54, 15, 70, 64, 35], ⟨37, true, (246597/1000000)⟩⟩]
def state62 : List Endpoint := [⟨37, true, (246597/1000000)⟩, ⟨167, true, (23207/200000)⟩, ⟨478, true, (131327/1000000)⟩, ⟨16, true, (26179/200000)⟩, ⟨279, false, (75497/125000)⟩, ⟨146, false, (88193/200000)⟩, ⟨369, false, (181941/500000)⟩, ⟨479, true, (179519/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [76, 94, 55, 16, 101, 64, 58], ⟨137, true, (2321/12500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [77, 95, 56, 17, 26, 10, 51], ⟨367, true, (150919/1000000)⟩⟩, ⟨.polynomial 0, [109, 0], ⟨35, true, (750769/1000000)⟩⟩, ⟨.polynomial 65, [110, 17], ⟨58, true, (356999/500000)⟩⟩, ⟨.polynomial 66, [100, 5], ⟨124, true, (143177/200000)⟩⟩, ⟨.polynomial 1, [101, 15], ⟨249, true, (37603/50000)⟩⟩, ⟨.polynomial 69, [99, 6, 106], ⟨57, false, (268449/500000)⟩⟩, ⟨.polynomial 70, [74, 10, 106], ⟨13, true, (395699/1000000)⟩⟩]
def state63 : List Endpoint := [⟨13, true, (395699/1000000)⟩, ⟨57, false, (268449/500000)⟩, ⟨249, true, (37603/50000)⟩, ⟨124, true, (143177/200000)⟩, ⟨58, true, (356999/500000)⟩, ⟨35, true, (750769/1000000)⟩, ⟨367, true, (150919/1000000)⟩, ⟨137, true, (2321/12500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨13, true, (395699/1000000)⟩, ⟨57, false, (268449/500000)⟩, ⟨249, true, (37603/50000)⟩, ⟨124, true, (143177/200000)⟩, ⟨58, true, (356999/500000)⟩, ⟨35, true, (750769/1000000)⟩, ⟨367, true, (150919/1000000)⟩, ⟨137, true, (2321/12500)⟩, ⟨37, true, (246597/1000000)⟩, ⟨167, true, (23207/200000)⟩, ⟨478, true, (131327/1000000)⟩, ⟨16, true, (26179/200000)⟩, ⟨146, false, (88193/200000)⟩, ⟨369, false, (181941/500000)⟩, ⟨378, true, (96687/1000000)⟩, ⟨679, true, (15221/100000)⟩, ⟨469, true, (252021/1000000)⟩, ⟨68, true, (79539/500000)⟩, ⟨689, true, (16489/100000)⟩, ⟨678, true, (28537/250000)⟩, ⟨179, true, (1731/15625)⟩, ⟨578, true, (114321/1000000)⟩, ⟨157, true, (45193/200000)⟩, ⟨379, false, (84929/250000)⟩, ⟨78, false, (408179/1000000)⟩, ⟨37, false, (224171/500000)⟩, ⟨169, true, (48967/500000)⟩, ⟨135, false, (175057/200000)⟩, ⟨359, true, (104691/250000)⟩, ⟨469, false, (95533/200000)⟩, ⟨246, true, (30583/100000)⟩, ⟨239, true, (79737/200000)⟩, ⟨57, true, (335153/1000000)⟩, ⟨45, true, (392579/1000000)⟩, ⟨24, true, (347479/1000000)⟩, ⟨267, true, (11983/100000)⟩, ⟨248, true, (4799/25000)⟩, ⟨69, true, (5523/50000)⟩, ⟨156, true, (174071/1000000)⟩, ⟨168, true, (111203/1000000)⟩, ⟨347, true, (56627/500000)⟩, ⟨15, true, (36951/200000)⟩, ⟨567, true, (149153/1000000)⟩, ⟨78, true, (193031/1000000)⟩, ⟨146, true, (103177/500000)⟩, ⟨178, true, (56027/500000)⟩, ⟨369, true, (29217/200000)⟩, ⟨379, true, (3639/25000)⟩, ⟨149, true, (5259/50000)⟩, ⟨358, true, (50531/500000)⟩, ⟨268, true, (168451/1000000)⟩, ⟨129, true, (12661/125000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 37, 38, 39, 41, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 62, 64, 68, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 71, [87, 11, 44], ⟨14, true, (430249/1000000)⟩⟩, ⟨.polynomial 72, [87, 44, 11], ⟨48, true, (208679/500000)⟩⟩, ⟨.polynomial 73, [13, 85, 11], ⟨17, true, (33993/100000)⟩⟩, ⟨.polynomial 74, [14, 20, 42], ⟨18, true, (50147/125000)⟩⟩, ⟨.polynomial 75, [87, 41, 19], ⟨79, true, (35567/100000)⟩⟩, ⟨.polynomial 76, [22, 42, 23], ⟨89, true, (108607/250000)⟩⟩, ⟨.polynomial 81, [41, 86, 21], ⟨279, true, (4563/12500)⟩⟩, ⟨.polynomial 82, [57, 87, 25], ⟨289, true, (426341/1000000)⟩⟩]
def state64 : List Endpoint := [⟨289, true, (426341/1000000)⟩, ⟨279, true, (4563/12500)⟩, ⟨89, true, (108607/250000)⟩, ⟨79, true, (35567/100000)⟩, ⟨18, true, (50147/125000)⟩, ⟨17, true, (33993/100000)⟩, ⟨48, true, (208679/500000)⟩, ⟨14, true, (430249/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 83, [48, 14, 80], ⟨346, true, (357173/1000000)⟩⟩, ⟨.polynomial 84, [85, 15, 51], ⟨356, true, (24567/62500)⟩⟩, ⟨.polynomial 85, [82, 20, 29], ⟨468, true, (13539/40000)⟩⟩, ⟨.polynomial 87, [33, 32, 56], ⟨158, true, (22617/50000)⟩⟩, ⟨.polynomial 103, [17, 95, 20, 97, 13], ⟨36, true, (172761/1000000)⟩⟩, ⟨.polynomial 8, [100, 17, 11, 98, 80], ⟨68, true, (79607/500000)⟩⟩, ⟨.polynomial 110, [96, 16, 45, 50, 69], ⟨234, true, (20889/125000)⟩⟩, ⟨.polynomial 9, [18, 95, 45, 66, 72], ⟨126, true, (1113/10000)⟩⟩]
def state65 : List Endpoint := [⟨126, true, (1113/10000)⟩, ⟨234, true, (20889/125000)⟩, ⟨68, true, (79607/500000)⟩, ⟨36, true, (172761/1000000)⟩, ⟨158, true, (22617/50000)⟩, ⟨468, true, (13539/40000)⟩, ⟨356, true, (24567/62500)⟩, ⟨346, true, (357173/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 10, [105, 65, 21, 98, 78], ⟨38, true, (105207/1000000)⟩⟩, ⟨.polynomial 111, [17, 31, 0, 24, 42], ⟨138, true, (25781/200000)⟩⟩, ⟨.polynomial 104, [21, 90, 99, 62, 76], ⟨147, true, (165173/1000000)⟩⟩, ⟨.polynomial 13, [100, 35, 21, 91, 77], ⟨479, true, (179831/1000000)⟩⟩, ⟨.polynomial 114, [25, 94, 53, 69, 83], ⟨345, true, (4997/40000)⟩⟩, ⟨.polynomial 118, [26, 92, 62, 49, 48], ⟨59, true, (84081/500000)⟩⟩, ⟨.polynomial 16, [110, 70, 106, 25, 88], ⟨129, true, (3169/31250)⟩⟩, ⟨.polynomial 91, [19, 94, 107, 11, 87], ⟨189, true, (12027/100000)⟩⟩]
def state66 : List Endpoint := [⟨189, true, (12027/100000)⟩, ⟨129, true, (3169/31250)⟩, ⟨59, true, (84081/500000)⟩, ⟨345, true, (4997/40000)⟩, ⟨479, true, (179831/1000000)⟩, ⟨147, true, (165173/1000000)⟩, ⟨138, true, (25781/200000)⟩, ⟨38, true, (105207/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 18, [103, 50, 99, 72, 36], ⟨139, true, (70367/500000)⟩⟩, ⟨.polynomial 115, [55, 71, 105, 16, 54], ⟨236, true, (163073/1000000)⟩⟩, ⟨.polynomial 112, [56, 44, 106, 15, 55], ⟨268, true, (10717/62500)⟩⟩, ⟨.polynomial 113, [59, 74, 22, 103, 52], ⟨579, true, (45647/250000)⟩⟩, ⟨.polynomial 19, [11, 102, 32, 106, 93], ⟨358, true, (50589/500000)⟩⟩, ⟨.polynomial 105, [12, 99, 23, 43, 53], ⟨389, true, (203/1600)⟩⟩, ⟨.polynomial 20, [32, 101, 7, 103, 86], ⟨149, true, (10541/100000)⟩⟩, ⟨.polynomial 106, [45, 9, 101, 36, 1, 63, 94], ⟨379, true, (36681/250000)⟩⟩]
def state67 : List Endpoint := [⟨379, true, (36681/250000)⟩, ⟨149, true, (10541/100000)⟩, ⟨389, true, (203/1600)⟩, ⟨358, true, (50589/500000)⟩, ⟨579, true, (45647/250000)⟩, ⟨268, true, (10717/62500)⟩, ⟨236, true, (163073/1000000)⟩, ⟨139, true, (70367/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 25, [107, 34, 58, 17, 7, 62, 91], ⟨369, true, (73787/500000)⟩⟩, ⟨.polynomial 116, [103, 36, 9, 114, 53, 69, 90], ⟨178, true, (56491/500000)⟩⟩, ⟨.polynomial 26, [113, 114, 109, 36, 25, 11, 94], ⟨146, true, (41383/200000)⟩⟩, ⟨.polynomial 28, [105, 40, 29, 111, 30, 6, 89], ⟨78, true, (48543/250000)⟩⟩, ⟨.polynomial 29, [69, 111, 121, 115, 123, 113, 104], ⟨456, true, (25823/125000)⟩⟩, ⟨.polynomial 30, [122, 44, 120, 114, 69, 112, 105], ⟨567, true, (74719/500000)⟩⟩, ⟨.polynomial 94, [109, 25, 122, 28, 16, 113, 51], ⟨15, true, (23449/125000)⟩⟩, ⟨.polynomial 95, [72, 53, 113, 47, 37, 115, 102], ⟨347, true, (56877/500000)⟩⟩]
def state68 : List Endpoint := [⟨347, true, (56877/500000)⟩, ⟨15, true, (23449/125000)⟩, ⟨567, true, (74719/500000)⟩, ⟨456, true, (25823/125000)⟩, ⟨78, true, (48543/250000)⟩, ⟨146, true, (41383/200000)⟩, ⟨178, true, (56491/500000)⟩, ⟨369, true, (73787/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨347, true, (56877/500000)⟩, ⟨15, true, (23449/125000)⟩, ⟨567, true, (74719/500000)⟩, ⟨456, true, (25823/125000)⟩, ⟨78, true, (48543/250000)⟩, ⟨146, true, (41383/200000)⟩, ⟨178, true, (56491/500000)⟩, ⟨369, true, (73787/500000)⟩, ⟨379, true, (36681/250000)⟩, ⟨149, true, (10541/100000)⟩, ⟨389, true, (203/1600)⟩, ⟨358, true, (50589/500000)⟩, ⟨579, true, (45647/250000)⟩, ⟨268, true, (10717/62500)⟩, ⟨236, true, (163073/1000000)⟩, ⟨139, true, (70367/500000)⟩, ⟨189, true, (12027/100000)⟩, ⟨129, true, (3169/31250)⟩, ⟨345, true, (4997/40000)⟩, ⟨479, true, (179831/1000000)⟩, ⟨147, true, (165173/1000000)⟩, ⟨138, true, (25781/200000)⟩, ⟨38, true, (105207/1000000)⟩, ⟨126, true, (1113/10000)⟩, ⟨234, true, (20889/125000)⟩, ⟨68, true, (79607/500000)⟩, ⟨36, true, (172761/1000000)⟩, ⟨289, true, (426341/1000000)⟩, ⟨279, true, (4563/12500)⟩, ⟨89, true, (108607/250000)⟩, ⟨17, true, (33993/100000)⟩, ⟨14, true, (430249/1000000)⟩, ⟨249, true, (37603/50000)⟩, ⟨58, true, (356999/500000)⟩, ⟨35, true, (750769/1000000)⟩, ⟨367, true, (150919/1000000)⟩, ⟨37, true, (246597/1000000)⟩, ⟨167, true, (23207/200000)⟩, ⟨478, true, (131327/1000000)⟩, ⟨16, true, (26179/200000)⟩, ⟨378, true, (96687/1000000)⟩, ⟨679, true, (15221/100000)⟩, ⟨469, true, (252021/1000000)⟩, ⟨689, true, (16489/100000)⟩, ⟨379, false, (84929/250000)⟩, ⟨169, true, (48967/500000)⟩, ⟨246, true, (30583/100000)⟩, ⟨24, true, (347479/1000000)⟩, ⟨156, true, (174071/1000000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 33, 34, 37, 39, 42, 44, 45, 46, 48, 49, 50, 51, 54, 55, 56, 58, 63, 66, 70, 74, 78, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 34, [11, 39, 33, 72, 22, 48, 66], ⟨168, true, (55881/500000)⟩⟩, ⟨.polynomial 97, [48, 46, 32, 78, 86, 43, 57], ⟨69, true, (111217/1000000)⟩⟩, ⟨.polynomial 98, [26, 69, 77, 30, 81, 21, 46], ⟨248, true, (194911/1000000)⟩⟩, ⟨.polynomial 41, [50, 70, 81, 32, 86, 30, 53], ⟨27, true, (8159/50000)⟩⟩, ⟨.polynomial 99, [50, 71, 73, 31, 82, 47, 54], ⟨267, true, (1893/15625)⟩⟩, ⟨.polynomial 43, [1, 88, 83], ⟨24, true, (17459/50000)⟩⟩, ⟨.polynomial 45, [32, 4, 13], ⟨39, true, (6743/15625)⟩⟩, ⟨.polynomial 46, [91, 89, 10], ⟨45, true, (49073/125000)⟩⟩]
def state69 : List Endpoint := [⟨45, true, (49073/125000)⟩, ⟨39, true, (6743/15625)⟩, ⟨24, true, (17459/50000)⟩, ⟨267, true, (1893/15625)⟩, ⟨27, true, (8159/50000)⟩, ⟨248, true, (194911/1000000)⟩, ⟨69, true, (111217/1000000)⟩, ⟨168, true, (55881/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 48, [91, 12, 46], ⟨48, true, (418499/1000000)⟩⟩, ⟨.polynomial 49, [91, 89, 11], ⟨57, true, (167719/500000)⟩⟩, ⟨.polynomial 50, [35, 8, 53], ⟨89, true, (435321/1000000)⟩⟩, ⟨.polynomial 53, [25, 88, 18], ⟨239, true, (403647/1000000)⟩⟩, ⟨.polynomial 101, [90, 7, 81], ⟨246, true, (19197/62500)⟩⟩, ⟨.polynomial 108, [0, 67, 90], ⟨469, false, (476343/1000000)⟩⟩, ⟨.polynomial 56, [37, 9, 51], ⟨127, true, (348487/1000000)⟩⟩, ⟨.polynomial 57, [10, 92, 56], ⟨279, true, (183181/500000)⟩⟩]
def state70 : List Endpoint := [⟨279, true, (183181/500000)⟩, ⟨127, true, (348487/1000000)⟩, ⟨469, false, (476343/1000000)⟩, ⟨246, true, (19197/62500)⟩, ⟨239, true, (403647/1000000)⟩, ⟨89, true, (435321/1000000)⟩, ⟨57, true, (167719/500000)⟩, ⟨48, true, (418499/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 58, [16, 24, 35], ⟨349, true, (440309/1000000)⟩⟩, ⟨.polynomial 59, [90, 52, 19], ⟨356, true, (393357/1000000)⟩⟩, ⟨.polynomial 60, [91, 26, 30], ⟨359, true, (52789/125000)⟩⟩, ⟨.polynomial 61, [57, 38, 86], ⟨489, true, (202079/500000)⟩⟩, ⟨.polynomial 117, [38], ⟨135, false, (35003/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 3, 103, 47, 102, 36, 89], ⟨169, true, (6129/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [88, 95, 12, 58, 88], ⟨37, false, (448057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [89, 96, 13, 59, 16, 74], ⟨379, false, (84783/250000)⟩⟩]
def state71 : List Endpoint := [⟨379, false, (84783/250000)⟩, ⟨37, false, (448057/1000000)⟩, ⟨169, true, (6129/62500)⟩, ⟨135, false, (35003/40000)⟩, ⟨489, true, (202079/500000)⟩, ⟨359, true, (52789/125000)⟩, ⟨356, true, (393357/1000000)⟩, ⟨349, true, (440309/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [90, 97, 14, 60, 25, 98], ⟨157, true, (226441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [91, 98, 15, 61, 58, 36], ⟨578, true, (114479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [92, 99, 16, 62, 107, 41, 94], ⟨179, true, (27817/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [92, 99, 66, 53, 31, 67, 33], ⟨678, true, (114689/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [93, 100, 67, 54, 17, 38, 44], ⟨689, true, (82987/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [93, 32, 111, 113, 20, 62], ⟨68, true, (51/320)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [88, 102, 53, 44, 62, 13, 39], ⟨469, true, (253007/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [89, 103, 54, 45, 15, 39, 4], ⟨679, true, (19149/125000)⟩⟩]
def state72 : List Endpoint := [⟨679, true, (19149/125000)⟩, ⟨469, true, (253007/1000000)⟩, ⟨68, true, (51/320)⟩, ⟨689, true, (82987/500000)⟩, ⟨678, true, (114689/1000000)⟩, ⟨179, true, (27817/250000)⟩, ⟨578, true, (114479/1000000)⟩, ⟨157, true, (226441/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [88, 37, 55, 19, 111, 107, 53], ⟨368, true, (52791/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [89, 53, 18, 111, 112, 108, 54], ⟨378, true, (96809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [89, 103, 29, 112, 66, 3], ⟨479, true, (180007/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [89, 4, 112, 22, 92, 18], ⟨369, false, (362503/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [90, 5, 113, 23, 92, 45], ⟨146, false, (439403/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [91, 2, 21, 115, 91], ⟨279, false, (18859/31250)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 6, 115, 33, 123, 68, 119], ⟨16, true, (32763/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [90, 51, 47, 112, 114, 110, 19], ⟨478, true, (13143/100000)⟩⟩]
def state73 : List Endpoint := [⟨478, true, (13143/100000)⟩, ⟨16, true, (32763/250000)⟩, ⟨279, false, (18859/31250)⟩, ⟨146, false, (439403/1000000)⟩, ⟨369, false, (362503/1000000)⟩, ⟨479, true, (180007/1000000)⟩, ⟨378, true, (96809/1000000)⟩, ⟨368, true, (52791/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨478, true, (13143/100000)⟩, ⟨16, true, (32763/250000)⟩, ⟨146, false, (439403/1000000)⟩, ⟨369, false, (362503/1000000)⟩, ⟨479, true, (180007/1000000)⟩, ⟨378, true, (96809/1000000)⟩, ⟨368, true, (52791/500000)⟩, ⟨679, true, (19149/125000)⟩, ⟨469, true, (253007/1000000)⟩, ⟨68, true, (51/320)⟩, ⟨689, true, (82987/500000)⟩, ⟨678, true, (114689/1000000)⟩, ⟨179, true, (27817/250000)⟩, ⟨578, true, (114479/1000000)⟩, ⟨157, true, (226441/1000000)⟩, ⟨379, false, (84783/250000)⟩, ⟨37, false, (448057/1000000)⟩, ⟨169, true, (6129/62500)⟩, ⟨135, false, (35003/40000)⟩, ⟨359, true, (52789/125000)⟩, ⟨356, true, (393357/1000000)⟩, ⟨469, false, (476343/1000000)⟩, ⟨246, true, (19197/62500)⟩, ⟨239, true, (403647/1000000)⟩, ⟨57, true, (167719/500000)⟩, ⟨45, true, (49073/125000)⟩, ⟨39, true, (6743/15625)⟩, ⟨24, true, (17459/50000)⟩, ⟨267, true, (1893/15625)⟩, ⟨248, true, (194911/1000000)⟩, ⟨69, true, (111217/1000000)⟩, ⟨168, true, (55881/500000)⟩, ⟨347, true, (56877/500000)⟩, ⟨15, true, (23449/125000)⟩, ⟨567, true, (74719/500000)⟩, ⟨456, true, (25823/125000)⟩, ⟨78, true, (48543/250000)⟩, ⟨146, true, (41383/200000)⟩, ⟨178, true, (56491/500000)⟩, ⟨369, true, (73787/500000)⟩, ⟨379, true, (36681/250000)⟩, ⟨149, true, (10541/100000)⟩, ⟨358, true, (50589/500000)⟩, ⟨579, true, (45647/250000)⟩, ⟨268, true, (10717/62500)⟩, ⟨139, true, (70367/500000)⟩, ⟨129, true, (3169/31250)⟩, ⟨138, true, (25781/200000)⟩, ⟨38, true, (105207/1000000)⟩, ⟨36, true, (172761/1000000)⟩, ⟨35, true, (750769/1000000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 26, 27, 28, 30, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 55, 57, 61, 62, 66, 74, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [52, 69, 4, 0, 37, 31, 17], ⟨167, true, (23269/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [52, 70, 44, 14, 51, 49, 27], ⟨37, true, (30937/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [53, 71, 45, 15, 78, 49, 47], ⟨137, true, (186693/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [54, 72, 46, 16, 23, 9, 42], ⟨367, true, (151703/1000000)⟩⟩, ⟨.polynomial 0, [86, 0], ⟨35, true, (751553/1000000)⟩⟩, ⟨.polynomial 65, [87, 16], ⟨58, true, (714539/1000000)⟩⟩, ⟨.polynomial 66, [77, 5], ⟨124, true, (143239/200000)⟩⟩, ⟨.polynomial 1, [78, 14], ⟨249, true, (376521/500000)⟩⟩]
def state74 : List Endpoint := [⟨249, true, (376521/500000)⟩, ⟨124, true, (143239/200000)⟩, ⟨58, true, (714539/1000000)⟩, ⟨35, true, (751553/1000000)⟩, ⟨367, true, (151703/1000000)⟩, ⟨137, true, (186693/1000000)⟩, ⟨37, true, (30937/125000)⟩, ⟨167, true, (23269/200000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 69, [76, 6, 83], ⟨57, false, (535999/1000000)⟩⟩, ⟨.polynomial 70, [58, 10, 83], ⟨13, true, (396813/1000000)⟩⟩, ⟨.polynomial 71, [96, 11, 47], ⟨14, true, (430967/1000000)⟩⟩, ⟨.polynomial 72, [96, 47, 11], ⟨48, true, (209301/500000)⟩⟩, ⟨.polynomial 73, [13, 94, 11], ⟨17, true, (340397/1000000)⟩⟩, ⟨.polynomial 74, [14, 22, 44], ⟨18, true, (402189/1000000)⟩⟩, ⟨.polynomial 75, [96, 44, 21], ⟨79, true, (357409/1000000)⟩⟩, ⟨.polynomial 76, [24, 45, 25], ⟨89, true, (218283/500000)⟩⟩]
def state75 : List Endpoint := [⟨89, true, (218283/500000)⟩, ⟨79, true, (357409/1000000)⟩, ⟨18, true, (402189/1000000)⟩, ⟨17, true, (340397/1000000)⟩, ⟨48, true, (209301/500000)⟩, ⟨14, true, (430967/1000000)⟩, ⟨13, true, (396813/1000000)⟩, ⟨57, false, (535999/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 81, [44, 95, 23], ⟨279, true, (22959/62500)⟩⟩, ⟨.polynomial 82, [61, 96, 27], ⟨289, true, (215223/500000)⟩⟩, ⟨.polynomial 83, [50, 14, 89], ⟨346, true, (358457/1000000)⟩⟩, ⟨.polynomial 84, [94, 15, 53], ⟨356, true, (394141/1000000)⟩⟩, ⟨.polynomial 85, [91, 20, 31], ⟨468, true, (339119/1000000)⟩⟩, ⟨.polynomial 87, [35, 34, 59], ⟨158, true, (226951/500000)⟩⟩, ⟨.polynomial 103, [17, 104, 20, 106, 13], ⟨36, true, (86671/500000)⟩⟩, ⟨.polynomial 8, [109, 17, 11, 107, 89], ⟨68, true, (31893/200000)⟩⟩]
def state76 : List Endpoint := [⟨68, true, (31893/200000)⟩, ⟨36, true, (86671/500000)⟩, ⟨158, true, (226951/500000)⟩, ⟨468, true, (339119/1000000)⟩, ⟨356, true, (394141/1000000)⟩, ⟨346, true, (358457/1000000)⟩, ⟨289, true, (215223/500000)⟩, ⟨279, true, (22959/62500)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 110, [105, 16, 47, 53, 78], ⟨234, true, (84831/500000)⟩⟩, ⟨.polynomial 9, [18, 104, 47, 71, 81], ⟨126, true, (13941/125000)⟩⟩, ⟨.polynomial 10, [114, 68, 21, 107, 87], ⟨38, true, (105319/1000000)⟩⟩, ⟨.polynomial 111, [17, 32, 0, 24, 43], ⟨138, true, (6481/50000)⟩⟩, ⟨.polynomial 119, [1, 68, 54, 33, 44], ⟨389, true, (127731/1000000)⟩⟩, ⟨.polynomial 104, [22, 100, 109, 66, 86], ⟨147, true, (165329/1000000)⟩⟩, ⟨.polynomial 13, [110, 38, 22, 101, 87], ⟨479, true, (180183/1000000)⟩⟩, ⟨.polynomial 114, [26, 104, 56, 73, 93], ⟨345, true, (125061/1000000)⟩⟩]
def state77 : List Endpoint := [⟨345, true, (125061/1000000)⟩, ⟨479, true, (180183/1000000)⟩, ⟨147, true, (165329/1000000)⟩, ⟨389, true, (127731/1000000)⟩, ⟨138, true, (6481/50000)⟩, ⟨38, true, (105319/1000000)⟩, ⟨126, true, (13941/125000)⟩, ⟨234, true, (84831/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 118, [27, 102, 65, 51, 50], ⟨59, true, (42601/250000)⟩⟩, ⟨.polynomial 16, [120, 74, 116, 26, 98], ⟨129, true, (50737/500000)⟩⟩, ⟨.polynomial 91, [20, 104, 117, 12, 97], ⟨189, true, (15079/125000)⟩⟩, ⟨.polynomial 18, [113, 52, 109, 76, 37], ⟨139, true, (141441/1000000)⟩⟩, ⟨.polynomial 115, [58, 75, 115, 17, 57], ⟨236, true, (165141/1000000)⟩⟩, ⟨.polynomial 112, [59, 47, 116, 16, 58], ⟨268, true, (17323/100000)⟩⟩, ⟨.polynomial 113, [62, 78, 23, 113, 54], ⟨579, true, (184029/1000000)⟩⟩, ⟨.polynomial 19, [12, 112, 33, 116, 103], ⟨358, true, (50629/500000)⟩⟩]
def state78 : List Endpoint := [⟨358, true, (50629/500000)⟩, ⟨579, true, (184029/1000000)⟩, ⟨268, true, (17323/100000)⟩, ⟨236, true, (165141/1000000)⟩, ⟨139, true, (141441/1000000)⟩, ⟨189, true, (15079/125000)⟩, ⟨129, true, (50737/500000)⟩, ⟨59, true, (42601/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨358, true, (50629/500000)⟩, ⟨579, true, (184029/1000000)⟩, ⟨268, true, (17323/100000)⟩, ⟨236, true, (165141/1000000)⟩, ⟨139, true, (141441/1000000)⟩, ⟨189, true, (15079/125000)⟩, ⟨129, true, (50737/500000)⟩, ⟨59, true, (42601/250000)⟩, ⟨345, true, (125061/1000000)⟩, ⟨479, true, (180183/1000000)⟩, ⟨147, true, (165329/1000000)⟩, ⟨389, true, (127731/1000000)⟩, ⟨138, true, (6481/50000)⟩, ⟨38, true, (105319/1000000)⟩, ⟨126, true, (13941/125000)⟩, ⟨234, true, (84831/500000)⟩, ⟨68, true, (31893/200000)⟩, ⟨36, true, (86671/500000)⟩, ⟨356, true, (394141/1000000)⟩, ⟨346, true, (358457/1000000)⟩, ⟨289, true, (215223/500000)⟩, ⟨279, true, (22959/62500)⟩, ⟨89, true, (218283/500000)⟩, ⟨79, true, (357409/1000000)⟩, ⟨17, true, (340397/1000000)⟩, ⟨48, true, (209301/500000)⟩, ⟨14, true, (430967/1000000)⟩, ⟨249, true, (376521/500000)⟩, ⟨124, true, (143239/200000)⟩, ⟨58, true, (714539/1000000)⟩, ⟨35, true, (751553/1000000)⟩, ⟨367, true, (151703/1000000)⟩, ⟨137, true, (186693/1000000)⟩, ⟨37, true, (30937/125000)⟩, ⟨167, true, (23269/200000)⟩, ⟨478, true, (13143/100000)⟩, ⟨16, true, (32763/250000)⟩, ⟨369, false, (362503/1000000)⟩, ⟨378, true, (96809/1000000)⟩, ⟨368, true, (52791/500000)⟩, ⟨679, true, (19149/125000)⟩, ⟨469, true, (253007/1000000)⟩, ⟨689, true, (82987/500000)⟩, ⟨179, true, (27817/250000)⟩, ⟨379, false, (84783/250000)⟩, ⟨169, true, (6129/62500)⟩, ⟨246, true, (19197/62500)⟩, ⟨57, true, (167719/500000)⟩, ⟨45, true, (49073/125000)⟩, ⟨24, true, (17459/50000)⟩, ⟨248, true, (194911/1000000)⟩, ⟨15, true, (23449/125000)⟩, ⟨456, true, (25823/125000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 45, 46, 47, 48, 50, 52, 55, 57, 62, 64, 65, 67, 69, 73, 75, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 20, [27, 72, 6, 74, 57], ⟨149, true, (105539/1000000)⟩⟩, ⟨.polynomial 120, [77, 30, 40, 52, 13, 87, 71], ⟨168, true, (56083/500000)⟩⟩, ⟨.polynomial 106, [40, 9, 73, 32, 13, 49, 66], ⟨379, true, (147447/1000000)⟩⟩, ⟨.polynomial 25, [79, 30, 48, 18, 7, 49, 63], ⟨369, true, (4639/31250)⟩⟩, ⟨.polynomial 116, [75, 32, 9, 86, 47, 54, 62], ⟨178, true, (56767/500000)⟩⟩, ⟨.polynomial 26, [85, 86, 81, 32, 24, 11, 66], ⟨146, true, (207241/1000000)⟩⟩, ⟨.polynomial 28, [77, 36, 28, 83, 29, 6, 61], ⟨78, true, (48701/250000)⟩⟩, ⟨.polynomial 30, [93, 39, 91, 85, 54, 83, 76], ⟨567, true, (7481/50000)⟩⟩]
def state79 : List Endpoint := [⟨567, true, (7481/50000)⟩, ⟨78, true, (48701/250000)⟩, ⟨146, true, (207241/1000000)⟩, ⟨178, true, (56767/500000)⟩, ⟨369, true, (4639/31250)⟩, ⟨379, true, (147447/1000000)⟩, ⟨168, true, (56083/500000)⟩, ⟨149, true, (105539/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 94, [80, 25, 93, 26, 15, 84, 45], ⟨15, true, (23663/125000)⟩⟩, ⟨.polynomial 95, [57, 47, 84, 42, 34, 86, 73], ⟨347, true, (114037/1000000)⟩⟩, ⟨.polynomial 97, [59, 55, 36, 91, 99, 51, 70], ⟨69, true, (111639/1000000)⟩⟩, ⟨.polynomial 98, [26, 82, 90, 32, 94, 20, 55], ⟨248, true, (98337/500000)⟩⟩, ⟨.polynomial 41, [61, 83, 94, 34, 99, 32, 66], ⟨27, true, (164253/1000000)⟩⟩, ⟨.polynomial 99, [59, 84, 86, 33, 95, 55, 67], ⟨267, true, (7627/62500)⟩⟩, ⟨.polynomial 43, [1, 101, 96], ⟨24, true, (350253/1000000)⟩⟩, ⟨.polynomial 45, [32, 4, 11], ⟨39, true, (433429/1000000)⟩⟩]
def state80 : List Endpoint := [⟨39, true, (433429/1000000)⟩, ⟨24, true, (350253/1000000)⟩, ⟨267, true, (7627/62500)⟩, ⟨27, true, (164253/1000000)⟩, ⟨248, true, (98337/500000)⟩, ⟨69, true, (111639/1000000)⟩, ⟨347, true, (114037/1000000)⟩, ⟨15, true, (23663/125000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 48, [103, 9, 51], ⟨48, true, (209617/500000)⟩⟩, ⟨.polynomial 49, [103, 101, 9], ⟨57, true, (16781/50000)⟩⟩, ⟨.polynomial 50, [34, 7, 60], ⟨89, true, (218539/500000)⟩⟩, ⟨.polynomial 53, [22, 100, 15], ⟨239, true, (406589/1000000)⟩⟩, ⟨.polynomial 101, [102, 6, 93], ⟨246, true, (4813/15625)⟩⟩, ⟨.polynomial 108, [0, 79, 102], ⟨469, false, (475463/1000000)⟩⟩, ⟨.polynomial 56, [36, 8, 56], ⟨127, true, (69981/200000)⟩⟩, ⟨.polynomial 57, [9, 104, 63], ⟨279, true, (11507/31250)⟩⟩]
def state81 : List Endpoint := [⟨279, true, (11507/31250)⟩, ⟨127, true, (69981/200000)⟩, ⟨469, false, (475463/1000000)⟩, ⟨246, true, (4813/15625)⟩, ⟨239, true, (406589/1000000)⟩, ⟨89, true, (218539/500000)⟩, ⟨57, true, (16781/50000)⟩, ⟨48, true, (209617/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 58, [14, 21, 33], ⟨349, true, (441667/1000000)⟩⟩, ⟨.polynomial 59, [102, 56, 17], ⟨356, true, (394323/1000000)⟩⟩, ⟨.polynomial 60, [103, 23, 27], ⟨359, true, (106119/250000)⟩⟩, ⟨.polynomial 61, [62, 36, 98], ⟨489, true, (404613/1000000)⟩⟩, ⟨.polynomial 117, [36], ⟨135, false, (874939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [99, 3, 115, 46, 114, 33, 101], ⟨169, true, (98139/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [100, 107, 12, 63, 100], ⟨37, false, (3583/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [101, 108, 13, 64, 15, 86], ⟨379, false, (42347/125000)⟩⟩]
def state82 : List Endpoint := [⟨379, false, (42347/125000)⟩, ⟨37, false, (3583/8000)⟩, ⟨169, true, (98139/1000000)⟩, ⟨135, false, (874939/1000000)⟩, ⟨489, true, (404613/1000000)⟩, ⟨359, true, (106119/250000)⟩, ⟨356, true, (394323/1000000)⟩, ⟨349, true, (441667/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨379, false, (42347/125000)⟩, ⟨37, false, (3583/8000)⟩, ⟨169, true, (98139/1000000)⟩, ⟨135, false, (874939/1000000)⟩, ⟨489, true, (404613/1000000)⟩, ⟨359, true, (106119/250000)⟩, ⟨356, true, (394323/1000000)⟩, ⟨349, true, (441667/1000000)⟩, ⟨279, true, (11507/31250)⟩, ⟨127, true, (69981/200000)⟩, ⟨469, false, (475463/1000000)⟩, ⟨246, true, (4813/15625)⟩, ⟨239, true, (406589/1000000)⟩, ⟨89, true, (218539/500000)⟩, ⟨57, true, (16781/50000)⟩, ⟨48, true, (209617/500000)⟩, ⟨39, true, (433429/1000000)⟩, ⟨24, true, (350253/1000000)⟩, ⟨267, true, (7627/62500)⟩, ⟨248, true, (98337/500000)⟩, ⟨69, true, (111639/1000000)⟩, ⟨347, true, (114037/1000000)⟩, ⟨15, true, (23663/125000)⟩, ⟨567, true, (7481/50000)⟩, ⟨78, true, (48701/250000)⟩, ⟨146, true, (207241/1000000)⟩, ⟨178, true, (56767/500000)⟩, ⟨369, true, (4639/31250)⟩, ⟨379, true, (147447/1000000)⟩, ⟨168, true, (56083/500000)⟩, ⟨149, true, (105539/1000000)⟩, ⟨358, true, (50629/500000)⟩, ⟨579, true, (184029/1000000)⟩, ⟨268, true, (17323/100000)⟩, ⟨236, true, (165141/1000000)⟩, ⟨139, true, (141441/1000000)⟩, ⟨189, true, (15079/125000)⟩, ⟨129, true, (50737/500000)⟩, ⟨147, true, (165329/1000000)⟩, ⟨389, true, (127731/1000000)⟩, ⟨138, true, (6481/50000)⟩, ⟨38, true, (105319/1000000)⟩, ⟨126, true, (13941/125000)⟩, ⟨36, true, (86671/500000)⟩, ⟨17, true, (340397/1000000)⟩, ⟨249, true, (376521/500000)⟩, ⟨58, true, (714539/1000000)⟩, ⟨35, true, (751553/1000000)⟩, ⟨37, true, (30937/125000)⟩, ⟨16, true, (32763/250000)⟩, ⟨378, true, (96809/1000000)⟩, ⟨45, true, (49073/125000)⟩, ⟨456, true, (25823/125000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 42, 43, 44, 45, 46, 49, 56, 59, 61, 62, 65, 68, 70, 80, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [70, 77, 14, 48, 22, 78], ⟨157, true, (45347/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [71, 78, 15, 49, 47, 32], ⟨578, true, (28647/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 79, 16, 50, 87, 37, 74], ⟨179, true, (27887/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [72, 79, 52, 46, 27, 53, 29], ⟨678, true, (11501/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [73, 80, 53, 47, 17, 43, 40], ⟨689, true, (20829/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [73, 57, 91, 93, 20, 51], ⟨68, true, (79777/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [68, 82, 48, 40, 51, 13, 36], ⟨469, true, (253579/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 83, 49, 41, 15, 35, 4], ⟨679, true, (76891/500000)⟩⟩]
def state83 : List Endpoint := [⟨679, true, (76891/500000)⟩, ⟨469, true, (253579/1000000)⟩, ⟨68, true, (79777/500000)⟩, ⟨689, true, (20829/125000)⟩, ⟨678, true, (11501/100000)⟩, ⟨179, true, (27887/250000)⟩, ⟨578, true, (28647/250000)⟩, ⟨157, true, (45347/200000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 33, 50, 19, 91, 87, 48], ⟨368, true, (105869/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [69, 47, 18, 91, 92, 88, 49], ⟨378, true, (19377/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [69, 83, 28, 92, 55, 3], ⟨479, true, (36057/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [69, 4, 92, 22, 72, 18], ⟨369, false, (361603/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [70, 5, 93, 23, 72, 42], ⟨146, false, (109593/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [71, 2, 21, 95, 71], ⟨279, false, (60321/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 6, 95, 32, 103, 58, 99], ⟨16, true, (65571/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [70, 47, 43, 92, 94, 90, 19], ⟨478, true, (65743/500000)⟩⟩]
def state84 : List Endpoint := [⟨478, true, (65743/500000)⟩, ⟨16, true, (65571/500000)⟩, ⟨279, false, (60321/100000)⟩, ⟨146, false, (109593/250000)⟩, ⟨369, false, (361603/1000000)⟩, ⟨479, true, (36057/200000)⟩, ⟨378, true, (19377/200000)⟩, ⟨368, true, (105869/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [70, 87, 5, 0, 41, 45, 18], ⟨167, true, (58273/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [70, 88, 49, 15, 64, 58, 33], ⟨37, true, (248047/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [71, 89, 50, 16, 96, 58, 53], ⟨137, true, (187311/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [72, 90, 51, 17, 25, 10, 46], ⟨367, true, (38047/250000)⟩⟩, ⟨.polynomial 0, [104, 0], ⟨35, true, (376019/500000)⟩⟩, ⟨.polynomial 65, [105, 17], ⟨58, true, (35743/50000)⟩⟩, ⟨.polynomial 66, [95, 5], ⟨124, true, (179099/250000)⟩⟩, ⟨.polynomial 1, [96, 15], ⟨249, true, (23551/31250)⟩⟩]
def state85 : List Endpoint := [⟨249, true, (23551/31250)⟩, ⟨124, true, (179099/250000)⟩, ⟨58, true, (35743/50000)⟩, ⟨35, true, (376019/500000)⟩, ⟨367, true, (38047/250000)⟩, ⟨137, true, (187311/1000000)⟩, ⟨37, true, (248047/1000000)⟩, ⟨167, true, (58273/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 69, [94, 6, 101], ⟨57, false, (66931/125000)⟩⟩, ⟨.polynomial 70, [68, 10, 101], ⟨13, true, (99371/250000)⟩⟩, ⟨.polynomial 71, [114, 11, 51], ⟨14, true, (431383/1000000)⟩⟩, ⟨.polynomial 72, [114, 51, 11], ⟨48, true, (41929/100000)⟩⟩, ⟨.polynomial 73, [13, 112, 11], ⟨17, true, (21293/62500)⟩⟩, ⟨.polynomial 74, [14, 23, 58], ⟨18, true, (201431/500000)⟩⟩, ⟨.polynomial 75, [114, 50, 22], ⟨79, true, (358421/1000000)⟩⟩, ⟨.polynomial 76, [25, 51, 26], ⟨89, true, (17513/40000)⟩⟩]
def state86 : List Endpoint := [⟨89, true, (17513/40000)⟩, ⟨79, true, (358421/1000000)⟩, ⟨18, true, (201431/500000)⟩, ⟨17, true, (21293/62500)⟩, ⟨48, true, (41929/100000)⟩, ⟨14, true, (431383/1000000)⟩, ⟨13, true, (99371/250000)⟩, ⟨57, false, (66931/125000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 81, [50, 113, 24], ⟨279, true, (184407/500000)⟩⟩, ⟨.polynomial 82, [66, 114, 28], ⟨289, true, (216431/500000)⟩⟩, ⟨.polynomial 83, [55, 14, 107], ⟨346, true, (14369/40000)⟩⟩, ⟨.polynomial 84, [112, 15, 58], ⟨356, true, (49351/125000)⟩⟩, ⟨.polynomial 85, [109, 20, 32], ⟨468, true, (42437/125000)⟩⟩, ⟨.polynomial 87, [36, 35, 63], ⟨158, true, (454857/1000000)⟩⟩, ⟨.polynomial 103, [17, 122, 20, 124, 13], ⟨36, true, (173701/1000000)⟩⟩, ⟨.polynomial 8, [127, 17, 11, 125, 107], ⟨68, true, (159607/1000000)⟩⟩]
def state87 : List Endpoint := [⟨68, true, (159607/1000000)⟩, ⟨36, true, (173701/1000000)⟩, ⟨158, true, (454857/1000000)⟩, ⟨468, true, (42437/125000)⟩, ⟨356, true, (49351/125000)⟩, ⟨346, true, (14369/40000)⟩, ⟨289, true, (216431/500000)⟩, ⟨279, true, (184407/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨68, true, (159607/1000000)⟩, ⟨36, true, (173701/1000000)⟩, ⟨158, true, (454857/1000000)⟩, ⟨468, true, (42437/125000)⟩, ⟨356, true, (49351/125000)⟩, ⟨346, true, (14369/40000)⟩, ⟨289, true, (216431/500000)⟩, ⟨279, true, (184407/500000)⟩, ⟨89, true, (17513/40000)⟩, ⟨79, true, (358421/1000000)⟩, ⟨18, true, (201431/500000)⟩, ⟨17, true, (21293/62500)⟩, ⟨48, true, (41929/100000)⟩, ⟨14, true, (431383/1000000)⟩, ⟨13, true, (99371/250000)⟩, ⟨249, true, (23551/31250)⟩, ⟨124, true, (179099/250000)⟩, ⟨58, true, (35743/50000)⟩, ⟨35, true, (376019/500000)⟩, ⟨367, true, (38047/250000)⟩, ⟨137, true, (187311/1000000)⟩, ⟨37, true, (248047/1000000)⟩, ⟨167, true, (58273/500000)⟩, ⟨478, true, (65743/500000)⟩, ⟨16, true, (65571/500000)⟩, ⟨146, false, (109593/250000)⟩, ⟨369, false, (361603/1000000)⟩, ⟨378, true, (19377/200000)⟩, ⟨368, true, (105869/1000000)⟩, ⟨679, true, (76891/500000)⟩, ⟨469, true, (253579/1000000)⟩, ⟨689, true, (20829/125000)⟩, ⟨179, true, (27887/250000)⟩, ⟨379, false, (42347/125000)⟩, ⟨37, false, (3583/8000)⟩, ⟨169, true, (98139/1000000)⟩, ⟨135, false, (874939/1000000)⟩, ⟨359, true, (106119/250000)⟩, ⟨469, false, (475463/1000000)⟩, ⟨246, true, (4813/15625)⟩, ⟨239, true, (406589/1000000)⟩, ⟨57, true, (16781/50000)⟩, ⟨39, true, (433429/1000000)⟩, ⟨24, true, (350253/1000000)⟩, ⟨248, true, (98337/500000)⟩, ⟨15, true, (23663/125000)⟩, ⟨146, true, (207241/1000000)⟩, ⟨369, true, (4639/31250)⟩, ⟨379, true, (147447/1000000)⟩, ⟨149, true, (105539/1000000)⟩, ⟨358, true, (50629/500000)⟩, ⟨129, true, (50737/500000)⟩, ⟨45, true, (49073/125000)⟩, ⟨456, true, (25823/125000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 33, 35, 37, 40, 41, 42, 43, 45, 50, 51, 52, 54, 56, 57, 59, 62, 65, 67, 68, 70, 71, 77, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 110, [84, 15, 40, 44, 57], ⟨234, true, (171197/1000000)⟩⟩, ⟨.polynomial 9, [17, 83, 40, 52, 60], ⟨126, true, (55837/500000)⟩⟩, ⟨.polynomial 10, [93, 52, 20, 86, 66], ⟨38, true, (26347/250000)⟩⟩, ⟨.polynomial 111, [17, 30, 0, 23, 37], ⟨138, true, (130059/1000000)⟩⟩, ⟨.polynomial 119, [1, 52, 46, 31, 38], ⟨389, true, (25691/200000)⟩⟩, ⟨.polynomial 104, [21, 79, 88, 51, 65], ⟨147, true, (165423/1000000)⟩⟩, ⟨.polynomial 13, [89, 36, 21, 80, 66], ⟨479, true, (180391/1000000)⟩⟩, ⟨.polynomial 114, [25, 83, 59, 57, 72], ⟨345, true, (31287/250000)⟩⟩]
def state88 : List Endpoint := [⟨345, true, (31287/250000)⟩, ⟨479, true, (180391/1000000)⟩, ⟨147, true, (165423/1000000)⟩, ⟨389, true, (25691/200000)⟩, ⟨138, true, (130059/1000000)⟩, ⟨38, true, (26347/250000)⟩, ⟨126, true, (55837/500000)⟩, ⟨234, true, (171197/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 118, [26, 81, 53, 45, 44], ⟨59, true, (171777/1000000)⟩⟩, ⟨.polynomial 16, [99, 58, 95, 25, 77], ⟨129, true, (20303/200000)⟩⟩, ⟨.polynomial 91, [20, 83, 96, 12, 76], ⟨189, true, (60431/500000)⟩⟩, ⟨.polynomial 18, [92, 46, 88, 60, 36], ⟨139, true, (35473/250000)⟩⟩, ⟨.polynomial 115, [51, 59, 94, 17, 50], ⟨236, true, (166437/1000000)⟩⟩, ⟨.polynomial 112, [52, 44, 95, 16, 51], ⟨268, true, (87179/500000)⟩⟩, ⟨.polynomial 113, [55, 62, 23, 92, 48], ⟨579, true, (46229/250000)⟩⟩, ⟨.polynomial 19, [12, 91, 32, 95, 82], ⟨358, true, (101307/1000000)⟩⟩]
def state89 : List Endpoint := [⟨358, true, (101307/1000000)⟩, ⟨579, true, (46229/250000)⟩, ⟨268, true, (87179/500000)⟩, ⟨236, true, (166437/1000000)⟩, ⟨139, true, (35473/250000)⟩, ⟨189, true, (60431/500000)⟩, ⟨129, true, (20303/200000)⟩, ⟨59, true, (171777/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 20, [31, 89, 6, 91, 74], ⟨149, true, (105617/1000000)⟩⟩, ⟨.polynomial 120, [94, 34, 45, 62, 13, 104, 88], ⟨168, true, (22503/200000)⟩⟩, ⟨.polynomial 106, [45, 9, 90, 36, 13, 59, 83], ⟨379, true, (147969/1000000)⟩⟩, ⟨.polynomial 25, [96, 34, 54, 18, 7, 58, 80], ⟨369, true, (74499/500000)⟩⟩, ⟨.polynomial 116, [92, 36, 9, 103, 52, 64, 79], ⟨178, true, (56933/500000)⟩⟩, ⟨.polynomial 26, [102, 103, 98, 36, 26, 11, 83], ⟨146, true, (207437/1000000)⟩⟩, ⟨.polynomial 28, [94, 40, 30, 100, 31, 6, 78], ⟨78, true, (195179/1000000)⟩⟩, ⟨.polynomial 30, [110, 43, 108, 102, 64, 100, 93], ⟨567, true, (149733/1000000)⟩⟩]
def state90 : List Endpoint := [⟨567, true, (149733/1000000)⟩, ⟨78, true, (195179/1000000)⟩, ⟨146, true, (207437/1000000)⟩, ⟨178, true, (56933/500000)⟩, ⟨369, true, (74499/500000)⟩, ⟨379, true, (147969/1000000)⟩, ⟨168, true, (22503/200000)⟩, ⟨149, true, (105617/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 94, [97, 25, 110, 28, 15, 101, 50], ⟨15, true, (23799/125000)⟩⟩, ⟨.polynomial 95, [77, 52, 101, 46, 37, 103, 90], ⟨347, true, (57101/500000)⟩⟩, ⟨.polynomial 97, [69, 61, 39, 108, 116, 56, 87], ⟨69, true, (55947/500000)⟩⟩, ⟨.polynomial 98, [26, 99, 107, 34, 111, 20, 60], ⟨248, true, (197763/1000000)⟩⟩, ⟨.polynomial 41, [71, 100, 111, 36, 116, 34, 83], ⟨27, true, (82447/500000)⟩⟩, ⟨.polynomial 99, [68, 101, 103, 35, 112, 60, 84], ⟨267, true, (61283/500000)⟩⟩, ⟨.polynomial 43, [1, 118, 113], ⟨24, true, (175447/500000)⟩⟩, ⟨.polynomial 45, [32, 4, 11], ⟨39, true, (434593/1000000)⟩⟩]
def state91 : List Endpoint := [⟨39, true, (434593/1000000)⟩, ⟨24, true, (175447/500000)⟩, ⟨267, true, (61283/500000)⟩, ⟨27, true, (82447/500000)⟩, ⟨248, true, (197763/1000000)⟩, ⟨69, true, (55947/500000)⟩, ⟨347, true, (57101/500000)⟩, ⟨15, true, (23799/125000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨39, true, (434593/1000000)⟩, ⟨24, true, (175447/500000)⟩, ⟨267, true, (61283/500000)⟩, ⟨248, true, (197763/1000000)⟩, ⟨69, true, (55947/500000)⟩, ⟨347, true, (57101/500000)⟩, ⟨15, true, (23799/125000)⟩, ⟨567, true, (149733/1000000)⟩, ⟨78, true, (195179/1000000)⟩, ⟨146, true, (207437/1000000)⟩, ⟨178, true, (56933/500000)⟩, ⟨369, true, (74499/500000)⟩, ⟨379, true, (147969/1000000)⟩, ⟨168, true, (22503/200000)⟩, ⟨149, true, (105617/1000000)⟩, ⟨358, true, (101307/1000000)⟩, ⟨579, true, (46229/250000)⟩, ⟨268, true, (87179/500000)⟩, ⟨236, true, (166437/1000000)⟩, ⟨139, true, (35473/250000)⟩, ⟨189, true, (60431/500000)⟩, ⟨129, true, (20303/200000)⟩, ⟨345, true, (31287/250000)⟩, ⟨479, true, (180391/1000000)⟩, ⟨147, true, (165423/1000000)⟩, ⟨389, true, (25691/200000)⟩, ⟨138, true, (130059/1000000)⟩, ⟨38, true, (26347/250000)⟩, ⟨126, true, (55837/500000)⟩, ⟨68, true, (159607/1000000)⟩, ⟨36, true, (173701/1000000)⟩, ⟨17, true, (21293/62500)⟩, ⟨249, true, (23551/31250)⟩, ⟨58, true, (35743/50000)⟩, ⟨35, true, (376019/500000)⟩, ⟨367, true, (38047/250000)⟩, ⟨37, true, (248047/1000000)⟩, ⟨167, true, (58273/500000)⟩, ⟨478, true, (65743/500000)⟩, ⟨16, true, (65571/500000)⟩, ⟨378, true, (19377/200000)⟩, ⟨679, true, (76891/500000)⟩, ⟨689, true, (20829/125000)⟩, ⟨45, true, (49073/125000)⟩, ⟨456, true, (25823/125000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33, 43, 47, 49, 50, 51, 53, 54, 55, 56, 59, 61, 63, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 48, [79, 8, 38], ⟨48, true, (83933/200000)⟩⟩, ⟨.polynomial 49, [79, 77, 8], ⟨57, true, (335733/1000000)⟩⟩, ⟨.polynomial 50, [31, 6, 44], ⟨89, true, (438133/1000000)⟩⟩, ⟨.polynomial 53, [21, 76, 14], ⟨239, true, (81687/200000)⟩⟩, ⟨.polynomial 101, [78, 6, 69], ⟨246, true, (154283/500000)⟩⟩, ⟨.polynomial 108, [0, 55, 78], ⟨469, false, (474929/1000000)⟩⟩, ⟨.polynomial 56, [34, 8, 43], ⟨127, true, (175393/500000)⟩⟩, ⟨.polynomial 57, [9, 80, 48], ⟨279, true, (92337/250000)⟩⟩]
def state92 : List Endpoint := [⟨279, true, (92337/250000)⟩, ⟨127, true, (175393/500000)⟩, ⟨469, false, (474929/1000000)⟩, ⟨246, true, (154283/500000)⟩, ⟨239, true, (81687/200000)⟩, ⟨89, true, (438133/1000000)⟩, ⟨57, true, (335733/1000000)⟩, ⟨48, true, (83933/200000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 58, [13, 20, 31], ⟨349, true, (221281/500000)⟩⟩, ⟨.polynomial 59, [78, 44, 16], ⟨356, true, (394921/1000000)⟩⟩, ⟨.polynomial 60, [79, 22, 26], ⟨359, true, (85177/200000)⟩⟩, ⟨.polynomial 61, [49, 34, 74], ⟨489, true, (404877/1000000)⟩⟩, ⟨.polynomial 117, [34], ⟨135, false, (218713/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 3, 91, 43, 90, 32, 77], ⟨169, true, (98187/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [76, 83, 12, 50, 76], ⟨37, false, (223881/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [77, 84, 13, 51, 15, 62], ⟨379, false, (84639/250000)⟩⟩]
def state93 : List Endpoint := [⟨379, false, (84639/250000)⟩, ⟨37, false, (223881/500000)⟩, ⟨169, true, (98187/1000000)⟩, ⟨135, false, (218713/250000)⟩, ⟨489, true, (404877/1000000)⟩, ⟨359, true, (85177/200000)⟩, ⟨356, true, (394921/1000000)⟩, ⟨349, true, (221281/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [78, 85, 14, 52, 22, 86], ⟨157, true, (5673/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [79, 86, 15, 53, 50, 32], ⟨578, true, (57327/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [80, 87, 16, 54, 95, 37, 82], ⟨179, true, (111727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 87, 58, 49, 27, 59, 29], ⟨678, true, (28801/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [81, 88, 59, 50, 17, 45, 40], ⟨689, true, (167077/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [81, 65, 99, 101, 20, 54], ⟨68, true, (7983/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [76, 90, 50, 40, 54, 13, 36], ⟨469, true, (126971/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [77, 91, 51, 41, 15, 35, 4], ⟨679, true, (154161/1000000)⟩⟩]
def state94 : List Endpoint := [⟨679, true, (154161/1000000)⟩, ⟨469, true, (126971/500000)⟩, ⟨68, true, (7983/50000)⟩, ⟨689, true, (167077/1000000)⟩, ⟨678, true, (28801/250000)⟩, ⟨179, true, (111727/1000000)⟩, ⟨578, true, (57327/500000)⟩, ⟨157, true, (5673/25000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [76, 33, 52, 19, 99, 95, 50], ⟨368, true, (53023/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [77, 49, 18, 99, 100, 96, 51], ⟨378, true, (24233/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [77, 91, 28, 100, 58, 3], ⟨479, true, (22557/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [77, 4, 100, 22, 80, 18], ⟨369, false, (361049/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [78, 5, 101, 23, 80, 42], ⟨146, false, (437747/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [79, 2, 21, 103, 79], ⟨279, false, (603039/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 6, 103, 32, 111, 61, 107], ⟨16, true, (65599/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [78, 47, 43, 100, 102, 98, 19], ⟨478, true, (131519/1000000)⟩⟩]
def state95 : List Endpoint := [⟨478, true, (131519/1000000)⟩, ⟨16, true, (65599/500000)⟩, ⟨279, false, (603039/1000000)⟩, ⟨146, false, (437747/1000000)⟩, ⟨369, false, (361049/1000000)⟩, ⟨479, true, (22557/125000)⟩, ⟨378, true, (24233/250000)⟩, ⟨368, true, (53023/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [78, 95, 5, 0, 41, 45, 18], ⟨167, true, (14587/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [78, 96, 49, 15, 67, 60, 33], ⟨37, true, (62097/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [79, 97, 50, 16, 104, 60, 53], ⟨137, true, (93847/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [80, 98, 51, 17, 25, 10, 46], ⟨367, true, (19061/125000)⟩⟩, ⟨.polynomial 0, [112, 0], ⟨35, true, (376169/500000)⟩⟩, ⟨.polynomial 65, [113, 17], ⟨58, true, (357527/500000)⟩⟩, ⟨.polynomial 66, [103, 5], ⟨124, true, (358273/500000)⟩⟩, ⟨.polynomial 1, [104, 15], ⟨249, true, (754011/1000000)⟩⟩]
def state96 : List Endpoint := [⟨249, true, (754011/1000000)⟩, ⟨124, true, (358273/500000)⟩, ⟨58, true, (357527/500000)⟩, ⟨35, true, (376169/500000)⟩, ⟨367, true, (19061/125000)⟩, ⟨137, true, (93847/500000)⟩, ⟨37, true, (62097/250000)⟩, ⟨167, true, (14587/125000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨249, true, (754011/1000000)⟩, ⟨124, true, (358273/500000)⟩, ⟨58, true, (357527/500000)⟩, ⟨35, true, (376169/500000)⟩, ⟨367, true, (19061/125000)⟩, ⟨137, true, (93847/500000)⟩, ⟨37, true, (62097/250000)⟩, ⟨167, true, (14587/125000)⟩, ⟨478, true, (131519/1000000)⟩, ⟨16, true, (65599/500000)⟩, ⟨146, false, (437747/1000000)⟩, ⟨369, false, (361049/1000000)⟩, ⟨378, true, (24233/250000)⟩, ⟨368, true, (53023/500000)⟩, ⟨679, true, (154161/1000000)⟩, ⟨469, true, (126971/500000)⟩, ⟨68, true, (7983/50000)⟩, ⟨689, true, (167077/1000000)⟩, ⟨678, true, (28801/250000)⟩, ⟨179, true, (111727/1000000)⟩, ⟨578, true, (57327/500000)⟩, ⟨157, true, (5673/25000)⟩, ⟨379, false, (84639/250000)⟩, ⟨37, false, (223881/500000)⟩, ⟨169, true, (98187/1000000)⟩, ⟨135, false, (218713/250000)⟩, ⟨359, true, (85177/200000)⟩, ⟨469, false, (474929/1000000)⟩, ⟨246, true, (154283/500000)⟩, ⟨239, true, (81687/200000)⟩, ⟨57, true, (335733/1000000)⟩, ⟨39, true, (434593/1000000)⟩, ⟨24, true, (175447/500000)⟩, ⟨267, true, (61283/500000)⟩, ⟨248, true, (197763/1000000)⟩, ⟨69, true, (55947/500000)⟩, ⟨347, true, (57101/500000)⟩, ⟨15, true, (23799/125000)⟩, ⟨567, true, (149733/1000000)⟩, ⟨78, true, (195179/1000000)⟩, ⟨146, true, (207437/1000000)⟩, ⟨178, true, (56933/500000)⟩, ⟨369, true, (74499/500000)⟩, ⟨379, true, (147969/1000000)⟩, ⟨168, true, (22503/200000)⟩, ⟨149, true, (105617/1000000)⟩, ⟨358, true, (101307/1000000)⟩, ⟨268, true, (87179/500000)⟩, ⟨129, true, (20303/200000)⟩, ⟨36, true, (173701/1000000)⟩, ⟨45, true, (49073/125000)⟩, ⟨456, true, (25823/125000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 61, 70, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 69, [69, 6, 76], ⟨57, false, (535107/1000000)⟩⟩, ⟨.polynomial 70, [50, 10, 76], ⟨13, true, (397899/1000000)⟩⟩, ⟨.polynomial 71, [89, 11, 42], ⟨14, true, (86327/200000)⟩⟩, ⟨.polynomial 72, [89, 42, 11], ⟨48, true, (209849/500000)⟩⟩, ⟨.polynomial 73, [13, 87, 11], ⟨17, true, (170447/500000)⟩⟩, ⟨.polynomial 74, [14, 21, 49], ⟨18, true, (403373/1000000)⟩⟩, ⟨.polynomial 75, [89, 41, 20], ⟨79, true, (71811/200000)⟩⟩, ⟨.polynomial 76, [23, 42, 24], ⟨89, true, (438631/1000000)⟩⟩]
def state97 : List Endpoint := [⟨89, true, (438631/1000000)⟩, ⟨79, true, (71811/200000)⟩, ⟨18, true, (403373/1000000)⟩, ⟨17, true, (170447/500000)⟩, ⟨48, true, (209849/500000)⟩, ⟨14, true, (86327/200000)⟩, ⟨13, true, (397899/1000000)⟩, ⟨57, false, (535107/1000000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 81, [41, 88, 22], ⟨279, true, (369727/1000000)⟩⟩, ⟨.polynomial 82, [56, 89, 26], ⟨289, true, (86887/200000)⟩⟩, ⟨.polynomial 83, [46, 14, 82], ⟨346, true, (35969/100000)⟩⟩, ⟨.polynomial 84, [87, 15, 49], ⟨356, true, (395221/1000000)⟩⟩, ⟨.polynomial 85, [84, 20, 30], ⟨468, true, (339723/1000000)⟩⟩, ⟨.polynomial 87, [34, 33, 54], ⟨158, true, (5693/12500)⟩⟩, ⟨.polynomial 103, [17, 97, 20, 99, 13], ⟨36, true, (173923/1000000)⟩⟩, ⟨.polynomial 8, [102, 17, 11, 100, 82], ⟨68, true, (39923/250000)⟩⟩]
def state98 : List Endpoint := [⟨68, true, (39923/250000)⟩, ⟨36, true, (173923/1000000)⟩, ⟨158, true, (5693/12500)⟩, ⟨468, true, (339723/1000000)⟩, ⟨356, true, (395221/1000000)⟩, ⟨346, true, (35969/100000)⟩, ⟨289, true, (86887/200000)⟩, ⟨279, true, (369727/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 110, [98, 16, 45, 50, 71], ⟨234, true, (172159/1000000)⟩⟩, ⟨.polynomial 9, [18, 97, 45, 65, 74], ⟨126, true, (55883/500000)⟩⟩, ⟨.polynomial 10, [107, 64, 21, 100, 80], ⟨38, true, (105431/1000000)⟩⟩, ⟨.polynomial 111, [17, 31, 0, 24, 42], ⟨138, true, (32583/250000)⟩⟩, ⟨.polynomial 119, [1, 63, 51, 32, 43], ⟨389, true, (64461/500000)⟩⟩, ⟨.polynomial 104, [22, 93, 102, 61, 79], ⟨147, true, (33097/200000)⟩⟩, ⟨.polynomial 13, [103, 37, 22, 94, 80], ⟨479, true, (45131/250000)⟩⟩, ⟨.polynomial 114, [26, 97, 73, 69, 86], ⟨345, true, (62601/500000)⟩⟩]
def state99 : List Endpoint := [⟨345, true, (62601/500000)⟩, ⟨479, true, (45131/250000)⟩, ⟨147, true, (33097/200000)⟩, ⟨389, true, (64461/500000)⟩, ⟨138, true, (32583/250000)⟩, ⟨38, true, (105431/1000000)⟩, ⟨126, true, (55883/500000)⟩, ⟨234, true, (172159/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 118, [27, 95, 61, 50, 49], ⟨59, true, (8633/50000)⟩⟩, ⟨.polynomial 16, [113, 70, 109, 26, 91], ⟨129, true, (101543/1000000)⟩⟩, ⟨.polynomial 91, [20, 97, 110, 12, 90], ⟨189, true, (15127/125000)⟩⟩, ⟨.polynomial 18, [106, 51, 102, 72, 37], ⟨139, true, (14217/100000)⟩⟩, ⟨.polynomial 115, [56, 70, 108, 17, 55], ⟨236, true, (167239/1000000)⟩⟩, ⟨.polynomial 112, [57, 46, 109, 16, 56], ⟨268, true, (7003/40000)⟩⟩, ⟨.polynomial 113, [60, 73, 23, 106, 53], ⟨579, true, (185523/1000000)⟩⟩, ⟨.polynomial 19, [12, 105, 33, 109, 96], ⟨358, true, (12667/125000)⟩⟩]
def state100 : List Endpoint := [⟨358, true, (12667/125000)⟩, ⟨579, true, (185523/1000000)⟩, ⟨268, true, (7003/40000)⟩, ⟨236, true, (167239/1000000)⟩, ⟨139, true, (14217/100000)⟩, ⟨189, true, (15127/125000)⟩, ⟨129, true, (101543/1000000)⟩, ⟨59, true, (8633/50000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 20, [32, 103, 6, 105, 88], ⟨149, true, (105667/1000000)⟩⟩, ⟨.polynomial 120, [108, 35, 46, 70, 13, 118, 102], ⟨168, true, (56367/500000)⟩⟩, ⟨.polynomial 106, [46, 9, 104, 37, 13, 64, 97], ⟨379, true, (148303/1000000)⟩⟩, ⟨.polynomial 25, [110, 35, 59, 18, 7, 63, 94], ⟨369, true, (7467/50000)⟩⟩, ⟨.polynomial 116, [106, 37, 9, 117, 55, 70, 93], ⟨178, true, (57039/500000)⟩⟩, ⟨.polynomial 26, [116, 117, 112, 37, 26, 11, 97], ⟨146, true, (5189/25000)⟩⟩, ⟨.polynomial 28, [108, 41, 30, 114, 31, 6, 92], ⟨78, true, (39083/200000)⟩⟩, ⟨.polynomial 30, [124, 44, 122, 116, 69, 114, 107], ⟨567, true, (149803/1000000)⟩⟩]
def state101 : List Endpoint := [⟨567, true, (149803/1000000)⟩, ⟨78, true, (39083/200000)⟩, ⟨146, true, (5189/25000)⟩, ⟨178, true, (57039/500000)⟩, ⟨369, true, (7467/50000)⟩, ⟨379, true, (148303/1000000)⟩, ⟨168, true, (56367/500000)⟩, ⟨149, true, (105667/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨567, true, (149803/1000000)⟩, ⟨78, true, (39083/200000)⟩, ⟨146, true, (5189/25000)⟩, ⟨178, true, (57039/500000)⟩, ⟨369, true, (7467/50000)⟩, ⟨379, true, (148303/1000000)⟩, ⟨168, true, (56367/500000)⟩, ⟨149, true, (105667/1000000)⟩, ⟨358, true, (12667/125000)⟩, ⟨579, true, (185523/1000000)⟩, ⟨268, true, (7003/40000)⟩, ⟨236, true, (167239/1000000)⟩, ⟨139, true, (14217/100000)⟩, ⟨189, true, (15127/125000)⟩, ⟨129, true, (101543/1000000)⟩, ⟨59, true, (8633/50000)⟩, ⟨345, true, (62601/500000)⟩, ⟨479, true, (45131/250000)⟩, ⟨147, true, (33097/200000)⟩, ⟨389, true, (64461/500000)⟩, ⟨138, true, (32583/250000)⟩, ⟨38, true, (105431/1000000)⟩, ⟨126, true, (55883/500000)⟩, ⟨234, true, (172159/1000000)⟩, ⟨68, true, (39923/250000)⟩, ⟨36, true, (173923/1000000)⟩, ⟨356, true, (395221/1000000)⟩, ⟨289, true, (86887/200000)⟩, ⟨279, true, (369727/1000000)⟩, ⟨17, true, (170447/500000)⟩, ⟨48, true, (209849/500000)⟩, ⟨14, true, (86327/200000)⟩, ⟨249, true, (754011/1000000)⟩, ⟨58, true, (357527/500000)⟩, ⟨35, true, (376169/500000)⟩, ⟨367, true, (19061/125000)⟩, ⟨37, true, (62097/250000)⟩, ⟨167, true, (14587/125000)⟩, ⟨478, true, (131519/1000000)⟩, ⟨16, true, (65599/500000)⟩, ⟨369, false, (361049/1000000)⟩, ⟨378, true, (24233/250000)⟩, ⟨679, true, (154161/1000000)⟩, ⟨469, true, (126971/500000)⟩, ⟨689, true, (167077/1000000)⟩, ⟨379, false, (84639/250000)⟩, ⟨169, true, (98187/1000000)⟩, ⟨246, true, (154283/500000)⟩, ⟨24, true, (175447/500000)⟩, ⟨45, true, (49073/125000)⟩, ⟨456, true, (25823/125000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 30, 31, 35, 36, 37, 40, 42, 43, 44, 46, 47, 48, 49, 51, 52, 54, 55, 57, 62, 64, 68, 72, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.polynomial 94, [70, 25, 83, 26, 15, 74, 40], ⟨15, true, (7643/40000)⟩⟩, ⟨.polynomial 95, [50, 42, 74, 37, 31, 76, 63], ⟨347, true, (114303/1000000)⟩⟩, ⟨.polynomial 97, [50, 48, 33, 81, 89, 45, 60], ⟨69, true, (2241/20000)⟩⟩, ⟨.polynomial 98, [26, 72, 80, 31, 84, 20, 48], ⟨248, true, (198443/1000000)⟩⟩, ⟨.polynomial 99, [51, 73, 75, 31, 84, 48, 56], ⟨267, true, (12291/100000)⟩⟩, ⟨.polynomial 45, [30, 2, 9], ⟨39, true, (435313/1000000)⟩⟩, ⟨.polynomial 48, [91, 7, 44], ⟨48, true, (209967/500000)⟩⟩, ⟨.polynomial 49, [91, 89, 7], ⟨57, true, (335803/1000000)⟩⟩]
def state102 : List Endpoint := [⟨57, true, (335803/1000000)⟩, ⟨48, true, (209967/500000)⟩, ⟨39, true, (435313/1000000)⟩, ⟨267, true, (12291/100000)⟩, ⟨248, true, (198443/1000000)⟩, ⟨69, true, (2241/20000)⟩, ⟨347, true, (114303/1000000)⟩, ⟨15, true, (7643/40000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 50, [32, 5, 52], ⟨89, true, (438819/1000000)⟩⟩, ⟨.polynomial 53, [20, 88, 13], ⟨239, true, (409579/1000000)⟩⟩, ⟨.polynomial 101, [90, 5, 81], ⟨246, true, (30891/100000)⟩⟩, ⟨.polynomial 108, [0, 67, 90], ⟨469, false, (94917/200000)⟩⟩, ⟨.polynomial 56, [34, 7, 49], ⟨127, true, (87843/250000)⟩⟩, ⟨.polynomial 57, [8, 92, 55], ⟨279, true, (370071/1000000)⟩⟩, ⟨.polynomial 58, [12, 19, 31], ⟨349, true, (44313/100000)⟩⟩, ⟨.polynomial 59, [90, 50, 15], ⟨356, true, (395291/1000000)⟩⟩]
def state103 : List Endpoint := [⟨356, true, (395291/1000000)⟩, ⟨349, true, (44313/100000)⟩, ⟨279, true, (370071/1000000)⟩, ⟨127, true, (87843/250000)⟩, ⟨469, false, (94917/200000)⟩, ⟨246, true, (30891/100000)⟩, ⟨239, true, (409579/1000000)⟩, ⟨89, true, (438819/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 60, [91, 21, 25], ⟨359, true, (213413/500000)⟩⟩, ⟨.polynomial 61, [55, 34, 86], ⟨489, true, (405043/1000000)⟩⟩, ⟨.polynomial 117, [34], ⟨135, false, (437399/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 3, 103, 44, 102, 31, 89], ⟨169, true, (98217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [88, 95, 12, 56, 88], ⟨37, false, (111923/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [89, 96, 13, 57, 20, 97], ⟨157, true, (45407/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [90, 97, 14, 58, 55, 30], ⟨578, true, (57347/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [91, 98, 15, 59, 106, 35, 93], ⟨179, true, (55919/500000)⟩⟩]
def state104 : List Endpoint := [⟨179, true, (55919/500000)⟩, ⟨578, true, (57347/500000)⟩, ⟨157, true, (45407/200000)⟩, ⟨37, false, (111923/250000)⟩, ⟨169, true, (98217/1000000)⟩, ⟨135, false, (437399/500000)⟩, ⟨489, true, (405043/1000000)⟩, ⟨359, true, (213413/500000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [91, 98, 63, 49, 25, 65, 27], ⟨678, true, (115327/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [92, 99, 64, 50, 16, 44, 38], ⟨689, true, (167369/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [92, 76, 110, 112, 19, 59], ⟨68, true, (6389/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [87, 101, 49, 38, 59, 12, 34], ⟨469, true, (254173/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [88, 102, 50, 39, 14, 33, 4], ⟨679, true, (154401/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [87, 31, 51, 18, 110, 106, 49], ⟨368, true, (106157/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [88, 48, 17, 110, 111, 107, 50], ⟨378, true, (96961/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [88, 102, 26, 111, 63, 3], ⟨479, true, (36113/200000)⟩⟩]
def state105 : List Endpoint := [⟨479, true, (36113/200000)⟩, ⟨378, true, (96961/1000000)⟩, ⟨368, true, (106157/1000000)⟩, ⟨679, true, (154401/1000000)⟩, ⟨469, true, (254173/1000000)⟩, ⟨68, true, (6389/40000)⟩, ⟨689, true, (167369/1000000)⟩, ⟨678, true, (115327/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨479, true, (36113/200000)⟩, ⟨378, true, (96961/1000000)⟩, ⟨368, true, (106157/1000000)⟩, ⟨679, true, (154401/1000000)⟩, ⟨469, true, (254173/1000000)⟩, ⟨68, true, (6389/40000)⟩, ⟨689, true, (167369/1000000)⟩, ⟨678, true, (115327/1000000)⟩, ⟨179, true, (55919/500000)⟩, ⟨578, true, (57347/500000)⟩, ⟨157, true, (45407/200000)⟩, ⟨37, false, (111923/250000)⟩, ⟨169, true, (98217/1000000)⟩, ⟨135, false, (437399/500000)⟩, ⟨489, true, (405043/1000000)⟩, ⟨359, true, (213413/500000)⟩, ⟨356, true, (395291/1000000)⟩, ⟨279, true, (370071/1000000)⟩, ⟨469, false, (94917/200000)⟩, ⟨246, true, (30891/100000)⟩, ⟨239, true, (409579/1000000)⟩, ⟨57, true, (335803/1000000)⟩, ⟨39, true, (435313/1000000)⟩, ⟨267, true, (12291/100000)⟩, ⟨248, true, (198443/1000000)⟩, ⟨69, true, (2241/20000)⟩, ⟨347, true, (114303/1000000)⟩, ⟨15, true, (7643/40000)⟩, ⟨78, true, (39083/200000)⟩, ⟨146, true, (5189/25000)⟩, ⟨178, true, (57039/500000)⟩, ⟨369, true, (7467/50000)⟩, ⟨379, true, (148303/1000000)⟩, ⟨168, true, (56367/500000)⟩, ⟨149, true, (105667/1000000)⟩, ⟨358, true, (12667/125000)⟩, ⟨579, true, (185523/1000000)⟩, ⟨268, true, (7003/40000)⟩, ⟨139, true, (14217/100000)⟩, ⟨129, true, (101543/1000000)⟩, ⟨138, true, (32583/250000)⟩, ⟨38, true, (105431/1000000)⟩, ⟨36, true, (173923/1000000)⟩, ⟨17, true, (170447/500000)⟩, ⟨35, true, (376169/500000)⟩, ⟨45, true, (49073/125000)⟩, ⟨589, false, (21561976353/31500500000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 46, 52, 53, 57, 61, 66, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [51, 4, 73, 19, 53, 34], ⟨146, false, (437343/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [52, 1, 18, 75, 52], ⟨279, false, (60293/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 5, 75, 25, 83, 45, 79], ⟨16, true, (32809/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [51, 39, 35, 72, 74, 70, 17], ⟨478, true, (131539/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [51, 67, 4, 0, 33, 37, 16], ⟨167, true, (11679/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [51, 68, 41, 14, 49, 46, 27], ⟨37, true, (124299/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [52, 69, 42, 15, 76, 46, 44], ⟨137, true, (187931/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [53, 70, 43, 16, 23, 9, 38], ⟨367, true, (38169/250000)⟩⟩]
def state106 : List Endpoint := [⟨367, true, (38169/250000)⟩, ⟨137, true, (187931/1000000)⟩, ⟨37, true, (124299/500000)⟩, ⟨167, true, (11679/100000)⟩, ⟨478, true, (131539/1000000)⟩, ⟨16, true, (32809/250000)⟩, ⟨279, false, (60293/100000)⟩, ⟨146, false, (437343/1000000)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 0, [84, 0], ⟨35, true, (376263/500000)⟩⟩, ⟨.polynomial 65, [85, 16], ⟨58, true, (715177/1000000)⟩⟩, ⟨.polynomial 66, [75, 5], ⟨124, true, (4479/6250)⟩⟩, ⟨.polynomial 1, [76, 14], ⟨249, true, (754251/1000000)⟩⟩, ⟨.polynomial 69, [74, 6, 81], ⟨57, false, (534897/1000000)⟩⟩, ⟨.polynomial 70, [55, 10, 81], ⟨13, true, (398159/1000000)⟩⟩, ⟨.polynomial 72, [93, 42, 10], ⟨48, true, (209977/500000)⟩⟩, ⟨.polynomial 74, [12, 20, 48], ⟨18, true, (80739/200000)⟩⟩]
def state107 : List Endpoint := [⟨18, true, (80739/200000)⟩, ⟨48, true, (209977/500000)⟩, ⟨13, true, (398159/1000000)⟩, ⟨57, false, (534897/1000000)⟩, ⟨249, true, (754251/1000000)⟩, ⟨124, true, (4479/6250)⟩, ⟨58, true, (715177/1000000)⟩, ⟨35, true, (376263/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 75, [92, 41, 19], ⟨79, true, (359451/1000000)⟩⟩, ⟨.polynomial 76, [22, 42, 23], ⟨89, true, (54893/125000)⟩⟩, ⟨.polynomial 82, [55, 91, 24], ⟨289, true, (108861/250000)⟩⟩, ⟨.polynomial 83, [45, 11, 84], ⟨346, true, (359979/1000000)⟩⟩, ⟨.polynomial 85, [85, 16, 27], ⟨468, true, (169933/500000)⟩⟩, ⟨.polynomial 87, [31, 30, 51], ⟨158, true, (455807/1000000)⟩⟩, ⟨.polynomial 103, [13, 98, 16, 100, 9], ⟨36, true, (8703/50000)⟩⟩, ⟨.polynomial 110, [98, 11, 43, 47, 72], ⟨234, true, (4319/25000)⟩⟩]
def state108 : List Endpoint := [⟨234, true, (4319/25000)⟩, ⟨36, true, (8703/50000)⟩, ⟨158, true, (455807/1000000)⟩, ⟨468, true, (169933/500000)⟩, ⟨346, true, (359979/1000000)⟩, ⟨289, true, (108861/250000)⟩, ⟨89, true, (54893/125000)⟩, ⟨79, true, (359451/1000000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 9, [13, 97, 43, 63, 75], ⟨126, true, (55913/500000)⟩⟩, ⟨.polynomial 10, [107, 60, 16, 100, 81], ⟨38, true, (52729/500000)⟩⟩, ⟨.polynomial 111, [12, 27, 0, 19, 37], ⟨138, true, (65251/500000)⟩⟩, ⟨.polynomial 119, [1, 59, 49, 28, 38], ⟨389, true, (64607/500000)⟩⟩, ⟨.polynomial 13, [102, 32, 16, 93, 80], ⟨479, true, (2822/15625)⟩⟩, ⟨.polynomial 118, [20, 93, 56, 44, 42], ⟨59, true, (173229/1000000)⟩⟩, ⟨.polynomial 16, [111, 64, 107, 19, 90], ⟨129, true, (101561/1000000)⟩⟩, ⟨.polynomial 91, [15, 95, 108, 9, 89], ⟨189, true, (121113/1000000)⟩⟩]
def state109 : List Endpoint := [⟨189, true, (121113/1000000)⟩, ⟨129, true, (101561/1000000)⟩, ⟨59, true, (173229/1000000)⟩, ⟨479, true, (2822/15625)⟩, ⟨389, true, (64607/500000)⟩, ⟨138, true, (65251/500000)⟩, ⟨38, true, (52729/500000)⟩, ⟨126, true, (55913/500000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def kept110 : List Endpoint := [⟨189, true, (121113/1000000)⟩, ⟨129, true, (101561/1000000)⟩, ⟨59, true, (173229/1000000)⟩, ⟨479, true, (2822/15625)⟩, ⟨389, true, (64607/500000)⟩, ⟨138, true, (65251/500000)⟩, ⟨38, true, (52729/500000)⟩, ⟨126, true, (55913/500000)⟩, ⟨234, true, (4319/25000)⟩, ⟨36, true, (8703/50000)⟩, ⟨468, true, (169933/500000)⟩, ⟨346, true, (359979/1000000)⟩, ⟨289, true, (108861/250000)⟩, ⟨89, true, (54893/125000)⟩, ⟨79, true, (359451/1000000)⟩, ⟨48, true, (209977/500000)⟩, ⟨249, true, (754251/1000000)⟩, ⟨124, true, (4479/6250)⟩, ⟨58, true, (715177/1000000)⟩, ⟨35, true, (376263/500000)⟩, ⟨367, true, (38169/250000)⟩, ⟨137, true, (187931/1000000)⟩, ⟨37, true, (124299/500000)⟩, ⟨478, true, (131539/1000000)⟩, ⟨16, true, (32809/250000)⟩, ⟨146, false, (437343/1000000)⟩, ⟨378, true, (96961/1000000)⟩, ⟨368, true, (106157/1000000)⟩, ⟨679, true, (154401/1000000)⟩, ⟨689, true, (167369/1000000)⟩, ⟨179, true, (55919/500000)⟩, ⟨37, false, (111923/250000)⟩, ⟨169, true, (98217/1000000)⟩, ⟨469, false, (94917/200000)⟩, ⟨246, true, (30891/100000)⟩, ⟨57, true, (335803/1000000)⟩, ⟨248, true, (198443/1000000)⟩, ⟨15, true, (7643/40000)⟩, ⟨369, true, (7467/50000)⟩, ⟨379, true, (148303/1000000)⟩, ⟨149, true, (105667/1000000)⟩, ⟨45, true, (49073/125000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked110 : references state109 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 33, 34, 35, 38, 40, 43, 44, 50, 51, 53, 56, 59, 63, 64, 66, 77, 79, 80, 82, 83, 84, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112] = some kept110 := by decide +kernel

def steps110 : List Step := [⟨.polynomial 18, [64, 32, 60, 40, 25], ⟨139, true, (35587/250000)⟩⟩, ⟨.polynomial 115, [35, 39, 66, 12, 34], ⟨236, true, (167747/1000000)⟩⟩, ⟨.polynomial 113, [37, 41, 16, 63, 33], ⟨579, true, (46477/250000)⟩⟩, ⟨.polynomial 19, [9, 62, 21, 66, 54], ⟨358, true, (50677/500000)⟩⟩, ⟨.polynomial 20, [20, 60, 5, 62, 48], ⟨149, true, (105699/1000000)⟩⟩, ⟨.polynomial 120, [65, 23, 32, 42, 10, 74, 59], ⟨168, true, (14109/125000)⟩⟩, ⟨.polynomial 106, [32, 8, 61, 25, 10, 41, 56], ⟨379, true, (74257/500000)⟩⟩, ⟨.polynomial 25, [67, 23, 39, 15, 6, 41, 54], ⟨369, true, (149557/1000000)⟩⟩]
def state110 : List Endpoint := [⟨369, true, (149557/1000000)⟩, ⟨379, true, (74257/500000)⟩, ⟨168, true, (14109/125000)⟩, ⟨149, true, (105699/1000000)⟩, ⟨358, true, (50677/500000)⟩, ⟨579, true, (46477/250000)⟩, ⟨236, true, (167747/1000000)⟩, ⟨139, true, (35587/250000)⟩] ++ kept110
theorem checked110 : replayWithCorners facts clauses kept110 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 116, [63, 25, 8, 74, 38, 44, 53], ⟨178, true, (11421/100000)⟩⟩, ⟨.polynomial 26, [73, 74, 69, 25, 20, 10, 57], ⟨146, true, (207637/1000000)⟩⟩, ⟨.polynomial 28, [65, 29, 23, 71, 24, 6, 53], ⟨78, true, (195563/1000000)⟩⟩, ⟨.polynomial 30, [80, 32, 78, 73, 46, 71, 64], ⟨567, true, (74923/500000)⟩⟩, ⟨.polynomial 95, [53, 38, 71, 34, 27, 73, 62], ⟨347, true, (22873/200000)⟩⟩, ⟨.polynomial 99, [47, 68, 70, 25, 79, 42, 55], ⟨267, true, (123133/1000000)⟩⟩, ⟨.polynomial 44, [23, 38, 74], ⟨13, true, (49787/125000)⟩⟩, ⟨.polynomial 48, [85, 4, 38], ⟨48, true, (210051/500000)⟩⟩]
def state111 : List Endpoint := [⟨48, true, (210051/500000)⟩, ⟨13, true, (49787/125000)⟩, ⟨267, true, (123133/1000000)⟩, ⟨347, true, (22873/200000)⟩, ⟨567, true, (74923/500000)⟩, ⟨78, true, (195563/1000000)⟩, ⟨146, true, (207637/1000000)⟩, ⟨178, true, (11421/100000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def kept112 : List Endpoint := [⟨48, true, (210051/500000)⟩, ⟨13, true, (49787/125000)⟩, ⟨267, true, (123133/1000000)⟩, ⟨347, true, (22873/200000)⟩, ⟨567, true, (74923/500000)⟩, ⟨78, true, (195563/1000000)⟩, ⟨146, true, (207637/1000000)⟩, ⟨178, true, (11421/100000)⟩, ⟨369, true, (149557/1000000)⟩, ⟨379, true, (74257/500000)⟩, ⟨168, true, (14109/125000)⟩, ⟨149, true, (105699/1000000)⟩, ⟨579, true, (46477/250000)⟩, ⟨236, true, (167747/1000000)⟩, ⟨139, true, (35587/250000)⟩, ⟨479, true, (2822/15625)⟩, ⟨126, true, (55913/500000)⟩, ⟨36, true, (8703/50000)⟩, ⟨468, true, (169933/500000)⟩, ⟨249, true, (754251/1000000)⟩, ⟨124, true, (4479/6250)⟩, ⟨58, true, (715177/1000000)⟩, ⟨35, true, (376263/500000)⟩, ⟨367, true, (38169/250000)⟩, ⟨478, true, (131539/1000000)⟩, ⟨16, true, (32809/250000)⟩, ⟨378, true, (96961/1000000)⟩, ⟨679, true, (154401/1000000)⟩, ⟨489, false, (21691436631/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked112 : references state111 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 19, 23, 25, 26, 32, 33, 34, 35, 36, 39, 40, 42, 44, 58, 59, 62, 65, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 81, 82, 83, 84, 85, 87] = some kept112 := by decide +kernel

def steps112 : List Step := [⟨.polynomial 52, [13, 16, 39], ⟨123, true, (372573/1000000)⟩⟩, ⟨.polynomial 53, [14, 43, 9], ⟨239, true, (6411/15625)⟩⟩, ⟨.polynomial 101, [45, 4, 39], ⟨246, true, (309133/1000000)⟩⟩, ⟨.polynomial 57, [5, 45, 30], ⟨279, true, (185267/500000)⟩⟩, ⟨.polynomial 58, [7, 13, 19], ⟨349, true, (443487/1000000)⟩⟩, ⟨.polynomial 59, [45, 28, 9], ⟨356, true, (197761/500000)⟩⟩, ⟨.polynomial 61, [30, 21, 41], ⟨489, true, (405147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [41, 1, 53, 24, 52, 21, 43], ⟨169, true, (24559/250000)⟩⟩]
def state112 : List Endpoint := [⟨169, true, (24559/250000)⟩, ⟨489, true, (405147/1000000)⟩, ⟨356, true, (197761/500000)⟩, ⟨349, true, (443487/1000000)⟩, ⟨279, true, (185267/500000)⟩, ⟨246, true, (309133/1000000)⟩, ⟨239, true, (6411/15625)⟩, ⟨123, true, (372573/1000000)⟩] ++ kept112
theorem checked112 : replayWithCorners facts clauses kept112 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [41, 47, 33, 25, 13, 34, 15], ⟨678, true, (28851/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [40, 48, 25, 22, 28, 4, 20], ⟨469, true, (3179/12500)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [40, 47, 12, 53, 29, 0], ⟨479, true, (36127/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [40, 23, 20, 51, 52, 49, 4], ⟨478, true, (4111/31250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [40, 47, 1, 0, 18, 22, 4], ⟨167, true, (2337/20000)⟩⟩]
def state113 : List Endpoint := [⟨167, true, (2337/20000)⟩, ⟨478, true, (4111/31250)⟩, ⟨479, true, (36127/200000)⟩, ⟨469, true, (3179/12500)⟩, ⟨678, true, (28851/250000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-376263/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-49787/125000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-210051/500000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-715177/1000000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-6411/15625),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-372573/1000000),[])]
def factor6 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-754251/1000000),[])]
def factor7 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-4479/6250),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-169933/500000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-195563/1000000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-28851/250000),[])]
def factor12 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-309133/1000000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-185267/500000),[])]
def factor15 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor16 : Polynomial := [(1,[8]), (-1,[6]), ((-351149/1260000),[])]
def factor17 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state113, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (376263/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((376263/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (49787/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((49787/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (210051/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((210051/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (715177/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((715177/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (6411/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((6411/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (372573/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((372573/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (754251/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((754251/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (4479/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((4479/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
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
  · have he := hb (⟨468, true, (169933/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((169933/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (195563/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((195563/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (28851/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((28851/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (309133/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((309133/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (185267/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((185267/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hd := p.ha_separation.1 (Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel))
    have hp : 0 ≤ (X 1).1-(X 0).1 := by linarith only [hd]
    have hu := hb (⟨14, false, (189/251)⟩) (by decide +kernel)
    change areaVars W (areaIndex (0,4,1)) ≤ (((189/251):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨167, true, (2337/20000)⟩) (by decide +kernel)
    change (((2337/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,1)) at hl
    rw [← signed_areaVars_index (6,7,1) true hs (by decide) (by decide +kernel)] at hl
    have hr := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,0)) at hr
    rw [← signed_areaVars_index (6,7,0) false hs (by decide) (by decide +kernel)] at hr
    have hbnd : h-a ≤ (((189/251):ℚ):ℝ) := by
      norm_num [sgArea,Bracket.eval,sarea,vertices,sixConfig,nConfig] at hu ⊢
      linarith only [hu]
    have he := ha_line_difference a h (X 0) (X 1)
    have hm := mul_le_mul_of_nonneg_right hbnd hp
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hr he hm ⊢
    nlinarith only [hl,hr,he,hm]
  · have he := p.contact_order
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(16883/40000)), ((31/251),(451423/1000000)), ((165497/250000),(220/251)), ((557287/1000000),(220/251)), ((557287/1000000),(220/251)), ((618377/1000000),(220/251)), ((43301/200000),(222697/500000)), ((310421/1000000),(110777/200000)), ((247597/500000),(156699/200000)), ((6449/20000),(83581/125000)), ((815721/1000000),1), ((31/251),(16519/40000)), ((31/251),(17143/50000)), ((85099/100000),1)]

def box0 : Box := [((31/251),(16883/40000)), ((31/251),(451423/1000000)), ((654801/1000000),(220/251)), ((543607/1000000),(220/251)), ((265111/500000),(220/251)), ((23117/40000),(220/251)), ((43301/200000),(93167/200000)), ((60911/200000),(110777/200000)), ((240097/500000),(156699/200000)), ((59697/200000),(83581/125000)), ((392337/500000),1), ((31/251),(427751/1000000)), ((31/251),(401019/1000000)), ((400787/500000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(654801/1000000)⟩, ⟨1,0,false,(16883/40000)⟩, ⟨1,5,true,(23117/40000)⟩, ⟨2,3,true,(543607/1000000)⟩, ⟨3,10,true,(392337/500000)⟩, ⟨3,11,false,(427751/1000000)⟩, ⟨4,1,false,(466191/1000000)⟩, ⟨5,1,false,(451423/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpppmpppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(16883/40000)), ((31/251),(451423/1000000)), ((654801/1000000),(220/251)), ((557287/1000000),(220/251)), ((265111/500000),(220/251)), ((73137/125000),(220/251)), ((43301/200000),(93167/200000)), ((310421/1000000),(110777/200000)), ((240097/500000),(156699/200000)), ((320829/1000000),(83581/125000)), ((809547/1000000),1), ((31/251),(427751/1000000)), ((31/251),(17419/50000)), ((85099/100000),1)]
def cutGroup1 : List Cut := [⟨6,12,false,(17419/50000)⟩, ⟨6,13,true,(85099/100000)⟩, ⟨7,5,true,(73137/125000)⟩, ⟨8,10,true,(809547/1000000)⟩, ⟨9,3,true,(557287/1000000)⟩, ⟨10,9,true,(79767/250000)⟩, ⟨11,9,true,(320829/1000000)⟩, ⟨12,7,true,(310421/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(16883/40000)), ((31/251),(451423/1000000)), ((165497/250000),(220/251)), ((557287/1000000),(220/251)), ((557287/1000000),(220/251)), ((618377/1000000),(220/251)), ((43301/200000),(222697/500000)), ((310421/1000000),(110777/200000)), ((247597/500000),(156699/200000)), ((320829/1000000),(83581/125000)), ((809547/1000000),1), ((31/251),(16519/40000)), ((31/251),(17143/50000)), ((85099/100000),1)]
def cutGroup2 : List Cut := [⟨13,6,false,(222697/500000)⟩, ⟨14,8,true,(494039/1000000)⟩, ⟨15,5,true,(618377/1000000)⟩, ⟨16,8,true,(247597/500000)⟩, ⟨17,4,true,(557287/1000000)⟩, ⟨0,2,true,(165497/250000)⟩, ⟨3,11,false,(16519/40000)⟩, ⟨6,12,false,(17143/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨8,10,true,(815721/1000000)⟩, ⟨11,9,true,(6449/20000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state113, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRmpppmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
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
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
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
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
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
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hkept110 := retain_endpoints hstate109 retainChecked110
  have hstate110 := replayWithCorners_sound hs hx hr hkept110 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hkept112 := retain_endpoints hstate111 retainChecked112
  have hstate112 := replayWithCorners_sound hs hx hr hkept112 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  exact coordinate_bounds p hbox hs hstate113


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-610875217901/5020000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((68953247/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-49919765827/5020000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-12785611573/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((31660453/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-172628326017/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-20568539689141/251000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((495516496197/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-903185283/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-31720337323/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-82562518149/500000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((1707757965647/50200000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-36195054447/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((359204614083471/12600200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb17 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: tb14
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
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
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((6333581918241/10040000000000))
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
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((159323128107381/251000000000000))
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

def seeds : List Endpoint := [⟨589, false, (4273944681/6300100000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨458, false, (44692703/125500000)⟩, ⟨145, false, (109227173/251000000)⟩, ⟨139, false, (6858663064661/12550000000000)⟩, ⟨138, false, (1429821480693/2510000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12757517843/15750250000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2064534339/2520040000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51912522363/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨12, false, (85318947/251000000)⟩, ⟨25, false, (6333581918241/10040000000000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (82562518149/500000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (6825610101/63001000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨349, true, (5051245168709/12550000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (4058947785501/12550000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (609466299896877/6300100000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (17620143630293/50200000000000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (25769153986389/62750000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (4273944681/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((4273944681/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (51369408563/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51369408563/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (43013874899/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43013874899/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (88292067/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((88292067/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (44692703/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((44692703/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (109227173/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((109227173/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (6858663064661/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((6858663064661/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (1429821480693/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((1429821480693/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (12757517843/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((12757517843/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2064534339/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2064534339/2520040000))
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
    cap_seed hs (2,5,1) true (51912522363/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51912522363/63001000000))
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
    cap_seed hs (2,4,6) true (25589590296579/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((25589590296579/50200000000000))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cap_seed hs (0,4,5) true (159323128107381/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((159323128107381/251000000000000))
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
    cap_seed hs (0,3,4) true (2067366623/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2067366623/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (85318947/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((85318947/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (6333581918241/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((6333581918241/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (6297190398241/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((6297190398241/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (82562518149/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-82562518149/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6825610101/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6825610101/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (4472649/7843750) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-4472649/7843750))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (5051245168709/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-5051245168709/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (141772827/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-141772827/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (4058947785501/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-4058947785501/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (609466299896877/6300100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-609466299896877/6300100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (17620143630293/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-17620143630293/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (25769153986389/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-25769153986389/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(1,[246, 479]), (-1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 4 5 7 8 9
def clause : Clause := [[(-1,[578, 49]), (-1,[789, 45]), (-1,[589, 47]), (1,[579, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 3 5 7 8 9
def clause : Clause := [[(-1,[578, 239]), (-1,[789, 235]), (1,[589, 237]), (-1,[579, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 0 7 8 9
def clause : Clause := [[(1,[78, 359]), (-1,[789, 35]), (-1,[89, 357]), (-1,[79, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(-1,[234, 789]), (1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 8 9 0 2 4 7
def clause : Clause := [[(-1,[24, 789]), (-1,[247, 89]), (-1,[47, 289]), (1,[27, 489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 8 9 0 3 5 7
def clause : Clause := [[(-1,[35, 789]), (-1,[357, 89]), (-1,[57, 389]), (1,[37, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 8 9 2 4 6 7
def clause : Clause := [[(-1,[246, 789]), (-1,[467, 289]), (1,[267, 489]), (-1,[247, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.supportPent (6,3,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (1,[78, 579]), (-1,[79, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨8,0,3,7,9⟩
def clause : Clause := [[(-1,[38, 789]), (1,[78, 389]), (-1,[89, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 7 9 2 3 4 8
def clause : Clause := [[(-1,[234, 789]), (-1,[348, 279]), (1,[248, 379]), (-1,[238, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨3,0,1,7,8⟩
def clause : Clause := [[(-1,[13, 378]), (1,[37, 138]), (-1,[38, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 4 1 6 8 9
def clause : Clause := [[(-1,[168, 249]), (1,[689, 124]), (-1,[189, 246]), (-1,[169, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(1,[236, 469]), (-1,[246, 369]), (-1,[269, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(-1,[246, 689]), (1,[268, 469]), (-1,[269, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(1,[156, 189]), (-1,[158, 169]), (-1,[159, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨9,5,1,6,8⟩
def clause : Clause := [[(-1,[159, 689]), (1,[569, 189]), (-1,[589, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C1.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C1.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,3,8,7,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    signed_clause hs C112.terms (by
      have h := p.upper_area.2
      norm_num [C112.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [28, 79], ⟨367, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [15, 44], ⟨679, false, (55329/200000)⟩⟩, ⟨.polynomial 2, [89, 86, 49], ⟨45, true, (294341/1000000)⟩⟩, ⟨.polynomial 3, [90, 81, 45], ⟨49, true, (2809/8000)⟩⟩, ⟨.polynomial 4, [20, 74, 68], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 5, [101, 87, 99, 93, 33], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [97, 90, 96, 93, 32], ⟨36, true, (20231/125000)⟩⟩, ⟨.polynomial 7, [94, 89, 92, 91, 33], ⟨68, true, (142557/1000000)⟩⟩]
def state0 : List Endpoint := [⟨68, true, (142557/1000000)⟩, ⟨36, true, (20231/125000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨146, false, (100899/200000)⟩, ⟨49, true, (2809/8000)⟩, ⟨45, true, (294341/1000000)⟩, ⟨679, false, (55329/200000)⟩, ⟨367, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [79, 69, 78, 71, 22], ⟨126, true, (104429/1000000)⟩⟩, ⟨.polynomial 9, [105, 60, 99, 82, 28], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 10, [100, 65, 0, 69, 39], ⟨358, true, (93307/1000000)⟩⟩, ⟨.polynomial 11, [85, 66, 84, 69, 18], ⟨234, true, (68881/500000)⟩⟩, ⟨.polynomial 11, [86, 67, 85, 70, 32], ⟨138, true, (23781/200000)⟩⟩, ⟨.polynomial 12, [86, 67, 85, 68, 33], ⟨389, true, (96029/1000000)⟩⟩, ⟨.polynomial 13, [83, 56, 82, 57, 29], ⟨479, true, (156739/1000000)⟩⟩, ⟨.polynomial 14, [98, 4, 97, 67, 43], ⟨578, true, (103337/1000000)⟩⟩]
def state1 : List Endpoint := [⟨578, true, (103337/1000000)⟩, ⟨479, true, (156739/1000000)⟩, ⟨389, true, (96029/1000000)⟩, ⟨138, true, (23781/200000)⟩, ⟨234, true, (68881/500000)⟩, ⟨358, true, (93307/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (104429/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [109, 60, 96, 87, 41], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 16, [106, 57, 97, 70, 23], ⟨15, true, (2258/15625)⟩⟩, ⟨.polynomial 17, [76, 55, 68, 62, 13], ⟨139, true, (60633/500000)⟩⟩, ⟨.polynomial 18, [9, 65, 101, 74, 43], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 19, [88, 60, 3, 65, 32], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 20, [95, 108, 71, 116, 12, 112, 46], ⟨236, true, (12587/100000)⟩⟩, ⟨.polynomial 21, [6, 18, 55, 19, 61, 108, 46], ⟨579, true, (118999/1000000)⟩⟩, ⟨.polynomial 22, [73, 105, 72, 5, 10, 107, 51], ⟨168, true, (50793/500000)⟩⟩]
def state2 : List Endpoint := [⟨168, true, (50793/500000)⟩, ⟨579, true, (118999/1000000)⟩, ⟨236, true, (12587/100000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨139, true, (60633/500000)⟩, ⟨15, true, (2258/15625)⟩, ⟨129, true, (243/2500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [60, 114, 72, 6, 11, 107, 46], ⟨137, true, (126819/1000000)⟩⟩, ⟨.polynomial 24, [9, 97, 58, 100, 2, 98, 25], ⟨237, true, (4853/50000)⟩⟩, ⟨.polynomial 25, [76, 94, 63, 14, 7, 96, 42], ⟨369, true, (63427/500000)⟩⟩, ⟨.polynomial 26, [85, 88, 77, 95, 84, 10, 44], ⟨146, true, (19149/100000)⟩⟩, ⟨.polynomial 26, [86, 89, 78, 96, 85, 11, 23], ⟨239, true, (28581/100000)⟩⟩, ⟨.polynomial 27, [62, 119, 105, 81, 106, 9, 37], ⟨78, true, (20659/125000)⟩⟩, ⟨.polynomial 28, [27, 80, 114, 88, 117, 83, 57], ⟨456, true, (201417/1000000)⟩⟩, ⟨.polynomial 29, [115, 6, 110, 84, 114, 81, 58], ⟨567, true, (68767/500000)⟩⟩]
def state3 : List Endpoint := [⟨567, true, (68767/500000)⟩, ⟨456, true, (201417/1000000)⟩, ⟨78, true, (20659/125000)⟩, ⟨239, true, (28581/100000)⟩, ⟨146, true, (19149/100000)⟩, ⟨369, true, (63427/500000)⟩, ⟨237, true, (4853/50000)⟩, ⟨137, true, (126819/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [99, 13, 93, 85, 97, 82, 50], ⟨569, true, (8547/62500)⟩⟩, ⟨.polynomial 31, [123, 67, 13, 112, 23, 1, 55], ⟨367, true, (99257/1000000)⟩⟩, ⟨.polynomial 32, [13, 96, 17, 77, 102, 72, 50], ⟨679, true, (47159/500000)⟩⟩, ⟨.polynomial 33, [15, 113, 117, 8, 25, 2, 63], ⟨689, true, (5039/40000)⟩⟩, ⟨.polynomial 34, [24, 69, 104, 84, 7, 77, 45], ⟨278, true, (25663/200000)⟩⟩, ⟨.polynomial 35, [90, 70, 77, 85, 18, 21, 45], ⟨178, true, (49277/500000)⟩⟩, ⟨.polynomial 36, [128, 71, 18, 115, 28, 15, 60], ⟨379, true, (58969/500000)⟩⟩, ⟨.polynomial 37, [134, 72, 108, 115, 125, 99, 41], ⟨27, true, (129869/1000000)⟩⟩]
def state4 : List Endpoint := [⟨27, true, (129869/1000000)⟩, ⟨379, true, (58969/500000)⟩, ⟨178, true, (49277/500000)⟩, ⟨278, true, (25663/200000)⟩, ⟨689, true, (5039/40000)⟩, ⟨679, true, (47159/500000)⟩, ⟨367, true, (99257/1000000)⟩, ⟨569, true, (8547/62500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨27, true, (129869/1000000)⟩, ⟨379, true, (58969/500000)⟩, ⟨178, true, (49277/500000)⟩, ⟨278, true, (25663/200000)⟩, ⟨689, true, (5039/40000)⟩, ⟨679, true, (47159/500000)⟩, ⟨367, true, (99257/1000000)⟩, ⟨569, true, (8547/62500)⟩, ⟨567, true, (68767/500000)⟩, ⟨456, true, (201417/1000000)⟩, ⟨78, true, (20659/125000)⟩, ⟨146, true, (19149/100000)⟩, ⟨369, true, (63427/500000)⟩, ⟨237, true, (4853/50000)⟩, ⟨168, true, (50793/500000)⟩, ⟨579, true, (118999/1000000)⟩, ⟨236, true, (12587/100000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨139, true, (60633/500000)⟩, ⟨15, true, (2258/15625)⟩, ⟨129, true, (243/2500)⟩, ⟨578, true, (103337/1000000)⟩, ⟨479, true, (156739/1000000)⟩, ⟨389, true, (96029/1000000)⟩, ⟨138, true, (23781/200000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (104429/1000000)⟩, ⟨68, true, (142557/1000000)⟩, ⟨36, true, (20231/125000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨679, false, (55329/200000)⟩, ⟨367, false, (55329/200000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨458, false, (44692703/125500000)⟩, ⟨145, false, (109227173/251000000)⟩, ⟨138, false, (1429821480693/2510000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12757517843/15750250000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2064534339/2520040000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51912522363/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨12, false, (85318947/251000000)⟩, ⟨25, false, (6333581918241/10040000000000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨349, true, (5051245168709/12550000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (4058947785501/12550000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (17620143630293/50200000000000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 78, 80, 81, 83, 85, 86, 90, 92, 93, 94, 95, 96, 98, 99, 100, 101, 106, 107, 108, 109, 110, 111, 113, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 130, 132, 133, 134, 136] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [100, 65, 74, 90, 96, 24, 33], ⟨37, true, (731/4000)⟩⟩, ⟨.polynomial 39, [88, 66, 71, 82, 87, 5, 36], ⟨267, true, (99217/1000000)⟩⟩, ⟨.polynomial 40, [2, 100, 88], ⟨24, true, (315869/1000000)⟩⟩, ⟨.polynomial 41, [32, 97, 76], ⟨13, true, (43481/125000)⟩⟩, ⟨.polynomial 42, [33, 95, 16], ⟨39, true, (190851/500000)⟩⟩, ⟨.polynomial 43, [104, 102, 14], ⟨45, true, (387417/1000000)⟩⟩, ⟨.polynomial 44, [105, 100, 17], ⟨14, true, (37749/100000)⟩⟩, ⟨.polynomial 45, [105, 17, 76], ⟨48, true, (43909/125000)⟩⟩]
def state5 : List Endpoint := [⟨48, true, (43909/125000)⟩, ⟨14, true, (37749/100000)⟩, ⟨45, true, (387417/1000000)⟩, ⟨39, true, (190851/500000)⟩, ⟨13, true, (43481/125000)⟩, ⟨24, true, (315869/1000000)⟩, ⟨267, true, (99217/1000000)⟩, ⟨37, true, (731/4000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [105, 100, 16], ⟨57, true, (161767/500000)⟩⟩, ⟨.polynomial 47, [37, 100, 13], ⟨89, true, (90383/250000)⟩⟩, ⟨.polynomial 48, [23, 93, 84], ⟨235, true, (14153/50000)⟩⟩, ⟨.polynomial 49, [27, 38, 84], ⟨123, true, (323299/1000000)⟩⟩, ⟨.polynomial 50, [28, 94, 24], ⟨239, true, (86431/250000)⟩⟩, ⟨.polynomial 51, [99, 11, 83], ⟨246, true, (285217/1000000)⟩⟩, ⟨.polynomial 52, [98, 96, 21], ⟨259, true, (5043/15625)⟩⟩, ⟨.polynomial 53, [98, 18, 37], ⟨258, true, (81163/250000)⟩⟩]
def state6 : List Endpoint := [⟨258, true, (81163/250000)⟩, ⟨259, true, (5043/15625)⟩, ⟨246, true, (285217/1000000)⟩, ⟨239, true, (86431/250000)⟩, ⟨123, true, (323299/1000000)⟩, ⟨235, true, (14153/50000)⟩, ⟨89, true, (90383/250000)⟩, ⟨57, true, (161767/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [43, 14, 83], ⟨127, true, (148323/500000)⟩⟩, ⟨.polynomial 55, [15, 99, 22], ⟨279, true, (57307/200000)⟩⟩, ⟨.polynomial 56, [92, 24, 26], ⟨356, true, (329791/1000000)⟩⟩, ⟨.polynomial 57, [93, 20, 34], ⟨359, true, (329937/1000000)⟩⟩, ⟨.polynomial 58, [89, 43, 85], ⟨489, true, (342739/1000000)⟩⟩, ⟨.polynomial 59, [53, 52], ⟨369, false, (379187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,5, false⟩, [86, 108, 120, 22, 85, 80], ⟨57, false, (270027/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,1, false⟩, [87, 109, 121, 23, 85, 80], ⟨17, false, (58009/100000)⟩⟩]
def state7 : List Endpoint := [⟨17, false, (58009/100000)⟩, ⟨57, false, (270027/500000)⟩, ⟨369, false, (379187/1000000)⟩, ⟨489, true, (342739/1000000)⟩, ⟨359, true, (329937/1000000)⟩, ⟨356, true, (329791/1000000)⟩, ⟨279, true, (57307/200000)⟩, ⟨127, true, (148323/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [88, 110, 122, 24, 50, 113, 101], ⟨378, true, (46811/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [89, 111, 123, 25, 18, 113], ⟨147, true, (1271/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 7, 123, 55, 119, 45, 94], ⟨169, true, (95999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [87, 101, 18, 26, 53, 81], ⟨78, false, (212041/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [88, 102, 19, 27, 23, 68], ⟨379, false, (44331/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [89, 103, 20, 28, 49, 104], ⟨157, true, (225813/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [90, 104, 21, 29, 125, 48], ⟨578, true, (54853/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [91, 105, 22, 30, 124, 50, 99], ⟨179, true, (103433/1000000)⟩⟩]
def state8 : List Endpoint := [⟨179, true, (103433/1000000)⟩, ⟨578, true, (54853/500000)⟩, ⟨157, true, (225813/1000000)⟩, ⟨379, false, (44331/125000)⟩, ⟨78, false, (212041/500000)⟩, ⟨169, true, (95999/1000000)⟩, ⟨147, true, (1271/8000)⟩, ⟨378, true, (46811/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [91, 105, 126, 61, 42, 7, 34], ⟨678, true, (104927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [92, 106, 127, 62, 23, 57, 99], ⟨689, true, (65633/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [92, 43, 131, 133, 26, 129], ⟨68, true, (76573/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [93, 44, 132, 134, 91, 72], ⟨468, false, (584519/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [13, 44, 128, 133, 66, 20, 39], ⟨268, true, (29137/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [90, 51, 2, 131, 141, 25, 126], ⟨236, true, (139839/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [88, 111, 65, 0, 123, 114, 55], ⟨469, true, (45993/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [89, 112, 66, 1, 24, 19, 107], ⟨569, true, (10179/62500)⟩⟩]
def state9 : List Endpoint := [⟨569, true, (10179/62500)⟩, ⟨469, true, (45993/200000)⟩, ⟨236, true, (139839/1000000)⟩, ⟨268, true, (29137/200000)⟩, ⟨468, false, (584519/1000000)⟩, ⟨68, true, (76573/500000)⟩, ⟨689, true, (65633/500000)⟩, ⟨678, true, (104927/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨569, true, (10179/62500)⟩, ⟨469, true, (45993/200000)⟩, ⟨236, true, (139839/1000000)⟩, ⟨268, true, (29137/200000)⟩, ⟨468, false, (584519/1000000)⟩, ⟨68, true, (76573/500000)⟩, ⟨689, true, (65633/500000)⟩, ⟨678, true, (104927/1000000)⟩, ⟨179, true, (103433/1000000)⟩, ⟨578, true, (54853/500000)⟩, ⟨157, true, (225813/1000000)⟩, ⟨379, false, (44331/125000)⟩, ⟨78, false, (212041/500000)⟩, ⟨169, true, (95999/1000000)⟩, ⟨147, true, (1271/8000)⟩, ⟨17, false, (58009/100000)⟩, ⟨57, false, (270027/500000)⟩, ⟨369, false, (379187/1000000)⟩, ⟨489, true, (342739/1000000)⟩, ⟨356, true, (329791/1000000)⟩, ⟨279, true, (57307/200000)⟩, ⟨127, true, (148323/500000)⟩, ⟨259, true, (5043/15625)⟩, ⟨246, true, (285217/1000000)⟩, ⟨239, true, (86431/250000)⟩, ⟨235, true, (14153/50000)⟩, ⟨57, true, (161767/500000)⟩, ⟨45, true, (387417/1000000)⟩, ⟨39, true, (190851/500000)⟩, ⟨13, true, (43481/125000)⟩, ⟨24, true, (315869/1000000)⟩, ⟨267, true, (99217/1000000)⟩, ⟨379, true, (58969/500000)⟩, ⟨178, true, (49277/500000)⟩, ⟨567, true, (68767/500000)⟩, ⟨78, true, (20659/125000)⟩, ⟨146, true, (19149/100000)⟩, ⟨369, true, (63427/500000)⟩, ⟨168, true, (50793/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨139, true, (60633/500000)⟩, ⟨15, true, (2258/15625)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (23781/200000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (104429/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨145, false, (109227173/251000000)⟩, ⟨138, false, (1429821480693/2510000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12757517843/15750250000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2064534339/2520040000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51912522363/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 31, 34, 35, 36, 37, 38, 41, 42, 48, 50, 51, 52, 54, 57, 58, 59, 60, 61, 65, 66, 67, 70, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 108, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 122, 123, 124, 125, 126, 128, 129, 131, 132, 133, 137, 138, 139, 140, 141, 142, 143, 144] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [64, 81, 46, 2, 20, 32, 8], ⟨679, true, (131529/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [64, 38, 89, 3, 104, 30, 98], ⟨16, true, (4979/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 38, 48, 25, 96, 86, 46], ⟨368, true, (101429/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [65, 17, 24, 95, 97, 87, 47], ⟨378, true, (23937/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [65, 82, 35, 96, 95, 5], ⟨479, true, (168569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [66, 83, 36, 97, 27, 84, 5], ⟨579, true, (73831/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [66, 7, 94, 29, 99, 49], ⟨126, true, (52633/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [67, 8, 95, 30, 69, 46], ⟨146, false, (466479/1000000)⟩⟩]
def state10 : List Endpoint := [⟨146, false, (466479/1000000)⟩, ⟨126, true, (52633/500000)⟩, ⟨579, true, (73831/500000)⟩, ⟨479, true, (168569/1000000)⟩, ⟨378, true, (23937/250000)⟩, ⟨368, true, (101429/1000000)⟩, ⟨16, true, (4979/40000)⟩, ⟨679, true, (131529/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [62, 2, 40, 90, 92, 88, 26], ⟨478, true, (30961/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [13, 16, 0, 87, 39, 111, 56], ⟨27, true, (33659/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [60, 86, 5, 1, 46, 48, 23], ⟨167, true, (22077/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [59, 87, 5, 20, 112, 56, 39], ⟨37, true, (112511/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [60, 88, 6, 21, 37, 106, 36], ⟨237, true, (39981/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [61, 89, 7, 22, 96, 57, 54], ⟨137, true, (45289/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [62, 90, 8, 23, 33, 11, 51], ⟨367, true, (68423/500000)⟩⟩, ⟨.polynomial 0, [111, 0], ⟨35, true, (92087/125000)⟩⟩]
def state11 : List Endpoint := [⟨35, true, (92087/125000)⟩, ⟨367, true, (68423/500000)⟩, ⟨137, true, (45289/250000)⟩, ⟨237, true, (39981/250000)⟩, ⟨37, true, (112511/500000)⟩, ⟨167, true, (22077/200000)⟩, ⟨27, true, (33659/250000)⟩, ⟨478, true, (30961/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [112, 23], ⟨58, true, (704777/1000000)⟩⟩, ⟨.polynomial 61, [95, 6], ⟨124, true, (142047/200000)⟩⟩, ⟨.polynomial 1, [96, 17], ⟨249, true, (731379/1000000)⟩⟩, ⟨.polynomial 62, [9, 118, 111], ⟨24, true, (80159/250000)⟩⟩, ⟨.polynomial 63, [8, 119, 105], ⟨34, true, (205511/500000)⟩⟩, ⟨.polynomial 64, [121, 19, 57], ⟨14, true, (81793/200000)⟩⟩, ⟨.polynomial 65, [121, 57, 13], ⟨48, true, (95529/250000)⟩⟩, ⟨.polynomial 66, [21, 119, 12], ⟨17, true, (16393/50000)⟩⟩]
def state12 : List Endpoint := [⟨17, true, (16393/50000)⟩, ⟨48, true, (95529/250000)⟩, ⟨14, true, (81793/200000)⟩, ⟨34, true, (205511/500000)⟩, ⟨24, true, (80159/250000)⟩, ⟨249, true, (731379/1000000)⟩, ⟨124, true, (142047/200000)⟩, ⟨58, true, (704777/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [22, 29, 62], ⟨18, true, (379207/1000000)⟩⟩, ⟨.polynomial 68, [121, 120, 24], ⟨79, true, (317529/1000000)⟩⟩, ⟨.polynomial 69, [31, 121, 32], ⟨89, true, (94353/250000)⟩⟩, ⟨.polynomial 70, [14, 116, 109], ⟨235, true, (86481/250000)⟩⟩, ⟨.polynomial 71, [30, 21, 109], ⟨123, true, (67621/200000)⟩⟩, ⟨.polynomial 72, [31, 117, 66], ⟨239, true, (359693/1000000)⟩⟩, ⟨.polynomial 73, [120, 118, 30], ⟨259, true, (5451/15625)⟩⟩, ⟨.polynomial 74, [62, 119, 30], ⟨279, true, (161873/500000)⟩⟩]
def state13 : List Endpoint := [⟨279, true, (161873/500000)⟩, ⟨259, true, (5451/15625)⟩, ⟨239, true, (359693/1000000)⟩, ⟨123, true, (67621/200000)⟩, ⟨235, true, (86481/250000)⟩, ⟨89, true, (94353/250000)⟩, ⟨79, true, (317529/1000000)⟩, ⟨18, true, (379207/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨279, true, (161873/500000)⟩, ⟨259, true, (5451/15625)⟩, ⟨239, true, (359693/1000000)⟩, ⟨123, true, (67621/200000)⟩, ⟨235, true, (86481/250000)⟩, ⟨89, true, (94353/250000)⟩, ⟨79, true, (317529/1000000)⟩, ⟨18, true, (379207/1000000)⟩, ⟨17, true, (16393/50000)⟩, ⟨48, true, (95529/250000)⟩, ⟨14, true, (81793/200000)⟩, ⟨34, true, (205511/500000)⟩, ⟨24, true, (80159/250000)⟩, ⟨249, true, (731379/1000000)⟩, ⟨124, true, (142047/200000)⟩, ⟨58, true, (704777/1000000)⟩, ⟨35, true, (92087/125000)⟩, ⟨367, true, (68423/500000)⟩, ⟨137, true, (45289/250000)⟩, ⟨237, true, (39981/250000)⟩, ⟨37, true, (112511/500000)⟩, ⟨167, true, (22077/200000)⟩, ⟨478, true, (30961/250000)⟩, ⟨146, false, (466479/1000000)⟩, ⟨579, true, (73831/500000)⟩, ⟨378, true, (23937/250000)⟩, ⟨16, true, (4979/40000)⟩, ⟨679, true, (131529/1000000)⟩, ⟨469, true, (45993/200000)⟩, ⟨236, true, (139839/1000000)⟩, ⟨268, true, (29137/200000)⟩, ⟨689, true, (65633/500000)⟩, ⟨678, true, (104927/1000000)⟩, ⟨578, true, (54853/500000)⟩, ⟨157, true, (225813/1000000)⟩, ⟨379, false, (44331/125000)⟩, ⟨78, false, (212041/500000)⟩, ⟨169, true, (95999/1000000)⟩, ⟨17, false, (58009/100000)⟩, ⟨57, false, (270027/500000)⟩, ⟨369, false, (379187/1000000)⟩, ⟨246, true, (285217/1000000)⟩, ⟨57, true, (161767/500000)⟩, ⟨45, true, (387417/1000000)⟩, ⟨178, true, (49277/500000)⟩, ⟨567, true, (68767/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨15, true, (2258/15625)⟩, ⟨129, true, (243/2500)⟩, ⟨38, true, (243/2500)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨145, false, (109227173/251000000)⟩, ⟨138, false, (1429821480693/2510000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12757517843/15750250000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2064534339/2520040000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51912522363/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 28, 30, 31, 33, 34, 35, 38, 39, 41, 42, 43, 44, 45, 47, 48, 49, 55, 58, 59, 65, 66, 71, 72, 74, 75, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 126, 128, 129, 130, 131, 132, 135, 136, 137] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [30, 91, 31], ⟨289, true, (369951/1000000)⟩⟩, ⟨.polynomial 76, [89, 18, 82], ⟨346, true, (161423/500000)⟩⟩, ⟨.polynomial 77, [87, 19, 47], ⟨356, true, (18369/50000)⟩⟩, ⟨.polynomial 78, [84, 25, 35], ⟨468, true, (321771/1000000)⟩⟩, ⟨.polynomial 79, [38, 37, 48], ⟨158, true, (434073/1000000)⟩⟩, ⟨.polynomial 80, [38, 29, 84], ⟨589, true, (10949/31250)⟩⟩, ⟨.polynomial 5, [109, 21, 108, 56, 82], ⟨28, true, (2643/25000)⟩⟩, ⟨.polynomial 6, [18, 105, 23, 107, 81], ⟨36, true, (42039/250000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (42039/250000)⟩, ⟨28, true, (2643/25000)⟩, ⟨589, true, (10949/31250)⟩, ⟨158, true, (434073/1000000)⟩, ⟨468, true, (321771/1000000)⟩, ⟨356, true, (18369/50000)⟩, ⟨346, true, (161423/500000)⟩, ⟨289, true, (369951/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 7, [108, 23, 17, 106, 82], ⟨68, true, (39811/250000)⟩⟩, ⟨.polynomial 81, [21, 58, 110, 22, 74], ⟨29, true, (2829/25000)⟩⟩, ⟨.polynomial 8, [24, 101, 51, 59, 73], ⟨126, true, (26747/250000)⟩⟩, ⟨.polynomial 9, [114, 58, 27, 106, 79], ⟨38, true, (6441/62500)⟩⟩, ⟨.polynomial 10, [28, 99, 0, 102, 89], ⟨358, true, (99029/1000000)⟩⟩, ⟨.polynomial 11, [16, 100, 108, 102, 69], ⟨234, true, (147411/1000000)⟩⟩, ⟨.polynomial 11, [17, 101, 109, 103, 83], ⟨138, true, (63617/500000)⟩⟩, ⟨.polynomial 13, [109, 43, 28, 96, 79], ⟨479, true, (43847/250000)⟩⟩]
def state15 : List Endpoint := [⟨479, true, (43847/250000)⟩, ⟨138, true, (63617/500000)⟩, ⟨234, true, (147411/1000000)⟩, ⟨358, true, (99029/1000000)⟩, ⟨38, true, (6441/62500)⟩, ⟨126, true, (26747/250000)⟩, ⟨29, true, (2829/25000)⟩, ⟨68, true, (39811/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 14, [58, 3, 31, 101, 92], ⟨578, true, (111333/1000000)⟩⟩, ⟨.polynomial 82, [65, 11, 32, 97, 69], ⟨59, true, (71241/500000)⟩⟩, ⟨.polynomial 15, [119, 64, 115, 32, 91], ⟨129, true, (24947/250000)⟩⟩, ⟨.polynomial 83, [26, 99, 116, 14, 90], ⟨189, true, (573/5000)⟩⟩, ⟨.polynomial 17, [109, 57, 104, 66, 43], ⟨139, true, (135721/1000000)⟩⟩, ⟨.polynomial 84, [63, 100, 27, 4, 57], ⟨579, true, (15431/100000)⟩⟩, ⟨.polynomial 18, [10, 105, 37, 109, 94], ⟨358, true, (99773/1000000)⟩⟩, ⟨.polynomial 85, [11, 102, 28, 48, 59], ⟨389, true, (10781/100000)⟩⟩]
def state16 : List Endpoint := [⟨389, true, (10781/100000)⟩, ⟨358, true, (99773/1000000)⟩, ⟨579, true, (15431/100000)⟩, ⟨139, true, (135721/1000000)⟩, ⟨189, true, (573/5000)⟩, ⟨129, true, (24947/250000)⟩, ⟨59, true, (71241/500000)⟩, ⟨578, true, (111333/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 19, [37, 104, 5, 106, 85], ⟨149, true, (20531/200000)⟩⟩, ⟨.polynomial 86, [50, 7, 104, 41, 1, 67, 95], ⟨379, true, (66763/500000)⟩⟩, ⟨.polynomial 25, [110, 39, 63, 12, 5, 67, 91], ⟨369, true, (17239/125000)⟩⟩, ⟨.polynomial 26, [116, 118, 111, 40, 25, 8, 93], ⟨146, true, (50719/250000)⟩⟩, ⟨.polynomial 87, [114, 119, 112, 29, 25, 9, 94], ⟨156, true, (811/5000)⟩⟩, ⟨.polynomial 27, [108, 45, 34, 114, 35, 6, 86], ⟨78, true, (89837/500000)⟩⟩, ⟨.polynomial 28, [73, 114, 128, 119, 130, 116, 105], ⟨456, true, (53633/250000)⟩⟩, ⟨.polynomial 29, [129, 49, 127, 117, 73, 115, 106], ⟨567, true, (75733/500000)⟩⟩]
def state17 : List Endpoint := [⟨567, true, (75733/500000)⟩, ⟨456, true, (53633/250000)⟩, ⟨78, true, (89837/500000)⟩, ⟨156, true, (811/5000)⟩, ⟨146, true, (50719/250000)⟩, ⟨369, true, (17239/125000)⟩, ⟨379, true, (66763/500000)⟩, ⟨149, true, (20531/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 88, [73, 11, 123, 121, 45, 116, 99], ⟨469, true, (241303/1000000)⟩⟩, ⟨.polynomial 89, [113, 25, 130, 30, 15, 117, 73], ⟨15, true, (166291/1000000)⟩⟩, ⟨.polynomial 90, [77, 59, 117, 54, 43, 119, 104], ⟨347, true, (106741/1000000)⟩⟩, ⟨.polynomial 91, [12, 61, 50, 119, 23, 6, 111], ⟨168, true, (5401/50000)⟩⟩, ⟨.polynomial 92, [11, 66, 17, 32, 49, 0, 101], ⟨689, true, (143831/1000000)⟩⟩, ⟨.polynomial 93, [49, 74, 47, 128, 138, 4, 102], ⟨69, true, (52057/500000)⟩⟩, ⟨.polynomial 34, [24, 117, 51, 63, 40, 60, 96], ⟨278, true, (19797/125000)⟩⟩, ⟨.polynomial 94, [53, 118, 14, 0, 20, 61, 102], ⟨178, true, (108007/1000000)⟩⟩]
def state18 : List Endpoint := [⟨178, true, (108007/1000000)⟩, ⟨278, true, (19797/125000)⟩, ⟨69, true, (52057/500000)⟩, ⟨689, true, (143831/1000000)⟩, ⟨168, true, (5401/50000)⟩, ⟨347, true, (106741/1000000)⟩, ⟨15, true, (166291/1000000)⟩, ⟨469, true, (241303/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨178, true, (108007/1000000)⟩, ⟨278, true, (19797/125000)⟩, ⟨69, true, (52057/500000)⟩, ⟨689, true, (143831/1000000)⟩, ⟨168, true, (5401/50000)⟩, ⟨347, true, (106741/1000000)⟩, ⟨15, true, (166291/1000000)⟩, ⟨567, true, (75733/500000)⟩, ⟨456, true, (53633/250000)⟩, ⟨78, true, (89837/500000)⟩, ⟨146, true, (50719/250000)⟩, ⟨369, true, (17239/125000)⟩, ⟨379, true, (66763/500000)⟩, ⟨149, true, (20531/200000)⟩, ⟨389, true, (10781/100000)⟩, ⟨358, true, (99773/1000000)⟩, ⟨579, true, (15431/100000)⟩, ⟨139, true, (135721/1000000)⟩, ⟨189, true, (573/5000)⟩, ⟨129, true, (24947/250000)⟩, ⟨59, true, (71241/500000)⟩, ⟨578, true, (111333/1000000)⟩, ⟨479, true, (43847/250000)⟩, ⟨138, true, (63617/500000)⟩, ⟨234, true, (147411/1000000)⟩, ⟨38, true, (6441/62500)⟩, ⟨126, true, (26747/250000)⟩, ⟨29, true, (2829/25000)⟩, ⟨68, true, (39811/250000)⟩, ⟨36, true, (42039/250000)⟩, ⟨28, true, (2643/25000)⟩, ⟨289, true, (369951/1000000)⟩, ⟨279, true, (161873/500000)⟩, ⟨259, true, (5451/15625)⟩, ⟨235, true, (86481/250000)⟩, ⟨89, true, (94353/250000)⟩, ⟨17, true, (16393/50000)⟩, ⟨24, true, (80159/250000)⟩, ⟨249, true, (731379/1000000)⟩, ⟨124, true, (142047/200000)⟩, ⟨58, true, (704777/1000000)⟩, ⟨35, true, (92087/125000)⟩, ⟨367, true, (68423/500000)⟩, ⟨237, true, (39981/250000)⟩, ⟨37, true, (112511/500000)⟩, ⟨167, true, (22077/200000)⟩, ⟨478, true, (30961/250000)⟩, ⟨378, true, (23937/250000)⟩, ⟨16, true, (4979/40000)⟩, ⟨679, true, (131529/1000000)⟩, ⟨236, true, (139839/1000000)⟩, ⟨379, false, (44331/125000)⟩, ⟨17, false, (58009/100000)⟩, ⟨57, false, (270027/500000)⟩, ⟨246, true, (285217/1000000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨145, false, (109227173/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12757517843/15750250000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2064534339/2520040000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51912522363/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 39, 40, 41, 44, 45, 48, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 65, 66, 67, 69, 75, 78, 79, 81, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 95, [24, 81, 89, 32, 96, 22, 51], ⟨248, true, (21193/125000)⟩⟩, ⟨.polynomial 37, [38, 82, 96, 36, 101, 32, 58], ⟨27, true, (36369/250000)⟩⟩, ⟨.polynomial 39, [56, 83, 85, 33, 97, 5, 59], ⟨267, true, (54417/500000)⟩⟩, ⟨.polynomial 40, [1, 103, 98], ⟨24, true, (82869/250000)⟩⟩, ⟨.polynomial 96, [48, 104, 9], ⟨34, true, (424763/1000000)⟩⟩, ⟨.polynomial 42, [34, 7, 16], ⟨39, true, (205091/500000)⟩⟩, ⟨.polynomial 43, [107, 105, 14], ⟨45, true, (100133/250000)⟩⟩, ⟨.polynomial 44, [108, 55, 17], ⟨14, true, (420351/1000000)⟩⟩]
def state19 : List Endpoint := [⟨14, true, (420351/1000000)⟩, ⟨45, true, (100133/250000)⟩, ⟨39, true, (205091/500000)⟩, ⟨34, true, (424763/1000000)⟩, ⟨24, true, (82869/250000)⟩, ⟨267, true, (54417/500000)⟩, ⟨27, true, (36369/250000)⟩, ⟨248, true, (21193/125000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 45, [108, 17, 54], ⟨48, true, (198259/500000)⟩⟩, ⟨.polynomial 46, [108, 106, 16], ⟨57, true, (168733/500000)⟩⟩, ⟨.polynomial 47, [38, 12, 13], ⟨89, true, (407189/1000000)⟩⟩, ⟨.polynomial 50, [61, 103, 22], ⟨239, true, (370751/1000000)⟩⟩, ⟨.polynomial 51, [107, 9, 95], ⟨246, true, (147417/500000)⟩⟩, ⟨.polynomial 53, [106, 14, 34], ⟨258, true, (362709/1000000)⟩⟩, ⟨.polynomial 54, [40, 11, 59], ⟨127, true, (326207/1000000)⟩⟩, ⟨.polynomial 55, [12, 107, 64], ⟨279, true, (333363/1000000)⟩⟩]
def state20 : List Endpoint := [⟨279, true, (333363/1000000)⟩, ⟨127, true, (326207/1000000)⟩, ⟨258, true, (362709/1000000)⟩, ⟨246, true, (147417/500000)⟩, ⟨239, true, (370751/1000000)⟩, ⟨89, true, (407189/1000000)⟩, ⟨57, true, (168733/500000)⟩, ⟨48, true, (198259/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 97, [21, 28, 38], ⟨349, true, (83131/200000)⟩⟩, ⟨.polynomial 56, [104, 59, 24], ⟨356, true, (5958/15625)⟩⟩, ⟨.polynomial 57, [105, 30, 34], ⟨359, true, (95209/250000)⟩⟩, ⟨.polynomial 58, [65, 41, 100], ⟨489, true, (49029/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [100, 115, 120, 18, 47, 86], ⟨279, false, (59979/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [101, 116, 121, 19, 13, 60], ⟨147, true, (83819/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [100, 4, 121, 51, 120, 39, 104], ⟨169, true, (24383/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [101, 110, 13, 67, 101], ⟨37, false, (446029/1000000)⟩⟩]
def state21 : List Endpoint := [⟨37, false, (446029/1000000)⟩, ⟨169, true, (24383/250000)⟩, ⟨147, true, (83819/500000)⟩, ⟨279, false, (59979/100000)⟩, ⟨489, true, (49029/125000)⟩, ⟨359, true, (95209/250000)⟩, ⟨356, true, (5958/15625)⟩, ⟨349, true, (83131/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [102, 111, 14, 68, 49, 96], ⟨78, false, (8127/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [103, 112, 15, 69, 19, 85], ⟨379, false, (339657/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [104, 113, 16, 70, 32, 114], ⟨157, true, (59297/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [105, 114, 17, 71, 67, 42], ⟨578, true, (56597/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [106, 115, 18, 72, 48, 9], ⟨579, true, (80873/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [107, 116, 19, 73, 127, 46, 111], ⟨179, true, (13681/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [107, 116, 78, 59, 39, 77, 30], ⟨678, true, (110697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [108, 117, 79, 60, 20, 45, 49], ⟨689, true, (6069/40000)⟩⟩]
def state22 : List Endpoint := [⟨689, true, (6069/40000)⟩, ⟨678, true, (110697/1000000)⟩, ⟨179, true, (13681/125000)⟩, ⟨579, true, (80873/500000)⟩, ⟨578, true, (56597/500000)⟩, ⟨157, true, (59297/250000)⟩, ⟨379, false, (339657/1000000)⟩, ⟨78, false, (8127/20000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [108, 40, 131, 133, 27, 73], ⟨36, true, (170169/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [109, 41, 132, 134, 24, 73], ⟨68, true, (80677/500000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [87, 41, 131, 133, 138, 68, 77], ⟨236, true, (148079/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [88, 42, 132, 134, 65, 21, 36], ⟨268, true, (79521/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [106, 122, 62, 1, 74, 19, 49], ⟨469, true, (60497/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [107, 123, 63, 2, 70, 18, 119], ⟨569, true, (175713/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [108, 124, 64, 3, 22, 50, 8], ⟨679, true, (144903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [107, 49, 65, 26, 135, 128, 62], ⟨368, true, (20903/200000)⟩⟩]
def state23 : List Endpoint := [⟨368, true, (20903/200000)⟩, ⟨679, true, (144903/1000000)⟩, ⟨569, true, (175713/1000000)⟩, ⟨469, true, (60497/250000)⟩, ⟨268, true, (79521/500000)⟩, ⟨236, true, (148079/1000000)⟩, ⟨68, true, (80677/500000)⟩, ⟨36, true, (170169/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨368, true, (20903/200000)⟩, ⟨679, true, (144903/1000000)⟩, ⟨569, true, (175713/1000000)⟩, ⟨469, true, (60497/250000)⟩, ⟨268, true, (79521/500000)⟩, ⟨236, true, (148079/1000000)⟩, ⟨68, true, (80677/500000)⟩, ⟨36, true, (170169/1000000)⟩, ⟨689, true, (6069/40000)⟩, ⟨678, true, (110697/1000000)⟩, ⟨579, true, (80873/500000)⟩, ⟨578, true, (56597/500000)⟩, ⟨157, true, (59297/250000)⟩, ⟨379, false, (339657/1000000)⟩, ⟨78, false, (8127/20000)⟩, ⟨37, false, (446029/1000000)⟩, ⟨169, true, (24383/250000)⟩, ⟨147, true, (83819/500000)⟩, ⟨279, false, (59979/100000)⟩, ⟨489, true, (49029/125000)⟩, ⟨356, true, (5958/15625)⟩, ⟨349, true, (83131/200000)⟩, ⟨127, true, (326207/1000000)⟩, ⟨246, true, (147417/500000)⟩, ⟨239, true, (370751/1000000)⟩, ⟨57, true, (168733/500000)⟩, ⟨45, true, (100133/250000)⟩, ⟨39, true, (205091/500000)⟩, ⟨24, true, (82869/250000)⟩, ⟨267, true, (54417/500000)⟩, ⟨248, true, (21193/125000)⟩, ⟨178, true, (108007/1000000)⟩, ⟨69, true, (52057/500000)⟩, ⟨168, true, (5401/50000)⟩, ⟨347, true, (106741/1000000)⟩, ⟨15, true, (166291/1000000)⟩, ⟨567, true, (75733/500000)⟩, ⟨78, true, (89837/500000)⟩, ⟨146, true, (50719/250000)⟩, ⟨369, true, (17239/125000)⟩, ⟨379, true, (66763/500000)⟩, ⟨149, true, (20531/200000)⟩, ⟨358, true, (99773/1000000)⟩, ⟨139, true, (135721/1000000)⟩, ⟨129, true, (24947/250000)⟩, ⟨138, true, (63617/500000)⟩, ⟨38, true, (6441/62500)⟩, ⟨235, true, (86481/250000)⟩, ⟨17, true, (16393/50000)⟩, ⟨249, true, (731379/1000000)⟩, ⟨124, true, (142047/200000)⟩, ⟨35, true, (92087/125000)⟩, ⟨17, false, (58009/100000)⟩, ⟨57, false, (270027/500000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨145, false, (109227173/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12757517843/15750250000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2064534339/2520040000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51912522363/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 27, 28, 30, 33, 34, 36, 37, 39, 40, 42, 44, 45, 46, 47, 49, 50, 51, 52, 53, 55, 57, 59, 63, 65, 74, 76, 78, 79, 81, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [67, 17, 22, 94, 95, 88, 45], ⟨378, true, (12079/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [67, 83, 30, 95, 50, 4], ⟨479, true, (88791/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [67, 5, 93, 25, 52, 46], ⟨126, true, (4357/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [68, 6, 94, 26, 71, 24], ⟨369, false, (375701/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [69, 7, 95, 27, 71, 45], ⟨146, false, (45413/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [23, 6, 96, 34, 106, 53, 102], ⟨16, true, (16177/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [65, 16, 46, 92, 94, 90, 25], ⟨478, true, (129957/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [63, 87, 5, 0, 45, 40, 23], ⟨167, true, (114609/1000000)⟩⟩]
def state24 : List Endpoint := [⟨167, true, (114609/1000000)⟩, ⟨478, true, (129957/1000000)⟩, ⟨16, true, (16177/125000)⟩, ⟨146, false, (45413/100000)⟩, ⟨369, false, (375701/1000000)⟩, ⟨126, true, (4357/40000)⟩, ⟨479, true, (88791/500000)⟩, ⟨378, true, (12079/125000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [62, 88, 18, 19, 59, 54, 35], ⟨37, true, (120583/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [63, 89, 19, 20, 56, 104, 33], ⟨237, true, (174017/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [64, 90, 20, 21, 97, 55, 53], ⟨137, true, (94689/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [65, 91, 21, 22, 31, 11, 50], ⟨367, true, (148033/1000000)⟩⟩, ⟨.polynomial 0, [108, 0], ⟨35, true, (747883/1000000)⟩⟩, ⟨.polynomial 60, [109, 22], ⟨58, true, (710547/1000000)⟩⟩, ⟨.polynomial 61, [96, 6], ⟨124, true, (714459/1000000)⟩⟩, ⟨.polynomial 1, [97, 16], ⟨249, true, (744753/1000000)⟩⟩]
def state25 : List Endpoint := [⟨249, true, (744753/1000000)⟩, ⟨124, true, (714459/1000000)⟩, ⟨58, true, (710547/1000000)⟩, ⟨35, true, (747883/1000000)⟩, ⟨367, true, (148033/1000000)⟩, ⟨137, true, (94689/500000)⟩, ⟨237, true, (174017/1000000)⟩, ⟨37, true, (120583/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 63, [7, 115, 50], ⟨34, true, (440907/1000000)⟩⟩, ⟨.polynomial 98, [24, 11, 102], ⟨13, true, (78517/200000)⟩⟩, ⟨.polynomial 64, [118, 12, 56], ⟨14, true, (106323/250000)⟩⟩, ⟨.polynomial 65, [118, 56, 12], ⟨48, true, (402631/1000000)⟩⟩, ⟨.polynomial 66, [14, 116, 12], ⟨17, true, (13481/40000)⟩⟩, ⟨.polynomial 67, [15, 27, 54], ⟨18, true, (39879/100000)⟩⟩, ⟨.polynomial 68, [118, 54, 23], ⟨79, true, (342017/1000000)⟩⟩, ⟨.polynomial 69, [29, 55, 31], ⟨89, true, (417193/1000000)⟩⟩]
def state26 : List Endpoint := [⟨89, true, (417193/1000000)⟩, ⟨79, true, (342017/1000000)⟩, ⟨18, true, (39879/100000)⟩, ⟨17, true, (13481/40000)⟩, ⟨48, true, (402631/1000000)⟩, ⟨14, true, (106323/250000)⟩, ⟨13, true, (78517/200000)⟩, ⟨34, true, (440907/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 70, [14, 116, 110], ⟨235, true, (360017/1000000)⟩⟩, ⟨.polynomial 71, [30, 22, 110], ⟨123, true, (87501/250000)⟩⟩, ⟨.polynomial 72, [31, 117, 65], ⟨239, true, (378991/1000000)⟩⟩, ⟨.polynomial 73, [120, 118, 29], ⟨259, true, (361713/1000000)⟩⟩, ⟨.polynomial 74, [57, 119, 29], ⟨279, true, (346737/1000000)⟩⟩, ⟨.polynomial 75, [33, 120, 37], ⟨289, true, (403767/1000000)⟩⟩, ⟨.polynomial 76, [64, 18, 112], ⟨346, true, (173887/500000)⟩⟩, ⟨.polynomial 77, [117, 19, 67], ⟨356, true, (392499/1000000)⟩⟩]
def state27 : List Endpoint := [⟨356, true, (392499/1000000)⟩, ⟨346, true, (173887/500000)⟩, ⟨289, true, (403767/1000000)⟩, ⟨279, true, (346737/1000000)⟩, ⟨259, true, (361713/1000000)⟩, ⟨239, true, (378991/1000000)⟩, ⟨123, true, (87501/250000)⟩, ⟨235, true, (360017/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨356, true, (392499/1000000)⟩, ⟨346, true, (173887/500000)⟩, ⟨289, true, (403767/1000000)⟩, ⟨279, true, (346737/1000000)⟩, ⟨259, true, (361713/1000000)⟩, ⟨239, true, (378991/1000000)⟩, ⟨123, true, (87501/250000)⟩, ⟨235, true, (360017/1000000)⟩, ⟨89, true, (417193/1000000)⟩, ⟨79, true, (342017/1000000)⟩, ⟨18, true, (39879/100000)⟩, ⟨17, true, (13481/40000)⟩, ⟨48, true, (402631/1000000)⟩, ⟨14, true, (106323/250000)⟩, ⟨13, true, (78517/200000)⟩, ⟨34, true, (440907/1000000)⟩, ⟨249, true, (744753/1000000)⟩, ⟨124, true, (714459/1000000)⟩, ⟨58, true, (710547/1000000)⟩, ⟨35, true, (747883/1000000)⟩, ⟨367, true, (148033/1000000)⟩, ⟨137, true, (94689/500000)⟩, ⟨237, true, (174017/1000000)⟩, ⟨37, true, (120583/500000)⟩, ⟨167, true, (114609/1000000)⟩, ⟨478, true, (129957/1000000)⟩, ⟨16, true, (16177/125000)⟩, ⟨146, false, (45413/100000)⟩, ⟨369, false, (375701/1000000)⟩, ⟨378, true, (12079/125000)⟩, ⟨368, true, (20903/200000)⟩, ⟨679, true, (144903/1000000)⟩, ⟨469, true, (60497/250000)⟩, ⟨268, true, (79521/500000)⟩, ⟨579, true, (80873/500000)⟩, ⟨578, true, (56597/500000)⟩, ⟨157, true, (59297/250000)⟩, ⟨379, false, (339657/1000000)⟩, ⟨78, false, (8127/20000)⟩, ⟨37, false, (446029/1000000)⟩, ⟨169, true, (24383/250000)⟩, ⟨246, true, (147417/500000)⟩, ⟨57, true, (168733/500000)⟩, ⟨45, true, (100133/250000)⟩, ⟨24, true, (82869/250000)⟩, ⟨248, true, (21193/125000)⟩, ⟨178, true, (108007/1000000)⟩, ⟨15, true, (166291/1000000)⟩, ⟨149, true, (20531/200000)⟩, ⟨358, true, (99773/1000000)⟩, ⟨129, true, (24947/250000)⟩, ⟨38, true, (6441/62500)⟩, ⟨17, false, (58009/100000)⟩, ⟨57, false, (270027/500000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨145, false, (109227173/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12757517843/15750250000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2064534339/2520040000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51912522363/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 35, 36, 42, 43, 44, 45, 46, 47, 48, 55, 57, 58, 60, 62, 63, 67, 73, 74, 76, 78, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 79, [36, 35, 46], ⟨158, true, (458389/1000000)⟩⟩, ⟨.polynomial 80, [36, 35, 81], ⟨589, true, (18397/50000)⟩⟩, ⟨.polynomial 5, [103, 20, 102, 53, 79], ⟨28, true, (27049/250000)⟩⟩, ⟨.polynomial 6, [18, 99, 22, 101, 78], ⟨36, true, (174173/1000000)⟩⟩, ⟨.polynomial 7, [102, 22, 16, 100, 79], ⟨68, true, (32619/200000)⟩⟩, ⟨.polynomial 81, [49, 55, 104, 21, 72], ⟨29, true, (116759/1000000)⟩⟩, ⟨.polynomial 99, [12, 51, 99, 23, 68], ⟨234, true, (76769/500000)⟩⟩, ⟨.polynomial 8, [24, 98, 48, 57, 72], ⟨126, true, (109373/1000000)⟩⟩]
def state28 : List Endpoint := [⟨126, true, (109373/1000000)⟩, ⟨234, true, (76769/500000)⟩, ⟨29, true, (116759/1000000)⟩, ⟨68, true, (32619/200000)⟩, ⟨36, true, (174173/1000000)⟩, ⟨28, true, (27049/250000)⟩, ⟨589, true, (18397/50000)⟩, ⟨158, true, (458389/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 9, [109, 57, 27, 101, 78], ⟨38, true, (26173/250000)⟩⟩, ⟨.polynomial 10, [28, 97, 0, 99, 87], ⟨358, true, (100543/1000000)⟩⟩, ⟨.polynomial 100, [24, 39, 1, 31, 49], ⟨138, true, (4047/31250)⟩⟩, ⟨.polynomial 13, [103, 43, 27, 93, 77], ⟨479, true, (90011/500000)⟩⟩, ⟨.polynomial 101, [31, 96, 55, 2, 83], ⟨345, true, (62649/500000)⟩⟩, ⟨.polynomial 14, [55, 3, 31, 99, 90], ⟨578, true, (114103/1000000)⟩⟩, ⟨.polynomial 82, [61, 12, 32, 95, 69], ⟨59, true, (78041/500000)⟩⟩, ⟨.polynomial 15, [114, 63, 110, 32, 89], ⟨129, true, (2523/25000)⟩⟩]
def state29 : List Endpoint := [⟨129, true, (2523/25000)⟩, ⟨59, true, (78041/500000)⟩, ⟨578, true, (114103/1000000)⟩, ⟨345, true, (62649/500000)⟩, ⟨479, true, (90011/500000)⟩, ⟨138, true, (4047/31250)⟩, ⟨358, true, (100543/1000000)⟩, ⟨38, true, (26173/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 83, [26, 97, 111, 15, 88], ⟨189, true, (60393/500000)⟩⟩, ⟨.polynomial 17, [106, 57, 102, 65, 44], ⟨139, true, (142329/1000000)⟩⟩, ⟨.polynomial 84, [60, 98, 27, 4, 56], ⟨579, true, (173273/1000000)⟩⟩, ⟨.polynomial 18, [10, 103, 37, 107, 92], ⟨358, true, (6293/62500)⟩⟩, ⟨.polynomial 85, [11, 100, 28, 49, 58], ⟨389, true, (123171/1000000)⟩⟩, ⟨.polynomial 19, [37, 102, 5, 104, 84], ⟨149, true, (104447/1000000)⟩⟩, ⟨.polynomial 22, [107, 40, 52, 69, 11, 118, 99], ⟨168, true, (54481/500000)⟩⟩, ⟨.polynomial 86, [52, 8, 103, 42, 2, 65, 94], ⟨379, true, (8999/62500)⟩⟩]
def state30 : List Endpoint := [⟨379, true, (8999/62500)⟩, ⟨168, true, (54481/500000)⟩, ⟨149, true, (104447/1000000)⟩, ⟨389, true, (123171/1000000)⟩, ⟨358, true, (6293/62500)⟩, ⟨579, true, (173273/1000000)⟩, ⟨139, true, (142329/1000000)⟩, ⟨189, true, (60393/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 25, [109, 40, 64, 17, 6, 65, 91], ⟨369, true, (143983/1000000)⟩⟩, ⟨.polynomial 102, [2, 41, 8, 66, 65, 70, 92], ⟨689, true, (1901/12500)⟩⟩, ⟨.polynomial 26, [115, 117, 111, 42, 27, 10, 94], ⟨146, true, (104177/500000)⟩⟩, ⟨.polynomial 87, [114, 118, 112, 31, 27, 11, 95], ⟨156, true, (33541/200000)⟩⟩, ⟨.polynomial 27, [108, 47, 36, 114, 37, 8, 87], ⟨78, true, (189629/1000000)⟩⟩, ⟨.polynomial 28, [72, 114, 125, 118, 127, 116, 105], ⟨456, true, (10819/50000)⟩⟩, ⟨.polynomial 29, [126, 51, 124, 117, 72, 115, 106], ⟨567, true, (38647/250000)⟩⟩, ⟨.polynomial 88, [72, 13, 122, 120, 47, 116, 100], ⟨469, true, (248117/1000000)⟩⟩]
def state31 : List Endpoint := [⟨469, true, (248117/1000000)⟩, ⟨567, true, (38647/250000)⟩, ⟨456, true, (10819/50000)⟩, ⟨78, true, (189629/1000000)⟩, ⟨156, true, (33541/200000)⟩, ⟨146, true, (104177/500000)⟩, ⟨689, true, (1901/12500)⟩, ⟨369, true, (143983/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨469, true, (248117/1000000)⟩, ⟨567, true, (38647/250000)⟩, ⟨456, true, (10819/50000)⟩, ⟨78, true, (189629/1000000)⟩, ⟨156, true, (33541/200000)⟩, ⟨146, true, (104177/500000)⟩, ⟨689, true, (1901/12500)⟩, ⟨369, true, (143983/1000000)⟩, ⟨379, true, (8999/62500)⟩, ⟨149, true, (104447/1000000)⟩, ⟨389, true, (123171/1000000)⟩, ⟨358, true, (6293/62500)⟩, ⟨579, true, (173273/1000000)⟩, ⟨139, true, (142329/1000000)⟩, ⟨189, true, (60393/500000)⟩, ⟨129, true, (2523/25000)⟩, ⟨59, true, (78041/500000)⟩, ⟨345, true, (62649/500000)⟩, ⟨479, true, (90011/500000)⟩, ⟨138, true, (4047/31250)⟩, ⟨38, true, (26173/250000)⟩, ⟨126, true, (109373/1000000)⟩, ⟨234, true, (76769/500000)⟩, ⟨29, true, (116759/1000000)⟩, ⟨68, true, (32619/200000)⟩, ⟨36, true, (174173/1000000)⟩, ⟨28, true, (27049/250000)⟩, ⟨356, true, (392499/1000000)⟩, ⟨289, true, (403767/1000000)⟩, ⟨279, true, (346737/1000000)⟩, ⟨239, true, (378991/1000000)⟩, ⟨235, true, (360017/1000000)⟩, ⟨89, true, (417193/1000000)⟩, ⟨17, true, (13481/40000)⟩, ⟨48, true, (402631/1000000)⟩, ⟨14, true, (106323/250000)⟩, ⟨249, true, (744753/1000000)⟩, ⟨124, true, (714459/1000000)⟩, ⟨58, true, (710547/1000000)⟩, ⟨35, true, (747883/1000000)⟩, ⟨367, true, (148033/1000000)⟩, ⟨237, true, (174017/1000000)⟩, ⟨37, true, (120583/500000)⟩, ⟨167, true, (114609/1000000)⟩, ⟨478, true, (129957/1000000)⟩, ⟨16, true, (16177/125000)⟩, ⟨369, false, (375701/1000000)⟩, ⟨378, true, (12079/125000)⟩, ⟨679, true, (144903/1000000)⟩, ⟨268, true, (79521/500000)⟩, ⟨379, false, (339657/1000000)⟩, ⟨169, true, (24383/250000)⟩, ⟨246, true, (147417/500000)⟩, ⟨45, true, (100133/250000)⟩, ⟨24, true, (82869/250000)⟩, ⟨17, false, (58009/100000)⟩, ⟨57, false, (270027/500000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨145, false, (109227173/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12757517843/15750250000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51912522363/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 32, 34, 35, 37, 39, 40, 43, 44, 45, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60, 61, 63, 65, 69, 72, 73, 75, 76, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 89, [82, 25, 95, 27, 16, 86, 46], ⟨15, true, (44727/250000)⟩⟩, ⟨.polynomial 90, [54, 48, 86, 43, 35, 88, 74], ⟨347, true, (112467/1000000)⟩⟩, ⟨.polynomial 91, [13, 47, 40, 88, 22, 6, 80], ⟨168, true, (11029/100000)⟩⟩, ⟨.polynomial 93, [57, 54, 38, 94, 102, 3, 72], ⟨69, true, (6771/62500)⟩⟩, ⟨.polynomial 34, [26, 85, 40, 51, 34, 48, 67], ⟨278, true, (41821/250000)⟩⟩, ⟨.polynomial 94, [42, 86, 14, 0, 20, 49, 72], ⟨178, true, (6919/62500)⟩⟩, ⟨.polynomial 95, [28, 87, 95, 35, 99, 24, 56], ⟨248, true, (186269/1000000)⟩⟩, ⟨.polynomial 37, [61, 88, 99, 39, 104, 35, 66], ⟨27, true, (156977/1000000)⟩⟩]
def state32 : List Endpoint := [⟨27, true, (156977/1000000)⟩, ⟨248, true, (186269/1000000)⟩, ⟨178, true, (6919/62500)⟩, ⟨278, true, (41821/250000)⟩, ⟨69, true, (6771/62500)⟩, ⟨168, true, (11029/100000)⟩, ⟨347, true, (112467/1000000)⟩, ⟨15, true, (44727/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 39, [60, 89, 91, 36, 100, 14, 67], ⟨267, true, (57937/500000)⟩⟩, ⟨.polynomial 40, [1, 106, 101], ⟨24, true, (342977/1000000)⟩⟩, ⟨.polynomial 96, [52, 107, 8], ⟨34, true, (446633/1000000)⟩⟩, ⟨.polynomial 42, [36, 7, 18], ⟨39, true, (106623/250000)⟩⟩, ⟨.polynomial 43, [110, 108, 14], ⟨45, true, (20119/50000)⟩⟩, ⟨.polynomial 44, [111, 58, 18], ⟨14, true, (43077/100000)⟩⟩, ⟨.polynomial 45, [111, 17, 58], ⟨48, true, (206293/500000)⟩⟩, ⟨.polynomial 46, [111, 109, 16], ⟨57, true, (85147/250000)⟩⟩]
def state33 : List Endpoint := [⟨57, true, (85147/250000)⟩, ⟨48, true, (206293/500000)⟩, ⟨14, true, (43077/100000)⟩, ⟨45, true, (20119/50000)⟩, ⟨39, true, (106623/250000)⟩, ⟨34, true, (446633/1000000)⟩, ⟨24, true, (342977/1000000)⟩, ⟨267, true, (57937/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 47, [40, 12, 22], ⟨89, true, (423511/1000000)⟩⟩, ⟨.polynomial 51, [109, 8, 100], ⟨246, true, (150937/500000)⟩⟩, ⟨.polynomial 103, [0, 85, 109], ⟨469, false, (481621/1000000)⟩⟩, ⟨.polynomial 54, [40, 10, 62], ⟨127, true, (21241/62500)⟩⟩, ⟨.polynomial 104, [41, 69, 17], ⟨128, true, (75741/200000)⟩⟩, ⟨.polynomial 55, [12, 112, 69], ⟨279, true, (353777/1000000)⟩⟩, ⟨.polynomial 97, [20, 30, 40], ⟨349, true, (436473/1000000)⟩⟩, ⟨.polynomial 56, [110, 63, 24], ⟨356, true, (395621/1000000)⟩⟩]
def state34 : List Endpoint := [⟨356, true, (395621/1000000)⟩, ⟨349, true, (436473/1000000)⟩, ⟨279, true, (353777/1000000)⟩, ⟨128, true, (75741/200000)⟩, ⟨127, true, (21241/62500)⟩, ⟨469, false, (481621/1000000)⟩, ⟨246, true, (150937/500000)⟩, ⟨89, true, (423511/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 57, [111, 32, 36], ⟨359, true, (410257/1000000)⟩⟩, ⟨.polynomial 58, [69, 43, 106], ⟨489, true, (402979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [106, 118, 123, 18, 49, 93], ⟨279, false, (599257/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [107, 119, 124, 19, 13, 64], ⟨147, true, (169809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [106, 4, 124, 53, 123, 41, 110], ⟨169, true, (49117/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [107, 116, 13, 71, 107], ⟨37, false, (442907/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [108, 117, 14, 72, 50, 103], ⟨78, false, (16089/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [109, 118, 15, 73, 19, 93], ⟨379, false, (83811/250000)⟩⟩]
def state35 : List Endpoint := [⟨379, false, (83811/250000)⟩, ⟨78, false, (16089/40000)⟩, ⟨37, false, (442907/1000000)⟩, ⟨169, true, (49117/500000)⟩, ⟨147, true, (169809/1000000)⟩, ⟨279, false, (599257/1000000)⟩, ⟨489, true, (402979/1000000)⟩, ⟨359, true, (410257/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [110, 119, 16, 74, 31, 120], ⟨157, true, (120279/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [111, 120, 17, 75, 71, 44], ⟨578, true, (114517/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [112, 121, 18, 76, 50, 9], ⟨579, true, (87989/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [113, 122, 19, 77, 130, 48, 117], ⟨179, true, (14021/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [113, 122, 81, 61, 39, 83, 30], ⟨678, true, (113449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [114, 123, 82, 62, 20, 47, 51], ⟨689, true, (163911/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [114, 40, 134, 136, 27, 77], ⟨36, true, (43753/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [115, 41, 135, 137, 24, 77], ⟨68, true, (82277/500000)⟩⟩]
def state36 : List Endpoint := [⟨68, true, (82277/500000)⟩, ⟨36, true, (43753/250000)⟩, ⟨689, true, (163911/1000000)⟩, ⟨678, true, (113449/1000000)⟩, ⟨179, true, (14021/125000)⟩, ⟨579, true, (87989/500000)⟩, ⟨578, true, (114517/1000000)⟩, ⟨157, true, (120279/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨68, true, (82277/500000)⟩, ⟨36, true, (43753/250000)⟩, ⟨689, true, (163911/1000000)⟩, ⟨678, true, (113449/1000000)⟩, ⟨179, true, (14021/125000)⟩, ⟨579, true, (87989/500000)⟩, ⟨578, true, (114517/1000000)⟩, ⟨157, true, (120279/500000)⟩, ⟨379, false, (83811/250000)⟩, ⟨78, false, (16089/40000)⟩, ⟨37, false, (442907/1000000)⟩, ⟨169, true, (49117/500000)⟩, ⟨147, true, (169809/1000000)⟩, ⟨279, false, (599257/1000000)⟩, ⟨489, true, (402979/1000000)⟩, ⟨356, true, (395621/1000000)⟩, ⟨349, true, (436473/1000000)⟩, ⟨279, true, (353777/1000000)⟩, ⟨128, true, (75741/200000)⟩, ⟨127, true, (21241/62500)⟩, ⟨469, false, (481621/1000000)⟩, ⟨246, true, (150937/500000)⟩, ⟨57, true, (85147/250000)⟩, ⟨45, true, (20119/50000)⟩, ⟨39, true, (106623/250000)⟩, ⟨24, true, (342977/1000000)⟩, ⟨267, true, (57937/500000)⟩, ⟨248, true, (186269/1000000)⟩, ⟨178, true, (6919/62500)⟩, ⟨278, true, (41821/250000)⟩, ⟨69, true, (6771/62500)⟩, ⟨168, true, (11029/100000)⟩, ⟨347, true, (112467/1000000)⟩, ⟨15, true, (44727/250000)⟩, ⟨567, true, (38647/250000)⟩, ⟨78, true, (189629/1000000)⟩, ⟨146, true, (104177/500000)⟩, ⟨369, true, (143983/1000000)⟩, ⟨379, true, (8999/62500)⟩, ⟨149, true, (104447/1000000)⟩, ⟨358, true, (6293/62500)⟩, ⟨139, true, (142329/1000000)⟩, ⟨129, true, (2523/25000)⟩, ⟨345, true, (62649/500000)⟩, ⟨138, true, (4047/31250)⟩, ⟨38, true, (26173/250000)⟩, ⟨126, true, (109373/1000000)⟩, ⟨28, true, (27049/250000)⟩, ⟨235, true, (360017/1000000)⟩, ⟨17, true, (13481/40000)⟩, ⟨249, true, (744753/1000000)⟩, ⟨35, true, (747883/1000000)⟩, ⟨237, true, (174017/1000000)⟩, ⟨167, true, (114609/1000000)⟩, ⟨16, true, (16177/125000)⟩, ⟨17, false, (58009/100000)⟩, ⟨57, false, (270027/500000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨145, false, (109227173/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51912522363/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 27, 28, 30, 31, 33, 34, 35, 36, 37, 38, 39, 41, 43, 45, 47, 48, 49, 51, 53, 55, 57, 59, 60, 61, 66, 71, 73, 76, 79, 81, 83, 85, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [56, 34, 93, 95, 99, 48, 52], ⟨236, true, (152933/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,8, false⟩, [56, 54, 94, 55, 48, 19, 30], ⟨268, true, (82373/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [72, 87, 48, 1, 52, 18, 41], ⟨469, true, (7803/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [73, 88, 49, 2, 20, 41, 7], ⟨679, true, (30297/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 40, 50, 25, 96, 92, 48], ⟨368, true, (26393/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [73, 17, 24, 96, 97, 93, 49], ⟨378, true, (96873/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [73, 88, 32, 97, 56, 3], ⟨479, true, (45357/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [73, 4, 97, 28, 76, 23], ⟨369, false, (91861/250000)⟩⟩]
def state37 : List Endpoint := [⟨369, false, (91861/250000)⟩, ⟨479, true, (45357/250000)⟩, ⟨378, true, (96873/1000000)⟩, ⟨368, true, (26393/250000)⟩, ⟨679, true, (30297/200000)⟩, ⟨469, true, (7803/31250)⟩, ⟨268, true, (82373/500000)⟩, ⟨236, true, (152933/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [74, 5, 98, 29, 76, 47], ⟨146, false, (27853/62500)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [22, 5, 99, 35, 107, 58, 103], ⟨16, true, (13087/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [72, 15, 48, 96, 98, 94, 24], ⟨478, true, (32821/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [70, 91, 4, 0, 47, 42, 22], ⟨167, true, (116437/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [69, 92, 17, 18, 63, 57, 36], ⟨37, true, (61797/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [70, 93, 18, 19, 100, 57, 54], ⟨137, true, (38417/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [71, 94, 19, 20, 29, 9, 51], ⟨367, true, (75909/500000)⟩⟩, ⟨.polynomial 0, [108, 0], ⟨35, true, (187917/250000)⟩⟩]
def state38 : List Endpoint := [⟨35, true, (187917/250000)⟩, ⟨367, true, (75909/500000)⟩, ⟨137, true, (38417/200000)⟩, ⟨37, true, (61797/250000)⟩, ⟨167, true, (116437/1000000)⟩, ⟨478, true, (32821/250000)⟩, ⟨16, true, (13087/100000)⟩, ⟨146, false, (27853/62500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 60, [109, 19], ⟨58, true, (713299/1000000)⟩⟩, ⟨.polynomial 61, [99, 5], ⟨124, true, (716287/1000000)⟩⟩, ⟨.polynomial 1, [100, 14], ⟨249, true, (150267/200000)⟩⟩, ⟨.polynomial 63, [6, 115, 51], ⟨34, true, (90531/200000)⟩⟩, ⟨.polynomial 98, [21, 10, 105], ⟨13, true, (199441/500000)⟩⟩, ⟨.polynomial 64, [118, 11, 57], ⟨14, true, (13507/31250)⟩⟩, ⟨.polynomial 65, [118, 57, 11], ⟨48, true, (413913/1000000)⟩⟩, ⟨.polynomial 66, [13, 116, 11], ⟨17, true, (340307/1000000)⟩⟩]
def state39 : List Endpoint := [⟨17, true, (340307/1000000)⟩, ⟨48, true, (413913/1000000)⟩, ⟨14, true, (13507/31250)⟩, ⟨13, true, (199441/500000)⟩, ⟨34, true, (90531/200000)⟩, ⟨249, true, (150267/200000)⟩, ⟨124, true, (716287/1000000)⟩, ⟨58, true, (713299/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 67, [14, 24, 55], ⟨18, true, (202857/500000)⟩⟩, ⟨.polynomial 68, [118, 55, 21], ⟨79, true, (352821/1000000)⟩⟩, ⟨.polynomial 69, [26, 56, 28], ⟨89, true, (436801/1000000)⟩⟩, ⟨.polynomial 72, [26, 117, 64], ⟨239, true, (97479/250000)⟩⟩, ⟨.polynomial 74, [54, 118, 24], ⟨279, true, (360359/1000000)⟩⟩, ⟨.polynomial 75, [27, 119, 31], ⟨289, true, (421657/1000000)⟩⟩, ⟨.polynomial 76, [62, 15, 112], ⟨346, true, (71457/200000)⟩⟩, ⟨.polynomial 77, [117, 16, 65], ⟨356, true, (199703/500000)⟩⟩]
def state40 : List Endpoint := [⟨356, true, (199703/500000)⟩, ⟨346, true, (71457/200000)⟩, ⟨289, true, (421657/1000000)⟩, ⟨279, true, (360359/1000000)⟩, ⟨239, true, (97479/250000)⟩, ⟨89, true, (436801/1000000)⟩, ⟨79, true, (352821/1000000)⟩, ⟨18, true, (202857/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨356, true, (199703/500000)⟩, ⟨346, true, (71457/200000)⟩, ⟨289, true, (421657/1000000)⟩, ⟨279, true, (360359/1000000)⟩, ⟨239, true, (97479/250000)⟩, ⟨89, true, (436801/1000000)⟩, ⟨79, true, (352821/1000000)⟩, ⟨18, true, (202857/500000)⟩, ⟨17, true, (340307/1000000)⟩, ⟨48, true, (413913/1000000)⟩, ⟨14, true, (13507/31250)⟩, ⟨13, true, (199441/500000)⟩, ⟨34, true, (90531/200000)⟩, ⟨249, true, (150267/200000)⟩, ⟨124, true, (716287/1000000)⟩, ⟨58, true, (713299/1000000)⟩, ⟨35, true, (187917/250000)⟩, ⟨367, true, (75909/500000)⟩, ⟨137, true, (38417/200000)⟩, ⟨37, true, (61797/250000)⟩, ⟨167, true, (116437/1000000)⟩, ⟨478, true, (32821/250000)⟩, ⟨16, true, (13087/100000)⟩, ⟨146, false, (27853/62500)⟩, ⟨369, false, (91861/250000)⟩, ⟨378, true, (96873/1000000)⟩, ⟨368, true, (26393/250000)⟩, ⟨679, true, (30297/200000)⟩, ⟨469, true, (7803/31250)⟩, ⟨689, true, (163911/1000000)⟩, ⟨678, true, (113449/1000000)⟩, ⟨179, true, (14021/125000)⟩, ⟨579, true, (87989/500000)⟩, ⟨578, true, (114517/1000000)⟩, ⟨157, true, (120279/500000)⟩, ⟨379, false, (83811/250000)⟩, ⟨78, false, (16089/40000)⟩, ⟨37, false, (442907/1000000)⟩, ⟨169, true, (49117/500000)⟩, ⟨469, false, (481621/1000000)⟩, ⟨246, true, (150937/500000)⟩, ⟨57, true, (85147/250000)⟩, ⟨45, true, (20119/50000)⟩, ⟨24, true, (342977/1000000)⟩, ⟨248, true, (186269/1000000)⟩, ⟨178, true, (6919/62500)⟩, ⟨15, true, (44727/250000)⟩, ⟨369, true, (143983/1000000)⟩, ⟨379, true, (8999/62500)⟩, ⟨149, true, (104447/1000000)⟩, ⟨358, true, (6293/62500)⟩, ⟨129, true, (2523/25000)⟩, ⟨345, true, (62649/500000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨145, false, (109227173/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51912522363/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 52, 53, 54, 55, 57, 59, 60, 65, 69, 70, 71, 72, 74, 75, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 78, [78, 21, 30], ⟨468, true, (337733/1000000)⟩⟩, ⟨.polynomial 79, [35, 34, 46], ⟨158, true, (465779/1000000)⟩⟩, ⟨.polynomial 80, [35, 34, 78], ⟨589, true, (76699/200000)⟩⟩, ⟨.polynomial 6, [15, 94, 19, 96, 74], ⟨36, true, (176449/1000000)⟩⟩, ⟨.polynomial 7, [97, 19, 13, 95, 75], ⟨68, true, (165151/1000000)⟩⟩, ⟨.polynomial 81, [48, 56, 99, 18, 69], ⟨29, true, (11921/100000)⟩⟩, ⟨.polynomial 105, [94, 19, 10, 50, 65], ⟨234, true, (162583/1000000)⟩⟩, ⟨.polynomial 8, [21, 93, 47, 58, 69], ⟨126, true, (110759/1000000)⟩⟩]
def state41 : List Endpoint := [⟨126, true, (110759/1000000)⟩, ⟨234, true, (162583/1000000)⟩, ⟨29, true, (11921/100000)⟩, ⟨68, true, (165151/1000000)⟩, ⟨36, true, (176449/1000000)⟩, ⟨589, true, (76699/200000)⟩, ⟨158, true, (465779/1000000)⟩, ⟨468, true, (337733/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 9, [103, 58, 24, 96, 75], ⟨38, true, (13159/125000)⟩⟩, ⟨.polynomial 10, [25, 93, 0, 61, 83], ⟨358, true, (10129/100000)⟩⟩, ⟨.polynomial 100, [21, 35, 1, 28, 47], ⟨138, true, (132899/1000000)⟩⟩, ⟨.polynomial 13, [98, 39, 24, 89, 74], ⟨479, true, (182629/1000000)⟩⟩, ⟨.polynomial 101, [28, 92, 54, 2, 80], ⟨345, true, (25251/200000)⟩⟩, ⟨.polynomial 82, [59, 10, 28, 90, 67], ⟨59, true, (165503/1000000)⟩⟩, ⟨.polynomial 15, [108, 63, 104, 28, 84], ⟨129, true, (101367/1000000)⟩⟩, ⟨.polynomial 83, [22, 92, 105, 13, 84], ⟨189, true, (122803/1000000)⟩⟩]
def state42 : List Endpoint := [⟨189, true, (122803/1000000)⟩, ⟨129, true, (101367/1000000)⟩, ⟨59, true, (165503/1000000)⟩, ⟨345, true, (25251/200000)⟩, ⟨479, true, (182629/1000000)⟩, ⟨138, true, (132899/1000000)⟩, ⟨358, true, (10129/100000)⟩, ⟨38, true, (13159/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 17, [101, 54, 97, 65, 39], ⟨139, true, (73151/500000)⟩⟩, ⟨.polynomial 106, [57, 64, 103, 18, 56], ⟨236, true, (159237/1000000)⟩⟩, ⟨.polynomial 107, [58, 47, 104, 17, 57], ⟨268, true, (10497/62500)⟩⟩, ⟨.polynomial 108, [60, 67, 25, 101, 56], ⟨579, true, (36961/200000)⟩⟩, ⟨.polynomial 85, [11, 96, 25, 45, 56], ⟨389, true, (6477/50000)⟩⟩, ⟨.polynomial 19, [34, 98, 6, 100, 81], ⟨149, true, (21063/200000)⟩⟩, ⟨.polynomial 22, [103, 37, 48, 68, 11, 113, 95], ⟨168, true, (55667/500000)⟩⟩, ⟨.polynomial 86, [48, 9, 99, 39, 2, 64, 91], ⟨379, true, (148383/1000000)⟩⟩]
def state43 : List Endpoint := [⟨379, true, (148383/1000000)⟩, ⟨168, true, (55667/500000)⟩, ⟨149, true, (21063/200000)⟩, ⟨389, true, (6477/50000)⟩, ⟨579, true, (36961/200000)⟩, ⟨268, true, (10497/62500)⟩, ⟨236, true, (159237/1000000)⟩, ⟨139, true, (73151/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 25, [105, 37, 62, 17, 7, 64, 88], ⟨369, true, (148329/1000000)⟩⟩, ⟨.polynomial 109, [101, 39, 9, 112, 56, 69, 87], ⟨178, true, (28217/250000)⟩⟩, ⟨.polynomial 26, [111, 112, 107, 39, 27, 11, 91], ⟨146, true, (105327/500000)⟩⟩, ⟨.polynomial 27, [103, 43, 32, 109, 33, 17, 85], ⟨78, true, (38849/200000)⟩⟩, ⟨.polynomial 28, [70, 109, 119, 113, 121, 111, 100], ⟨456, true, (216641/1000000)⟩⟩, ⟨.polynomial 29, [120, 47, 118, 112, 70, 110, 101], ⟨567, true, (155409/1000000)⟩⟩, ⟨.polynomial 88, [70, 13, 116, 115, 43, 111, 96], ⟨469, true, (12619/50000)⟩⟩, ⟨.polynomial 89, [108, 27, 121, 31, 17, 112, 55], ⟨15, true, (187637/1000000)⟩⟩]
def state44 : List Endpoint := [⟨15, true, (187637/1000000)⟩, ⟨469, true, (12619/50000)⟩, ⟨567, true, (155409/1000000)⟩, ⟨456, true, (216641/1000000)⟩, ⟨78, true, (38849/200000)⟩, ⟨146, true, (105327/500000)⟩, ⟨178, true, (28217/250000)⟩, ⟨369, true, (148329/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨15, true, (187637/1000000)⟩, ⟨469, true, (12619/50000)⟩, ⟨567, true, (155409/1000000)⟩, ⟨456, true, (216641/1000000)⟩, ⟨78, true, (38849/200000)⟩, ⟨146, true, (105327/500000)⟩, ⟨178, true, (28217/250000)⟩, ⟨369, true, (148329/1000000)⟩, ⟨379, true, (148383/1000000)⟩, ⟨168, true, (55667/500000)⟩, ⟨149, true, (21063/200000)⟩, ⟨389, true, (6477/50000)⟩, ⟨579, true, (36961/200000)⟩, ⟨268, true, (10497/62500)⟩, ⟨236, true, (159237/1000000)⟩, ⟨139, true, (73151/500000)⟩, ⟨189, true, (122803/1000000)⟩, ⟨129, true, (101367/1000000)⟩, ⟨345, true, (25251/200000)⟩, ⟨479, true, (182629/1000000)⟩, ⟨138, true, (132899/1000000)⟩, ⟨358, true, (10129/100000)⟩, ⟨38, true, (13159/125000)⟩, ⟨126, true, (110759/1000000)⟩, ⟨234, true, (162583/1000000)⟩, ⟨29, true, (11921/100000)⟩, ⟨68, true, (165151/1000000)⟩, ⟨36, true, (176449/1000000)⟩, ⟨289, true, (421657/1000000)⟩, ⟨279, true, (360359/1000000)⟩, ⟨89, true, (436801/1000000)⟩, ⟨17, true, (340307/1000000)⟩, ⟨48, true, (413913/1000000)⟩, ⟨14, true, (13507/31250)⟩, ⟨249, true, (150267/200000)⟩, ⟨124, true, (716287/1000000)⟩, ⟨58, true, (713299/1000000)⟩, ⟨35, true, (187917/250000)⟩, ⟨367, true, (75909/500000)⟩, ⟨37, true, (61797/250000)⟩, ⟨167, true, (116437/1000000)⟩, ⟨478, true, (32821/250000)⟩, ⟨16, true, (13087/100000)⟩, ⟨378, true, (96873/1000000)⟩, ⟨679, true, (30297/200000)⟩, ⟨689, true, (163911/1000000)⟩, ⟨379, false, (83811/250000)⟩, ⟨169, true, (49117/500000)⟩, ⟨246, true, (150937/500000)⟩, ⟨45, true, (20119/50000)⟩, ⟨24, true, (342977/1000000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨145, false, (109227173/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51912522363/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 34, 35, 37, 40, 41, 42, 45, 46, 47, 48, 49, 51, 52, 53, 54, 57, 59, 61, 67, 70, 72, 74, 75, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 90, [49, 43, 78, 39, 32, 80, 66], ⟨347, true, (57309/500000)⟩⟩, ⟨.polynomial 93, [51, 48, 34, 85, 93, 2, 63], ⟨69, true, (111079/1000000)⟩⟩, ⟨.polynomial 95, [26, 76, 84, 31, 88, 21, 48], ⟨248, true, (48933/250000)⟩⟩, ⟨.polynomial 37, [53, 77, 88, 33, 93, 31, 56], ⟨27, true, (40913/250000)⟩⟩, ⟨.polynomial 39, [52, 78, 80, 32, 89, 49, 57], ⟨267, true, (60441/500000)⟩⟩, ⟨.polynomial 40, [1, 95, 90], ⟨24, true, (87413/250000)⟩⟩, ⟨.polynomial 96, [45, 96, 5], ⟨34, true, (227403/500000)⟩⟩, ⟨.polynomial 42, [34, 5, 14], ⟨39, true, (435857/1000000)⟩⟩]
def state45 : List Endpoint := [⟨39, true, (435857/1000000)⟩, ⟨34, true, (227403/500000)⟩, ⟨24, true, (87413/250000)⟩, ⟨267, true, (60441/500000)⟩, ⟨27, true, (40913/250000)⟩, ⟨248, true, (48933/250000)⟩, ⟨69, true, (111079/1000000)⟩, ⟨347, true, (57309/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 43, [99, 97, 11], ⟨45, true, (402641/1000000)⟩⟩, ⟨.polynomial 44, [100, 51, 14], ⟨14, true, (108631/250000)⟩⟩, ⟨.polynomial 45, [100, 14, 51], ⟨48, true, (418529/1000000)⟩⟩, ⟨.polynomial 46, [100, 98, 13], ⟨57, true, (341409/1000000)⟩⟩, ⟨.polynomial 47, [38, 10, 57], ⟨89, true, (440141/1000000)⟩⟩, ⟨.polynomial 50, [27, 97, 20], ⟨239, true, (200283/500000)⟩⟩, ⟨.polynomial 51, [99, 9, 90], ⟨246, true, (153441/500000)⟩⟩, ⟨.polynomial 103, [0, 75, 99], ⟨469, false, (476613/1000000)⟩⟩]
def state46 : List Endpoint := [⟨469, false, (476613/1000000)⟩, ⟨246, true, (153441/500000)⟩, ⟨239, true, (200283/500000)⟩, ⟨89, true, (440141/1000000)⟩, ⟨57, true, (341409/1000000)⟩, ⟨48, true, (418529/1000000)⟩, ⟨14, true, (108631/250000)⟩, ⟨45, true, (402641/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 54, [39, 11, 56], ⟨127, true, (174039/500000)⟩⟩, ⟨.polynomial 55, [12, 101, 61], ⟨279, true, (365367/1000000)⟩⟩, ⟨.polynomial 110, [31, 102, 63], ⟨289, true, (424863/1000000)⟩⟩, ⟨.polynomial 97, [18, 27, 38], ⟨349, true, (44563/100000)⟩⟩, ⟨.polynomial 56, [100, 58, 22], ⟨356, true, (400227/1000000)⟩⟩, ⟨.polynomial 58, [62, 40, 95], ⟨489, true, (406913/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [95, 107, 112, 18, 47, 82], ⟨279, false, (598893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [96, 108, 113, 19, 13, 58], ⟨147, true, (170637/1000000)⟩⟩]
def state47 : List Endpoint := [⟨147, true, (170637/1000000)⟩, ⟨279, false, (598893/1000000)⟩, ⟨489, true, (406913/1000000)⟩, ⟨356, true, (400227/1000000)⟩, ⟨349, true, (44563/100000)⟩, ⟨289, true, (424863/1000000)⟩, ⟨279, true, (365367/1000000)⟩, ⟨127, true, (174039/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [95, 3, 113, 51, 112, 39, 99], ⟨169, true, (19731/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [96, 105, 13, 64, 96], ⟨37, false, (221043/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [97, 106, 14, 65, 48, 92], ⟨78, false, (10027/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [98, 107, 15, 66, 19, 83], ⟨379, false, (66709/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [99, 108, 16, 67, 28, 109], ⟨157, true, (121009/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [100, 109, 17, 68, 65, 50], ⟨578, true, (57569/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [101, 110, 18, 69, 118, 45, 105], ⟨179, true, (56881/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [101, 110, 73, 58, 35, 74, 37], ⟨678, true, (11487/100000)⟩⟩]
def state48 : List Endpoint := [⟨678, true, (11487/100000)⟩, ⟨179, true, (56881/500000)⟩, ⟨578, true, (57569/500000)⟩, ⟨157, true, (121009/500000)⟩, ⟨379, false, (66709/200000)⟩, ⟨78, false, (10027/25000)⟩, ⟨37, false, (221043/500000)⟩, ⟨169, true, (19731/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [102, 111, 74, 59, 19, 43, 48], ⟨689, true, (33771/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [102, 36, 122, 124, 26, 70], ⟨36, true, (44191/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [103, 37, 123, 125, 23, 70], ⟨68, true, (41457/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [99, 114, 58, 49, 69, 15, 45], ⟨469, true, (253457/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [100, 115, 59, 50, 18, 44, 5], ⟨679, true, (77513/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [99, 42, 60, 22, 123, 119, 57], ⟨368, true, (106969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [100, 14, 21, 123, 124, 120, 58], ⟨378, true, (97233/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [100, 115, 34, 124, 73, 3], ⟨479, true, (36663/200000)⟩⟩]
def state49 : List Endpoint := [⟨479, true, (36663/200000)⟩, ⟨378, true, (97233/1000000)⟩, ⟨368, true, (106969/1000000)⟩, ⟨679, true, (77513/500000)⟩, ⟨469, true, (253457/1000000)⟩, ⟨68, true, (41457/250000)⟩, ⟨36, true, (44191/250000)⟩, ⟨689, true, (33771/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨479, true, (36663/200000)⟩, ⟨378, true, (97233/1000000)⟩, ⟨368, true, (106969/1000000)⟩, ⟨679, true, (77513/500000)⟩, ⟨469, true, (253457/1000000)⟩, ⟨68, true, (41457/250000)⟩, ⟨36, true, (44191/250000)⟩, ⟨689, true, (33771/200000)⟩, ⟨678, true, (11487/100000)⟩, ⟨179, true, (56881/500000)⟩, ⟨578, true, (57569/500000)⟩, ⟨157, true, (121009/500000)⟩, ⟨379, false, (66709/200000)⟩, ⟨78, false, (10027/25000)⟩, ⟨37, false, (221043/500000)⟩, ⟨169, true, (19731/200000)⟩, ⟨279, false, (598893/1000000)⟩, ⟨489, true, (406913/1000000)⟩, ⟨356, true, (400227/1000000)⟩, ⟨349, true, (44563/100000)⟩, ⟨289, true, (424863/1000000)⟩, ⟨469, false, (476613/1000000)⟩, ⟨246, true, (153441/500000)⟩, ⟨239, true, (200283/500000)⟩, ⟨57, true, (341409/1000000)⟩, ⟨45, true, (402641/1000000)⟩, ⟨39, true, (435857/1000000)⟩, ⟨24, true, (87413/250000)⟩, ⟨267, true, (60441/500000)⟩, ⟨248, true, (48933/250000)⟩, ⟨69, true, (111079/1000000)⟩, ⟨347, true, (57309/500000)⟩, ⟨15, true, (187637/1000000)⟩, ⟨567, true, (155409/1000000)⟩, ⟨78, true, (38849/200000)⟩, ⟨146, true, (105327/500000)⟩, ⟨178, true, (28217/250000)⟩, ⟨369, true, (148329/1000000)⟩, ⟨379, true, (148383/1000000)⟩, ⟨168, true, (55667/500000)⟩, ⟨149, true, (21063/200000)⟩, ⟨579, true, (36961/200000)⟩, ⟨139, true, (73151/500000)⟩, ⟨129, true, (101367/1000000)⟩, ⟨345, true, (25251/200000)⟩, ⟨138, true, (132899/1000000)⟩, ⟨358, true, (10129/100000)⟩, ⟨38, true, (13159/125000)⟩, ⟨17, true, (340307/1000000)⟩, ⟨35, true, (187917/250000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨145, false, (109227173/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51912522363/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 28, 31, 32, 34, 35, 37, 38, 39, 40, 42, 44, 45, 46, 47, 48, 49, 50, 52, 55, 57, 58, 60, 61, 62, 71, 77, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [59, 4, 83, 22, 29, 20], ⟨268, true, (84761/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [60, 5, 84, 23, 63, 20], ⟨369, false, (36217/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [61, 6, 85, 24, 63, 42], ⟨146, false, (439739/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [19, 6, 86, 31, 94, 51, 90], ⟨16, true, (131403/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [59, 45, 42, 83, 85, 81, 21], ⟨478, true, (13177/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [57, 78, 5, 0, 40, 44, 20], ⟨167, true, (23463/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [56, 79, 47, 16, 55, 53, 32], ⟨37, true, (31249/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [57, 80, 48, 17, 87, 52, 49], ⟨137, true, (1561/8000)⟩⟩]
def state50 : List Endpoint := [⟨137, true, (1561/8000)⟩, ⟨37, true, (31249/125000)⟩, ⟨167, true, (23463/200000)⟩, ⟨478, true, (13177/100000)⟩, ⟨16, true, (131403/1000000)⟩, ⟨146, false, (439739/1000000)⟩, ⟨369, false, (36217/100000)⟩, ⟨268, true, (84761/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [58, 81, 49, 18, 26, 10, 45], ⟨367, true, (154191/1000000)⟩⟩, ⟨.polynomial 0, [95, 0], ⟨35, true, (754041/1000000)⟩⟩, ⟨.polynomial 60, [96, 18], ⟨58, true, (4467/6250)⟩⟩, ⟨.polynomial 61, [86, 5], ⟨124, true, (143433/200000)⟩⟩, ⟨.polynomial 1, [87, 15], ⟨249, true, (188719/250000)⟩⟩, ⟨.polynomial 63, [6, 102, 44], ⟨34, true, (45761/100000)⟩⟩, ⟨.polynomial 98, [20, 10, 92], ⟨13, true, (401167/1000000)⟩⟩, ⟨.polynomial 64, [105, 11, 50], ⟨14, true, (435057/1000000)⟩⟩]
def state51 : List Endpoint := [⟨14, true, (435057/1000000)⟩, ⟨13, true, (401167/1000000)⟩, ⟨34, true, (45761/100000)⟩, ⟨249, true, (188719/250000)⟩, ⟨124, true, (143433/200000)⟩, ⟨58, true, (4467/6250)⟩, ⟨35, true, (754041/1000000)⟩, ⟨367, true, (154191/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 65, [105, 50, 11], ⟨48, true, (83803/200000)⟩⟩, ⟨.polynomial 66, [13, 103, 11], ⟨17, true, (170859/500000)⟩⟩, ⟨.polynomial 67, [14, 23, 57], ⟨18, true, (81713/200000)⟩⟩, ⟨.polynomial 68, [105, 49, 22], ⟨79, true, (71821/200000)⟩⟩, ⟨.polynomial 69, [25, 50, 27], ⟨89, true, (222881/500000)⟩⟩, ⟨.polynomial 74, [49, 104, 24], ⟨279, true, (92227/250000)⟩⟩, ⟨.polynomial 75, [21, 105, 29], ⟨289, true, (431377/1000000)⟩⟩, ⟨.polynomial 76, [54, 14, 98], ⟨346, true, (361809/1000000)⟩⟩]
def state52 : List Endpoint := [⟨346, true, (361809/1000000)⟩, ⟨289, true, (431377/1000000)⟩, ⟨279, true, (92227/250000)⟩, ⟨89, true, (222881/500000)⟩, ⟨79, true, (71821/200000)⟩, ⟨18, true, (81713/200000)⟩, ⟨17, true, (170859/500000)⟩, ⟨48, true, (83803/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 77, [103, 15, 57], ⟨356, true, (2013/5000)⟩⟩, ⟨.polynomial 78, [100, 20, 33], ⟨468, true, (8491/25000)⟩⟩, ⟨.polynomial 79, [37, 36, 62], ⟨158, true, (58753/125000)⟩⟩, ⟨.polynomial 80, [37, 68, 100], ⟨589, true, (392943/1000000)⟩⟩, ⟨.polynomial 6, [14, 116, 18, 118, 96], ⟨36, true, (177523/1000000)⟩⟩, ⟨.polynomial 7, [119, 18, 12, 117, 97], ⟨68, true, (166107/1000000)⟩⟩, ⟨.polynomial 81, [57, 73, 121, 17, 91], ⟨29, true, (120533/1000000)⟩⟩, ⟨.polynomial 105, [116, 18, 54, 60, 87], ⟨234, true, (169547/1000000)⟩⟩]
def state53 : List Endpoint := [⟨234, true, (169547/1000000)⟩, ⟨29, true, (120533/1000000)⟩, ⟨68, true, (166107/1000000)⟩, ⟨36, true, (177523/1000000)⟩, ⟨589, true, (392943/1000000)⟩, ⟨158, true, (58753/125000)⟩, ⟨468, true, (8491/25000)⟩, ⟨356, true, (2013/5000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 8, [20, 115, 54, 75, 91], ⟨126, true, (22317/200000)⟩⟩, ⟨.polynomial 9, [125, 79, 23, 118, 97], ⟨38, true, (2641/25000)⟩⟩, ⟨.polynomial 10, [24, 115, 0, 78, 105], ⟨358, true, (50869/500000)⟩⟩, ⟨.polynomial 100, [20, 36, 1, 27, 49], ⟨138, true, (134859/1000000)⟩⟩, ⟨.polynomial 13, [120, 40, 23, 111, 96], ⟨479, true, (183961/1000000)⟩⟩, ⟨.polynomial 101, [27, 114, 62, 2, 102], ⟨345, true, (126743/1000000)⟩⟩, ⟨.polynomial 82, [70, 10, 27, 112, 89], ⟨59, true, (34389/200000)⟩⟩, ⟨.polynomial 15, [130, 79, 126, 27, 106], ⟨129, true, (50791/500000)⟩⟩]
def state54 : List Endpoint := [⟨129, true, (50791/500000)⟩, ⟨59, true, (34389/200000)⟩, ⟨345, true, (126743/1000000)⟩, ⟨479, true, (183961/1000000)⟩, ⟨138, true, (134859/1000000)⟩, ⟨358, true, (50869/500000)⟩, ⟨38, true, (2641/25000)⟩, ⟨126, true, (22317/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨129, true, (50791/500000)⟩, ⟨59, true, (34389/200000)⟩, ⟨345, true, (126743/1000000)⟩, ⟨479, true, (183961/1000000)⟩, ⟨138, true, (134859/1000000)⟩, ⟨358, true, (50869/500000)⟩, ⟨38, true, (2641/25000)⟩, ⟨126, true, (22317/200000)⟩, ⟨234, true, (169547/1000000)⟩, ⟨29, true, (120533/1000000)⟩, ⟨68, true, (166107/1000000)⟩, ⟨36, true, (177523/1000000)⟩, ⟨158, true, (58753/125000)⟩, ⟨468, true, (8491/25000)⟩, ⟨356, true, (2013/5000)⟩, ⟨346, true, (361809/1000000)⟩, ⟨289, true, (431377/1000000)⟩, ⟨279, true, (92227/250000)⟩, ⟨89, true, (222881/500000)⟩, ⟨79, true, (71821/200000)⟩, ⟨18, true, (81713/200000)⟩, ⟨17, true, (170859/500000)⟩, ⟨48, true, (83803/200000)⟩, ⟨14, true, (435057/1000000)⟩, ⟨249, true, (188719/250000)⟩, ⟨124, true, (143433/200000)⟩, ⟨58, true, (4467/6250)⟩, ⟨35, true, (754041/1000000)⟩, ⟨367, true, (154191/1000000)⟩, ⟨137, true, (1561/8000)⟩, ⟨37, true, (31249/125000)⟩, ⟨167, true, (23463/200000)⟩, ⟨478, true, (13177/100000)⟩, ⟨16, true, (131403/1000000)⟩, ⟨146, false, (439739/1000000)⟩, ⟨369, false, (36217/100000)⟩, ⟨378, true, (97233/1000000)⟩, ⟨368, true, (106969/1000000)⟩, ⟨679, true, (77513/500000)⟩, ⟨689, true, (33771/200000)⟩, ⟨179, true, (56881/500000)⟩, ⟨379, false, (66709/200000)⟩, ⟨78, false, (10027/25000)⟩, ⟨37, false, (221043/500000)⟩, ⟨169, true, (19731/200000)⟩, ⟨469, false, (476613/1000000)⟩, ⟨246, true, (153441/500000)⟩, ⟨57, true, (341409/1000000)⟩, ⟨45, true, (402641/1000000)⟩, ⟨24, true, (87413/250000)⟩, ⟨248, true, (48933/250000)⟩, ⟨15, true, (187637/1000000)⟩, ⟨78, true, (38849/200000)⟩, ⟨369, true, (148329/1000000)⟩, ⟨379, true, (148383/1000000)⟩, ⟨149, true, (21063/200000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨145, false, (109227173/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51912522363/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 47, 49, 52, 53, 54, 55, 61, 62, 64, 65, 67, 69, 72, 74, 77, 78, 80, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 83, [20, 79, 92, 12, 71], ⟨189, true, (123803/1000000)⟩⟩, ⟨.polynomial 17, [88, 45, 84, 56, 35], ⟨139, true, (2328/15625)⟩⟩, ⟨.polynomial 106, [48, 55, 90, 17, 47], ⟨236, true, (20763/125000)⟩⟩, ⟨.polynomial 107, [49, 42, 91, 16, 48], ⟨268, true, (34999/200000)⟩⟩, ⟨.polynomial 111, [51, 40, 56, 88, 47], ⟨578, true, (7247/62500)⟩⟩, ⟨.polynomial 108, [52, 59, 24, 89, 48], ⟨579, true, (38027/200000)⟩⟩, ⟨.polynomial 85, [12, 84, 24, 42, 48], ⟨389, true, (1657/12500)⟩⟩, ⟨.polynomial 19, [31, 86, 7, 88, 69], ⟨149, true, (105779/1000000)⟩⟩]
def state55 : List Endpoint := [⟨149, true, (105779/1000000)⟩, ⟨389, true, (1657/12500)⟩, ⟨579, true, (38027/200000)⟩, ⟨578, true, (7247/62500)⟩, ⟨268, true, (34999/200000)⟩, ⟨236, true, (20763/125000)⟩, ⟨139, true, (2328/15625)⟩, ⟨189, true, (123803/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 22, [91, 34, 45, 59, 12, 101, 83], ⟨168, true, (113043/1000000)⟩⟩, ⟨.polynomial 86, [45, 10, 87, 36, 2, 56, 79], ⟨379, true, (37679/250000)⟩⟩, ⟨.polynomial 25, [93, 34, 54, 18, 8, 56, 76], ⟨369, true, (30269/200000)⟩⟩, ⟨.polynomial 109, [89, 36, 10, 100, 51, 61, 75], ⟨178, true, (57317/500000)⟩⟩, ⟨.polynomial 26, [99, 100, 95, 36, 27, 12, 79], ⟨146, true, (52951/250000)⟩⟩, ⟨.polynomial 27, [91, 40, 31, 97, 32, 18, 73], ⟨78, true, (6147/31250)⟩⟩, ⟨.polynomial 28, [62, 97, 107, 101, 109, 99, 88], ⟨456, true, (108339/500000)⟩⟩, ⟨.polynomial 29, [108, 44, 106, 100, 62, 98, 89], ⟨567, true, (155953/1000000)⟩⟩]
def state56 : List Endpoint := [⟨567, true, (155953/1000000)⟩, ⟨456, true, (108339/500000)⟩, ⟨78, true, (6147/31250)⟩, ⟨146, true, (52951/250000)⟩, ⟨178, true, (57317/500000)⟩, ⟨369, true, (30269/200000)⟩, ⟨379, true, (37679/250000)⟩, ⟨168, true, (113043/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 88, [62, 14, 104, 103, 40, 99, 84], ⟨469, true, (6381/25000)⟩⟩, ⟨.polynomial 89, [96, 28, 109, 31, 18, 100, 52], ⟨15, true, (1207/6250)⟩⟩, ⟨.polynomial 90, [66, 54, 100, 48, 40, 102, 88], ⟨347, true, (115651/1000000)⟩⟩, ⟨.polynomial 93, [68, 63, 42, 107, 115, 2, 85], ⟨69, true, (112599/1000000)⟩⟩, ⟨.polynomial 95, [28, 98, 106, 37, 110, 23, 61], ⟨248, true, (100713/500000)⟩⟩, ⟨.polynomial 37, [70, 99, 110, 39, 115, 37, 78], ⟨27, true, (83553/500000)⟩⟩, ⟨.polynomial 39, [68, 100, 102, 38, 111, 61, 79], ⟨267, true, (123561/1000000)⟩⟩, ⟨.polynomial 40, [1, 117, 112], ⟨24, true, (176553/500000)⟩⟩]
def state57 : List Endpoint := [⟨24, true, (176553/500000)⟩, ⟨267, true, (123561/1000000)⟩, ⟨27, true, (83553/500000)⟩, ⟨248, true, (100713/500000)⟩, ⟨69, true, (112599/1000000)⟩, ⟨347, true, (115651/1000000)⟩, ⟨15, true, (1207/6250)⟩, ⟨469, true, (6381/25000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨24, true, (176553/500000)⟩, ⟨267, true, (123561/1000000)⟩, ⟨27, true, (83553/500000)⟩, ⟨248, true, (100713/500000)⟩, ⟨69, true, (112599/1000000)⟩, ⟨347, true, (115651/1000000)⟩, ⟨15, true, (1207/6250)⟩, ⟨567, true, (155953/1000000)⟩, ⟨456, true, (108339/500000)⟩, ⟨78, true, (6147/31250)⟩, ⟨146, true, (52951/250000)⟩, ⟨178, true, (57317/500000)⟩, ⟨369, true, (30269/200000)⟩, ⟨379, true, (37679/250000)⟩, ⟨168, true, (113043/1000000)⟩, ⟨149, true, (105779/1000000)⟩, ⟨389, true, (1657/12500)⟩, ⟨579, true, (38027/200000)⟩, ⟨578, true, (7247/62500)⟩, ⟨268, true, (34999/200000)⟩, ⟨236, true, (20763/125000)⟩, ⟨139, true, (2328/15625)⟩, ⟨189, true, (123803/1000000)⟩, ⟨129, true, (50791/500000)⟩, ⟨345, true, (126743/1000000)⟩, ⟨479, true, (183961/1000000)⟩, ⟨138, true, (134859/1000000)⟩, ⟨358, true, (50869/500000)⟩, ⟨38, true, (2641/25000)⟩, ⟨126, true, (22317/200000)⟩, ⟨29, true, (120533/1000000)⟩, ⟨68, true, (166107/1000000)⟩, ⟨36, true, (177523/1000000)⟩, ⟨17, true, (170859/500000)⟩, ⟨249, true, (188719/250000)⟩, ⟨124, true, (143433/200000)⟩, ⟨58, true, (4467/6250)⟩, ⟨35, true, (754041/1000000)⟩, ⟨367, true, (154191/1000000)⟩, ⟨37, true, (31249/125000)⟩, ⟨167, true, (23463/200000)⟩, ⟨478, true, (13177/100000)⟩, ⟨16, true, (131403/1000000)⟩, ⟨378, true, (97233/1000000)⟩, ⟨679, true, (77513/500000)⟩, ⟨689, true, (33771/200000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨145, false, (109227173/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51912522363/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 33, 34, 35, 45, 48, 49, 50, 51, 52, 54, 55, 56, 57, 60, 62, 63, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 96, [39, 83, 5], ⟨34, true, (458643/1000000)⟩⟩, ⟨.polynomial 42, [33, 5, 13], ⟨39, true, (441467/1000000)⟩⟩, ⟨.polynomial 43, [86, 84, 10], ⟨45, true, (201339/500000)⟩⟩, ⟨.polynomial 44, [87, 45, 13], ⟨14, true, (436207/1000000)⟩⟩, ⟨.polynomial 45, [87, 13, 45], ⟨48, true, (210737/500000)⟩⟩, ⟨.polynomial 46, [87, 85, 12], ⟨57, true, (341953/1000000)⟩⟩, ⟨.polynomial 47, [37, 10, 51], ⟨89, true, (447561/1000000)⟩⟩, ⟨.polynomial 50, [27, 84, 19], ⟨239, true, (410449/1000000)⟩⟩]
def state58 : List Endpoint := [⟨239, true, (410449/1000000)⟩, ⟨89, true, (447561/1000000)⟩, ⟨57, true, (341953/1000000)⟩, ⟨48, true, (210737/500000)⟩, ⟨14, true, (436207/1000000)⟩, ⟨45, true, (201339/500000)⟩, ⟨39, true, (441467/1000000)⟩, ⟨34, true, (458643/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 51, [86, 9, 77], ⟨246, true, (309561/1000000)⟩⟩, ⟨.polynomial 103, [0, 63, 86], ⟨469, false, (236967/500000)⟩⟩, ⟨.polynomial 54, [39, 11, 50], ⟨127, true, (352461/1000000)⟩⟩, ⟨.polynomial 55, [12, 88, 55], ⟨279, true, (371587/1000000)⟩⟩, ⟨.polynomial 110, [31, 89, 57], ⟨289, true, (8737/20000)⟩⟩, ⟨.polynomial 97, [18, 26, 38], ⟨349, true, (56291/125000)⟩⟩, ⟨.polynomial 56, [87, 52, 21], ⟨356, true, (50393/125000)⟩⟩, ⟨.polynomial 57, [88, 28, 32], ⟨359, true, (433851/1000000)⟩⟩]
def state59 : List Endpoint := [⟨359, true, (433851/1000000)⟩, ⟨356, true, (50393/125000)⟩, ⟨349, true, (56291/125000)⟩, ⟨289, true, (8737/20000)⟩, ⟨279, true, (371587/1000000)⟩, ⟨127, true, (352461/1000000)⟩, ⟨469, false, (236967/500000)⟩, ⟨246, true, (309561/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 58, [57, 41, 83], ⟨489, true, (408731/1000000)⟩⟩, ⟨.polynomial 112, [41], ⟨135, false, (873257/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [84, 96, 101, 20, 48, 72], ⟨279, false, (598697/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [85, 97, 102, 21, 15, 54], ⟨147, true, (21377/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 5, 102, 52, 101, 41, 88], ⟨169, true, (98941/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [85, 94, 15, 60, 85], ⟨37, false, (220771/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [86, 95, 16, 61, 50, 82], ⟨78, false, (400327/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [87, 96, 17, 62, 21, 73], ⟨379, false, (332483/1000000)⟩⟩]
def state60 : List Endpoint := [⟨379, false, (332483/1000000)⟩, ⟨78, false, (400327/1000000)⟩, ⟨37, false, (220771/500000)⟩, ⟨169, true, (98941/1000000)⟩, ⟨147, true, (21377/125000)⟩, ⟨279, false, (598697/1000000)⟩, ⟨135, false, (873257/1000000)⟩, ⟨489, true, (408731/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [88, 97, 18, 63, 30, 98], ⟨157, true, (121477/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [89, 98, 19, 64, 106, 46, 93], ⟨179, true, (28711/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [89, 98, 68, 58, 35, 69, 37], ⟨678, true, (11593/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [90, 99, 69, 59, 20, 43, 49], ⟨689, true, (171167/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [90, 36, 110, 112, 27, 65], ⟨36, true, (88837/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [91, 37, 111, 113, 24, 65], ⟨68, true, (166467/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [88, 102, 59, 50, 64, 16, 45], ⟨469, true, (255497/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [89, 103, 60, 51, 19, 44, 5], ⟨679, true, (78543/500000)⟩⟩]
def state61 : List Endpoint := [⟨679, true, (78543/500000)⟩, ⟨469, true, (255497/1000000)⟩, ⟨68, true, (166467/1000000)⟩, ⟨36, true, (88837/500000)⟩, ⟨689, true, (171167/1000000)⟩, ⟨678, true, (11593/100000)⟩, ⟨179, true, (28711/250000)⟩, ⟨157, true, (121477/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [88, 42, 61, 23, 111, 107, 58], ⟨368, true, (107783/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [89, 13, 22, 111, 112, 108, 59], ⟨378, true, (97441/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [89, 103, 35, 112, 68, 3], ⟨479, true, (184333/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [89, 4, 112, 26, 38, 22], ⟨268, true, (175659/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [90, 5, 113, 27, 93, 22], ⟨369, false, (35937/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [91, 6, 114, 28, 93, 52], ⟨146, false, (218287/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [92, 7, 115, 29, 91, 87, 106], ⟨156, false, (229437/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [20, 7, 116, 40, 124, 72, 120], ⟨16, true, (26327/200000)⟩⟩]
def state62 : List Endpoint := [⟨16, true, (26327/200000)⟩, ⟨156, false, (229437/500000)⟩, ⟨146, false, (218287/500000)⟩, ⟨369, false, (35937/100000)⟩, ⟨268, true, (175659/1000000)⟩, ⟨479, true, (184333/1000000)⟩, ⟨378, true, (97441/1000000)⟩, ⟨368, true, (107783/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨16, true, (26327/200000)⟩, ⟨156, false, (229437/500000)⟩, ⟨146, false, (218287/500000)⟩, ⟨369, false, (35937/100000)⟩, ⟨268, true, (175659/1000000)⟩, ⟨479, true, (184333/1000000)⟩, ⟨378, true, (97441/1000000)⟩, ⟨368, true, (107783/1000000)⟩, ⟨679, true, (78543/500000)⟩, ⟨469, true, (255497/1000000)⟩, ⟨68, true, (166467/1000000)⟩, ⟨36, true, (88837/500000)⟩, ⟨689, true, (171167/1000000)⟩, ⟨678, true, (11593/100000)⟩, ⟨179, true, (28711/250000)⟩, ⟨157, true, (121477/500000)⟩, ⟨379, false, (332483/1000000)⟩, ⟨78, false, (400327/1000000)⟩, ⟨37, false, (220771/500000)⟩, ⟨169, true, (98941/1000000)⟩, ⟨135, false, (873257/1000000)⟩, ⟨489, true, (408731/1000000)⟩, ⟨359, true, (433851/1000000)⟩, ⟨356, true, (50393/125000)⟩, ⟨469, false, (236967/500000)⟩, ⟨246, true, (309561/1000000)⟩, ⟨239, true, (410449/1000000)⟩, ⟨57, true, (341953/1000000)⟩, ⟨45, true, (201339/500000)⟩, ⟨39, true, (441467/1000000)⟩, ⟨24, true, (176553/500000)⟩, ⟨267, true, (123561/1000000)⟩, ⟨248, true, (100713/500000)⟩, ⟨69, true, (112599/1000000)⟩, ⟨347, true, (115651/1000000)⟩, ⟨15, true, (1207/6250)⟩, ⟨567, true, (155953/1000000)⟩, ⟨78, true, (6147/31250)⟩, ⟨146, true, (52951/250000)⟩, ⟨178, true, (57317/500000)⟩, ⟨369, true, (30269/200000)⟩, ⟨379, true, (37679/250000)⟩, ⟨168, true, (113043/1000000)⟩, ⟨149, true, (105779/1000000)⟩, ⟨579, true, (38027/200000)⟩, ⟨578, true, (7247/62500)⟩, ⟨139, true, (2328/15625)⟩, ⟨129, true, (50791/500000)⟩, ⟨345, true, (126743/1000000)⟩, ⟨138, true, (134859/1000000)⟩, ⟨358, true, (50869/500000)⟩, ⟨38, true, (2641/25000)⟩, ⟨35, true, (754041/1000000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨145, false, (109227173/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51912522363/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 30, 31, 32, 34, 37, 38, 40, 41, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 57, 58, 61, 63, 64, 66, 67, 68, 77, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [57, 44, 41, 80, 82, 78, 21], ⟨478, true, (26399/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [55, 75, 6, 0, 39, 43, 20], ⟨167, true, (118121/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [55, 76, 46, 47, 54, 53, 31], ⟨37, true, (31491/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [56, 77, 47, 48, 84, 52, 49], ⟨137, true, (196957/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [57, 78, 48, 49, 27, 11, 44], ⟨367, true, (155719/1000000)⟩⟩, ⟨.polynomial 0, [92, 0], ⟨35, true, (755569/1000000)⟩⟩, ⟨.polynomial 60, [93, 19], ⟨58, true, (35789/50000)⟩⟩, ⟨.polynomial 61, [83, 5], ⟨124, true, (717971/1000000)⟩⟩]
def state63 : List Endpoint := [⟨124, true, (717971/1000000)⟩, ⟨58, true, (35789/50000)⟩, ⟨35, true, (755569/1000000)⟩, ⟨367, true, (155719/1000000)⟩, ⟨137, true, (196957/1000000)⟩, ⟨37, true, (31491/125000)⟩, ⟨167, true, (118121/1000000)⟩, ⟨478, true, (26399/200000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 1, [84, 16], ⟨249, true, (94617/125000)⟩⟩, ⟨.polynomial 63, [6, 99, 43], ⟨34, true, (460579/1000000)⟩⟩, ⟨.polynomial 98, [21, 10, 89], ⟨13, true, (402309/1000000)⟩⟩, ⟨.polynomial 64, [102, 11, 49], ⟨14, true, (436439/1000000)⟩⟩, ⟨.polynomial 65, [102, 49, 11], ⟨48, true, (421699/1000000)⟩⟩, ⟨.polynomial 66, [13, 100, 11], ⟨17, true, (85689/250000)⟩⟩, ⟨.polynomial 68, [101, 47, 22], ⟨79, true, (72537/200000)⟩⟩, ⟨.polynomial 69, [25, 48, 27], ⟨89, true, (450233/1000000)⟩⟩]
def state64 : List Endpoint := [⟨89, true, (450233/1000000)⟩, ⟨79, true, (72537/200000)⟩, ⟨17, true, (85689/250000)⟩, ⟨48, true, (421699/1000000)⟩, ⟨14, true, (436439/1000000)⟩, ⟨13, true, (402309/1000000)⟩, ⟨34, true, (460579/1000000)⟩, ⟨249, true, (94617/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 74, [47, 100, 24], ⟨279, true, (373647/1000000)⟩⟩, ⟨.polynomial 75, [21, 101, 29], ⟨289, true, (219913/500000)⟩⟩, ⟨.polynomial 76, [52, 13, 94], ⟨346, true, (36437/100000)⟩⟩, ⟨.polynomial 77, [99, 14, 55], ⟨356, true, (6323/15625)⟩⟩, ⟨.polynomial 78, [96, 19, 33], ⟨468, true, (13637/40000)⟩⟩, ⟨.polynomial 79, [36, 66, 60], ⟨158, true, (23677/50000)⟩⟩, ⟨.polynomial 6, [12, 111, 16, 113, 91], ⟨36, true, (89091/500000)⟩⟩, ⟨.polynomial 7, [114, 16, 10, 112, 92], ⟨68, true, (2604/15625)⟩⟩]
def state65 : List Endpoint := [⟨68, true, (2604/15625)⟩, ⟨36, true, (89091/500000)⟩, ⟨158, true, (23677/50000)⟩, ⟨468, true, (13637/40000)⟩, ⟨356, true, (6323/15625)⟩, ⟨346, true, (36437/100000)⟩, ⟨289, true, (219913/500000)⟩, ⟨279, true, (373647/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 105, [110, 15, 50, 56, 82], ⟨234, true, (174639/1000000)⟩⟩, ⟨.polynomial 8, [17, 109, 50, 72, 86], ⟨126, true, (14007/125000)⟩⟩, ⟨.polynomial 9, [119, 76, 20, 112, 92], ⟨38, true, (26471/250000)⟩⟩, ⟨.polynomial 10, [21, 109, 0, 75, 99], ⟨358, true, (25503/250000)⟩⟩, ⟨.polynomial 100, [17, 34, 1, 24, 46], ⟨138, true, (68007/500000)⟩⟩, ⟨.polynomial 13, [114, 38, 20, 105, 91], ⟨479, true, (184709/1000000)⟩⟩, ⟨.polynomial 101, [24, 108, 58, 2, 97], ⟨345, true, (25407/200000)⟩⟩, ⟨.polynomial 113, [25, 106, 66, 53, 51], ⟨59, true, (44103/250000)⟩⟩]
def state66 : List Endpoint := [⟨59, true, (44103/250000)⟩, ⟨345, true, (25407/200000)⟩, ⟨479, true, (184709/1000000)⟩, ⟨138, true, (68007/500000)⟩, ⟨358, true, (25503/250000)⟩, ⟨38, true, (26471/250000)⟩, ⟨126, true, (14007/125000)⟩, ⟨234, true, (174639/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 15, [124, 75, 120, 24, 100], ⟨129, true, (101739/1000000)⟩⟩, ⟨.polynomial 17, [116, 52, 112, 76, 35], ⟨139, true, (150541/1000000)⟩⟩, ⟨.polynomial 114, [12, 53, 109, 76, 35], ⟨189, true, (125013/1000000)⟩⟩, ⟨.polynomial 106, [60, 75, 119, 16, 59], ⟨236, true, (85177/500000)⟩⟩, ⟨.polynomial 107, [61, 48, 120, 15, 60], ⟨268, true, (178701/1000000)⟩⟩, ⟨.polynomial 111, [64, 43, 74, 117, 55], ⟨578, true, (58447/500000)⟩⟩, ⟨.polynomial 108, [65, 79, 23, 118, 56], ⟨579, true, (24139/125000)⟩⟩, ⟨.polynomial 85, [12, 113, 23, 45, 56], ⟨389, true, (67093/500000)⟩⟩]
def state67 : List Endpoint := [⟨389, true, (67093/500000)⟩, ⟨579, true, (24139/125000)⟩, ⟨578, true, (58447/500000)⟩, ⟨268, true, (178701/1000000)⟩, ⟨236, true, (85177/500000)⟩, ⟨189, true, (125013/1000000)⟩, ⟨139, true, (150541/1000000)⟩, ⟨129, true, (101739/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨389, true, (67093/500000)⟩, ⟨579, true, (24139/125000)⟩, ⟨578, true, (58447/500000)⟩, ⟨268, true, (178701/1000000)⟩, ⟨236, true, (85177/500000)⟩, ⟨189, true, (125013/1000000)⟩, ⟨139, true, (150541/1000000)⟩, ⟨129, true, (101739/1000000)⟩, ⟨59, true, (44103/250000)⟩, ⟨345, true, (25407/200000)⟩, ⟨479, true, (184709/1000000)⟩, ⟨138, true, (68007/500000)⟩, ⟨358, true, (25503/250000)⟩, ⟨38, true, (26471/250000)⟩, ⟨126, true, (14007/125000)⟩, ⟨234, true, (174639/1000000)⟩, ⟨68, true, (2604/15625)⟩, ⟨36, true, (89091/500000)⟩, ⟨356, true, (6323/15625)⟩, ⟨346, true, (36437/100000)⟩, ⟨289, true, (219913/500000)⟩, ⟨279, true, (373647/1000000)⟩, ⟨89, true, (450233/1000000)⟩, ⟨79, true, (72537/200000)⟩, ⟨17, true, (85689/250000)⟩, ⟨48, true, (421699/1000000)⟩, ⟨14, true, (436439/1000000)⟩, ⟨249, true, (94617/125000)⟩, ⟨124, true, (717971/1000000)⟩, ⟨58, true, (35789/50000)⟩, ⟨35, true, (755569/1000000)⟩, ⟨367, true, (155719/1000000)⟩, ⟨137, true, (196957/1000000)⟩, ⟨37, true, (31491/125000)⟩, ⟨167, true, (118121/1000000)⟩, ⟨478, true, (26399/200000)⟩, ⟨16, true, (26327/200000)⟩, ⟨369, false, (35937/100000)⟩, ⟨378, true, (97441/1000000)⟩, ⟨368, true, (107783/1000000)⟩, ⟨679, true, (78543/500000)⟩, ⟨689, true, (171167/1000000)⟩, ⟨179, true, (28711/250000)⟩, ⟨379, false, (332483/1000000)⟩, ⟨169, true, (98941/1000000)⟩, ⟨246, true, (309561/1000000)⟩, ⟨57, true, (341953/1000000)⟩, ⟨45, true, (201339/500000)⟩, ⟨24, true, (176553/500000)⟩, ⟨248, true, (100713/500000)⟩, ⟨15, true, (1207/6250)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨145, false, (109227173/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51912522363/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 46, 47, 48, 52, 54, 56, 59, 65, 67, 68, 70, 72, 75, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 19, [27, 73, 7, 75, 57], ⟨149, true, (106053/1000000)⟩⟩, ⟨.polynomial 22, [78, 30, 40, 51, 12, 88, 70], ⟨168, true, (114127/1000000)⟩⟩, ⟨.polynomial 86, [40, 10, 74, 32, 2, 48, 67], ⟨379, true, (38033/250000)⟩⟩, ⟨.polynomial 25, [80, 30, 47, 18, 9, 48, 64], ⟨369, true, (38299/250000)⟩⟩, ⟨.polynomial 109, [76, 32, 9, 87, 46, 53, 63], ⟨178, true, (28959/250000)⟩⟩, ⟨.polynomial 26, [86, 87, 82, 32, 24, 12, 67], ⟨146, true, (664/3125)⟩⟩, ⟨.polynomial 27, [78, 36, 28, 84, 29, 18, 61], ⟨78, true, (198061/1000000)⟩⟩, ⟨.polynomial 28, [54, 84, 94, 88, 96, 86, 75], ⟨456, true, (216683/1000000)⟩⟩]
def state68 : List Endpoint := [⟨456, true, (216683/1000000)⟩, ⟨78, true, (198061/1000000)⟩, ⟨146, true, (664/3125)⟩, ⟨178, true, (28959/250000)⟩, ⟨369, true, (38299/250000)⟩, ⟨379, true, (38033/250000)⟩, ⟨168, true, (114127/1000000)⟩, ⟨149, true, (106053/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 29, [95, 40, 93, 87, 54, 85, 76], ⟨567, true, (2442/15625)⟩⟩, ⟨.polynomial 88, [54, 15, 91, 90, 36, 86, 72], ⟨469, true, (256861/1000000)⟩⟩, ⟨.polynomial 89, [83, 27, 96, 28, 18, 87, 47], ⟨15, true, (196487/1000000)⟩⟩, ⟨.polynomial 90, [58, 49, 87, 44, 36, 89, 76], ⟨347, true, (116241/1000000)⟩⟩, ⟨.polynomial 93, [60, 56, 38, 94, 102, 2, 73], ⟨69, true, (113421/1000000)⟩⟩, ⟨.polynomial 95, [28, 85, 93, 34, 97, 23, 56], ⟨248, true, (51257/250000)⟩⟩, ⟨.polynomial 37, [62, 86, 97, 36, 102, 34, 66], ⟨27, true, (21167/125000)⟩⟩, ⟨.polynomial 39, [60, 87, 89, 35, 98, 56, 67], ⟨267, true, (7837/62500)⟩⟩]
def state69 : List Endpoint := [⟨267, true, (7837/62500)⟩, ⟨27, true, (21167/125000)⟩, ⟨248, true, (51257/250000)⟩, ⟨69, true, (113421/1000000)⟩, ⟨347, true, (116241/1000000)⟩, ⟨15, true, (196487/1000000)⟩, ⟨469, true, (256861/1000000)⟩, ⟨567, true, (2442/15625)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 40, [1, 104, 99], ⟨24, true, (44417/125000)⟩⟩, ⟨.polynomial 96, [50, 105, 5], ⟨34, true, (461169/1000000)⟩⟩, ⟨.polynomial 42, [35, 5, 14], ⟨39, true, (444799/1000000)⟩⟩, ⟨.polynomial 43, [108, 106, 11], ⟨45, true, (402683/1000000)⟩⟩, ⟨.polynomial 44, [109, 56, 14], ⟨14, true, (87423/200000)⟩⟩, ⟨.polynomial 45, [109, 14, 56], ⟨48, true, (26441/62500)⟩⟩, ⟨.polynomial 46, [109, 107, 13], ⟨57, true, (21393/62500)⟩⟩, ⟨.polynomial 47, [39, 10, 64], ⟨89, true, (112811/250000)⟩⟩]
def state70 : List Endpoint := [⟨89, true, (112811/250000)⟩, ⟨57, true, (21393/62500)⟩, ⟨48, true, (26441/62500)⟩, ⟨14, true, (87423/200000)⟩, ⟨45, true, (402683/1000000)⟩, ⟨39, true, (444799/1000000)⟩, ⟨34, true, (461169/1000000)⟩, ⟨24, true, (44417/125000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 50, [28, 106, 20], ⟨239, true, (8331/20000)⟩⟩, ⟨.polynomial 51, [108, 9, 99], ⟨246, true, (9731/31250)⟩⟩, ⟨.polynomial 103, [0, 85, 108], ⟨469, false, (472103/1000000)⟩⟩, ⟨.polynomial 54, [41, 11, 61], ⟨127, true, (355569/1000000)⟩⟩, ⟨.polynomial 55, [12, 110, 68], ⟨279, true, (187739/500000)⟩⟩, ⟨.polynomial 110, [32, 111, 70], ⟨289, true, (110717/250000)⟩⟩, ⟨.polynomial 97, [18, 27, 40], ⟨349, true, (226541/500000)⟩⟩, ⟨.polynomial 56, [109, 62, 22], ⟨356, true, (405007/1000000)⟩⟩]
def state71 : List Endpoint := [⟨356, true, (405007/1000000)⟩, ⟨349, true, (226541/500000)⟩, ⟨289, true, (110717/250000)⟩, ⟨279, true, (187739/500000)⟩, ⟨127, true, (355569/1000000)⟩, ⟨469, false, (472103/1000000)⟩, ⟨246, true, (9731/31250)⟩, ⟨239, true, (8331/20000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 57, [110, 29, 33], ⟨359, true, (109561/250000)⟩⟩, ⟨.polynomial 58, [68, 43, 105], ⟨489, true, (51213/125000)⟩⟩, ⟨.polynomial 112, [43], ⟨135, false, (174593/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [106, 118, 123, 20, 14, 63], ⟨147, true, (171271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [105, 4, 123, 53, 122, 42, 109], ⟨169, true, (19821/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [106, 115, 14, 70, 106], ⟨37, false, (441207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [107, 116, 15, 71, 51, 103], ⟨78, false, (399857/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [108, 117, 16, 72, 20, 94], ⟨379, false, (331841/1000000)⟩⟩]
def state72 : List Endpoint := [⟨379, false, (331841/1000000)⟩, ⟨78, false, (399857/1000000)⟩, ⟨37, false, (441207/1000000)⟩, ⟨169, true, (19821/200000)⟩, ⟨147, true, (171271/1000000)⟩, ⟨135, false, (174593/200000)⟩, ⟨489, true, (51213/125000)⟩, ⟨359, true, (109561/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨379, false, (331841/1000000)⟩, ⟨78, false, (399857/1000000)⟩, ⟨37, false, (441207/1000000)⟩, ⟨169, true, (19821/200000)⟩, ⟨147, true, (171271/1000000)⟩, ⟨135, false, (174593/200000)⟩, ⟨489, true, (51213/125000)⟩, ⟨359, true, (109561/250000)⟩, ⟨356, true, (405007/1000000)⟩, ⟨349, true, (226541/500000)⟩, ⟨289, true, (110717/250000)⟩, ⟨279, true, (187739/500000)⟩, ⟨127, true, (355569/1000000)⟩, ⟨469, false, (472103/1000000)⟩, ⟨246, true, (9731/31250)⟩, ⟨239, true, (8331/20000)⟩, ⟨89, true, (112811/250000)⟩, ⟨57, true, (21393/62500)⟩, ⟨48, true, (26441/62500)⟩, ⟨45, true, (402683/1000000)⟩, ⟨39, true, (444799/1000000)⟩, ⟨34, true, (461169/1000000)⟩, ⟨24, true, (44417/125000)⟩, ⟨267, true, (7837/62500)⟩, ⟨248, true, (51257/250000)⟩, ⟨69, true, (113421/1000000)⟩, ⟨347, true, (116241/1000000)⟩, ⟨15, true, (196487/1000000)⟩, ⟨469, true, (256861/1000000)⟩, ⟨567, true, (2442/15625)⟩, ⟨456, true, (216683/1000000)⟩, ⟨78, true, (198061/1000000)⟩, ⟨146, true, (664/3125)⟩, ⟨178, true, (28959/250000)⟩, ⟨369, true, (38299/250000)⟩, ⟨379, true, (38033/250000)⟩, ⟨168, true, (114127/1000000)⟩, ⟨149, true, (106053/1000000)⟩, ⟨389, true, (67093/500000)⟩, ⟨579, true, (24139/125000)⟩, ⟨578, true, (58447/500000)⟩, ⟨236, true, (85177/500000)⟩, ⟨189, true, (125013/1000000)⟩, ⟨139, true, (150541/1000000)⟩, ⟨129, true, (101739/1000000)⟩, ⟨345, true, (25407/200000)⟩, ⟨138, true, (68007/500000)⟩, ⟨358, true, (25503/250000)⟩, ⟨38, true, (26471/250000)⟩, ⟨126, true, (14007/125000)⟩, ⟨36, true, (89091/500000)⟩, ⟨17, true, (85689/250000)⟩, ⟨249, true, (94617/125000)⟩, ⟨58, true, (35789/50000)⟩, ⟨35, true, (755569/1000000)⟩, ⟨37, true, (31491/125000)⟩, ⟨16, true, (26327/200000)⟩, ⟨378, true, (97441/1000000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨145, false, (109227173/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51912522363/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 51, 52, 53, 54, 57, 64, 67, 69, 70, 73, 76, 78, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [76, 85, 17, 55, 27, 86], ⟨157, true, (243529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [77, 86, 18, 56, 94, 44, 81], ⟨179, true, (11547/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [77, 86, 58, 52, 33, 59, 35], ⟨678, true, (23317/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [78, 87, 59, 53, 19, 41, 45], ⟨689, true, (43203/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [78, 34, 98, 100, 25, 58], ⟨36, true, (44567/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [79, 35, 99, 101, 23, 58], ⟨68, true, (83427/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [76, 90, 55, 47, 17, 41, 4], ⟨679, true, (39583/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 39, 56, 21, 98, 94, 53], ⟨368, true, (108281/1000000)⟩⟩]
def state73 : List Endpoint := [⟨368, true, (108281/1000000)⟩, ⟨679, true, (39583/250000)⟩, ⟨68, true, (83427/500000)⟩, ⟨36, true, (44567/250000)⟩, ⟨689, true, (43203/250000)⟩, ⟨678, true, (23317/200000)⟩, ⟨179, true, (11547/100000)⟩, ⟨157, true, (243529/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [76, 12, 20, 98, 99, 95, 54], ⟨378, true, (97563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [76, 90, 32, 99, 61, 37], ⟨479, true, (92479/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [76, 38, 99, 24, 34, 20], ⟨268, true, (44773/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [77, 39, 100, 25, 80, 20], ⟨369, false, (71501/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [78, 40, 101, 26, 80, 49], ⟨146, false, (17377/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [79, 41, 102, 27, 78, 74, 93], ⟨156, false, (456959/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [80, 4, 25, 104, 80], ⟨279, false, (598537/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 8, 104, 38, 112, 66, 108], ⟨16, true, (65903/500000)⟩⟩]
def state74 : List Endpoint := [⟨16, true, (65903/500000)⟩, ⟨279, false, (598537/1000000)⟩, ⟨156, false, (456959/1000000)⟩, ⟨146, false, (17377/40000)⟩, ⟨369, false, (71501/200000)⟩, ⟨268, true, (44773/250000)⟩, ⟨479, true, (92479/500000)⟩, ⟨378, true, (97563/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [78, 55, 51, 101, 103, 99, 22], ⟨478, true, (26423/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [76, 96, 7, 0, 49, 53, 20], ⟨167, true, (118617/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [76, 97, 57, 58, 72, 66, 38], ⟨37, true, (126673/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [77, 98, 58, 59, 105, 65, 62], ⟨137, true, (198041/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [78, 99, 59, 60, 28, 12, 54], ⟨367, true, (78349/500000)⟩⟩, ⟨.polynomial 0, [113, 0], ⟨35, true, (189137/250000)⟩⟩, ⟨.polynomial 60, [114, 19], ⟨58, true, (143287/200000)⟩⟩, ⟨.polynomial 61, [104, 5], ⟨124, true, (718467/1000000)⟩⟩]
def state75 : List Endpoint := [⟨124, true, (718467/1000000)⟩, ⟨58, true, (143287/200000)⟩, ⟨35, true, (189137/250000)⟩, ⟨367, true, (78349/500000)⟩, ⟨137, true, (198041/1000000)⟩, ⟨37, true, (126673/500000)⟩, ⟨167, true, (118617/1000000)⟩, ⟨478, true, (26423/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨124, true, (718467/1000000)⟩, ⟨58, true, (143287/200000)⟩, ⟨35, true, (189137/250000)⟩, ⟨367, true, (78349/500000)⟩, ⟨137, true, (198041/1000000)⟩, ⟨37, true, (126673/500000)⟩, ⟨167, true, (118617/1000000)⟩, ⟨478, true, (26423/200000)⟩, ⟨16, true, (65903/500000)⟩, ⟨156, false, (456959/1000000)⟩, ⟨146, false, (17377/40000)⟩, ⟨369, false, (71501/200000)⟩, ⟨268, true, (44773/250000)⟩, ⟨378, true, (97563/1000000)⟩, ⟨368, true, (108281/1000000)⟩, ⟨679, true, (39583/250000)⟩, ⟨68, true, (83427/500000)⟩, ⟨36, true, (44567/250000)⟩, ⟨689, true, (43203/250000)⟩, ⟨678, true, (23317/200000)⟩, ⟨179, true, (11547/100000)⟩, ⟨157, true, (243529/1000000)⟩, ⟨379, false, (331841/1000000)⟩, ⟨78, false, (399857/1000000)⟩, ⟨37, false, (441207/1000000)⟩, ⟨169, true, (19821/200000)⟩, ⟨135, false, (174593/200000)⟩, ⟨359, true, (109561/250000)⟩, ⟨469, false, (472103/1000000)⟩, ⟨246, true, (9731/31250)⟩, ⟨239, true, (8331/20000)⟩, ⟨57, true, (21393/62500)⟩, ⟨45, true, (402683/1000000)⟩, ⟨24, true, (44417/125000)⟩, ⟨267, true, (7837/62500)⟩, ⟨248, true, (51257/250000)⟩, ⟨69, true, (113421/1000000)⟩, ⟨347, true, (116241/1000000)⟩, ⟨15, true, (196487/1000000)⟩, ⟨469, true, (256861/1000000)⟩, ⟨567, true, (2442/15625)⟩, ⟨78, true, (198061/1000000)⟩, ⟨146, true, (664/3125)⟩, ⟨178, true, (28959/250000)⟩, ⟨369, true, (38299/250000)⟩, ⟨379, true, (38033/250000)⟩, ⟨168, true, (114127/1000000)⟩, ⟨149, true, (106053/1000000)⟩, ⟨578, true, (58447/500000)⟩, ⟨129, true, (101739/1000000)⟩, ⟨345, true, (25407/200000)⟩, ⟨358, true, (25503/250000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 37, 38, 39, 41, 43, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 64, 68, 69, 71, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 1, [73, 15], ⟨249, true, (379091/500000)⟩⟩, ⟨.polynomial 63, [6, 88, 38], ⟨34, true, (462587/1000000)⟩⟩, ⟨.polynomial 98, [19, 10, 78], ⟨13, true, (201537/500000)⟩⟩, ⟨.polynomial 64, [91, 11, 45], ⟨14, true, (218643/500000)⟩⟩, ⟨.polynomial 65, [91, 45, 11], ⟨48, true, (52897/125000)⟩⟩, ⟨.polynomial 66, [13, 89, 11], ⟨17, true, (343423/1000000)⟩⟩, ⟨.polynomial 68, [90, 42, 21], ⟨79, true, (364753/1000000)⟩⟩, ⟨.polynomial 69, [23, 43, 25], ⟨89, true, (453087/1000000)⟩⟩]
def state76 : List Endpoint := [⟨89, true, (453087/1000000)⟩, ⟨79, true, (364753/1000000)⟩, ⟨17, true, (343423/1000000)⟩, ⟨48, true, (52897/125000)⟩, ⟨14, true, (218643/500000)⟩, ⟨13, true, (201537/500000)⟩, ⟨34, true, (462587/1000000)⟩, ⟨249, true, (379091/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 74, [42, 89, 23], ⟨279, true, (94181/250000)⟩⟩, ⟨.polynomial 75, [21, 90, 27], ⟨289, true, (55613/125000)⟩⟩, ⟨.polynomial 76, [47, 13, 83], ⟨346, true, (365939/1000000)⟩⟩, ⟨.polynomial 77, [88, 14, 51], ⟨356, true, (202993/500000)⟩⟩, ⟨.polynomial 78, [85, 19, 31], ⟨468, true, (3417/10000)⟩⟩, ⟨.polynomial 79, [34, 61, 56], ⟨158, true, (476259/1000000)⟩⟩, ⟨.polynomial 6, [12, 100, 16, 102, 80], ⟨36, true, (178619/1000000)⟩⟩, ⟨.polynomial 7, [103, 16, 10, 101, 81], ⟨68, true, (20871/125000)⟩⟩]
def state77 : List Endpoint := [⟨68, true, (20871/125000)⟩, ⟨36, true, (178619/1000000)⟩, ⟨158, true, (476259/1000000)⟩, ⟨468, true, (3417/10000)⟩, ⟨356, true, (202993/500000)⟩, ⟨346, true, (365939/1000000)⟩, ⟨289, true, (55613/125000)⟩, ⟨279, true, (94181/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 105, [99, 15, 46, 51, 72], ⟨234, true, (35577/200000)⟩⟩, ⟨.polynomial 8, [17, 98, 46, 66, 75], ⟨126, true, (112377/1000000)⟩⟩, ⟨.polynomial 9, [108, 69, 20, 101, 81], ⟨38, true, (53019/500000)⟩⟩, ⟨.polynomial 10, [21, 98, 0, 69, 88], ⟨358, true, (12773/125000)⟩⟩, ⟨.polynomial 100, [17, 33, 1, 24, 44], ⟨138, true, (136727/1000000)⟩⟩, ⟨.polynomial 13, [103, 60, 20, 94, 80], ⟨479, true, (37037/200000)⟩⟩, ⟨.polynomial 101, [24, 97, 54, 2, 86], ⟨345, true, (127219/1000000)⟩⟩, ⟨.polynomial 113, [25, 95, 61, 50, 49], ⟨59, true, (179237/1000000)⟩⟩]
def state78 : List Endpoint := [⟨59, true, (179237/1000000)⟩, ⟨345, true, (127219/1000000)⟩, ⟨479, true, (37037/200000)⟩, ⟨138, true, (136727/1000000)⟩, ⟨358, true, (12773/125000)⟩, ⟨38, true, (53019/500000)⟩, ⟨126, true, (112377/1000000)⟩, ⟨234, true, (35577/200000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 15, [113, 71, 109, 24, 89], ⟨129, true, (50917/500000)⟩⟩, ⟨.polynomial 17, [105, 50, 101, 72, 35], ⟨139, true, (75779/500000)⟩⟩, ⟨.polynomial 114, [12, 51, 98, 72, 35], ⟨189, true, (126517/1000000)⟩⟩, ⟨.polynomial 106, [56, 71, 108, 16, 55], ⟨236, true, (43283/250000)⟩⟩, ⟨.polynomial 107, [57, 46, 109, 15, 56], ⟨268, true, (36259/200000)⟩⟩, ⟨.polynomial 111, [60, 42, 70, 106, 53], ⟨578, true, (117437/1000000)⟩⟩, ⟨.polynomial 108, [61, 75, 23, 107, 54], ⟨579, true, (48727/250000)⟩⟩, ⟨.polynomial 85, [12, 102, 23, 44, 54], ⟨389, true, (135213/1000000)⟩⟩]
def state79 : List Endpoint := [⟨389, true, (135213/1000000)⟩, ⟨579, true, (48727/250000)⟩, ⟨578, true, (117437/1000000)⟩, ⟨268, true, (36259/200000)⟩, ⟨236, true, (43283/250000)⟩, ⟨189, true, (126517/1000000)⟩, ⟨139, true, (75779/500000)⟩, ⟨129, true, (50917/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨389, true, (135213/1000000)⟩, ⟨579, true, (48727/250000)⟩, ⟨578, true, (117437/1000000)⟩, ⟨268, true, (36259/200000)⟩, ⟨236, true, (43283/250000)⟩, ⟨189, true, (126517/1000000)⟩, ⟨139, true, (75779/500000)⟩, ⟨129, true, (50917/500000)⟩, ⟨59, true, (179237/1000000)⟩, ⟨345, true, (127219/1000000)⟩, ⟨479, true, (37037/200000)⟩, ⟨138, true, (136727/1000000)⟩, ⟨358, true, (12773/125000)⟩, ⟨38, true, (53019/500000)⟩, ⟨126, true, (112377/1000000)⟩, ⟨234, true, (35577/200000)⟩, ⟨68, true, (20871/125000)⟩, ⟨36, true, (178619/1000000)⟩, ⟨356, true, (202993/500000)⟩, ⟨346, true, (365939/1000000)⟩, ⟨289, true, (55613/125000)⟩, ⟨279, true, (94181/250000)⟩, ⟨89, true, (453087/1000000)⟩, ⟨79, true, (364753/1000000)⟩, ⟨17, true, (343423/1000000)⟩, ⟨48, true, (52897/125000)⟩, ⟨14, true, (218643/500000)⟩, ⟨249, true, (379091/500000)⟩, ⟨124, true, (718467/1000000)⟩, ⟨58, true, (143287/200000)⟩, ⟨35, true, (189137/250000)⟩, ⟨367, true, (78349/500000)⟩, ⟨137, true, (198041/1000000)⟩, ⟨37, true, (126673/500000)⟩, ⟨167, true, (118617/1000000)⟩, ⟨478, true, (26423/200000)⟩, ⟨16, true, (65903/500000)⟩, ⟨369, false, (71501/200000)⟩, ⟨378, true, (97563/1000000)⟩, ⟨368, true, (108281/1000000)⟩, ⟨679, true, (39583/250000)⟩, ⟨689, true, (43203/250000)⟩, ⟨179, true, (11547/100000)⟩, ⟨379, false, (331841/1000000)⟩, ⟨169, true, (19821/200000)⟩, ⟨246, true, (9731/31250)⟩, ⟨57, true, (21393/62500)⟩, ⟨45, true, (402683/1000000)⟩, ⟨24, true, (44417/125000)⟩, ⟨248, true, (51257/250000)⟩, ⟨15, true, (196487/1000000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 45, 46, 47, 50, 52, 54, 57, 61, 63, 64, 65, 67, 70, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 19, [27, 71, 7, 73, 56], ⟨149, true, (53109/500000)⟩⟩, ⟨.polynomial 22, [76, 30, 40, 51, 12, 86, 68], ⟨168, true, (57399/500000)⟩⟩, ⟨.polynomial 86, [40, 10, 72, 32, 2, 48, 65], ⟨379, true, (153027/1000000)⟩⟩, ⟨.polynomial 25, [78, 30, 47, 18, 9, 48, 62], ⟨369, true, (154403/1000000)⟩⟩, ⟨.polynomial 109, [74, 32, 9, 85, 46, 53, 61], ⟨178, true, (116667/1000000)⟩⟩, ⟨.polynomial 26, [84, 85, 80, 32, 24, 12, 65], ⟨146, true, (53223/250000)⟩⟩, ⟨.polynomial 27, [76, 36, 28, 82, 29, 18, 60], ⟨78, true, (99449/500000)⟩⟩, ⟨.polynomial 28, [54, 82, 92, 86, 94, 84, 73], ⟨456, true, (54171/250000)⟩⟩]
def state80 : List Endpoint := [⟨456, true, (54171/250000)⟩, ⟨78, true, (99449/500000)⟩, ⟨146, true, (53223/250000)⟩, ⟨178, true, (116667/1000000)⟩, ⟨369, true, (154403/1000000)⟩, ⟨379, true, (153027/1000000)⟩, ⟨168, true, (57399/500000)⟩, ⟨149, true, (53109/500000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 29, [93, 40, 91, 85, 54, 83, 74], ⟨567, true, (19561/125000)⟩⟩, ⟨.polynomial 88, [54, 15, 89, 88, 36, 84, 70], ⟨469, true, (128967/500000)⟩⟩, ⟨.polynomial 89, [81, 27, 94, 28, 18, 85, 47], ⟨15, true, (99351/500000)⟩⟩, ⟨.polynomial 90, [58, 49, 85, 44, 36, 87, 74], ⟨347, true, (29151/250000)⟩⟩, ⟨.polynomial 93, [60, 56, 38, 92, 100, 2, 71], ⟨69, true, (113943/1000000)⟩⟩, ⟨.polynomial 95, [28, 83, 91, 34, 95, 23, 56], ⟨248, true, (20733/100000)⟩⟩, ⟨.polynomial 37, [62, 84, 95, 36, 100, 34, 66], ⟨27, true, (1067/6250)⟩⟩, ⟨.polynomial 39, [60, 85, 87, 35, 96, 56, 67], ⟨267, true, (126557/1000000)⟩⟩]
def state81 : List Endpoint := [⟨267, true, (126557/1000000)⟩, ⟨27, true, (1067/6250)⟩, ⟨248, true, (20733/100000)⟩, ⟨69, true, (113943/1000000)⟩, ⟨347, true, (29151/250000)⟩, ⟨15, true, (99351/500000)⟩, ⟨469, true, (128967/500000)⟩, ⟨567, true, (19561/125000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 40, [1, 102, 97], ⟨24, true, (4459/12500)⟩⟩, ⟨.polynomial 96, [50, 103, 5], ⟨34, true, (9259/20000)⟩⟩, ⟨.polynomial 42, [35, 5, 14], ⟨39, true, (89393/200000)⟩⟩, ⟨.polynomial 43, [106, 104, 11], ⟨45, true, (100671/250000)⟩⟩, ⟨.polynomial 44, [107, 56, 14], ⟨14, true, (218849/500000)⟩⟩, ⟨.polynomial 45, [107, 14, 56], ⟨48, true, (424013/1000000)⟩⟩, ⟨.polynomial 46, [107, 105, 13], ⟨57, true, (42811/125000)⟩⟩, ⟨.polynomial 47, [39, 10, 64], ⟨89, true, (453723/1000000)⟩⟩]
def state82 : List Endpoint := [⟨89, true, (453723/1000000)⟩, ⟨57, true, (42811/125000)⟩, ⟨48, true, (424013/1000000)⟩, ⟨14, true, (218849/500000)⟩, ⟨45, true, (100671/250000)⟩, ⟨39, true, (89393/200000)⟩, ⟨34, true, (9259/20000)⟩, ⟨24, true, (4459/12500)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 50, [28, 104, 20], ⟨239, true, (84107/200000)⟩⟩, ⟨.polynomial 51, [106, 9, 97], ⟨246, true, (312557/1000000)⟩⟩, ⟨.polynomial 103, [0, 83, 106], ⟨469, false, (235469/500000)⟩⟩, ⟨.polynomial 54, [41, 11, 61], ⟨127, true, (357551/1000000)⟩⟩, ⟨.polynomial 55, [12, 108, 68], ⟨279, true, (377889/1000000)⟩⟩, ⟨.polynomial 110, [32, 109, 70], ⟨289, true, (447107/1000000)⟩⟩, ⟨.polynomial 97, [18, 27, 40], ⟨349, true, (14213/31250)⟩⟩, ⟨.polynomial 56, [107, 62, 22], ⟨356, true, (203093/500000)⟩⟩]
def state83 : List Endpoint := [⟨356, true, (203093/500000)⟩, ⟨349, true, (14213/31250)⟩, ⟨289, true, (447107/1000000)⟩, ⟨279, true, (377889/1000000)⟩, ⟨127, true, (357551/1000000)⟩, ⟨469, false, (235469/500000)⟩, ⟨246, true, (312557/1000000)⟩, ⟨239, true, (84107/200000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 57, [108, 29, 33], ⟨359, true, (88187/200000)⟩⟩, ⟨.polynomial 58, [68, 43, 103], ⟨489, true, (4103/10000)⟩⟩, ⟨.polynomial 115, [36, 35, 104], ⟨589, true, (81069/200000)⟩⟩, ⟨.polynomial 112, [44], ⟨135, false, (872781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [105, 117, 122, 21, 15, 64], ⟨147, true, (171431/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [104, 5, 122, 54, 121, 43, 108], ⟨169, true, (99213/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [105, 114, 15, 71, 105], ⟨37, false, (441007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [106, 115, 16, 72, 52, 102], ⟨78, false, (99893/250000)⟩⟩]
def state84 : List Endpoint := [⟨78, false, (99893/250000)⟩, ⟨37, false, (441007/1000000)⟩, ⟨169, true, (99213/1000000)⟩, ⟨147, true, (171431/1000000)⟩, ⟨135, false, (872781/1000000)⟩, ⟨589, true, (81069/200000)⟩, ⟨489, true, (4103/10000)⟩, ⟨359, true, (88187/200000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨78, false, (99893/250000)⟩, ⟨37, false, (441007/1000000)⟩, ⟨169, true, (99213/1000000)⟩, ⟨147, true, (171431/1000000)⟩, ⟨135, false, (872781/1000000)⟩, ⟨589, true, (81069/200000)⟩, ⟨489, true, (4103/10000)⟩, ⟨359, true, (88187/200000)⟩, ⟨356, true, (203093/500000)⟩, ⟨349, true, (14213/31250)⟩, ⟨289, true, (447107/1000000)⟩, ⟨279, true, (377889/1000000)⟩, ⟨127, true, (357551/1000000)⟩, ⟨469, false, (235469/500000)⟩, ⟨246, true, (312557/1000000)⟩, ⟨239, true, (84107/200000)⟩, ⟨89, true, (453723/1000000)⟩, ⟨57, true, (42811/125000)⟩, ⟨48, true, (424013/1000000)⟩, ⟨45, true, (100671/250000)⟩, ⟨39, true, (89393/200000)⟩, ⟨34, true, (9259/20000)⟩, ⟨24, true, (4459/12500)⟩, ⟨267, true, (126557/1000000)⟩, ⟨248, true, (20733/100000)⟩, ⟨69, true, (113943/1000000)⟩, ⟨347, true, (29151/250000)⟩, ⟨15, true, (99351/500000)⟩, ⟨469, true, (128967/500000)⟩, ⟨567, true, (19561/125000)⟩, ⟨456, true, (54171/250000)⟩, ⟨78, true, (99449/500000)⟩, ⟨146, true, (53223/250000)⟩, ⟨178, true, (116667/1000000)⟩, ⟨369, true, (154403/1000000)⟩, ⟨379, true, (153027/1000000)⟩, ⟨168, true, (57399/500000)⟩, ⟨149, true, (53109/500000)⟩, ⟨389, true, (135213/1000000)⟩, ⟨579, true, (48727/250000)⟩, ⟨578, true, (117437/1000000)⟩, ⟨236, true, (43283/250000)⟩, ⟨189, true, (126517/1000000)⟩, ⟨139, true, (75779/500000)⟩, ⟨129, true, (50917/500000)⟩, ⟨345, true, (127219/1000000)⟩, ⟨138, true, (136727/1000000)⟩, ⟨358, true, (12773/125000)⟩, ⟨38, true, (53019/500000)⟩, ⟨126, true, (112377/1000000)⟩, ⟨36, true, (178619/1000000)⟩, ⟨17, true, (343423/1000000)⟩, ⟨249, true, (379091/500000)⟩, ⟨58, true, (143287/200000)⟩, ⟨35, true, (189137/250000)⟩, ⟨37, true, (126673/500000)⟩, ⟨16, true, (65903/500000)⟩, ⟨378, true, (97563/1000000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 51, 52, 53, 54, 57, 64, 67, 69, 70, 73, 76, 78, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [74, 83, 17, 55, 20, 61], ⟨379, false, (4143/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 84, 18, 56, 92, 44, 79], ⟨179, true, (115881/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [75, 84, 58, 52, 33, 59, 35], ⟨678, true, (29253/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [76, 85, 59, 53, 19, 41, 45], ⟨689, true, (4359/25000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [76, 34, 96, 98, 25, 58], ⟨36, true, (178673/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [77, 35, 97, 99, 23, 58], ⟨68, true, (167091/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 88, 55, 47, 17, 41, 4], ⟨679, true, (1273/8000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 39, 56, 21, 96, 92, 53], ⟨368, true, (108593/1000000)⟩⟩]
def state85 : List Endpoint := [⟨368, true, (108593/1000000)⟩, ⟨679, true, (1273/8000)⟩, ⟨68, true, (167091/1000000)⟩, ⟨36, true, (178673/1000000)⟩, ⟨689, true, (4359/25000)⟩, ⟨678, true, (29253/250000)⟩, ⟨179, true, (115881/1000000)⟩, ⟨379, false, (4143/12500)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [74, 11, 20, 96, 97, 93, 54], ⟨378, true, (97639/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [74, 88, 32, 97, 61, 37], ⟨479, true, (185381/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [74, 38, 97, 24, 34, 20], ⟨268, true, (45359/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [75, 39, 98, 25, 78, 20], ⟨369, false, (2227/6250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [76, 40, 99, 26, 78, 49], ⟨146, false, (21653/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, true⟩, [77, 41, 100, 27, 76, 73], ⟨569, false, (220951/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [78, 4, 25, 102, 78], ⟨279, false, (299057/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 8, 102, 38, 110, 66, 106], ⟨16, true, (131937/1000000)⟩⟩]
def state86 : List Endpoint := [⟨16, true, (131937/1000000)⟩, ⟨279, false, (299057/500000)⟩, ⟨569, false, (220951/500000)⟩, ⟨146, false, (21653/50000)⟩, ⟨369, false, (2227/6250)⟩, ⟨268, true, (45359/250000)⟩, ⟨479, true, (185381/1000000)⟩, ⟨378, true, (97639/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [77, 55, 51, 99, 101, 97, 22], ⟨478, true, (132189/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [76, 94, 7, 0, 49, 53, 19], ⟨167, true, (118929/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [76, 95, 57, 58, 72, 66, 38], ⟨37, true, (254233/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [77, 96, 58, 59, 103, 65, 62], ⟨137, true, (198721/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [78, 97, 59, 60, 28, 12, 54], ⟨367, true, (157319/1000000)⟩⟩, ⟨.polynomial 0, [111, 0], ⟨35, true, (757169/1000000)⟩⟩, ⟨.polynomial 60, [112, 19], ⟨58, true, (358431/500000)⟩⟩, ⟨.polynomial 61, [102, 5], ⟨124, true, (718779/1000000)⟩⟩]
def state87 : List Endpoint := [⟨124, true, (718779/1000000)⟩, ⟨58, true, (358431/500000)⟩, ⟨35, true, (757169/1000000)⟩, ⟨367, true, (157319/1000000)⟩, ⟨137, true, (198721/1000000)⟩, ⟨37, true, (254233/1000000)⟩, ⟨167, true, (118929/1000000)⟩, ⟨478, true, (132189/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨124, true, (718779/1000000)⟩, ⟨58, true, (358431/500000)⟩, ⟨35, true, (757169/1000000)⟩, ⟨367, true, (157319/1000000)⟩, ⟨137, true, (198721/1000000)⟩, ⟨37, true, (254233/1000000)⟩, ⟨167, true, (118929/1000000)⟩, ⟨478, true, (132189/1000000)⟩, ⟨16, true, (131937/1000000)⟩, ⟨569, false, (220951/500000)⟩, ⟨146, false, (21653/50000)⟩, ⟨369, false, (2227/6250)⟩, ⟨268, true, (45359/250000)⟩, ⟨378, true, (97639/1000000)⟩, ⟨368, true, (108593/1000000)⟩, ⟨679, true, (1273/8000)⟩, ⟨68, true, (167091/1000000)⟩, ⟨36, true, (178673/1000000)⟩, ⟨689, true, (4359/25000)⟩, ⟨678, true, (29253/250000)⟩, ⟨179, true, (115881/1000000)⟩, ⟨379, false, (4143/12500)⟩, ⟨78, false, (99893/250000)⟩, ⟨37, false, (441007/1000000)⟩, ⟨169, true, (99213/1000000)⟩, ⟨135, false, (872781/1000000)⟩, ⟨589, true, (81069/200000)⟩, ⟨359, true, (88187/200000)⟩, ⟨469, false, (235469/500000)⟩, ⟨246, true, (312557/1000000)⟩, ⟨239, true, (84107/200000)⟩, ⟨57, true, (42811/125000)⟩, ⟨45, true, (100671/250000)⟩, ⟨24, true, (4459/12500)⟩, ⟨267, true, (126557/1000000)⟩, ⟨248, true, (20733/100000)⟩, ⟨69, true, (113943/1000000)⟩, ⟨347, true, (29151/250000)⟩, ⟨15, true, (99351/500000)⟩, ⟨469, true, (128967/500000)⟩, ⟨567, true, (19561/125000)⟩, ⟨456, true, (54171/250000)⟩, ⟨78, true, (99449/500000)⟩, ⟨146, true, (53223/250000)⟩, ⟨369, true, (154403/1000000)⟩, ⟨379, true, (153027/1000000)⟩, ⟨149, true, (53109/500000)⟩, ⟨129, true, (50917/500000)⟩, ⟨345, true, (127219/1000000)⟩, ⟨358, true, (12773/125000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 37, 38, 39, 41, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 61, 68, 69, 71, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 1, [71, 15], ⟨249, true, (30359/40000)⟩⟩, ⟨.polynomial 63, [6, 86, 38], ⟨34, true, (463837/1000000)⟩⟩, ⟨.polynomial 98, [19, 10, 76], ⟨13, true, (40361/100000)⟩⟩, ⟨.polynomial 64, [89, 11, 46], ⟨14, true, (437829/1000000)⟩⟩, ⟨.polynomial 65, [89, 46, 11], ⟨48, true, (424087/1000000)⟩⟩, ⟨.polynomial 66, [13, 87, 11], ⟨17, true, (171933/500000)⟩⟩, ⟨.polynomial 68, [88, 42, 21], ⟨79, true, (91517/250000)⟩⟩, ⟨.polynomial 69, [23, 43, 25], ⟨89, true, (227697/500000)⟩⟩]
def state88 : List Endpoint := [⟨89, true, (227697/500000)⟩, ⟨79, true, (91517/250000)⟩, ⟨17, true, (171933/500000)⟩, ⟨48, true, (424087/1000000)⟩, ⟨14, true, (437829/1000000)⟩, ⟨13, true, (40361/100000)⟩, ⟨34, true, (463837/1000000)⟩, ⟨249, true, (30359/40000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 74, [42, 87, 23], ⟨279, true, (189341/500000)⟩⟩, ⟨.polynomial 75, [21, 88, 27], ⟨289, true, (112199/250000)⟩⟩, ⟨.polynomial 76, [47, 13, 81], ⟨346, true, (366923/1000000)⟩⟩, ⟨.polynomial 77, [86, 14, 51], ⟨356, true, (406807/1000000)⟩⟩, ⟨.polynomial 78, [83, 19, 31], ⟨468, true, (342201/1000000)⟩⟩, ⟨.polynomial 6, [11, 97, 15, 99, 77], ⟨36, true, (178893/1000000)⟩⟩, ⟨.polynomial 7, [100, 15, 9, 98, 78], ⟨68, true, (41791/250000)⟩⟩, ⟨.polynomial 105, [96, 14, 45, 50, 69], ⟨234, true, (90003/500000)⟩⟩]
def state89 : List Endpoint := [⟨234, true, (90003/500000)⟩, ⟨68, true, (41791/250000)⟩, ⟨36, true, (178893/1000000)⟩, ⟨468, true, (342201/1000000)⟩, ⟨356, true, (406807/1000000)⟩, ⟨346, true, (366923/1000000)⟩, ⟨289, true, (112199/250000)⟩, ⟨279, true, (189341/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 8, [16, 95, 45, 63, 72], ⟨126, true, (112579/1000000)⟩⟩, ⟨.polynomial 9, [105, 66, 19, 98, 78], ⟨38, true, (13267/125000)⟩⟩, ⟨.polynomial 10, [20, 95, 0, 66, 85], ⟨358, true, (51147/500000)⟩⟩, ⟨.polynomial 100, [16, 32, 1, 23, 42], ⟨138, true, (4287/31250)⟩⟩, ⟨.polynomial 13, [100, 59, 19, 91, 77], ⟨479, true, (92763/500000)⟩⟩, ⟨.polynomial 101, [23, 94, 53, 2, 83], ⟨345, true, (25467/200000)⟩⟩, ⟨.polynomial 113, [24, 92, 60, 49, 47], ⟨59, true, (90533/500000)⟩⟩, ⟨.polynomial 15, [110, 69, 106, 23, 86], ⟨129, true, (101893/1000000)⟩⟩]
def state90 : List Endpoint := [⟨129, true, (101893/1000000)⟩, ⟨59, true, (90533/500000)⟩, ⟨345, true, (25467/200000)⟩, ⟨479, true, (92763/500000)⟩, ⟨138, true, (4287/31250)⟩, ⟨358, true, (51147/500000)⟩, ⟨38, true, (13267/125000)⟩, ⟨126, true, (112579/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 17, [102, 48, 98, 70, 34], ⟨139, true, (38053/250000)⟩⟩, ⟨.polynomial 106, [54, 69, 104, 14, 53], ⟨236, true, (34987/200000)⟩⟩, ⟨.polynomial 107, [55, 44, 105, 13, 54], ⟨268, true, (91649/500000)⟩⟩, ⟨.polynomial 111, [58, 40, 69, 102, 50], ⟨578, true, (11777/100000)⟩⟩, ⟨.polynomial 108, [59, 73, 21, 103, 51], ⟨579, true, (98019/500000)⟩⟩, ⟨.polynomial 85, [11, 98, 21, 42, 51], ⟨389, true, (67991/500000)⟩⟩, ⟨.polynomial 19, [29, 100, 6, 102, 85], ⟨149, true, (26581/250000)⟩⟩, ⟨.polynomial 116, [101, 49, 57, 55, 40], ⟨189, true, (1277/10000)⟩⟩]
def state91 : List Endpoint := [⟨189, true, (1277/10000)⟩, ⟨149, true, (26581/250000)⟩, ⟨389, true, (67991/500000)⟩, ⟨579, true, (98019/500000)⟩, ⟨578, true, (11777/100000)⟩, ⟨268, true, (91649/500000)⟩, ⟨236, true, (34987/200000)⟩, ⟨139, true, (38053/250000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 22, [106, 33, 46, 70, 12, 116, 98], ⟨168, true, (28809/250000)⟩⟩, ⟨.polynomial 86, [46, 10, 102, 35, 3, 64, 95], ⟨379, true, (153643/1000000)⟩⟩, ⟨.polynomial 25, [108, 33, 58, 18, 9, 63, 92], ⟨369, true, (9699/62500)⟩⟩, ⟨.polynomial 109, [104, 35, 3, 115, 55, 70, 91], ⟨178, true, (58613/500000)⟩⟩, ⟨.polynomial 26, [114, 115, 110, 35, 25, 12, 95], ⟨146, true, (6661/31250)⟩⟩, ⟨.polynomial 27, [106, 39, 29, 112, 30, 18, 90], ⟨78, true, (199491/1000000)⟩⟩, ⟨.polynomial 29, [122, 42, 120, 114, 69, 112, 103], ⟨567, true, (39153/250000)⟩⟩, ⟨.polynomial 88, [68, 14, 118, 117, 38, 113, 99], ⟨469, true, (258623/1000000)⟩⟩]
def state92 : List Endpoint := [⟨469, true, (258623/1000000)⟩, ⟨567, true, (39153/250000)⟩, ⟨78, true, (199491/1000000)⟩, ⟨146, true, (6661/31250)⟩, ⟨178, true, (58613/500000)⟩, ⟨369, true, (9699/62500)⟩, ⟨379, true, (153643/1000000)⟩, ⟨168, true, (28809/250000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨469, true, (258623/1000000)⟩, ⟨567, true, (39153/250000)⟩, ⟨78, true, (199491/1000000)⟩, ⟨146, true, (6661/31250)⟩, ⟨178, true, (58613/500000)⟩, ⟨369, true, (9699/62500)⟩, ⟨379, true, (153643/1000000)⟩, ⟨168, true, (28809/250000)⟩, ⟨189, true, (1277/10000)⟩, ⟨149, true, (26581/250000)⟩, ⟨389, true, (67991/500000)⟩, ⟨579, true, (98019/500000)⟩, ⟨578, true, (11777/100000)⟩, ⟨268, true, (91649/500000)⟩, ⟨236, true, (34987/200000)⟩, ⟨139, true, (38053/250000)⟩, ⟨129, true, (101893/1000000)⟩, ⟨59, true, (90533/500000)⟩, ⟨345, true, (25467/200000)⟩, ⟨479, true, (92763/500000)⟩, ⟨138, true, (4287/31250)⟩, ⟨358, true, (51147/500000)⟩, ⟨38, true, (13267/125000)⟩, ⟨126, true, (112579/1000000)⟩, ⟨234, true, (90003/500000)⟩, ⟨68, true, (41791/250000)⟩, ⟨36, true, (178893/1000000)⟩, ⟨356, true, (406807/1000000)⟩, ⟨289, true, (112199/250000)⟩, ⟨279, true, (189341/500000)⟩, ⟨89, true, (227697/500000)⟩, ⟨17, true, (171933/500000)⟩, ⟨48, true, (424087/1000000)⟩, ⟨14, true, (437829/1000000)⟩, ⟨249, true, (30359/40000)⟩, ⟨124, true, (718779/1000000)⟩, ⟨58, true, (358431/500000)⟩, ⟨35, true, (757169/1000000)⟩, ⟨367, true, (157319/1000000)⟩, ⟨37, true, (254233/1000000)⟩, ⟨167, true, (118929/1000000)⟩, ⟨478, true, (132189/1000000)⟩, ⟨16, true, (131937/1000000)⟩, ⟨369, false, (2227/6250)⟩, ⟨378, true, (97639/1000000)⟩, ⟨679, true, (1273/8000)⟩, ⟨689, true, (4359/25000)⟩, ⟨379, false, (4143/12500)⟩, ⟨169, true, (99213/1000000)⟩, ⟨246, true, (312557/1000000)⟩, ⟨45, true, (100671/250000)⟩, ⟨24, true, (4459/12500)⟩, ⟨456, true, (54171/250000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 34, 35, 36, 39, 40, 41, 42, 43, 45, 46, 47, 48, 51, 53, 55, 58, 61, 64, 69, 72, 73, 81, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 89, [73, 26, 86, 27, 17, 77, 43], ⟨15, true, (100063/500000)⟩⟩, ⟨.polynomial 90, [51, 45, 77, 40, 33, 79, 66], ⟨347, true, (11683/100000)⟩⟩, ⟨.polynomial 93, [53, 50, 35, 84, 92, 2, 63], ⟨69, true, (57137/500000)⟩⟩, ⟨.polynomial 95, [27, 75, 83, 32, 87, 22, 50], ⟨248, true, (208821/1000000)⟩⟩, ⟨.polynomial 37, [55, 76, 87, 34, 92, 32, 58], ⟨27, true, (171753/1000000)⟩⟩, ⟨.polynomial 39, [54, 77, 79, 33, 88, 51, 59], ⟨267, true, (127457/1000000)⟩⟩, ⟨.polynomial 40, [1, 94, 89], ⟨24, true, (357753/1000000)⟩⟩, ⟨.polynomial 96, [46, 95, 5], ⟨34, true, (464063/1000000)⟩⟩]
def state93 : List Endpoint := [⟨34, true, (464063/1000000)⟩, ⟨24, true, (357753/1000000)⟩, ⟨267, true, (127457/1000000)⟩, ⟨27, true, (171753/1000000)⟩, ⟨248, true, (208821/1000000)⟩, ⟨69, true, (57137/500000)⟩, ⟨347, true, (11683/100000)⟩, ⟨15, true, (100063/500000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 42, [34, 5, 13], ⟨39, true, (448351/1000000)⟩⟩, ⟨.polynomial 44, [98, 51, 12], ⟨14, true, (438089/1000000)⟩⟩, ⟨.polynomial 45, [98, 12, 51], ⟨48, true, (10617/25000)⟩⟩, ⟨.polynomial 46, [98, 96, 12], ⟨57, true, (85653/250000)⟩⟩, ⟨.polynomial 47, [37, 9, 58], ⟨89, true, (227899/500000)⟩⟩, ⟨.polynomial 50, [27, 95, 18], ⟨239, true, (423119/1000000)⟩⟩, ⟨.polynomial 51, [97, 8, 88], ⟨246, true, (313457/1000000)⟩⟩, ⟨.polynomial 103, [0, 74, 97], ⟨469, false, (235019/500000)⟩⟩]
def state94 : List Endpoint := [⟨469, false, (235019/500000)⟩, ⟨246, true, (313457/1000000)⟩, ⟨239, true, (423119/1000000)⟩, ⟨89, true, (227899/500000)⟩, ⟨57, true, (85653/250000)⟩, ⟨48, true, (10617/25000)⟩, ⟨14, true, (438089/1000000)⟩, ⟨39, true, (448351/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 54, [39, 10, 56], ⟨127, true, (71793/200000)⟩⟩, ⟨.polynomial 55, [11, 99, 62], ⟨279, true, (189791/500000)⟩⟩, ⟨.polynomial 110, [31, 100, 64], ⟨289, true, (225329/500000)⟩⟩, ⟨.polynomial 56, [97, 57, 20], ⟨356, true, (406931/1000000)⟩⟩, ⟨.polynomial 57, [98, 26, 31], ⟨359, true, (442681/1000000)⟩⟩, ⟨.polynomial 58, [62, 40, 93], ⟨489, true, (82143/200000)⟩⟩, ⟨.polynomial 115, [34, 33, 94], ⟨589, true, (50851/125000)⟩⟩, ⟨.polynomial 112, [41], ⟨135, false, (174533/200000)⟩⟩]
def state95 : List Endpoint := [⟨135, false, (174533/200000)⟩, ⟨589, true, (50851/125000)⟩, ⟨489, true, (82143/200000)⟩, ⟨359, true, (442681/1000000)⟩, ⟨356, true, (406931/1000000)⟩, ⟨289, true, (225329/500000)⟩, ⟨279, true, (189791/500000)⟩, ⟨127, true, (71793/200000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [95, 107, 112, 19, 14, 59], ⟨147, true, (34307/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [94, 5, 112, 51, 111, 40, 98], ⟨169, true, (49641/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [95, 104, 14, 65, 95], ⟨37, false, (440883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [96, 105, 15, 66, 49, 92], ⟨78, false, (79879/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [97, 106, 16, 67, 19, 84], ⟨379, false, (165593/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [98, 107, 17, 68, 115, 44, 102], ⟨179, true, (23229/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [98, 107, 72, 56, 32, 74, 34], ⟨678, true, (1173/10000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [99, 108, 73, 57, 18, 41, 39], ⟨689, true, (43897/250000)⟩⟩]
def state96 : List Endpoint := [⟨689, true, (43897/250000)⟩, ⟨678, true, (1173/10000)⟩, ⟨179, true, (23229/200000)⟩, ⟨379, false, (165593/500000)⟩, ⟨78, false, (79879/200000)⟩, ⟨37, false, (440883/1000000)⟩, ⟨169, true, (49641/500000)⟩, ⟨147, true, (34307/200000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨689, true, (43897/250000)⟩, ⟨678, true, (1173/10000)⟩, ⟨179, true, (23229/200000)⟩, ⟨379, false, (165593/500000)⟩, ⟨78, false, (79879/200000)⟩, ⟨37, false, (440883/1000000)⟩, ⟨169, true, (49641/500000)⟩, ⟨147, true, (34307/200000)⟩, ⟨135, false, (174533/200000)⟩, ⟨589, true, (50851/125000)⟩, ⟨489, true, (82143/200000)⟩, ⟨359, true, (442681/1000000)⟩, ⟨356, true, (406931/1000000)⟩, ⟨289, true, (225329/500000)⟩, ⟨279, true, (189791/500000)⟩, ⟨127, true, (71793/200000)⟩, ⟨469, false, (235019/500000)⟩, ⟨246, true, (313457/1000000)⟩, ⟨239, true, (423119/1000000)⟩, ⟨57, true, (85653/250000)⟩, ⟨48, true, (10617/25000)⟩, ⟨39, true, (448351/1000000)⟩, ⟨34, true, (464063/1000000)⟩, ⟨24, true, (357753/1000000)⟩, ⟨267, true, (127457/1000000)⟩, ⟨248, true, (208821/1000000)⟩, ⟨69, true, (57137/500000)⟩, ⟨347, true, (11683/100000)⟩, ⟨15, true, (100063/500000)⟩, ⟨469, true, (258623/1000000)⟩, ⟨78, true, (199491/1000000)⟩, ⟨146, true, (6661/31250)⟩, ⟨369, true, (9699/62500)⟩, ⟨379, true, (153643/1000000)⟩, ⟨168, true, (28809/250000)⟩, ⟨149, true, (26581/250000)⟩, ⟨579, true, (98019/500000)⟩, ⟨578, true, (11777/100000)⟩, ⟨236, true, (34987/200000)⟩, ⟨139, true, (38053/250000)⟩, ⟨129, true, (101893/1000000)⟩, ⟨345, true, (25467/200000)⟩, ⟨138, true, (4287/31250)⟩, ⟨358, true, (51147/500000)⟩, ⟨38, true, (13267/125000)⟩, ⟨126, true, (112579/1000000)⟩, ⟨17, true, (171933/500000)⟩, ⟨249, true, (30359/40000)⟩, ⟨58, true, (358431/500000)⟩, ⟨35, true, (757169/1000000)⟩, ⟨45, true, (100671/250000)⟩, ⟨456, true, (54171/250000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 32, 34, 35, 37, 38, 39, 41, 43, 44, 46, 47, 48, 50, 52, 53, 54, 55, 63, 66, 68, 69, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [66, 51, 86, 88, 22, 49], ⟨36, true, (178927/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [67, 52, 87, 89, 21, 49], ⟨68, true, (167251/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [64, 78, 47, 40, 16, 35, 4], ⟨679, true, (79831/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 34, 48, 20, 86, 82, 45], ⟨368, true, (108801/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [64, 11, 19, 86, 87, 83, 46], ⟨378, true, (12211/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [64, 78, 29, 87, 52, 34], ⟨479, true, (185651/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [64, 35, 87, 23, 31, 19], ⟨268, true, (183323/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [65, 36, 88, 24, 67, 42], ⟨146, false, (432013/1000000)⟩⟩]
def state97 : List Endpoint := [⟨146, false, (432013/1000000)⟩, ⟨268, true, (183323/1000000)⟩, ⟨479, true, (185651/1000000)⟩, ⟨378, true, (12211/125000)⟩, ⟨368, true, (108801/1000000)⟩, ⟨679, true, (79831/500000)⟩, ⟨68, true, (167251/1000000)⟩, ⟨36, true, (178927/1000000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 5,9, true⟩, [66, 37, 89, 25, 65, 62], ⟨569, false, (55141/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [67, 3, 23, 91, 67], ⟨279, false, (149461/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 7, 91, 34, 99, 56, 95], ⟨16, true, (16503/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [66, 47, 44, 88, 90, 86, 21], ⟨478, true, (1653/12500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [65, 83, 6, 0, 43, 46, 18], ⟨167, true, (11913/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [65, 84, 49, 50, 62, 57, 34], ⟨37, true, (127397/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [66, 85, 50, 51, 92, 56, 53], ⟨137, true, (49789/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [67, 86, 51, 52, 27, 11, 47], ⟨367, true, (157723/1000000)⟩⟩]
def state98 : List Endpoint := [⟨367, true, (157723/1000000)⟩, ⟨137, true, (49789/250000)⟩, ⟨37, true, (127397/500000)⟩, ⟨167, true, (11913/100000)⟩, ⟨478, true, (1653/12500)⟩, ⟨16, true, (16503/125000)⟩, ⟨279, false, (149461/250000)⟩, ⟨569, false, (55141/125000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 0, [100, 0], ⟨35, true, (757573/1000000)⟩⟩, ⟨.polynomial 60, [101, 18], ⟨58, true, (14343/20000)⟩⟩, ⟨.polynomial 61, [91, 5], ⟨124, true, (35949/50000)⟩⟩, ⟨.polynomial 1, [92, 16], ⟨249, true, (94939/125000)⟩⟩, ⟨.polynomial 63, [6, 107, 47], ⟨34, true, (29039/62500)⟩⟩, ⟨.polynomial 98, [20, 10, 97], ⟨13, true, (403951/1000000)⟩⟩, ⟨.polynomial 64, [110, 11, 53], ⟨14, true, (13693/31250)⟩⟩, ⟨.polynomial 65, [110, 53, 11], ⟨48, true, (424731/1000000)⟩⟩]
def state99 : List Endpoint := [⟨48, true, (424731/1000000)⟩, ⟨14, true, (13693/31250)⟩, ⟨13, true, (403951/1000000)⟩, ⟨34, true, (29039/62500)⟩, ⟨249, true, (94939/125000)⟩, ⟨124, true, (35949/50000)⟩, ⟨58, true, (14343/20000)⟩, ⟨35, true, (757573/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 66, [13, 108, 11], ⟨17, true, (172077/500000)⟩⟩, ⟨.polynomial 68, [109, 51, 22], ⟨79, true, (45867/125000)⟩⟩, ⟨.polynomial 69, [24, 52, 26], ⟨89, true, (457113/1000000)⟩⟩, ⟨.polynomial 74, [51, 108, 24], ⟨279, true, (380119/1000000)⟩⟩, ⟨.polynomial 75, [21, 109, 28], ⟨289, true, (451911/1000000)⟩⟩, ⟨.polynomial 76, [56, 13, 102], ⟨346, true, (367553/1000000)⟩⟩, ⟨.polynomial 78, [103, 18, 31], ⟨468, true, (17127/50000)⟩⟩, ⟨.polynomial 6, [10, 117, 14, 119, 97], ⟨36, true, (44767/250000)⟩⟩]
def state100 : List Endpoint := [⟨36, true, (44767/250000)⟩, ⟨468, true, (17127/50000)⟩, ⟨346, true, (367553/1000000)⟩, ⟨289, true, (451911/1000000)⟩, ⟨279, true, (380119/1000000)⟩, ⟨89, true, (457113/1000000)⟩, ⟨79, true, (45867/125000)⟩, ⟨17, true, (172077/500000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨36, true, (44767/250000)⟩, ⟨468, true, (17127/50000)⟩, ⟨346, true, (367553/1000000)⟩, ⟨289, true, (451911/1000000)⟩, ⟨279, true, (380119/1000000)⟩, ⟨89, true, (457113/1000000)⟩, ⟨79, true, (45867/125000)⟩, ⟨17, true, (172077/500000)⟩, ⟨48, true, (424731/1000000)⟩, ⟨14, true, (13693/31250)⟩, ⟨13, true, (403951/1000000)⟩, ⟨249, true, (94939/125000)⟩, ⟨124, true, (35949/50000)⟩, ⟨58, true, (14343/20000)⟩, ⟨35, true, (757573/1000000)⟩, ⟨367, true, (157723/1000000)⟩, ⟨137, true, (49789/250000)⟩, ⟨37, true, (127397/500000)⟩, ⟨167, true, (11913/100000)⟩, ⟨478, true, (1653/12500)⟩, ⟨16, true, (16503/125000)⟩, ⟨569, false, (55141/125000)⟩, ⟨146, false, (432013/1000000)⟩, ⟨378, true, (12211/125000)⟩, ⟨368, true, (108801/1000000)⟩, ⟨679, true, (79831/500000)⟩, ⟨689, true, (43897/250000)⟩, ⟨179, true, (23229/200000)⟩, ⟨379, false, (165593/500000)⟩, ⟨78, false, (79879/200000)⟩, ⟨37, false, (440883/1000000)⟩, ⟨169, true, (49641/500000)⟩, ⟨135, false, (174533/200000)⟩, ⟨589, true, (50851/125000)⟩, ⟨359, true, (442681/1000000)⟩, ⟨469, false, (235019/500000)⟩, ⟨246, true, (313457/1000000)⟩, ⟨239, true, (423119/1000000)⟩, ⟨57, true, (85653/250000)⟩, ⟨24, true, (357753/1000000)⟩, ⟨248, true, (208821/1000000)⟩, ⟨15, true, (100063/500000)⟩, ⟨469, true, (258623/1000000)⟩, ⟨78, true, (199491/1000000)⟩, ⟨369, true, (9699/62500)⟩, ⟨379, true, (153643/1000000)⟩, ⟨149, true, (26581/250000)⟩, ⟨129, true, (101893/1000000)⟩, ⟨345, true, (25467/200000)⟩, ⟨358, true, (51147/500000)⟩, ⟨45, true, (100671/250000)⟩, ⟨456, true, (54171/250000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (4472649/7843750)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 27, 28, 29, 32, 34, 35, 36, 37, 38, 40, 41, 43, 48, 49, 50, 51, 55, 57, 60, 61, 62, 64, 65, 67, 72, 73, 75, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 7, [88, 13, 8, 86, 66], ⟨68, true, (167301/1000000)⟩⟩, ⟨.polynomial 105, [84, 12, 38, 41, 57], ⟨234, true, (181393/1000000)⟩⟩, ⟨.polynomial 8, [14, 83, 38, 49, 60], ⟨126, true, (56363/500000)⟩⟩, ⟨.polynomial 9, [93, 52, 17, 86, 66], ⟨38, true, (531/5000)⟩⟩, ⟨.polynomial 10, [18, 83, 0, 52, 73], ⟨358, true, (20473/200000)⟩⟩, ⟨.polynomial 100, [15, 28, 1, 21, 35], ⟨138, true, (137477/1000000)⟩⟩, ⟨.polynomial 13, [88, 48, 17, 79, 65], ⟨479, true, (185749/1000000)⟩⟩, ⟨.polynomial 101, [21, 82, 57, 2, 71], ⟨345, true, (127411/1000000)⟩⟩]
def state101 : List Endpoint := [⟨345, true, (127411/1000000)⟩, ⟨479, true, (185749/1000000)⟩, ⟨138, true, (137477/1000000)⟩, ⟨358, true, (20473/200000)⟩, ⟨38, true, (531/5000)⟩, ⟨126, true, (56363/500000)⟩, ⟨234, true, (181393/1000000)⟩, ⟨68, true, (167301/1000000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 113, [22, 80, 49, 42, 40], ⟨59, true, (182253/1000000)⟩⟩, ⟨.polynomial 15, [98, 55, 94, 21, 74], ⟨129, true, (101931/1000000)⟩⟩, ⟨.polynomial 17, [90, 41, 86, 56, 32], ⟨139, true, (152693/1000000)⟩⟩, ⟨.polynomial 106, [47, 55, 92, 13, 46], ⟨236, true, (176211/1000000)⟩⟩, ⟨.polynomial 107, [48, 38, 93, 13, 47], ⟨268, true, (184869/1000000)⟩⟩, ⟨.polynomial 111, [51, 36, 56, 90, 43], ⟨578, true, (58997/500000)⟩⟩, ⟨.polynomial 108, [52, 59, 20, 91, 44], ⟨579, true, (98399/500000)⟩⟩, ⟨.polynomial 85, [11, 86, 20, 38, 44], ⟨389, true, (68267/500000)⟩⟩]
def state102 : List Endpoint := [⟨389, true, (68267/500000)⟩, ⟨579, true, (98399/500000)⟩, ⟨578, true, (58997/500000)⟩, ⟨268, true, (184869/1000000)⟩, ⟨236, true, (176211/1000000)⟩, ⟨139, true, (152693/1000000)⟩, ⟨129, true, (101931/1000000)⟩, ⟨59, true, (182253/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 19, [27, 88, 6, 90, 73], ⟨149, true, (21279/200000)⟩⟩, ⟨.polynomial 116, [89, 43, 50, 48, 38], ⟨189, true, (5143/40000)⟩⟩, ⟨.polynomial 22, [94, 31, 42, 59, 12, 104, 86], ⟨168, true, (115521/1000000)⟩⟩, ⟨.polynomial 86, [42, 10, 90, 33, 3, 57, 83], ⟨379, true, (9629/62500)⟩⟩, ⟨.polynomial 25, [96, 31, 51, 18, 9, 56, 80], ⟨369, true, (155741/1000000)⟩⟩, ⟨.polynomial 109, [92, 33, 3, 103, 48, 61, 79], ⟨178, true, (147/1250)⟩⟩, ⟨.polynomial 26, [102, 103, 98, 33, 24, 12, 83], ⟨146, true, (106661/500000)⟩⟩, ⟨.polynomial 27, [94, 37, 28, 100, 29, 18, 78], ⟨78, true, (99953/500000)⟩⟩]
def state103 : List Endpoint := [⟨78, true, (99953/500000)⟩, ⟨146, true, (106661/500000)⟩, ⟨178, true, (147/1250)⟩, ⟨369, true, (155741/1000000)⟩, ⟨379, true, (9629/62500)⟩, ⟨168, true, (115521/1000000)⟩, ⟨189, true, (5143/40000)⟩, ⟨149, true, (21279/200000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 29, [110, 40, 108, 102, 62, 100, 91], ⟨567, true, (156691/1000000)⟩⟩, ⟨.polynomial 88, [61, 14, 106, 105, 36, 101, 87], ⟨469, true, (51827/200000)⟩⟩, ⟨.polynomial 90, [76, 49, 101, 43, 34, 103, 90], ⟨347, true, (116981/1000000)⟩⟩, ⟨.polynomial 93, [66, 58, 36, 108, 116, 1, 87], ⟨69, true, (114511/1000000)⟩⟩, ⟨.polynomial 95, [26, 99, 107, 32, 111, 21, 56], ⟨248, true, (209837/1000000)⟩⟩, ⟨.polynomial 37, [68, 100, 111, 34, 116, 32, 82], ⟨27, true, (21569/125000)⟩⟩, ⟨.polynomial 39, [66, 101, 103, 33, 112, 56, 83], ⟨267, true, (128171/1000000)⟩⟩, ⟨.polynomial 42, [31, 3, 10], ⟨39, true, (11233/25000)⟩⟩]
def state104 : List Endpoint := [⟨39, true, (11233/25000)⟩, ⟨267, true, (128171/1000000)⟩, ⟨27, true, (21569/125000)⟩, ⟨248, true, (209837/1000000)⟩, ⟨69, true, (114511/1000000)⟩, ⟨347, true, (116981/1000000)⟩, ⟨469, true, (51827/200000)⟩, ⟨567, true, (156691/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨39, true, (11233/25000)⟩, ⟨267, true, (128171/1000000)⟩, ⟨27, true, (21569/125000)⟩, ⟨248, true, (209837/1000000)⟩, ⟨69, true, (114511/1000000)⟩, ⟨347, true, (116981/1000000)⟩, ⟨469, true, (51827/200000)⟩, ⟨567, true, (156691/1000000)⟩, ⟨78, true, (99953/500000)⟩, ⟨146, true, (106661/500000)⟩, ⟨178, true, (147/1250)⟩, ⟨369, true, (155741/1000000)⟩, ⟨379, true, (9629/62500)⟩, ⟨168, true, (115521/1000000)⟩, ⟨189, true, (5143/40000)⟩, ⟨149, true, (21279/200000)⟩, ⟨389, true, (68267/500000)⟩, ⟨579, true, (98399/500000)⟩, ⟨578, true, (58997/500000)⟩, ⟨268, true, (184869/1000000)⟩, ⟨236, true, (176211/1000000)⟩, ⟨139, true, (152693/1000000)⟩, ⟨129, true, (101931/1000000)⟩, ⟨345, true, (127411/1000000)⟩, ⟨479, true, (185749/1000000)⟩, ⟨138, true, (137477/1000000)⟩, ⟨358, true, (20473/200000)⟩, ⟨38, true, (531/5000)⟩, ⟨126, true, (56363/500000)⟩, ⟨68, true, (167301/1000000)⟩, ⟨36, true, (44767/250000)⟩, ⟨17, true, (172077/500000)⟩, ⟨249, true, (94939/125000)⟩, ⟨124, true, (35949/50000)⟩, ⟨58, true, (14343/20000)⟩, ⟨35, true, (757573/1000000)⟩, ⟨367, true, (157723/1000000)⟩, ⟨37, true, (127397/500000)⟩, ⟨167, true, (11913/100000)⟩, ⟨478, true, (1653/12500)⟩, ⟨16, true, (16503/125000)⟩, ⟨378, true, (12211/125000)⟩, ⟨679, true, (79831/500000)⟩, ⟨689, true, (43897/250000)⟩, ⟨456, true, (54171/250000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨459, false, (88292067/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (25589590296579/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨24, false, (6297190398241/10040000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 39, 43, 44, 45, 46, 47, 49, 50, 51, 52, 55, 57, 58, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 44, [76, 40, 9], ⟨14, true, (219173/500000)⟩⟩, ⟨.polynomial 45, [76, 9, 40], ⟨48, true, (212573/500000)⟩⟩, ⟨.polynomial 46, [76, 74, 9], ⟨57, true, (342691/1000000)⟩⟩, ⟨.polynomial 47, [32, 7, 46], ⟨89, true, (2287/5000)⟩⟩, ⟨.polynomial 50, [24, 73, 15], ⟨239, true, (53119/125000)⟩⟩, ⟨.polynomial 51, [75, 6, 68], ⟨246, true, (314171/1000000)⟩⟩, ⟨.polynomial 103, [0, 57, 75], ⟨469, false, (117331/250000)⟩⟩, ⟨.polynomial 54, [35, 8, 45], ⟨127, true, (360027/1000000)⟩⟩]
def state105 : List Endpoint := [⟨127, true, (360027/1000000)⟩, ⟨469, false, (117331/250000)⟩, ⟨246, true, (314171/1000000)⟩, ⟨239, true, (53119/125000)⟩, ⟨89, true, (2287/5000)⟩, ⟨57, true, (342691/1000000)⟩, ⟨48, true, (212573/500000)⟩, ⟨14, true, (219173/500000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 55, [9, 77, 50], ⟨279, true, (380833/1000000)⟩⟩, ⟨.polynomial 56, [75, 45, 16], ⟨356, true, (203707/500000)⟩⟩, ⟨.polynomial 58, [49, 34, 71], ⟨489, true, (410989/1000000)⟩⟩, ⟨.polynomial 115, [29, 28, 72], ⟨589, true, (25487/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [72, 82, 87, 14, 11, 45], ⟨147, true, (171603/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 3, 87, 43, 86, 34, 75], ⟨169, true, (99333/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 80, 11, 51, 87, 35, 76], ⟨179, true, (58169/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [72, 80, 55, 45, 23, 56, 25], ⟨678, true, (58747/500000)⟩⟩]
def state106 : List Endpoint := [⟨678, true, (58747/500000)⟩, ⟨179, true, (58169/500000)⟩, ⟨169, true, (99333/1000000)⟩, ⟨147, true, (171603/1000000)⟩, ⟨589, true, (25487/62500)⟩, ⟨489, true, (410989/1000000)⟩, ⟨356, true, (203707/500000)⟩, ⟨279, true, (380833/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [73, 81, 56, 46, 12, 32, 30], ⟨689, true, (88251/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [73, 61, 91, 93, 15, 51], ⟨68, true, (167361/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [72, 83, 46, 38, 9, 30, 3], ⟨679, true, (160051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 28, 47, 13, 90, 86, 44], ⟨368, true, (54471/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [73, 7, 12, 90, 91, 87, 45], ⟨378, true, (97719/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [73, 84, 22, 91, 53, 27], ⟨479, true, (185843/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [73, 28, 91, 16, 75, 37], ⟨146, false, (431187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, true⟩, [74, 29, 92, 17, 73, 70], ⟨569, false, (88103/200000)⟩⟩]
def state107 : List Endpoint := [⟨569, false, (88103/200000)⟩, ⟨146, false, (431187/1000000)⟩, ⟨479, true, (185843/1000000)⟩, ⟨378, true, (97719/1000000)⟩, ⟨368, true, (54471/500000)⟩, ⟨679, true, (160051/1000000)⟩, ⟨68, true, (167361/1000000)⟩, ⟨689, true, (88251/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨569, false, (88103/200000)⟩, ⟨146, false, (431187/1000000)⟩, ⟨479, true, (185843/1000000)⟩, ⟨378, true, (97719/1000000)⟩, ⟨368, true, (54471/500000)⟩, ⟨679, true, (160051/1000000)⟩, ⟨68, true, (167361/1000000)⟩, ⟨689, true, (88251/500000)⟩, ⟨678, true, (58747/500000)⟩, ⟨179, true, (58169/500000)⟩, ⟨169, true, (99333/1000000)⟩, ⟨589, true, (25487/62500)⟩, ⟨489, true, (410989/1000000)⟩, ⟨356, true, (203707/500000)⟩, ⟨279, true, (380833/1000000)⟩, ⟨469, false, (117331/250000)⟩, ⟨246, true, (314171/1000000)⟩, ⟨239, true, (53119/125000)⟩, ⟨39, true, (11233/25000)⟩, ⟨267, true, (128171/1000000)⟩, ⟨248, true, (209837/1000000)⟩, ⟨69, true, (114511/1000000)⟩, ⟨347, true, (116981/1000000)⟩, ⟨146, true, (106661/500000)⟩, ⟨369, true, (155741/1000000)⟩, ⟨379, true, (9629/62500)⟩, ⟨168, true, (115521/1000000)⟩, ⟨149, true, (21279/200000)⟩, ⟨579, true, (98399/500000)⟩, ⟨578, true, (58997/500000)⟩, ⟨268, true, (184869/1000000)⟩, ⟨129, true, (101931/1000000)⟩, ⟨345, true, (127411/1000000)⟩, ⟨358, true, (20473/200000)⟩, ⟨38, true, (531/5000)⟩, ⟨17, true, (172077/500000)⟩, ⟨35, true, (757573/1000000)⟩, ⟨589, false, (4273944681/6300100000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (159323128107381/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2067366623/2520040000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (141772827/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 24, 25, 27, 28, 29, 33, 35, 36, 37, 39, 41, 42, 43, 46, 47, 50, 51, 55, 59, 69, 70, 72, 73, 75, 77, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [41, 2, 14, 56, 41], ⟨279, false, (149413/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [0, 6, 56, 20, 64, 36, 60], ⟨16, true, (132081/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [41, 30, 27, 54, 55, 52, 14], ⟨478, true, (66137/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [41, 50, 5, 0, 26, 29, 13], ⟨167, true, (59633/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [41, 51, 32, 33, 40, 38, 22], ⟨37, true, (10207/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [42, 52, 33, 34, 18, 9, 29], ⟨367, true, (78999/500000)⟩⟩, ⟨.polynomial 0, [64, 0], ⟨35, true, (94731/125000)⟩⟩, ⟨.polynomial 60, [65, 15], ⟨58, true, (22417/31250)⟩⟩]
def state108 : List Endpoint := [⟨58, true, (22417/31250)⟩, ⟨35, true, (94731/125000)⟩, ⟨367, true, (78999/500000)⟩, ⟨37, true, (10207/40000)⟩, ⟨167, true, (59633/500000)⟩, ⟨478, true, (66137/500000)⟩, ⟨16, true, (132081/1000000)⟩, ⟨279, false, (149413/250000)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 61, [57, 4], ⟨124, true, (179779/250000)⟩⟩, ⟨.polynomial 1, [58, 14], ⟨249, true, (759901/1000000)⟩⟩, ⟨.polynomial 63, [5, 71, 32], ⟨34, true, (116289/250000)⟩⟩, ⟨.polynomial 68, [69, 32, 16], ⟨79, true, (183781/500000)⟩⟩, ⟨.polynomial 69, [18, 33, 19], ⟨89, true, (229187/500000)⟩⟩, ⟨.polynomial 75, [43, 68, 20], ⟨289, true, (454371/1000000)⟩⟩, ⟨.polynomial 76, [36, 8, 63], ⟨346, true, (367979/1000000)⟩⟩, ⟨.polynomial 78, [64, 12, 23], ⟨468, true, (21423/62500)⟩⟩]
def state109 : List Endpoint := [⟨468, true, (21423/62500)⟩, ⟨346, true, (367979/1000000)⟩, ⟨289, true, (454371/1000000)⟩, ⟨89, true, (229187/500000)⟩, ⟨79, true, (183781/500000)⟩, ⟨34, true, (116289/250000)⟩, ⟨249, true, (759901/1000000)⟩, ⟨124, true, (179779/250000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 6, [5, 76, 9, 78, 60], ⟨36, true, (89593/500000)⟩⟩, ⟨.polynomial 105, [74, 7, 34, 37, 57], ⟨234, true, (45591/250000)⟩⟩, ⟨.polynomial 8, [9, 73, 34, 49, 59], ⟨126, true, (112837/1000000)⟩⟩, ⟨.polynomial 9, [83, 52, 12, 76, 62], ⟨38, true, (106243/1000000)⟩⟩, ⟨.polynomial 10, [13, 73, 0, 52, 66], ⟨358, true, (25603/250000)⟩⟩, ⟨.polynomial 17, [75, 31, 72, 48, 22], ⟨139, true, (38267/250000)⟩⟩, ⟨.polynomial 106, [38, 46, 77, 7, 37], ⟨236, true, (44293/250000)⟩⟩, ⟨.polynomial 116, [71, 30, 34, 33, 23], ⟨189, true, (2019/15625)⟩⟩]
def state110 : List Endpoint := [⟨189, true, (2019/15625)⟩, ⟨236, true, (44293/250000)⟩, ⟨139, true, (38267/250000)⟩, ⟨358, true, (25603/250000)⟩, ⟨38, true, (106243/1000000)⟩, ⟨126, true, (112837/1000000)⟩, ⟨234, true, (45591/250000)⟩, ⟨36, true, (89593/500000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def kept111 : List Endpoint := [⟨189, true, (2019/15625)⟩, ⟨236, true, (44293/250000)⟩, ⟨139, true, (38267/250000)⟩, ⟨358, true, (25603/250000)⟩, ⟨126, true, (112837/1000000)⟩, ⟨234, true, (45591/250000)⟩, ⟨36, true, (89593/500000)⟩, ⟨468, true, (21423/62500)⟩, ⟨289, true, (454371/1000000)⟩, ⟨89, true, (229187/500000)⟩, ⟨79, true, (183781/500000)⟩, ⟨249, true, (759901/1000000)⟩, ⟨124, true, (179779/250000)⟩, ⟨58, true, (22417/31250)⟩, ⟨35, true, (94731/125000)⟩, ⟨16, true, (132081/1000000)⟩, ⟨378, true, (97719/1000000)⟩, ⟨679, true, (160051/1000000)⟩, ⟨689, true, (88251/500000)⟩, ⟨179, true, (58169/500000)⟩, ⟨169, true, (99333/1000000)⟩, ⟨246, true, (314171/1000000)⟩, ⟨248, true, (209837/1000000)⟩, ⟨489, false, (43013874899/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked111 : references state110 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 22, 27, 29, 31, 33, 34, 40, 44, 62, 63, 65, 66, 69, 71, 73, 75, 76, 77, 79, 80, 86] = some kept111 := by decide +kernel

def steps111 : List Step := [⟨.polynomial 25, [30, 11, 20, 5, 2, 21, 26], ⟨369, true, (78081/500000)⟩⟩, ⟨.polynomial 109, [29, 13, 1, 35, 20, 23, 26], ⟨178, true, (117863/1000000)⟩⟩, ⟨.polynomial 27, [30, 16, 11, 33, 12, 5, 26], ⟨78, true, (50051/250000)⟩⟩, ⟨.polynomial 39, [24, 31, 32, 11, 37, 21, 26], ⟨267, true, (16091/125000)⟩⟩, ⟨.polynomial 41, [10, 19, 34], ⟨13, true, (404267/1000000)⟩⟩, ⟨.polynomial 49, [6, 9, 35], ⟨123, true, (383009/1000000)⟩⟩, ⟨.polynomial 50, [7, 39, 5], ⟨239, true, (213167/500000)⟩⟩, ⟨.polynomial 51, [41, 3, 36], ⟨246, true, (39341/125000)⟩⟩]
def state111 : List Endpoint := [⟨246, true, (39341/125000)⟩, ⟨239, true, (213167/500000)⟩, ⟨123, true, (383009/1000000)⟩, ⟨13, true, (404267/1000000)⟩, ⟨267, true, (16091/125000)⟩, ⟨78, true, (50051/250000)⟩, ⟨178, true, (117863/1000000)⟩, ⟨369, true, (78081/500000)⟩] ++ kept111
theorem checked111 : replayWithCorners facts clauses kept111 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 55, [4, 41, 25], ⟨279, true, (381779/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [36, 39, 24, 15, 6, 25, 7], ⟨678, true, (117629/1000000)⟩⟩]
def state112 : List Endpoint := [⟨678, true, (117629/1000000)⟩, ⟨279, true, (381779/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-94731/125000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-404267/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-22417/31250),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-213167/500000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-383009/1000000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-759901/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-21423/62500),[])]
def factor8 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-50051/250000),[])]
def factor9 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-117629/1000000),[])]
def factor10 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-39341/125000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-381779/1000000),[])]
def factor13 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state112, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨35, true, (94731/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((94731/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (404267/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((404267/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (22417/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((22417/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (213167/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((213167/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (383009/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((383009/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (759901/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((759901/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨468, true, (21423/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((21423/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (50051/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((50051/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (117629/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((117629/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (39341/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((39341/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (381779/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((381779/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((31/251),(415263/1000000)), ((31/251),(109879/250000)), ((673589/1000000),(220/251)), ((560991/1000000),(220/251)), ((560991/1000000),(220/251)), ((618377/1000000),(220/251)), ((43301/200000),(108657/250000)), ((311223/1000000),(110777/200000)), ((126321/250000),(156699/200000)), ((325511/1000000),(83581/125000)), ((825687/1000000),1), ((31/251),(407201/1000000)), ((31/251),(331341/1000000)), ((215403/250000),1)]

def box0 : Box := [((31/251),(415263/1000000)), ((31/251),(109879/250000)), ((671197/1000000),(220/251)), ((557287/1000000),(220/251)), ((557287/1000000),(220/251)), ((618377/1000000),(220/251)), ((43301/200000),(222697/500000)), ((310421/1000000),(110777/200000)), ((247597/500000),(156699/200000)), ((6449/20000),(83581/125000)), ((51477/62500),1), ((31/251),(204543/500000)), ((31/251),(166361/500000)), ((215403/250000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(671197/1000000)⟩, ⟨1,0,false,(415263/1000000)⟩, ⟨2,11,false,(204543/500000)⟩, ⟨3,1,false,(450161/1000000)⟩, ⟨4,1,false,(109879/250000)⟩, ⟨5,12,false,(166361/500000)⟩, ⟨5,13,true,(215403/250000)⟩, ⟨6,10,true,(51477/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(415263/1000000)), ((31/251),(109879/250000)), ((673589/1000000),(220/251)), ((560991/1000000),(220/251)), ((560991/1000000),(220/251)), ((618377/1000000),(220/251)), ((43301/200000),(108657/250000)), ((311223/1000000),(110777/200000)), ((126321/250000),(156699/200000)), ((32529/100000),(83581/125000)), ((51477/62500),1), ((31/251),(204543/500000)), ((31/251),(166361/500000)), ((215403/250000),1)]
def cutGroup1 : List Cut := [⟨7,3,true,(560991/1000000)⟩, ⟨8,9,true,(323709/1000000)⟩, ⟨9,9,true,(32529/100000)⟩, ⟨10,7,true,(311223/1000000)⟩, ⟨11,6,false,(108657/250000)⟩, ⟨12,8,true,(126321/250000)⟩, ⟨13,4,true,(560991/1000000)⟩, ⟨0,2,true,(673589/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨2,11,false,(407201/1000000)⟩, ⟨5,12,false,(331341/1000000)⟩, ⟨6,10,true,(825687/1000000)⟩, ⟨9,9,true,(325511/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state112, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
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
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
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
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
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
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hkept111 := retain_endpoints hstate110 retainChecked111
  have hstate111 := replayWithCorners_sound hs hx hr hkept111 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  exact coordinate_bounds p hbox hs hstate112


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-8230205793173/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((27512001/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-172702342601/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-141576168831/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-55759/630010000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-45934177803/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-23053267072223/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((5042658177969/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-91878650441/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-17659465677/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-87357093433/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((1469593329829/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-192992716077/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((854355305397887/63001000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb17 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: tb14
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
          [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((38966294522573/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((158398284577669/251000000000000))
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

def seeds : List Endpoint := [⟨589, false, (10664199257/15750250000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨458, false, (22094101/62750000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨139, false, (135385367042807/251000000000000)⟩, ⟨138, false, (140656234711639/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (50939803991/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51568430981/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨12, false, (20767131/62750000)⟩, ⟨25, false, (38966294522573/62750000000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (87357093433/500000000000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (6909380347/63001000000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨349, true, (103472282948319/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (21717136620163/62750000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (400494846197237/3937562500000000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (92754608257513/251000000000000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (104965960041449/251000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (10664199257/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((10664199257/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (51369408563/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51369408563/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (42936329453/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((42936329453/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (87262729/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((87262729/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (22094101/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((22094101/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (108412293/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((108412293/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (135385367042807/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((135385367042807/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (140656234711639/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((140656234711639/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (50939803991/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((50939803991/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (51568430981/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((51568430981/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (12954968499/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((12954968499/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,6) true (6349189188267/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((6349189188267/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (158398284577669/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((158398284577669/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (51631161403/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51631161403/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (20767131/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((20767131/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (38966294522573/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((38966294522573/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (38778333772573/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((38778333772573/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (87357093433/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-87357093433/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (6909380347/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-6909380347/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (144299279/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-144299279/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (103472282948319/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-103472282948319/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (142587707/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-142587707/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (21717136620163/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-21717136620163/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (400494846197237/3937562500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-400494846197237/3937562500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (92754608257513/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-92754608257513/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (104965960041449/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-104965960041449/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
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
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,6,7,9⟩
def clause : Clause := [[(1,[246, 479]), (-1,[247, 469]), (-1,[249, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 5 7 8 9
def clause : Clause := [[(-1,[578, 49]), (-1,[789, 45]), (-1,[589, 47]), (1,[579, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 7 8 9
def clause : Clause := [[(1,[78, 359]), (-1,[789, 35]), (-1,[89, 357]), (-1,[79, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(-1,[234, 789]), (1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 8 9 0 2 4 7
def clause : Clause := [[(-1,[24, 789]), (-1,[247, 89]), (-1,[47, 289]), (1,[27, 489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 8 9 0 3 5 7
def clause : Clause := [[(-1,[35, 789]), (-1,[357, 89]), (-1,[57, 389]), (1,[37, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 8 9 2 3 5 7
def clause : Clause := [[(-1,[235, 789]), (-1,[357, 289]), (-1,[257, 389]), (1,[237, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 8 9 2 4 6 7
def clause : Clause := [[(-1,[246, 789]), (-1,[467, 289]), (1,[267, 489]), (-1,[247, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (6,3,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(-1,[57, 789]), (1,[78, 579]), (-1,[79, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 7 9 2 3 4 8
def clause : Clause := [[(-1,[234, 789]), (-1,[348, 279]), (1,[248, 379]), (-1,[238, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨3,0,1,7,8⟩
def clause : Clause := [[(-1,[13, 378]), (1,[37, 138]), (-1,[38, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨8,0,3,7,9⟩
def clause : Clause := [[(-1,[38, 789]), (1,[78, 389]), (-1,[89, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 4 1 6 8 9
def clause : Clause := [[(-1,[168, 249]), (1,[689, 124]), (-1,[189, 246]), (-1,[169, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(1,[236, 469]), (-1,[246, 369]), (-1,[269, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(-1,[246, 689]), (1,[268, 469]), (-1,[269, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(1,[156, 189]), (-1,[158, 169]), (-1,[159, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨9,5,1,6,8⟩
def clause : Clause := [[(-1,[159, 689]), (1,[569, 189]), (-1,[589, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C1.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C1.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,3,8,7,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    signed_clause hs C111.terms (by
      have h := p.upper_area.2
      norm_num [C111.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [28, 80], ⟨367, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [15, 45], ⟨679, false, (55329/200000)⟩⟩, ⟨.polynomial 2, [89, 87, 49], ⟨45, true, (29567/100000)⟩⟩, ⟨.polynomial 3, [90, 82, 45], ⟨49, true, (180357/500000)⟩⟩, ⟨.polynomial 4, [20, 75, 69], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 5, [101, 88, 99, 93, 33], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [97, 91, 96, 93, 32], ⟨36, true, (81951/500000)⟩⟩, ⟨.polynomial 7, [79, 69, 78, 71, 21], ⟨126, true, (26503/250000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (26503/250000)⟩, ⟨36, true, (81951/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨146, false, (100899/200000)⟩, ⟨49, true, (180357/500000)⟩, ⟨45, true, (29567/100000)⟩, ⟨679, false, (55329/200000)⟩, ⟨367, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [104, 60, 98, 82, 27], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 9, [99, 65, 0, 69, 38], ⟨358, true, (93403/1000000)⟩⟩, ⟨.polynomial 10, [85, 66, 84, 69, 17], ⟨234, true, (140579/1000000)⟩⟩, ⟨.polynomial 10, [86, 67, 85, 70, 31], ⟨138, true, (59681/500000)⟩⟩, ⟨.polynomial 11, [86, 67, 85, 68, 32], ⟨389, true, (97403/1000000)⟩⟩, ⟨.polynomial 12, [83, 55, 82, 57, 28], ⟨479, true, (39923/250000)⟩⟩, ⟨.polynomial 13, [98, 4, 97, 67, 42], ⟨578, true, (12921/125000)⟩⟩, ⟨.polynomial 14, [104, 55, 96, 69, 21], ⟨15, true, (36807/250000)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (36807/250000)⟩, ⟨578, true, (12921/125000)⟩, ⟨479, true, (39923/250000)⟩, ⟨389, true, (97403/1000000)⟩, ⟨138, true, (59681/500000)⟩, ⟨234, true, (140579/1000000)⟩, ⟨358, true, (93403/1000000)⟩, ⟨38, true, (243/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [88, 56, 80, 64, 29], ⟨149, true, (4687/50000)⟩⟩, ⟨.polynomial 16, [76, 54, 68, 0, 12], ⟨139, true, (122001/1000000)⟩⟩, ⟨.polynomial 17, [9, 64, 101, 74, 42], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 18, [88, 59, 83, 64, 31], ⟨149, true, (24569/250000)⟩⟩, ⟨.polynomial 19, [95, 107, 71, 115, 12, 111, 45], ⟨236, true, (127793/1000000)⟩⟩, ⟨.polynomial 20, [6, 17, 54, 18, 60, 107, 45], ⟨579, true, (60247/500000)⟩⟩, ⟨.polynomial 21, [73, 105, 72, 6, 10, 107, 50], ⟨168, true, (50961/500000)⟩⟩, ⟨.polynomial 22, [59, 113, 72, 7, 11, 107, 45], ⟨137, true, (31813/250000)⟩⟩]
def state2 : List Endpoint := [⟨137, true, (31813/250000)⟩, ⟨168, true, (50961/500000)⟩, ⟨579, true, (60247/500000)⟩, ⟨236, true, (127793/1000000)⟩, ⟨149, true, (24569/250000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨139, true, (122001/1000000)⟩, ⟨149, true, (4687/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [75, 93, 61, 13, 6, 95, 40], ⟨369, true, (127387/1000000)⟩⟩, ⟨.polynomial 24, [6, 117, 108, 4, 16, 93, 53], ⟨268, true, (121867/1000000)⟩⟩, ⟨.polynomial 25, [85, 88, 77, 95, 84, 90, 43], ⟨146, true, (193563/1000000)⟩⟩, ⟨.polynomial 25, [86, 89, 78, 96, 85, 91, 22], ⟨239, true, (36113/125000)⟩⟩, ⟨.polynomial 26, [61, 118, 105, 81, 106, 9, 36], ⟨78, true, (83781/500000)⟩⟩, ⟨.polynomial 27, [26, 80, 114, 88, 116, 83, 56], ⟨456, true, (202721/1000000)⟩⟩, ⟨.polynomial 28, [115, 6, 110, 84, 114, 81, 57], ⟨567, true, (27651/200000)⟩⟩, ⟨.polynomial 29, [99, 13, 93, 85, 97, 82, 49], ⟨569, true, (27503/200000)⟩⟩]
def state3 : List Endpoint := [⟨569, true, (27503/200000)⟩, ⟨567, true, (27651/200000)⟩, ⟨456, true, (202721/1000000)⟩, ⟨78, true, (83781/500000)⟩, ⟨239, true, (36113/125000)⟩, ⟨146, true, (193563/1000000)⟩, ⟨268, true, (121867/1000000)⟩, ⟨369, true, (127387/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [122, 66, 13, 112, 23, 1, 54], ⟨367, true, (12417/125000)⟩⟩, ⟨.polynomial 31, [13, 96, 97, 77, 102, 71, 49], ⟨679, true, (11857/125000)⟩⟩, ⟨.polynomial 32, [14, 8, 98, 77, 103, 11, 50], ⟨689, true, (126741/1000000)⟩⟩, ⟨.polynomial 33, [24, 68, 104, 84, 7, 76, 44], ⟨278, true, (64611/500000)⟩⟩, ⟨.polynomial 34, [90, 69, 76, 85, 18, 21, 44], ⟨178, true, (49619/500000)⟩⟩, ⟨.polynomial 35, [127, 70, 18, 115, 28, 15, 59], ⟨379, true, (14763/125000)⟩⟩, ⟨.polynomial 36, [133, 71, 108, 115, 124, 99, 40], ⟨27, true, (135727/1000000)⟩⟩, ⟨.polynomial 37, [129, 72, 92, 116, 123, 26, 39], ⟨37, true, (186217/1000000)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (186217/1000000)⟩, ⟨27, true, (135727/1000000)⟩, ⟨379, true, (14763/125000)⟩, ⟨178, true, (49619/500000)⟩, ⟨278, true, (64611/500000)⟩, ⟨689, true, (126741/1000000)⟩, ⟨679, true, (11857/125000)⟩, ⟨367, true, (12417/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨37, true, (186217/1000000)⟩, ⟨27, true, (135727/1000000)⟩, ⟨379, true, (14763/125000)⟩, ⟨178, true, (49619/500000)⟩, ⟨278, true, (64611/500000)⟩, ⟨689, true, (126741/1000000)⟩, ⟨679, true, (11857/125000)⟩, ⟨367, true, (12417/125000)⟩, ⟨569, true, (27503/200000)⟩, ⟨567, true, (27651/200000)⟩, ⟨456, true, (202721/1000000)⟩, ⟨78, true, (83781/500000)⟩, ⟨146, true, (193563/1000000)⟩, ⟨369, true, (127387/1000000)⟩, ⟨168, true, (50961/500000)⟩, ⟨579, true, (60247/500000)⟩, ⟨236, true, (127793/1000000)⟩, ⟨149, true, (24569/250000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨139, true, (122001/1000000)⟩, ⟨15, true, (36807/250000)⟩, ⟨578, true, (12921/125000)⟩, ⟨479, true, (39923/250000)⟩, ⟨389, true, (97403/1000000)⟩, ⟨138, true, (59681/500000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (26503/250000)⟩, ⟨36, true, (81951/500000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨679, false, (55329/200000)⟩, ⟨367, false, (55329/200000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨458, false, (22094101/62750000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨138, false, (140656234711639/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (50939803991/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51568430981/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨12, false, (20767131/62750000)⟩, ⟨25, false, (38966294522573/62750000000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨349, true, (103472282948319/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (21717136620163/62750000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (400494846197237/3937562500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (92754608257513/251000000000000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (104965960041449/251000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 31, 32, 33, 34, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 78, 80, 81, 84, 85, 86, 91, 93, 94, 95, 96, 97, 99, 100, 101, 102, 104, 107, 108, 109, 110, 111, 112, 114, 116, 117, 119, 120, 121, 122, 123, 125, 126, 127, 130, 131, 132, 133, 134, 136] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [89, 63, 72, 79, 82, 23, 31], ⟨237, true, (99237/1000000)⟩⟩, ⟨.polynomial 39, [87, 64, 69, 80, 86, 6, 34], ⟨267, true, (51297/500000)⟩⟩, ⟨.polynomial 40, [3, 99, 87], ⟨24, true, (321727/1000000)⟩⟩, ⟨.polynomial 41, [30, 97, 74], ⟨13, true, (174951/500000)⟩⟩, ⟨.polynomial 42, [31, 95, 17], ⟨39, true, (384289/1000000)⟩⟩, ⟨.polynomial 43, [103, 101, 15], ⟨45, true, (388721/1000000)⟩⟩, ⟨.polynomial 44, [104, 100, 18], ⟨14, true, (379563/1000000)⟩⟩, ⟨.polynomial 45, [104, 18, 74], ⟨48, true, (176781/500000)⟩⟩]
def state5 : List Endpoint := [⟨48, true, (176781/500000)⟩, ⟨14, true, (379563/1000000)⟩, ⟨45, true, (388721/1000000)⟩, ⟨39, true, (384289/1000000)⟩, ⟨13, true, (174951/500000)⟩, ⟨24, true, (321727/1000000)⟩, ⟨267, true, (51297/500000)⟩, ⟨237, true, (99237/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [104, 100, 17], ⟨57, true, (64851/200000)⟩⟩, ⟨.polynomial 47, [8, 91, 81], ⟨235, true, (285237/1000000)⟩⟩, ⟨.polynomial 48, [26, 36, 81], ⟨123, true, (65361/200000)⟩⟩, ⟨.polynomial 49, [27, 91, 24], ⟨239, true, (17409/50000)⟩⟩, ⟨.polynomial 50, [97, 10, 80], ⟨246, true, (144297/500000)⟩⟩, ⟨.polynomial 51, [96, 93, 21], ⟨259, true, (64703/200000)⟩⟩, ⟨.polynomial 52, [96, 18, 35], ⟨258, true, (32559/100000)⟩⟩, ⟨.polynomial 53, [41, 13, 80], ⟨127, true, (150803/500000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (150803/500000)⟩, ⟨258, true, (32559/100000)⟩, ⟨259, true, (64703/200000)⟩, ⟨246, true, (144297/500000)⟩, ⟨239, true, (17409/50000)⟩, ⟨123, true, (65361/200000)⟩, ⟨235, true, (285237/1000000)⟩, ⟨57, true, (64851/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [14, 96, 22], ⟨279, true, (5809/20000)⟩⟩, ⟨.polynomial 55, [89, 24, 26], ⟨356, true, (330591/1000000)⟩⟩, ⟨.polynomial 56, [90, 20, 33], ⟨359, true, (165799/500000)⟩⟩, ⟨.polynomial 57, [86, 41, 82], ⟨489, true, (86423/250000)⟩⟩, ⟨.polynomial 58, [50, 49], ⟨369, false, (379187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,5, false⟩, [83, 106, 118, 22, 82, 77], ⟨57, false, (534581/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 0,1, false⟩, [84, 107, 119, 23, 82, 77], ⟨17, false, (576159/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [85, 108, 120, 24, 48, 111, 98], ⟨378, true, (1463/15625)⟩⟩]
def state7 : List Endpoint := [⟨378, true, (1463/15625)⟩, ⟨17, false, (576159/1000000)⟩, ⟨57, false, (534581/1000000)⟩, ⟨369, false, (379187/1000000)⟩, ⟨489, true, (86423/250000)⟩, ⟨359, true, (165799/500000)⟩, ⟨356, true, (330591/1000000)⟩, ⟨279, true, (5809/20000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [86, 109, 121, 25, 17, 111], ⟨147, true, (4039/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 7, 121, 52, 118, 44, 91], ⟨169, true, (96077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [84, 98, 17, 26, 51, 78], ⟨78, false, (423281/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [85, 99, 18, 27, 22, 65], ⟨379, false, (176877/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [86, 100, 19, 28, 48, 101], ⟨157, true, (114151/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [87, 101, 20, 29, 124, 47], ⟨578, true, (109787/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 102, 21, 30, 123, 49, 96], ⟨179, true, (6483/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [88, 102, 125, 58, 42, 7, 34], ⟨678, true, (105441/1000000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (105441/1000000)⟩, ⟨179, true, (6483/62500)⟩, ⟨578, true, (109787/1000000)⟩, ⟨157, true, (114151/500000)⟩, ⟨379, false, (176877/500000)⟩, ⟨78, false, (423281/1000000)⟩, ⟨169, true, (96077/1000000)⟩, ⟨147, true, (4039/25000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [89, 103, 126, 59, 122, 55, 96], ⟨689, true, (33147/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [89, 43, 129, 131, 25, 128], ⟨68, true, (77189/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 4,8, false⟩, [90, 44, 130, 132, 88, 69], ⟨468, false, (582943/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [13, 44, 127, 131, 63, 20, 39], ⟨268, true, (146441/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [87, 50, 2, 130, 140, 25, 124], ⟨236, true, (70467/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [85, 108, 63, 0, 121, 111, 54], ⟨469, true, (232651/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [86, 109, 64, 1, 24, 19, 104], ⟨569, true, (163807/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [87, 110, 65, 2, 22, 41, 8], ⟨679, true, (33087/250000)⟩⟩]
def state9 : List Endpoint := [⟨679, true, (33087/250000)⟩, ⟨569, true, (163807/1000000)⟩, ⟨469, true, (232651/1000000)⟩, ⟨236, true, (70467/500000)⟩, ⟨268, true, (146441/1000000)⟩, ⟨468, false, (582943/1000000)⟩, ⟨68, true, (77189/500000)⟩, ⟨689, true, (33147/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨679, true, (33087/250000)⟩, ⟨569, true, (163807/1000000)⟩, ⟨469, true, (232651/1000000)⟩, ⟨236, true, (70467/500000)⟩, ⟨268, true, (146441/1000000)⟩, ⟨468, false, (582943/1000000)⟩, ⟨68, true, (77189/500000)⟩, ⟨689, true, (33147/250000)⟩, ⟨678, true, (105441/1000000)⟩, ⟨578, true, (109787/1000000)⟩, ⟨157, true, (114151/500000)⟩, ⟨379, false, (176877/500000)⟩, ⟨78, false, (423281/1000000)⟩, ⟨169, true, (96077/1000000)⟩, ⟨147, true, (4039/25000)⟩, ⟨17, false, (576159/1000000)⟩, ⟨57, false, (534581/1000000)⟩, ⟨369, false, (379187/1000000)⟩, ⟨489, true, (86423/250000)⟩, ⟨356, true, (330591/1000000)⟩, ⟨127, true, (150803/500000)⟩, ⟨259, true, (64703/200000)⟩, ⟨246, true, (144297/500000)⟩, ⟨239, true, (17409/50000)⟩, ⟨235, true, (285237/1000000)⟩, ⟨57, true, (64851/200000)⟩, ⟨45, true, (388721/1000000)⟩, ⟨39, true, (384289/1000000)⟩, ⟨13, true, (174951/500000)⟩, ⟨24, true, (321727/1000000)⟩, ⟨267, true, (51297/500000)⟩, ⟨379, true, (14763/125000)⟩, ⟨178, true, (49619/500000)⟩, ⟨567, true, (27651/200000)⟩, ⟨78, true, (83781/500000)⟩, ⟨146, true, (193563/1000000)⟩, ⟨369, true, (127387/1000000)⟩, ⟨168, true, (50961/500000)⟩, ⟨149, true, (24569/250000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨139, true, (122001/1000000)⟩, ⟨15, true, (36807/250000)⟩, ⟨138, true, (59681/500000)⟩, ⟨38, true, (243/2500)⟩, ⟨126, true, (26503/250000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨138, false, (140656234711639/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (50939803991/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51568430981/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨349, true, (103472282948319/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (400494846197237/3937562500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (104965960041449/251000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 26, 27, 28, 30, 31, 34, 35, 36, 37, 38, 42, 43, 49, 51, 52, 53, 54, 57, 58, 59, 60, 64, 65, 66, 68, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 102, 103, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128, 131, 132, 133, 136, 137, 138, 139, 140, 141, 142, 143, 144] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [61, 36, 87, 3, 104, 28, 97], ⟨16, true, (124729/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 36, 45, 23, 95, 84, 43], ⟨368, true, (101679/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 16, 22, 94, 96, 85, 44], ⟨378, true, (95797/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [62, 79, 33, 95, 94, 5], ⟨479, true, (170343/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [63, 80, 34, 96, 25, 81, 5], ⟨579, true, (148391/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [63, 7, 92, 27, 98, 93], ⟨126, true, (857/8000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [64, 8, 93, 28, 66, 44], ⟨146, false, (231271/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [59, 2, 38, 87, 90, 85, 25], ⟨478, true, (124209/1000000)⟩⟩]
def state10 : List Endpoint := [⟨478, true, (124209/1000000)⟩, ⟨146, false, (231271/500000)⟩, ⟨126, true, (857/8000)⟩, ⟨579, true, (148391/1000000)⟩, ⟨479, true, (170343/1000000)⟩, ⟨378, true, (95797/1000000)⟩, ⟨368, true, (101679/1000000)⟩, ⟨16, true, (124729/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [13, 16, 0, 84, 37, 111, 53], ⟨27, true, (34001/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [57, 83, 5, 1, 44, 46, 22], ⟨167, true, (2771/25000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [56, 84, 5, 19, 111, 53, 37], ⟨37, true, (225723/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [57, 85, 6, 20, 35, 105, 34], ⟨237, true, (160781/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [58, 86, 7, 21, 93, 54, 52], ⟨137, true, (182359/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [59, 87, 8, 22, 32, 11, 49], ⟨367, true, (137289/1000000)⟩⟩, ⟨.polynomial 0, [110, 0], ⟨35, true, (737139/1000000)⟩⟩, ⟨.polynomial 59, [111, 23], ⟨58, true, (705291/1000000)⟩⟩]
def state11 : List Endpoint := [⟨58, true, (705291/1000000)⟩, ⟨35, true, (737139/1000000)⟩, ⟨367, true, (137289/1000000)⟩, ⟨137, true, (182359/1000000)⟩, ⟨237, true, (160781/1000000)⟩, ⟨37, true, (225723/1000000)⟩, ⟨167, true, (2771/25000)⟩, ⟨27, true, (34001/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [92, 6], ⟨124, true, (71069/100000)⟩⟩, ⟨.polynomial 1, [93, 17], ⟨249, true, (366099/500000)⟩⟩, ⟨.polynomial 61, [9, 117, 110], ⟨24, true, (80501/250000)⟩⟩, ⟨.polynomial 62, [119, 18, 54], ⟨14, true, (102823/250000)⟩⟩, ⟨.polynomial 63, [119, 54, 12], ⟨48, true, (384771/1000000)⟩⟩, ⟨.polynomial 64, [20, 117, 11], ⟨17, true, (328569/1000000)⟩⟩, ⟨.polynomial 65, [21, 28, 59], ⟨18, true, (381029/1000000)⟩⟩, ⟨.polynomial 66, [119, 118, 23], ⟨79, true, (79587/250000)⟩⟩]
def state12 : List Endpoint := [⟨79, true, (79587/250000)⟩, ⟨18, true, (381029/1000000)⟩, ⟨17, true, (328569/1000000)⟩, ⟨48, true, (384771/1000000)⟩, ⟨14, true, (102823/250000)⟩, ⟨24, true, (80501/250000)⟩, ⟨249, true, (366099/500000)⟩, ⟨124, true, (71069/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [30, 119, 31], ⟨89, true, (189983/500000)⟩⟩, ⟨.polynomial 68, [13, 114, 105], ⟨235, true, (346781/1000000)⟩⟩, ⟨.polynomial 69, [29, 20, 105], ⟨123, true, (341059/1000000)⟩⟩, ⟨.polynomial 70, [30, 114, 63], ⟨239, true, (361321/1000000)⟩⟩, ⟨.polynomial 71, [118, 115, 29], ⟨259, true, (349807/1000000)⟩⟩, ⟨.polynomial 72, [59, 116, 29], ⟨279, true, (163971/500000)⟩⟩, ⟨.polynomial 73, [34, 117, 37], ⟨289, true, (372029/1000000)⟩⟩, ⟨.polynomial 74, [115, 17, 107], ⟨346, true, (323289/1000000)⟩⟩]
def state13 : List Endpoint := [⟨346, true, (323289/1000000)⟩, ⟨289, true, (372029/1000000)⟩, ⟨279, true, (163971/500000)⟩, ⟨259, true, (349807/1000000)⟩, ⟨239, true, (361321/1000000)⟩, ⟨123, true, (341059/1000000)⟩, ⟨235, true, (346781/1000000)⟩, ⟨89, true, (189983/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨346, true, (323289/1000000)⟩, ⟨289, true, (372029/1000000)⟩, ⟨279, true, (163971/500000)⟩, ⟨259, true, (349807/1000000)⟩, ⟨239, true, (361321/1000000)⟩, ⟨123, true, (341059/1000000)⟩, ⟨235, true, (346781/1000000)⟩, ⟨89, true, (189983/500000)⟩, ⟨79, true, (79587/250000)⟩, ⟨18, true, (381029/1000000)⟩, ⟨17, true, (328569/1000000)⟩, ⟨48, true, (384771/1000000)⟩, ⟨14, true, (102823/250000)⟩, ⟨24, true, (80501/250000)⟩, ⟨249, true, (366099/500000)⟩, ⟨124, true, (71069/100000)⟩, ⟨58, true, (705291/1000000)⟩, ⟨35, true, (737139/1000000)⟩, ⟨367, true, (137289/1000000)⟩, ⟨137, true, (182359/1000000)⟩, ⟨237, true, (160781/1000000)⟩, ⟨37, true, (225723/1000000)⟩, ⟨167, true, (2771/25000)⟩, ⟨478, true, (124209/1000000)⟩, ⟨146, false, (231271/500000)⟩, ⟨579, true, (148391/1000000)⟩, ⟨378, true, (95797/1000000)⟩, ⟨16, true, (124729/1000000)⟩, ⟨679, true, (33087/250000)⟩, ⟨469, true, (232651/1000000)⟩, ⟨268, true, (146441/1000000)⟩, ⟨678, true, (105441/1000000)⟩, ⟨578, true, (109787/1000000)⟩, ⟨157, true, (114151/500000)⟩, ⟨379, false, (176877/500000)⟩, ⟨78, false, (423281/1000000)⟩, ⟨169, true, (96077/1000000)⟩, ⟨17, false, (576159/1000000)⟩, ⟨57, false, (534581/1000000)⟩, ⟨369, false, (379187/1000000)⟩, ⟨246, true, (144297/500000)⟩, ⟨57, true, (64851/200000)⟩, ⟨45, true, (388721/1000000)⟩, ⟨178, true, (49619/500000)⟩, ⟨567, true, (27651/200000)⟩, ⟨149, true, (24569/250000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨15, true, (36807/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨138, false, (140656234711639/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (50939803991/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51568430981/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨349, true, (103472282948319/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (400494846197237/3937562500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (104965960041449/251000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 29, 31, 32, 34, 36, 40, 41, 42, 43, 44, 45, 47, 48, 49, 54, 57, 58, 64, 65, 70, 71, 73, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 124, 126, 128, 129, 130, 131, 132, 134, 136, 137, 138] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [83, 18, 44], ⟨356, true, (11517/31250)⟩⟩, ⟨.polynomial 76, [80, 24, 32], ⟨468, true, (6453/20000)⟩⟩, ⟨.polynomial 77, [35, 34, 45], ⟨158, true, (437327/1000000)⟩⟩, ⟨.polynomial 78, [35, 28, 80], ⟨589, true, (175589/500000)⟩⟩, ⟨.polynomial 5, [107, 20, 106, 52, 78], ⟨28, true, (52887/500000)⟩⟩, ⟨.polynomial 6, [105, 102, 22, 104, 77], ⟨36, true, (170259/1000000)⟩⟩, ⟨.polynomial 79, [105, 22, 17, 103, 78], ⟨68, true, (160641/1000000)⟩⟩, ⟨.polynomial 80, [20, 97, 108, 21, 70], ⟨29, true, (23011/200000)⟩⟩]
def state14 : List Endpoint := [⟨29, true, (23011/200000)⟩, ⟨68, true, (160641/1000000)⟩, ⟨36, true, (170259/1000000)⟩, ⟨28, true, (52887/500000)⟩, ⟨589, true, (175589/500000)⟩, ⟨158, true, (437327/1000000)⟩, ⟨468, true, (6453/20000)⟩, ⟨356, true, (11517/31250)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 7, [23, 97, 48, 98, 69], ⟨126, true, (3403/31250)⟩⟩, ⟨.polynomial 8, [112, 55, 26, 103, 75], ⟨38, true, (103111/1000000)⟩⟩, ⟨.polynomial 9, [27, 96, 0, 98, 85], ⟨358, true, (99189/1000000)⟩⟩, ⟨.polynomial 10, [16, 97, 105, 98, 65], ⟨234, true, (75439/500000)⟩⟩, ⟨.polynomial 10, [17, 98, 106, 99, 79], ⟨138, true, (128107/1000000)⟩⟩, ⟨.polynomial 11, [107, 98, 17, 99, 80], ⟨389, true, (109003/1000000)⟩⟩, ⟨.polynomial 12, [107, 43, 28, 93, 76], ⟨479, true, (44341/250000)⟩⟩, ⟨.polynomial 13, [56, 4, 31, 98, 89], ⟨578, true, (111529/1000000)⟩⟩]
def state15 : List Endpoint := [⟨578, true, (111529/1000000)⟩, ⟨479, true, (44341/250000)⟩, ⟨389, true, (109003/1000000)⟩, ⟨138, true, (128107/1000000)⟩, ⟨234, true, (75439/500000)⟩, ⟨358, true, (99189/1000000)⟩, ⟨38, true, (103111/1000000)⟩, ⟨126, true, (3403/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 81, [63, 12, 32, 94, 66], ⟨59, true, (71927/500000)⟩⟩, ⟨.polynomial 82, [26, 95, 113, 14, 86], ⟨189, true, (23063/200000)⟩⟩, ⟨.polynomial 16, [105, 54, 100, 63, 42], ⟨139, true, (68879/500000)⟩⟩, ⟨.polynomial 83, [60, 96, 27, 3, 54], ⟨579, true, (155123/1000000)⟩⟩, ⟨.polynomial 17, [10, 101, 36, 106, 90], ⟨358, true, (24961/250000)⟩⟩, ⟨.polynomial 18, [35, 99, 111, 101, 80], ⟨149, true, (51497/500000)⟩⟩, ⟨.polynomial 19, [27, 121, 104, 35, 13, 122, 93], ⟨236, true, (142371/1000000)⟩⟩, ⟨.polynomial 84, [49, 6, 100, 40, 9, 64, 91], ⟨379, true, (134261/1000000)⟩⟩]
def state16 : List Endpoint := [⟨379, true, (134261/1000000)⟩, ⟨236, true, (142371/1000000)⟩, ⟨149, true, (51497/500000)⟩, ⟨358, true, (24961/250000)⟩, ⟨579, true, (155123/1000000)⟩, ⟨139, true, (68879/500000)⟩, ⟨189, true, (23063/200000)⟩, ⟨59, true, (71927/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 23, [106, 38, 60, 12, 5, 64, 87], ⟨369, true, (69793/500000)⟩⟩, ⟨.polynomial 25, [112, 114, 107, 39, 25, 115, 89], ⟨146, true, (204263/1000000)⟩⟩, ⟨.polynomial 85, [110, 115, 108, 29, 25, 116, 90], ⟨156, true, (16399/100000)⟩⟩, ⟨.polynomial 26, [104, 44, 34, 110, 35, 6, 82], ⟨78, true, (180183/1000000)⟩⟩, ⟨.polynomial 27, [70, 110, 125, 115, 127, 112, 101], ⟨456, true, (215833/1000000)⟩⟩, ⟨.polynomial 28, [126, 48, 124, 113, 70, 111, 102], ⟨567, true, (152397/1000000)⟩⟩, ⟨.polynomial 86, [70, 11, 119, 117, 44, 112, 95], ⟨469, true, (243461/1000000)⟩⟩, ⟨.polynomial 87, [109, 25, 127, 30, 14, 113, 70], ⟨15, true, (167429/1000000)⟩⟩]
def state17 : List Endpoint := [⟨15, true, (167429/1000000)⟩, ⟨469, true, (243461/1000000)⟩, ⟨567, true, (152397/1000000)⟩, ⟨456, true, (215833/1000000)⟩, ⟨78, true, (180183/1000000)⟩, ⟨156, true, (16399/100000)⟩, ⟨146, true, (204263/1000000)⟩, ⟨369, true, (69793/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 88, [74, 58, 113, 53, 43, 115, 100], ⟨347, true, (107261/1000000)⟩⟩, ⟨.polynomial 89, [12, 60, 49, 115, 23, 6, 107], ⟨168, true, (54167/500000)⟩⟩, ⟨.polynomial 32, [12, 64, 124, 32, 48, 0, 97], ⟨689, true, (36287/250000)⟩⟩, ⟨.polynomial 90, [48, 71, 47, 124, 136, 4, 98], ⟨69, true, (1637/15625)⟩⟩, ⟨.polynomial 33, [24, 113, 50, 62, 40, 59, 92], ⟨278, true, (159609/1000000)⟩⟩, ⟨.polynomial 91, [52, 114, 15, 0, 127, 60, 98], ⟨178, true, (3393/31250)⟩⟩, ⟨.polynomial 92, [26, 115, 124, 40, 132, 23, 72], ⟨248, true, (172507/1000000)⟩⟩, ⟨.polynomial 36, [52, 116, 132, 46, 137, 40, 90], ⟨27, true, (146557/1000000)⟩⟩]
def state18 : List Endpoint := [⟨27, true, (146557/1000000)⟩, ⟨248, true, (172507/1000000)⟩, ⟨178, true, (3393/31250)⟩, ⟨278, true, (159609/1000000)⟩, ⟨69, true, (1637/15625)⟩, ⟨689, true, (36287/250000)⟩, ⟨168, true, (54167/500000)⟩, ⟨347, true, (107261/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨27, true, (146557/1000000)⟩, ⟨248, true, (172507/1000000)⟩, ⟨178, true, (3393/31250)⟩, ⟨278, true, (159609/1000000)⟩, ⟨69, true, (1637/15625)⟩, ⟨689, true, (36287/250000)⟩, ⟨168, true, (54167/500000)⟩, ⟨347, true, (107261/1000000)⟩, ⟨15, true, (167429/1000000)⟩, ⟨567, true, (152397/1000000)⟩, ⟨456, true, (215833/1000000)⟩, ⟨78, true, (180183/1000000)⟩, ⟨146, true, (204263/1000000)⟩, ⟨369, true, (69793/500000)⟩, ⟨379, true, (134261/1000000)⟩, ⟨236, true, (142371/1000000)⟩, ⟨149, true, (51497/500000)⟩, ⟨358, true, (24961/250000)⟩, ⟨579, true, (155123/1000000)⟩, ⟨139, true, (68879/500000)⟩, ⟨189, true, (23063/200000)⟩, ⟨59, true, (71927/500000)⟩, ⟨578, true, (111529/1000000)⟩, ⟨479, true, (44341/250000)⟩, ⟨389, true, (109003/1000000)⟩, ⟨138, true, (128107/1000000)⟩, ⟨38, true, (103111/1000000)⟩, ⟨126, true, (3403/31250)⟩, ⟨29, true, (23011/200000)⟩, ⟨68, true, (160641/1000000)⟩, ⟨36, true, (170259/1000000)⟩, ⟨28, true, (52887/500000)⟩, ⟨289, true, (372029/1000000)⟩, ⟨259, true, (349807/1000000)⟩, ⟨235, true, (346781/1000000)⟩, ⟨17, true, (328569/1000000)⟩, ⟨249, true, (366099/500000)⟩, ⟨124, true, (71069/100000)⟩, ⟨58, true, (705291/1000000)⟩, ⟨35, true, (737139/1000000)⟩, ⟨367, true, (137289/1000000)⟩, ⟨237, true, (160781/1000000)⟩, ⟨37, true, (225723/1000000)⟩, ⟨167, true, (2771/25000)⟩, ⟨478, true, (124209/1000000)⟩, ⟨378, true, (95797/1000000)⟩, ⟨16, true, (124729/1000000)⟩, ⟨679, true, (33087/250000)⟩, ⟨17, false, (576159/1000000)⟩, ⟨57, false, (534581/1000000)⟩, ⟨246, true, (144297/500000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (50939803991/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51568430981/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (400494846197237/3937562500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 41, 43, 46, 50, 54, 55, 56, 57, 58, 60, 61, 62, 63, 66, 67, 68, 77, 78, 80, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 142, 143] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 39, [50, 76, 78, 32, 91, 5, 53], ⟨267, true, (21991/200000)⟩⟩, ⟨.polynomial 40, [1, 97, 92], ⟨24, true, (332557/1000000)⟩⟩, ⟨.polynomial 93, [44, 98, 9], ⟨34, true, (6656/15625)⟩⟩, ⟨.polynomial 42, [33, 7, 16], ⟨39, true, (414613/1000000)⟩⟩, ⟨.polynomial 43, [101, 99, 14], ⟨45, true, (401833/1000000)⟩⟩, ⟨.polynomial 44, [102, 51, 17], ⟨14, true, (52749/125000)⟩⟩, ⟨.polynomial 45, [102, 17, 50], ⟨48, true, (24837/62500)⟩⟩, ⟨.polynomial 46, [102, 100, 16], ⟨57, true, (338397/1000000)⟩⟩]
def state19 : List Endpoint := [⟨57, true, (338397/1000000)⟩, ⟨48, true, (24837/62500)⟩, ⟨14, true, (52749/125000)⟩, ⟨45, true, (401833/1000000)⟩, ⟨39, true, (414613/1000000)⟩, ⟨34, true, (6656/15625)⟩, ⟨24, true, (332557/1000000)⟩, ⟨267, true, (21991/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 94, [37, 12, 13], ⟨89, true, (410557/1000000)⟩⟩, ⟨.polynomial 49, [24, 96, 22], ⟨239, true, (374957/1000000)⟩⟩, ⟨.polynomial 50, [101, 9, 88], ⟨246, true, (59191/200000)⟩⟩, ⟨.polynomial 52, [100, 14, 33], ⟨258, true, (182069/500000)⟩⟩, ⟨.polynomial 53, [39, 11, 55], ⟨127, true, (329691/1000000)⟩⟩, ⟨.polynomial 54, [12, 100, 60], ⟨279, true, (335303/1000000)⟩⟩, ⟨.polynomial 95, [21, 28, 37], ⟨349, true, (209443/500000)⟩⟩, ⟨.polynomial 55, [97, 55, 24], ⟨356, true, (191343/500000)⟩⟩]
def state20 : List Endpoint := [⟨356, true, (191343/500000)⟩, ⟨349, true, (209443/500000)⟩, ⟨279, true, (335303/1000000)⟩, ⟨127, true, (329691/1000000)⟩, ⟨258, true, (182069/500000)⟩, ⟨246, true, (59191/200000)⟩, ⟨239, true, (374957/1000000)⟩, ⟨89, true, (410557/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 56, [98, 30, 34], ⟨359, true, (23899/62500)⟩⟩, ⟨.polynomial 57, [61, 40, 93], ⟨489, true, (394573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [93, 109, 114, 18, 46, 80], ⟨279, false, (595373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [94, 110, 115, 19, 13, 56], ⟨147, true, (170457/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [93, 4, 115, 50, 114, 39, 97], ⟨169, true, (97749/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [94, 103, 13, 63, 94], ⟨37, false, (222549/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [95, 104, 14, 64, 48, 90], ⟨78, false, (50661/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [96, 105, 15, 65, 19, 79], ⟨379, false, (338387/1000000)⟩⟩]
def state21 : List Endpoint := [⟨379, false, (338387/1000000)⟩, ⟨78, false, (50661/125000)⟩, ⟨37, false, (222549/500000)⟩, ⟨169, true, (97749/1000000)⟩, ⟨147, true, (170457/1000000)⟩, ⟨279, false, (595373/1000000)⟩, ⟨489, true, (394573/1000000)⟩, ⟨359, true, (23899/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [97, 106, 16, 66, 32, 107], ⟨157, true, (239721/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [98, 107, 17, 67, 63, 42], ⟨578, true, (56691/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [99, 108, 18, 68, 47, 9], ⟨579, true, (81447/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [100, 109, 19, 69, 121, 46, 104], ⟨179, true, (2757/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [100, 109, 74, 58, 39, 73, 30], ⟨678, true, (13873/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [101, 110, 75, 59, 20, 53, 49], ⟨689, true, (153123/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [101, 40, 125, 127, 27, 69], ⟨36, true, (10713/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [102, 41, 126, 128, 24, 69], ⟨68, true, (162501/1000000)⟩⟩]
def state22 : List Endpoint := [⟨68, true, (162501/1000000)⟩, ⟨36, true, (10713/62500)⟩, ⟨689, true, (153123/1000000)⟩, ⟨678, true, (13873/125000)⟩, ⟨179, true, (2757/25000)⟩, ⟨579, true, (81447/500000)⟩, ⟨578, true, (56691/500000)⟩, ⟨157, true, (239721/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [81, 41, 125, 127, 132, 66, 73], ⟨236, true, (148941/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,8, false⟩, [82, 42, 126, 128, 64, 21, 36], ⟨268, true, (80043/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [100, 115, 61, 1, 70, 19, 50], ⟨469, true, (243777/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [101, 116, 62, 2, 68, 18, 112], ⟨569, true, (88467/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [102, 117, 63, 3, 22, 50, 8], ⟨679, true, (29189/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [101, 49, 64, 26, 129, 121, 62], ⟨368, true, (52427/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [102, 18, 25, 129, 130, 122, 63], ⟨378, true, (3869/40000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [102, 117, 38, 130, 75, 4], ⟨479, true, (17941/100000)⟩⟩]
def state23 : List Endpoint := [⟨479, true, (17941/100000)⟩, ⟨378, true, (3869/40000)⟩, ⟨368, true, (52427/500000)⟩, ⟨679, true, (29189/200000)⟩, ⟨569, true, (88467/500000)⟩, ⟨469, true, (243777/1000000)⟩, ⟨268, true, (80043/500000)⟩, ⟨236, true, (148941/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨479, true, (17941/100000)⟩, ⟨378, true, (3869/40000)⟩, ⟨368, true, (52427/500000)⟩, ⟨679, true, (29189/200000)⟩, ⟨569, true, (88467/500000)⟩, ⟨469, true, (243777/1000000)⟩, ⟨268, true, (80043/500000)⟩, ⟨236, true, (148941/1000000)⟩, ⟨68, true, (162501/1000000)⟩, ⟨36, true, (10713/62500)⟩, ⟨689, true, (153123/1000000)⟩, ⟨678, true, (13873/125000)⟩, ⟨579, true, (81447/500000)⟩, ⟨578, true, (56691/500000)⟩, ⟨157, true, (239721/1000000)⟩, ⟨379, false, (338387/1000000)⟩, ⟨78, false, (50661/125000)⟩, ⟨37, false, (222549/500000)⟩, ⟨169, true, (97749/1000000)⟩, ⟨279, false, (595373/1000000)⟩, ⟨489, true, (394573/1000000)⟩, ⟨356, true, (191343/500000)⟩, ⟨349, true, (209443/500000)⟩, ⟨246, true, (59191/200000)⟩, ⟨239, true, (374957/1000000)⟩, ⟨57, true, (338397/1000000)⟩, ⟨45, true, (401833/1000000)⟩, ⟨39, true, (414613/1000000)⟩, ⟨24, true, (332557/1000000)⟩, ⟨267, true, (21991/200000)⟩, ⟨248, true, (172507/1000000)⟩, ⟨178, true, (3393/31250)⟩, ⟨69, true, (1637/15625)⟩, ⟨168, true, (54167/500000)⟩, ⟨347, true, (107261/1000000)⟩, ⟨15, true, (167429/1000000)⟩, ⟨567, true, (152397/1000000)⟩, ⟨78, true, (180183/1000000)⟩, ⟨146, true, (204263/1000000)⟩, ⟨369, true, (69793/500000)⟩, ⟨379, true, (134261/1000000)⟩, ⟨149, true, (51497/500000)⟩, ⟨358, true, (24961/250000)⟩, ⟨139, true, (68879/500000)⟩, ⟨138, true, (128107/1000000)⟩, ⟨38, true, (103111/1000000)⟩, ⟨235, true, (346781/1000000)⟩, ⟨17, true, (328569/1000000)⟩, ⟨124, true, (71069/100000)⟩, ⟨35, true, (737139/1000000)⟩, ⟨17, false, (576159/1000000)⟩, ⟨57, false, (534581/1000000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (50939803991/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51568430981/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (400494846197237/3937562500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 29, 30, 32, 35, 36, 38, 39, 41, 42, 44, 46, 47, 48, 49, 51, 52, 53, 54, 56, 57, 59, 65, 66, 74, 75, 77, 79, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [63, 5, 88, 23, 48, 89], ⟨126, true, (109751/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [64, 6, 89, 24, 67, 23], ⟨369, false, (74879/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [65, 7, 90, 25, 67, 43], ⟨146, false, (452763/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [22, 6, 91, 32, 102, 50, 98], ⟨16, true, (32449/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [61, 16, 44, 87, 89, 85, 24], ⟨478, true, (65123/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [59, 82, 5, 0, 43, 38, 23], ⟨167, true, (11507/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [58, 83, 18, 19, 55, 51, 33], ⟨37, true, (6059/25000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,3, false⟩, [59, 84, 19, 20, 53, 100, 31], ⟨237, true, (175073/1000000)⟩⟩]
def state24 : List Endpoint := [⟨237, true, (175073/1000000)⟩, ⟨37, true, (6059/25000)⟩, ⟨167, true, (11507/100000)⟩, ⟨478, true, (65123/500000)⟩, ⟨16, true, (32449/250000)⟩, ⟨146, false, (452763/1000000)⟩, ⟨369, false, (74879/200000)⟩, ⟨126, true, (109751/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [60, 85, 20, 21, 92, 52, 51], ⟨137, true, (191091/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [61, 86, 21, 22, 30, 11, 48], ⟨367, true, (148831/1000000)⟩⟩, ⟨.polynomial 0, [104, 0], ⟨35, true, (748681/1000000)⟩⟩, ⟨.polynomial 59, [105, 22], ⟨58, true, (355417/500000)⟩⟩, ⟨.polynomial 60, [91, 6], ⟨124, true, (17873/25000)⟩⟩, ⟨.polynomial 1, [92, 16], ⟨249, true, (149159/200000)⟩⟩, ⟨.polynomial 96, [7, 111, 48], ⟨34, true, (442621/1000000)⟩⟩, ⟨.polynomial 97, [24, 11, 97], ⟨13, true, (98551/250000)⟩⟩]
def state25 : List Endpoint := [⟨13, true, (98551/250000)⟩, ⟨34, true, (442621/1000000)⟩, ⟨249, true, (149159/200000)⟩, ⟨124, true, (17873/25000)⟩, ⟨58, true, (355417/500000)⟩, ⟨35, true, (748681/1000000)⟩, ⟨367, true, (148831/1000000)⟩, ⟨137, true, (191091/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 62, [114, 12, 54], ⟨14, true, (427059/1000000)⟩⟩, ⟨.polynomial 63, [114, 54, 12], ⟨48, true, (403429/1000000)⟩⟩, ⟨.polynomial 64, [14, 112, 12], ⟨17, true, (168933/500000)⟩⟩, ⟨.polynomial 65, [15, 27, 52], ⟨18, true, (400631/1000000)⟩⟩, ⟨.polynomial 66, [114, 52, 23], ⟨79, true, (343713/1000000)⟩⟩, ⟨.polynomial 67, [29, 53, 31], ⟨89, true, (52549/125000)⟩⟩, ⟨.polynomial 68, [14, 112, 105], ⟨235, true, (361073/1000000)⟩⟩, ⟨.polynomial 69, [30, 22, 105], ⟨123, true, (87923/250000)⟩⟩]
def state26 : List Endpoint := [⟨123, true, (87923/250000)⟩, ⟨235, true, (361073/1000000)⟩, ⟨89, true, (52549/125000)⟩, ⟨79, true, (343713/1000000)⟩, ⟨18, true, (400631/1000000)⟩, ⟨17, true, (168933/500000)⟩, ⟨48, true, (403429/1000000)⟩, ⟨14, true, (427059/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 70, [31, 112, 63], ⟨239, true, (381527/1000000)⟩⟩, ⟨.polynomial 71, [116, 113, 29], ⟨259, true, (181467/500000)⟩⟩, ⟨.polynomial 72, [55, 114, 29], ⟨279, true, (3489/10000)⟩⟩, ⟨.polynomial 73, [33, 115, 37], ⟨289, true, (406209/1000000)⟩⟩, ⟨.polynomial 74, [62, 18, 107], ⟨346, true, (87273/250000)⟩⟩, ⟨.polynomial 75, [112, 19, 65], ⟨356, true, (98557/250000)⟩⟩, ⟨.polynomial 77, [44, 43, 61], ⟨158, true, (461679/1000000)⟩⟩, ⟨.polynomial 78, [44, 43, 108], ⟨589, true, (92319/250000)⟩⟩]
def state27 : List Endpoint := [⟨589, true, (92319/250000)⟩, ⟨158, true, (461679/1000000)⟩, ⟨356, true, (98557/250000)⟩, ⟨346, true, (87273/250000)⟩, ⟨289, true, (406209/1000000)⟩, ⟨279, true, (3489/10000)⟩, ⟨259, true, (181467/500000)⟩, ⟨239, true, (381527/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨589, true, (92319/250000)⟩, ⟨158, true, (461679/1000000)⟩, ⟨356, true, (98557/250000)⟩, ⟨346, true, (87273/250000)⟩, ⟨289, true, (406209/1000000)⟩, ⟨279, true, (3489/10000)⟩, ⟨259, true, (181467/500000)⟩, ⟨239, true, (381527/1000000)⟩, ⟨123, true, (87923/250000)⟩, ⟨235, true, (361073/1000000)⟩, ⟨89, true, (52549/125000)⟩, ⟨79, true, (343713/1000000)⟩, ⟨18, true, (400631/1000000)⟩, ⟨17, true, (168933/500000)⟩, ⟨48, true, (403429/1000000)⟩, ⟨14, true, (427059/1000000)⟩, ⟨13, true, (98551/250000)⟩, ⟨34, true, (442621/1000000)⟩, ⟨249, true, (149159/200000)⟩, ⟨124, true, (17873/25000)⟩, ⟨58, true, (355417/500000)⟩, ⟨35, true, (748681/1000000)⟩, ⟨367, true, (148831/1000000)⟩, ⟨137, true, (191091/1000000)⟩, ⟨237, true, (175073/1000000)⟩, ⟨37, true, (6059/25000)⟩, ⟨167, true, (11507/100000)⟩, ⟨478, true, (65123/500000)⟩, ⟨16, true, (32449/250000)⟩, ⟨146, false, (452763/1000000)⟩, ⟨369, false, (74879/200000)⟩, ⟨378, true, (3869/40000)⟩, ⟨368, true, (52427/500000)⟩, ⟨679, true, (29189/200000)⟩, ⟨469, true, (243777/1000000)⟩, ⟨268, true, (80043/500000)⟩, ⟨379, false, (338387/1000000)⟩, ⟨78, false, (50661/125000)⟩, ⟨37, false, (222549/500000)⟩, ⟨169, true, (97749/1000000)⟩, ⟨246, true, (59191/200000)⟩, ⟨57, true, (338397/1000000)⟩, ⟨45, true, (401833/1000000)⟩, ⟨24, true, (332557/1000000)⟩, ⟨248, true, (172507/1000000)⟩, ⟨15, true, (167429/1000000)⟩, ⟨149, true, (51497/500000)⟩, ⟨358, true, (24961/250000)⟩, ⟨38, true, (103111/1000000)⟩, ⟨17, false, (576159/1000000)⟩, ⟨57, false, (534581/1000000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (50939803991/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (51568430981/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (400494846197237/3937562500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 37, 38, 47, 48, 49, 50, 55, 57, 58, 60, 62, 67, 73, 74, 77, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 5, [98, 20, 97, 48, 73], ⟨28, true, (27061/250000)⟩⟩, ⟨.polynomial 6, [18, 94, 22, 96, 72], ⟨36, true, (175561/1000000)⟩⟩, ⟨.polynomial 79, [97, 22, 16, 95, 73], ⟨68, true, (164207/1000000)⟩⟩, ⟨.polynomial 80, [46, 91, 99, 21, 67], ⟨29, true, (117723/1000000)⟩⟩, ⟨.polynomial 98, [12, 48, 94, 23, 63], ⟨234, true, (155347/1000000)⟩⟩, ⟨.polynomial 7, [24, 92, 45, 93, 67], ⟨126, true, (110199/1000000)⟩⟩, ⟨.polynomial 8, [104, 53, 27, 96, 73], ⟨38, true, (104799/1000000)⟩⟩, ⟨.polynomial 9, [28, 91, 0, 93, 81], ⟨358, true, (100753/1000000)⟩⟩]
def state28 : List Endpoint := [⟨358, true, (100753/1000000)⟩, ⟨38, true, (104799/1000000)⟩, ⟨126, true, (110199/1000000)⟩, ⟨234, true, (155347/1000000)⟩, ⟨29, true, (117723/1000000)⟩, ⟨68, true, (164207/1000000)⟩, ⟨36, true, (175561/1000000)⟩, ⟨28, true, (27061/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 99, [24, 39, 1, 31, 46], ⟨138, true, (130657/1000000)⟩⟩, ⟨.polynomial 12, [98, 43, 27, 87, 72], ⟨479, true, (181909/1000000)⟩⟩, ⟨.polynomial 100, [31, 90, 52, 2, 78], ⟨345, true, (125629/1000000)⟩⟩, ⟨.polynomial 13, [52, 3, 31, 93, 84], ⟨578, true, (114321/1000000)⟩⟩, ⟨.polynomial 81, [57, 12, 32, 89, 64], ⟨59, true, (156903/1000000)⟩⟩, ⟨.polynomial 82, [25, 90, 105, 14, 82], ⟨189, true, (121509/1000000)⟩⟩, ⟨.polynomial 16, [99, 53, 95, 60, 43], ⟨139, true, (719/5000)⟩⟩, ⟨.polynomial 83, [56, 91, 26, 3, 52], ⟨579, true, (174603/1000000)⟩⟩]
def state29 : List Endpoint := [⟨579, true, (174603/1000000)⟩, ⟨139, true, (719/5000)⟩, ⟨189, true, (121509/1000000)⟩, ⟨59, true, (156903/1000000)⟩, ⟨578, true, (114321/1000000)⟩, ⟨345, true, (125629/1000000)⟩, ⟨479, true, (181909/1000000)⟩, ⟨138, true, (130657/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 101, [9, 92, 26, 47, 53], ⟨389, true, (124377/1000000)⟩⟩, ⟨.polynomial 18, [35, 94, 105, 96, 77], ⟨149, true, (104673/1000000)⟩⟩, ⟨.polynomial 21, [99, 38, 50, 63, 9, 111, 91], ⟨168, true, (21863/200000)⟩⟩, ⟨.polynomial 84, [50, 6, 95, 40, 2, 60, 87], ⟨379, true, (36193/250000)⟩⟩, ⟨.polynomial 23, [101, 38, 59, 15, 5, 60, 84], ⟨369, true, (36253/250000)⟩⟩, ⟨.polynomial 102, [2, 39, 7, 61, 60, 65, 85], ⟨689, true, (153281/1000000)⟩⟩, ⟨.polynomial 25, [107, 109, 103, 40, 25, 110, 87], ⟨146, true, (52357/250000)⟩⟩, ⟨.polynomial 85, [106, 110, 104, 29, 25, 111, 88], ⟨156, true, (4227/25000)⟩⟩]
def state30 : List Endpoint := [⟨156, true, (4227/25000)⟩, ⟨146, true, (52357/250000)⟩, ⟨689, true, (153281/1000000)⟩, ⟨369, true, (36253/250000)⟩, ⟨379, true, (36193/250000)⟩, ⟨168, true, (21863/200000)⟩, ⟨149, true, (104673/1000000)⟩, ⟨389, true, (124377/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 26, [100, 45, 34, 106, 35, 16, 80], ⟨78, true, (9519/50000)⟩⟩, ⟨.polynomial 27, [67, 106, 118, 110, 120, 108, 97], ⟨456, true, (217681/1000000)⟩⟩, ⟨.polynomial 28, [119, 49, 117, 109, 67, 107, 98], ⟨567, true, (7781/50000)⟩⟩, ⟨.polynomial 86, [67, 12, 114, 112, 45, 108, 93], ⟨469, true, (249623/1000000)⟩⟩, ⟨.polynomial 87, [105, 26, 120, 30, 15, 109, 58], ⟨15, true, (18051/100000)⟩⟩, ⟨.polynomial 88, [71, 60, 109, 54, 43, 111, 97], ⟨347, true, (22573/200000)⟩⟩, ⟨.polynomial 89, [22, 58, 50, 111, 23, 6, 103], ⟨168, true, (110559/1000000)⟩⟩, ⟨.polynomial 90, [74, 70, 46, 118, 127, 3, 95], ⟨69, true, (54443/500000)⟩⟩]
def state31 : List Endpoint := [⟨69, true, (54443/500000)⟩, ⟨168, true, (110559/1000000)⟩, ⟨347, true, (22573/200000)⟩, ⟨15, true, (18051/100000)⟩, ⟨469, true, (249623/1000000)⟩, ⟨567, true, (7781/50000)⟩, ⟨456, true, (217681/1000000)⟩, ⟨78, true, (9519/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨69, true, (54443/500000)⟩, ⟨168, true, (110559/1000000)⟩, ⟨347, true, (22573/200000)⟩, ⟨15, true, (18051/100000)⟩, ⟨567, true, (7781/50000)⟩, ⟨456, true, (217681/1000000)⟩, ⟨78, true, (9519/50000)⟩, ⟨146, true, (52357/250000)⟩, ⟨689, true, (153281/1000000)⟩, ⟨369, true, (36253/250000)⟩, ⟨379, true, (36193/250000)⟩, ⟨149, true, (104673/1000000)⟩, ⟨389, true, (124377/1000000)⟩, ⟨579, true, (174603/1000000)⟩, ⟨139, true, (719/5000)⟩, ⟨189, true, (121509/1000000)⟩, ⟨59, true, (156903/1000000)⟩, ⟨345, true, (125629/1000000)⟩, ⟨479, true, (181909/1000000)⟩, ⟨138, true, (130657/1000000)⟩, ⟨358, true, (100753/1000000)⟩, ⟨38, true, (104799/1000000)⟩, ⟨126, true, (110199/1000000)⟩, ⟨234, true, (155347/1000000)⟩, ⟨29, true, (117723/1000000)⟩, ⟨68, true, (164207/1000000)⟩, ⟨36, true, (175561/1000000)⟩, ⟨28, true, (27061/250000)⟩, ⟨289, true, (406209/1000000)⟩, ⟨279, true, (3489/10000)⟩, ⟨239, true, (381527/1000000)⟩, ⟨235, true, (361073/1000000)⟩, ⟨89, true, (52549/125000)⟩, ⟨17, true, (168933/500000)⟩, ⟨249, true, (149159/200000)⟩, ⟨124, true, (17873/25000)⟩, ⟨58, true, (355417/500000)⟩, ⟨35, true, (748681/1000000)⟩, ⟨367, true, (148831/1000000)⟩, ⟨237, true, (175073/1000000)⟩, ⟨37, true, (6059/25000)⟩, ⟨167, true, (11507/100000)⟩, ⟨478, true, (65123/500000)⟩, ⟨16, true, (32449/250000)⟩, ⟨378, true, (3869/40000)⟩, ⟨679, true, (29189/200000)⟩, ⟨268, true, (80043/500000)⟩, ⟨379, false, (338387/1000000)⟩, ⟨246, true, (59191/200000)⟩, ⟨24, true, (332557/1000000)⟩, ⟨17, false, (576159/1000000)⟩, ⟨57, false, (534581/1000000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (50939803991/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (400494846197237/3937562500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 36, 37, 39, 41, 42, 45, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 63, 65, 67, 68, 72, 75, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 33, [23, 76, 34, 44, 30, 42, 58], ⟨278, true, (168543/1000000)⟩⟩, ⟨.polynomial 91, [36, 77, 12, 0, 88, 43, 63], ⟨178, true, (55549/500000)⟩⟩, ⟨.polynomial 92, [25, 78, 86, 31, 91, 20, 49], ⟨248, true, (94289/500000)⟩⟩, ⟨.polynomial 36, [52, 79, 91, 35, 96, 31, 57], ⟨27, true, (79089/500000)⟩⟩, ⟨.polynomial 39, [52, 80, 82, 32, 92, 12, 58], ⟨267, true, (58367/500000)⟩⟩, ⟨.polynomial 40, [1, 98, 93], ⟨24, true, (172089/500000)⟩⟩, ⟨.polynomial 93, [46, 99, 8], ⟨34, true, (17929/40000)⟩⟩, ⟨.polynomial 42, [33, 7, 16], ⟨39, true, (429459/1000000)⟩⟩]
def state32 : List Endpoint := [⟨39, true, (429459/1000000)⟩, ⟨34, true, (17929/40000)⟩, ⟨24, true, (172089/500000)⟩, ⟨267, true, (58367/500000)⟩, ⟨27, true, (79089/500000)⟩, ⟨248, true, (94289/500000)⟩, ⟨178, true, (55549/500000)⟩, ⟨278, true, (168543/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 43, [102, 100, 13], ⟨45, true, (403681/1000000)⟩⟩, ⟨.polynomial 44, [103, 52, 16], ⟨14, true, (13507/31250)⟩⟩, ⟨.polynomial 45, [103, 16, 52], ⟨48, true, (206813/500000)⟩⟩, ⟨.polynomial 46, [103, 101, 15], ⟨57, true, (17081/50000)⟩⟩, ⟨.polynomial 94, [37, 12, 20], ⟨89, true, (213187/500000)⟩⟩, ⟨.polynomial 50, [101, 8, 91], ⟨246, true, (151367/500000)⟩⟩, ⟨.polynomial 103, [0, 76, 100], ⟨469, false, (480761/1000000)⟩⟩, ⟨.polynomial 53, [37, 10, 56], ⟨127, true, (342003/1000000)⟩⟩]
def state33 : List Endpoint := [⟨127, true, (342003/1000000)⟩, ⟨469, false, (480761/1000000)⟩, ⟨246, true, (151367/500000)⟩, ⟨89, true, (213187/500000)⟩, ⟨57, true, (17081/50000)⟩, ⟨48, true, (206813/500000)⟩, ⟨14, true, (13507/31250)⟩, ⟨45, true, (403681/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 104, [38, 62, 17], ⟨128, true, (95211/250000)⟩⟩, ⟨.polynomial 54, [12, 103, 62], ⟨279, true, (355679/1000000)⟩⟩, ⟨.polynomial 95, [20, 28, 36], ⟨349, true, (219773/500000)⟩⟩, ⟨.polynomial 55, [101, 57, 23], ⟨356, true, (397451/1000000)⟩⟩, ⟨.polynomial 56, [102, 30, 33], ⟨359, true, (3299/8000)⟩⟩, ⟨.polynomial 57, [63, 39, 97], ⟨489, true, (81031/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [97, 110, 115, 18, 46, 84], ⟨279, false, (594971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [98, 111, 116, 19, 13, 58], ⟨147, true, (172633/1000000)⟩⟩]
def state34 : List Endpoint := [⟨147, true, (172633/1000000)⟩, ⟨279, false, (594971/1000000)⟩, ⟨489, true, (81031/200000)⟩, ⟨359, true, (3299/8000)⟩, ⟨356, true, (397451/1000000)⟩, ⟨349, true, (219773/500000)⟩, ⟨279, true, (355679/1000000)⟩, ⟨128, true, (95211/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [97, 4, 116, 50, 115, 38, 101], ⟨169, true, (9839/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [98, 107, 13, 65, 98], ⟨37, false, (707/1600)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [99, 108, 14, 66, 47, 94], ⟨78, false, (100257/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [100, 109, 15, 67, 19, 84], ⟨379, false, (334043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [101, 110, 16, 68, 31, 111], ⟨157, true, (243223/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [102, 111, 17, 69, 65, 49], ⟨578, true, (114691/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [103, 112, 18, 70, 46, 9], ⟨579, true, (88687/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [104, 113, 19, 71, 122, 45, 108], ⟨179, true, (112799/1000000)⟩⟩]
def state35 : List Endpoint := [⟨179, true, (112799/1000000)⟩, ⟨579, true, (88687/500000)⟩, ⟨578, true, (114691/1000000)⟩, ⟨157, true, (243223/1000000)⟩, ⟨379, false, (334043/1000000)⟩, ⟨78, false, (100257/250000)⟩, ⟨37, false, (707/1600)⟩, ⟨169, true, (9839/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [104, 113, 75, 58, 38, 76, 30], ⟨678, true, (22749/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [105, 114, 76, 59, 20, 45, 48], ⟨689, true, (165031/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [105, 39, 126, 128, 27, 71], ⟨36, true, (88193/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [106, 40, 127, 129, 24, 71], ⟨68, true, (16571/100000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [87, 40, 126, 128, 132, 67, 75], ⟨236, true, (76957/500000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,8, false⟩, [87, 78, 127, 80, 64, 20, 36], ⟨268, true, (165829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [104, 119, 60, 1, 72, 19, 49], ⟨469, true, (15683/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [105, 120, 61, 2, 21, 49, 7], ⟨679, true, (76181/500000)⟩⟩]
def state36 : List Endpoint := [⟨679, true, (76181/500000)⟩, ⟨469, true, (15683/62500)⟩, ⟨268, true, (165829/1000000)⟩, ⟨236, true, (76957/500000)⟩, ⟨68, true, (16571/100000)⟩, ⟨36, true, (88193/500000)⟩, ⟨689, true, (165031/1000000)⟩, ⟨678, true, (22749/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨679, true, (76181/500000)⟩, ⟨469, true, (15683/62500)⟩, ⟨268, true, (165829/1000000)⟩, ⟨236, true, (76957/500000)⟩, ⟨68, true, (16571/100000)⟩, ⟨36, true, (88193/500000)⟩, ⟨689, true, (165031/1000000)⟩, ⟨678, true, (22749/200000)⟩, ⟨179, true, (112799/1000000)⟩, ⟨579, true, (88687/500000)⟩, ⟨578, true, (114691/1000000)⟩, ⟨157, true, (243223/1000000)⟩, ⟨379, false, (334043/1000000)⟩, ⟨78, false, (100257/250000)⟩, ⟨37, false, (707/1600)⟩, ⟨169, true, (9839/100000)⟩, ⟨147, true, (172633/1000000)⟩, ⟨279, false, (594971/1000000)⟩, ⟨489, true, (81031/200000)⟩, ⟨356, true, (397451/1000000)⟩, ⟨349, true, (219773/500000)⟩, ⟨127, true, (342003/1000000)⟩, ⟨469, false, (480761/1000000)⟩, ⟨246, true, (151367/500000)⟩, ⟨57, true, (17081/50000)⟩, ⟨45, true, (403681/1000000)⟩, ⟨39, true, (429459/1000000)⟩, ⟨24, true, (172089/500000)⟩, ⟨267, true, (58367/500000)⟩, ⟨248, true, (94289/500000)⟩, ⟨178, true, (55549/500000)⟩, ⟨69, true, (54443/500000)⟩, ⟨168, true, (110559/1000000)⟩, ⟨347, true, (22573/200000)⟩, ⟨15, true, (18051/100000)⟩, ⟨567, true, (7781/50000)⟩, ⟨78, true, (9519/50000)⟩, ⟨146, true, (52357/250000)⟩, ⟨369, true, (36253/250000)⟩, ⟨379, true, (36193/250000)⟩, ⟨149, true, (104673/1000000)⟩, ⟨139, true, (719/5000)⟩, ⟨345, true, (125629/1000000)⟩, ⟨138, true, (130657/1000000)⟩, ⟨358, true, (100753/1000000)⟩, ⟨38, true, (104799/1000000)⟩, ⟨126, true, (110199/1000000)⟩, ⟨17, true, (168933/500000)⟩, ⟨249, true, (149159/200000)⟩, ⟨35, true, (748681/1000000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (400494846197237/3937562500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 25, 26, 28, 31, 32, 34, 35, 37, 38, 40, 41, 42, 43, 44, 46, 47, 49, 50, 51, 54, 57, 59, 60, 61, 62, 73, 74, 77, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 37, 46, 23, 86, 81, 43], ⟨368, true, (53003/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [62, 17, 22, 86, 87, 82, 44], ⟨378, true, (19399/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [62, 77, 30, 87, 50, 3], ⟨479, true, (22903/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [62, 4, 86, 26, 65, 23], ⟨369, false, (366379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [63, 5, 87, 27, 65, 44], ⟨146, false, (444607/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [22, 5, 88, 33, 97, 52, 93], ⟨16, true, (5251/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [61, 15, 45, 85, 87, 83, 24], ⟨478, true, (131553/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [59, 80, 4, 0, 44, 39, 22], ⟨167, true, (116813/1000000)⟩⟩]
def state37 : List Endpoint := [⟨167, true, (116813/1000000)⟩, ⟨478, true, (131553/1000000)⟩, ⟨16, true, (5251/40000)⟩, ⟨146, false, (444607/1000000)⟩, ⟨369, false, (366379/1000000)⟩, ⟨479, true, (22903/125000)⟩, ⟨378, true, (19399/200000)⟩, ⟨368, true, (53003/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [58, 81, 17, 18, 57, 53, 34], ⟨37, true, (248233/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [59, 82, 18, 19, 89, 52, 50], ⟨137, true, (193901/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [60, 83, 19, 20, 29, 9, 48], ⟨367, true, (38161/250000)⟩⟩, ⟨.polynomial 0, [98, 0], ⟨35, true, (376247/500000)⟩⟩, ⟨.polynomial 59, [99, 19], ⟨58, true, (142719/200000)⟩⟩, ⟨.polynomial 60, [88, 5], ⟨124, true, (716663/1000000)⟩⟩, ⟨.polynomial 1, [89, 14], ⟨249, true, (188053/250000)⟩⟩, ⟨.polynomial 96, [6, 105, 48], ⟨34, true, (227049/500000)⟩⟩]
def state38 : List Endpoint := [⟨34, true, (227049/500000)⟩, ⟨249, true, (188053/250000)⟩, ⟨124, true, (716663/1000000)⟩, ⟨58, true, (142719/200000)⟩, ⟨35, true, (376247/500000)⟩, ⟨367, true, (38161/250000)⟩, ⟨137, true, (193901/1000000)⟩, ⟨37, true, (248233/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 97, [21, 10, 94], ⟨13, true, (400661/1000000)⟩⟩, ⟨.polynomial 62, [108, 11, 54], ⟨14, true, (433703/1000000)⟩⟩, ⟨.polynomial 63, [108, 54, 11], ⟨48, true, (414933/1000000)⟩⟩, ⟨.polynomial 64, [13, 106, 11], ⟨17, true, (10659/31250)⟩⟩, ⟨.polynomial 65, [14, 24, 52], ⟨18, true, (50943/125000)⟩⟩, ⟨.polynomial 66, [108, 52, 21], ⟨79, true, (44281/125000)⟩⟩, ⟨.polynomial 67, [26, 53, 28], ⟨89, true, (439627/1000000)⟩⟩, ⟨.polynomial 70, [26, 106, 61], ⟨239, true, (195963/500000)⟩⟩]
def state39 : List Endpoint := [⟨239, true, (195963/500000)⟩, ⟨89, true, (439627/1000000)⟩, ⟨79, true, (44281/125000)⟩, ⟨18, true, (50943/125000)⟩, ⟨17, true, (10659/31250)⟩, ⟨48, true, (414933/1000000)⟩, ⟨14, true, (433703/1000000)⟩, ⟨13, true, (400661/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 72, [52, 107, 24], ⟨279, true, (22631/62500)⟩⟩, ⟨.polynomial 73, [27, 108, 31], ⟨289, true, (21193/50000)⟩⟩, ⟨.polynomial 74, [59, 15, 101], ⟨346, true, (358509/1000000)⟩⟩, ⟨.polynomial 75, [106, 16, 62], ⟨356, true, (25079/62500)⟩⟩, ⟨.polynomial 76, [103, 21, 35], ⟨468, true, (169149/500000)⟩⟩, ⟨.polynomial 77, [40, 39, 59], ⟨158, true, (117253/250000)⟩⟩, ⟨.polynomial 78, [40, 39, 103], ⟨589, true, (77013/200000)⟩⟩, ⟨.polynomial 6, [15, 120, 19, 122, 99], ⟨36, true, (88907/500000)⟩⟩]
def state40 : List Endpoint := [⟨36, true, (88907/500000)⟩, ⟨589, true, (77013/200000)⟩, ⟨158, true, (117253/250000)⟩, ⟨468, true, (169149/500000)⟩, ⟨356, true, (25079/62500)⟩, ⟨346, true, (358509/1000000)⟩, ⟨289, true, (21193/50000)⟩, ⟨279, true, (22631/62500)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨36, true, (88907/500000)⟩, ⟨589, true, (77013/200000)⟩, ⟨158, true, (117253/250000)⟩, ⟨468, true, (169149/500000)⟩, ⟨356, true, (25079/62500)⟩, ⟨346, true, (358509/1000000)⟩, ⟨289, true, (21193/50000)⟩, ⟨279, true, (22631/62500)⟩, ⟨239, true, (195963/500000)⟩, ⟨89, true, (439627/1000000)⟩, ⟨79, true, (44281/125000)⟩, ⟨18, true, (50943/125000)⟩, ⟨17, true, (10659/31250)⟩, ⟨48, true, (414933/1000000)⟩, ⟨14, true, (433703/1000000)⟩, ⟨13, true, (400661/1000000)⟩, ⟨249, true, (188053/250000)⟩, ⟨124, true, (716663/1000000)⟩, ⟨58, true, (142719/200000)⟩, ⟨35, true, (376247/500000)⟩, ⟨367, true, (38161/250000)⟩, ⟨137, true, (193901/1000000)⟩, ⟨37, true, (248233/1000000)⟩, ⟨167, true, (116813/1000000)⟩, ⟨478, true, (131553/1000000)⟩, ⟨16, true, (5251/40000)⟩, ⟨146, false, (444607/1000000)⟩, ⟨369, false, (366379/1000000)⟩, ⟨378, true, (19399/200000)⟩, ⟨368, true, (53003/500000)⟩, ⟨679, true, (76181/500000)⟩, ⟨469, true, (15683/62500)⟩, ⟨689, true, (165031/1000000)⟩, ⟨179, true, (112799/1000000)⟩, ⟨379, false, (334043/1000000)⟩, ⟨78, false, (100257/250000)⟩, ⟨37, false, (707/1600)⟩, ⟨169, true, (9839/100000)⟩, ⟨469, false, (480761/1000000)⟩, ⟨246, true, (151367/500000)⟩, ⟨57, true, (17081/50000)⟩, ⟨45, true, (403681/1000000)⟩, ⟨24, true, (172089/500000)⟩, ⟨248, true, (94289/500000)⟩, ⟨15, true, (18051/100000)⟩, ⟨369, true, (36253/250000)⟩, ⟨379, true, (36193/250000)⟩, ⟨149, true, (104673/1000000)⟩, ⟨345, true, (125629/1000000)⟩, ⟨358, true, (100753/1000000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨158, false, (51369408563/63001000000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (400494846197237/3937562500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 38, 40, 44, 45, 46, 47, 54, 55, 56, 57, 59, 61, 66, 70, 71, 72, 74, 76, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 79, [91, 18, 13, 89, 68], ⟨68, true, (16631/100000)⟩⟩, ⟨.polynomial 80, [43, 85, 93, 17, 62], ⟨29, true, (14969/125000)⟩⟩, ⟨.polynomial 105, [88, 18, 10, 45, 58], ⟨234, true, (20517/125000)⟩⟩, ⟨.polynomial 7, [20, 86, 42, 87, 62], ⟨126, true, (111171/1000000)⟩⟩, ⟨.polynomial 8, [97, 53, 23, 90, 68], ⟨38, true, (52691/500000)⟩⟩, ⟨.polynomial 9, [24, 86, 0, 53, 76], ⟨358, true, (101547/1000000)⟩⟩, ⟨.polynomial 99, [21, 34, 1, 27, 42], ⟨138, true, (134191/1000000)⟩⟩, ⟨.polynomial 12, [92, 38, 23, 82, 67], ⟨479, true, (184403/1000000)⟩⟩]
def state41 : List Endpoint := [⟨479, true, (184403/1000000)⟩, ⟨138, true, (134191/1000000)⟩, ⟨358, true, (101547/1000000)⟩, ⟨38, true, (52691/500000)⟩, ⟨126, true, (111171/1000000)⟩, ⟨234, true, (20517/125000)⟩, ⟨29, true, (14969/125000)⟩, ⟨68, true, (16631/100000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 100, [27, 85, 49, 2, 73], ⟨345, true, (126611/1000000)⟩⟩, ⟨.polynomial 81, [53, 10, 27, 83, 60], ⟨59, true, (83319/500000)⟩⟩, ⟨.polynomial 82, [21, 84, 98, 12, 76], ⟨189, true, (30879/250000)⟩⟩, ⟨.polynomial 16, [93, 48, 89, 58, 37], ⟨139, true, (18451/125000)⟩⟩, ⟨.polynomial 106, [51, 57, 95, 17, 50], ⟨236, true, (20083/125000)⟩⟩, ⟨.polynomial 107, [52, 45, 96, 16, 51], ⟨268, true, (169361/1000000)⟩⟩, ⟨.polynomial 108, [54, 60, 24, 93, 50], ⟨579, true, (93241/500000)⟩⟩, ⟨.polynomial 101, [10, 88, 24, 43, 50], ⟨389, true, (130769/1000000)⟩⟩]
def state42 : List Endpoint := [⟨389, true, (130769/1000000)⟩, ⟨579, true, (93241/500000)⟩, ⟨268, true, (169361/1000000)⟩, ⟨236, true, (20083/125000)⟩, ⟨139, true, (18451/125000)⟩, ⟨189, true, (30879/250000)⟩, ⟨59, true, (83319/500000)⟩, ⟨345, true, (126611/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 18, [32, 90, 100, 92, 73], ⟨149, true, (52733/500000)⟩⟩, ⟨.polynomial 21, [95, 35, 46, 61, 10, 106, 87], ⟨168, true, (22357/200000)⟩⟩, ⟨.polynomial 84, [46, 8, 91, 37, 2, 58, 83], ⟨379, true, (149251/1000000)⟩⟩, ⟨.polynomial 23, [97, 35, 56, 16, 7, 58, 80], ⟨369, true, (7461/50000)⟩⟩, ⟨.polynomial 109, [93, 37, 9, 105, 53, 63, 79], ⟨178, true, (22683/200000)⟩⟩, ⟨.polynomial 25, [103, 104, 99, 37, 26, 105, 83], ⟨146, true, (52873/250000)⟩⟩, ⟨.polynomial 26, [95, 41, 31, 101, 32, 16, 77], ⟨78, true, (195009/1000000)⟩⟩, ⟨.polynomial 27, [64, 101, 112, 105, 114, 103, 92], ⟨456, true, (217941/1000000)⟩⟩]
def state43 : List Endpoint := [⟨456, true, (217941/1000000)⟩, ⟨78, true, (195009/1000000)⟩, ⟨146, true, (52873/250000)⟩, ⟨178, true, (22683/200000)⟩, ⟨369, true, (7461/50000)⟩, ⟨379, true, (149251/1000000)⟩, ⟨168, true, (22357/200000)⟩, ⟨149, true, (52733/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 28, [113, 45, 111, 104, 64, 102, 93], ⟨567, true, (15647/100000)⟩⟩, ⟨.polynomial 86, [64, 13, 108, 107, 41, 103, 88], ⟨469, true, (203/800)⟩⟩, ⟨.polynomial 87, [100, 26, 114, 30, 16, 104, 53], ⟨15, true, (189289/1000000)⟩⟩, ⟨.polynomial 88, [68, 55, 104, 49, 40, 106, 92], ⟨347, true, (115037/1000000)⟩⟩, ⟨.polynomial 90, [70, 65, 42, 111, 120, 2, 89], ⟨69, true, (111577/1000000)⟩⟩, ⟨.polynomial 92, [26, 102, 110, 36, 115, 21, 63], ⟨248, true, (39569/200000)⟩⟩, ⟨.polynomial 36, [72, 103, 115, 39, 120, 36, 82], ⟨27, true, (82399/500000)⟩⟩, ⟨.polynomial 39, [70, 104, 106, 37, 116, 63, 83], ⟨267, true, (121671/1000000)⟩⟩]
def state44 : List Endpoint := [⟨267, true, (121671/1000000)⟩, ⟨27, true, (82399/500000)⟩, ⟨248, true, (39569/200000)⟩, ⟨69, true, (111577/1000000)⟩, ⟨347, true, (115037/1000000)⟩, ⟨15, true, (189289/1000000)⟩, ⟨469, true, (203/800)⟩, ⟨567, true, (15647/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨267, true, (121671/1000000)⟩, ⟨27, true, (82399/500000)⟩, ⟨248, true, (39569/200000)⟩, ⟨69, true, (111577/1000000)⟩, ⟨347, true, (115037/1000000)⟩, ⟨15, true, (189289/1000000)⟩, ⟨567, true, (15647/100000)⟩, ⟨456, true, (217941/1000000)⟩, ⟨78, true, (195009/1000000)⟩, ⟨146, true, (52873/250000)⟩, ⟨178, true, (22683/200000)⟩, ⟨369, true, (7461/50000)⟩, ⟨379, true, (149251/1000000)⟩, ⟨168, true, (22357/200000)⟩, ⟨149, true, (52733/500000)⟩, ⟨389, true, (130769/1000000)⟩, ⟨579, true, (93241/500000)⟩, ⟨268, true, (169361/1000000)⟩, ⟨236, true, (20083/125000)⟩, ⟨139, true, (18451/125000)⟩, ⟨189, true, (30879/250000)⟩, ⟨345, true, (126611/1000000)⟩, ⟨479, true, (184403/1000000)⟩, ⟨138, true, (134191/1000000)⟩, ⟨358, true, (101547/1000000)⟩, ⟨38, true, (52691/500000)⟩, ⟨126, true, (111171/1000000)⟩, ⟨29, true, (14969/125000)⟩, ⟨68, true, (16631/100000)⟩, ⟨36, true, (88907/500000)⟩, ⟨17, true, (10659/31250)⟩, ⟨249, true, (188053/250000)⟩, ⟨124, true, (716663/1000000)⟩, ⟨58, true, (142719/200000)⟩, ⟨35, true, (376247/500000)⟩, ⟨367, true, (38161/250000)⟩, ⟨37, true, (248233/1000000)⟩, ⟨167, true, (116813/1000000)⟩, ⟨478, true, (131553/1000000)⟩, ⟨16, true, (5251/40000)⟩, ⟨378, true, (19399/200000)⟩, ⟨679, true, (76181/500000)⟩, ⟨689, true, (165031/1000000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (400494846197237/3937562500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 31, 32, 44, 48, 49, 50, 51, 52, 54, 55, 56, 57, 60, 62, 64, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 40, [1, 82, 77], ⟨24, true, (175399/500000)⟩⟩, ⟨.polynomial 93, [37, 83, 5], ⟨34, true, (45627/100000)⟩⟩, ⟨.polynomial 42, [31, 5, 13], ⟨39, true, (438611/1000000)⟩⟩, ⟨.polynomial 43, [86, 84, 10], ⟨45, true, (403941/1000000)⟩⟩, ⟨.polynomial 44, [87, 43, 13], ⟨14, true, (435767/1000000)⟩⟩, ⟨.polynomial 45, [87, 13, 43], ⟨48, true, (209781/500000)⟩⟩, ⟨.polynomial 46, [87, 85, 12], ⟨57, true, (34247/100000)⟩⟩, ⟨.polynomial 94, [35, 10, 49], ⟨89, true, (221459/500000)⟩⟩]
def state45 : List Endpoint := [⟨89, true, (221459/500000)⟩, ⟨57, true, (34247/100000)⟩, ⟨48, true, (209781/500000)⟩, ⟨14, true, (435767/1000000)⟩, ⟨45, true, (403941/1000000)⟩, ⟨39, true, (438611/1000000)⟩, ⟨34, true, (45627/100000)⟩, ⟨24, true, (175399/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 49, [26, 83, 19], ⟨239, true, (100721/250000)⟩⟩, ⟨.polynomial 50, [86, 9, 76], ⟨246, true, (307671/1000000)⟩⟩, ⟨.polynomial 103, [0, 61, 85], ⟨469, false, (29739/62500)⟩⟩, ⟨.polynomial 53, [37, 11, 48], ⟨127, true, (69931/200000)⟩⟩, ⟨.polynomial 54, [12, 87, 53], ⟨279, true, (367033/1000000)⟩⟩, ⟨.polynomial 110, [30, 88, 55], ⟨289, true, (6678/15625)⟩⟩, ⟨.polynomial 95, [18, 26, 36], ⟨349, true, (448691/1000000)⟩⟩, ⟨.polynomial 55, [86, 50, 21], ⟨356, true, (201057/500000)⟩⟩]
def state46 : List Endpoint := [⟨356, true, (201057/500000)⟩, ⟨349, true, (448691/1000000)⟩, ⟨289, true, (6678/15625)⟩, ⟨279, true, (367033/1000000)⟩, ⟨127, true, (69931/200000)⟩, ⟨469, false, (29739/62500)⟩, ⟨246, true, (307671/1000000)⟩, ⟨239, true, (100721/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 56, [87, 28, 32], ⟨359, true, (428733/1000000)⟩⟩, ⟨.polynomial 57, [55, 39, 82], ⟨489, true, (102239/250000)⟩⟩, ⟨.polynomial 111, [39], ⟨135, false, (873389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [83, 96, 101, 20, 46, 70], ⟨279, false, (297333/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [84, 97, 102, 21, 15, 52], ⟨147, true, (173429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 5, 102, 50, 101, 40, 87], ⟨169, true, (49397/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [84, 93, 15, 58, 84], ⟨37, false, (17641/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [85, 94, 16, 59, 48, 80], ⟨78, false, (399849/1000000)⟩⟩]
def state47 : List Endpoint := [⟨78, false, (399849/1000000)⟩, ⟨37, false, (17641/40000)⟩, ⟨169, true, (49397/500000)⟩, ⟨147, true, (173429/1000000)⟩, ⟨279, false, (297333/500000)⟩, ⟨135, false, (873389/1000000)⟩, ⟨489, true, (102239/250000)⟩, ⟨359, true, (428733/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [86, 95, 17, 60, 21, 71], ⟨379, false, (166171/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [87, 96, 18, 61, 30, 97], ⟨157, true, (30589/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [88, 97, 19, 62, 59, 50], ⟨578, true, (1803/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [89, 98, 20, 63, 107, 46, 93], ⟨179, true, (3573/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [89, 98, 67, 57, 36, 68, 38], ⟨678, true, (11523/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [90, 99, 68, 58, 21, 44, 49], ⟨689, true, (84983/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [90, 37, 111, 113, 28, 64], ⟨36, true, (89067/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [91, 38, 112, 114, 25, 64], ⟨68, true, (10437/62500)⟩⟩]
def state48 : List Endpoint := [⟨68, true, (10437/62500)⟩, ⟨36, true, (89067/500000)⟩, ⟨689, true, (84983/500000)⟩, ⟨678, true, (11523/100000)⟩, ⟨179, true, (3573/31250)⟩, ⟨578, true, (1803/15625)⟩, ⟨157, true, (30589/125000)⟩, ⟨379, false, (166171/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [87, 102, 58, 50, 63, 17, 46], ⟨469, true, (254413/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [88, 103, 59, 51, 20, 45, 5], ⟨679, true, (6233/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [87, 43, 60, 24, 112, 107, 57], ⟨368, true, (107459/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [88, 14, 23, 112, 113, 108, 58], ⟨378, true, (9737/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [88, 103, 36, 113, 67, 3], ⟨479, true, (46261/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [88, 4, 112, 27, 39, 23], ⟨268, true, (171017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [89, 5, 113, 28, 92, 23], ⟨369, false, (22573/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [90, 6, 114, 29, 92, 53], ⟨146, false, (219401/500000)⟩⟩]
def state49 : List Endpoint := [⟨146, false, (219401/500000)⟩, ⟨369, false, (22573/62500)⟩, ⟨268, true, (171017/1000000)⟩, ⟨479, true, (46261/250000)⟩, ⟨378, true, (9737/100000)⟩, ⟨368, true, (107459/1000000)⟩, ⟨679, true, (6233/40000)⟩, ⟨469, true, (254413/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [20, 6, 115, 40, 124, 70, 120], ⟨16, true, (65899/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [88, 57, 53, 112, 114, 110, 23], ⟨478, true, (132023/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [86, 107, 5, 0, 51, 55, 20], ⟨167, true, (1177/10000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [86, 108, 59, 16, 77, 68, 40], ⟨37, true, (15691/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [87, 109, 60, 17, 116, 67, 63], ⟨137, true, (19701/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [88, 110, 61, 18, 29, 10, 56], ⟨367, true, (19381/125000)⟩⟩, ⟨.polynomial 0, [125, 0], ⟨35, true, (377449/500000)⟩⟩, ⟨.polynomial 59, [126, 18], ⟨58, true, (17877/25000)⟩⟩]
def state50 : List Endpoint := [⟨58, true, (17877/25000)⟩, ⟨35, true, (377449/500000)⟩, ⟨367, true, (19381/125000)⟩, ⟨137, true, (19701/100000)⟩, ⟨37, true, (15691/62500)⟩, ⟨167, true, (1177/10000)⟩, ⟨478, true, (132023/1000000)⟩, ⟨16, true, (65899/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨58, true, (17877/25000)⟩, ⟨35, true, (377449/500000)⟩, ⟨367, true, (19381/125000)⟩, ⟨137, true, (19701/100000)⟩, ⟨37, true, (15691/62500)⟩, ⟨167, true, (1177/10000)⟩, ⟨478, true, (132023/1000000)⟩, ⟨16, true, (65899/500000)⟩, ⟨146, false, (219401/500000)⟩, ⟨369, false, (22573/62500)⟩, ⟨268, true, (171017/1000000)⟩, ⟨378, true, (9737/100000)⟩, ⟨368, true, (107459/1000000)⟩, ⟨679, true, (6233/40000)⟩, ⟨469, true, (254413/1000000)⟩, ⟨68, true, (10437/62500)⟩, ⟨36, true, (89067/500000)⟩, ⟨689, true, (84983/500000)⟩, ⟨678, true, (11523/100000)⟩, ⟨179, true, (3573/31250)⟩, ⟨578, true, (1803/15625)⟩, ⟨157, true, (30589/125000)⟩, ⟨379, false, (166171/500000)⟩, ⟨78, false, (399849/1000000)⟩, ⟨37, false, (17641/40000)⟩, ⟨169, true, (49397/500000)⟩, ⟨135, false, (873389/1000000)⟩, ⟨359, true, (428733/1000000)⟩, ⟨469, false, (29739/62500)⟩, ⟨246, true, (307671/1000000)⟩, ⟨239, true, (100721/250000)⟩, ⟨57, true, (34247/100000)⟩, ⟨45, true, (403941/1000000)⟩, ⟨24, true, (175399/500000)⟩, ⟨267, true, (121671/1000000)⟩, ⟨248, true, (39569/200000)⟩, ⟨69, true, (111577/1000000)⟩, ⟨347, true, (115037/1000000)⟩, ⟨15, true, (189289/1000000)⟩, ⟨567, true, (15647/100000)⟩, ⟨78, true, (195009/1000000)⟩, ⟨146, true, (52873/250000)⟩, ⟨178, true, (22683/200000)⟩, ⟨369, true, (7461/50000)⟩, ⟨379, true, (149251/1000000)⟩, ⟨168, true, (22357/200000)⟩, ⟨149, true, (52733/500000)⟩, ⟨345, true, (126611/1000000)⟩, ⟨358, true, (101547/1000000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (400494846197237/3937562500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 31, 37, 38, 39, 41, 44, 47, 48, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 69, 72, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 60, [73, 5], ⟨124, true, (14351/20000)⟩⟩, ⟨.polynomial 1, [74, 14], ⟨249, true, (30227/40000)⟩⟩, ⟨.polynomial 96, [6, 90, 39], ⟨34, true, (459093/1000000)⟩⟩, ⟨.polynomial 97, [19, 10, 79], ⟨13, true, (100733/250000)⟩⟩, ⟨.polynomial 62, [93, 11, 45], ⟨14, true, (43629/100000)⟩⟩, ⟨.polynomial 63, [93, 45, 11], ⟨48, true, (6563/15625)⟩⟩, ⟨.polynomial 64, [13, 91, 11], ⟨17, true, (171249/500000)⟩⟩, ⟨.polynomial 65, [14, 22, 52], ⟨18, true, (16423/40000)⟩⟩]
def state51 : List Endpoint := [⟨18, true, (16423/40000)⟩, ⟨17, true, (171249/500000)⟩, ⟨48, true, (6563/15625)⟩, ⟨14, true, (43629/100000)⟩, ⟨13, true, (100733/250000)⟩, ⟨34, true, (459093/1000000)⟩, ⟨249, true, (30227/40000)⟩, ⟨124, true, (14351/20000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 66, [93, 44, 21], ⟨79, true, (180201/500000)⟩⟩, ⟨.polynomial 67, [24, 45, 26], ⟨89, true, (89707/200000)⟩⟩, ⟨.polynomial 72, [44, 91, 23], ⟨279, true, (5789/15625)⟩⟩, ⟨.polynomial 73, [21, 92, 28], ⟨289, true, (433983/1000000)⟩⟩, ⟨.polynomial 74, [49, 14, 85], ⟨346, true, (72617/200000)⟩⟩, ⟨.polynomial 75, [90, 15, 52], ⟨356, true, (202259/500000)⟩⟩, ⟨.polynomial 76, [87, 20, 32], ⟨468, true, (340253/1000000)⟩⟩, ⟨.polynomial 77, [36, 35, 57], ⟨158, true, (473519/1000000)⟩⟩]
def state52 : List Endpoint := [⟨158, true, (473519/1000000)⟩, ⟨468, true, (340253/1000000)⟩, ⟨356, true, (202259/500000)⟩, ⟨346, true, (72617/200000)⟩, ⟨289, true, (433983/1000000)⟩, ⟨279, true, (5789/15625)⟩, ⟨89, true, (89707/200000)⟩, ⟨79, true, (180201/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 6, [13, 103, 17, 105, 82], ⟨36, true, (22363/125000)⟩⟩, ⟨.polynomial 79, [106, 17, 11, 104, 83], ⟨68, true, (2091/12500)⟩⟩, ⟨.polynomial 80, [51, 100, 108, 16, 77], ⟨29, true, (15111/125000)⟩⟩, ⟨.polynomial 105, [103, 17, 49, 54, 73], ⟨234, true, (2139/12500)⟩⟩, ⟨.polynomial 7, [19, 101, 49, 102, 77], ⟨126, true, (55919/500000)⟩⟩, ⟨.polynomial 8, [112, 69, 22, 105, 83], ⟨38, true, (105777/1000000)⟩⟩, ⟨.polynomial 9, [23, 101, 0, 69, 91], ⟨358, true, (102007/1000000)⟩⟩, ⟨.polynomial 99, [19, 34, 1, 26, 47], ⟨138, true, (136211/1000000)⟩⟩]
def state53 : List Endpoint := [⟨138, true, (136211/1000000)⟩, ⟨358, true, (102007/1000000)⟩, ⟨38, true, (105777/1000000)⟩, ⟨126, true, (55919/500000)⟩, ⟨234, true, (2139/12500)⟩, ⟨29, true, (15111/125000)⟩, ⟨68, true, (2091/12500)⟩, ⟨36, true, (22363/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 12, [107, 38, 22, 97, 82], ⟨479, true, (185681/1000000)⟩⟩, ⟨.polynomial 100, [26, 100, 57, 2, 88], ⟨345, true, (127109/1000000)⟩⟩, ⟨.polynomial 112, [27, 98, 64, 53, 52], ⟨59, true, (173301/1000000)⟩⟩, ⟨.polynomial 82, [19, 99, 113, 11, 91], ⟨189, true, (62289/500000)⟩⟩, ⟨.polynomial 16, [108, 53, 104, 74, 36], ⟨139, true, (37563/250000)⟩⟩, ⟨.polynomial 106, [58, 72, 110, 16, 57], ⟨236, true, (167451/1000000)⟩⟩, ⟨.polynomial 107, [59, 47, 111, 15, 58], ⟨268, true, (176403/1000000)⟩⟩, ⟨.polynomial 113, [62, 42, 71, 108, 55], ⟨578, true, (29183/250000)⟩⟩]
def state54 : List Endpoint := [⟨578, true, (29183/250000)⟩, ⟨268, true, (176403/1000000)⟩, ⟨236, true, (167451/1000000)⟩, ⟨139, true, (37563/250000)⟩, ⟨189, true, (62289/500000)⟩, ⟨59, true, (173301/1000000)⟩, ⟨345, true, (127109/1000000)⟩, ⟨479, true, (185681/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 108, [63, 76, 23, 109, 56], ⟨579, true, (191897/1000000)⟩⟩, ⟨.polynomial 101, [11, 104, 23, 44, 56], ⟨389, true, (33457/250000)⟩⟩, ⟨.polynomial 18, [32, 106, 116, 108, 89], ⟨149, true, (52947/500000)⟩⟩, ⟨.polynomial 21, [111, 35, 47, 73, 11, 122, 103], ⟨168, true, (28383/250000)⟩⟩, ⟨.polynomial 84, [47, 9, 107, 37, 2, 67, 99], ⟨379, true, (3791/25000)⟩⟩, ⟨.polynomial 23, [113, 35, 62, 17, 8, 66, 96], ⟨369, true, (15221/100000)⟩⟩, ⟨.polynomial 109, [109, 37, 10, 121, 57, 73, 95], ⟨178, true, (115161/1000000)⟩⟩, ⟨.polynomial 25, [119, 120, 115, 37, 26, 121, 99], ⟨146, true, (106269/500000)⟩⟩]
def state55 : List Endpoint := [⟨146, true, (106269/500000)⟩, ⟨178, true, (115161/1000000)⟩, ⟨369, true, (15221/100000)⟩, ⟨379, true, (3791/25000)⟩, ⟨168, true, (28383/250000)⟩, ⟨149, true, (52947/500000)⟩, ⟨389, true, (33457/250000)⟩, ⟨579, true, (191897/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨146, true, (106269/500000)⟩, ⟨178, true, (115161/1000000)⟩, ⟨369, true, (15221/100000)⟩, ⟨379, true, (3791/25000)⟩, ⟨168, true, (28383/250000)⟩, ⟨149, true, (52947/500000)⟩, ⟨389, true, (33457/250000)⟩, ⟨579, true, (191897/1000000)⟩, ⟨578, true, (29183/250000)⟩, ⟨268, true, (176403/1000000)⟩, ⟨236, true, (167451/1000000)⟩, ⟨139, true, (37563/250000)⟩, ⟨189, true, (62289/500000)⟩, ⟨59, true, (173301/1000000)⟩, ⟨345, true, (127109/1000000)⟩, ⟨479, true, (185681/1000000)⟩, ⟨138, true, (136211/1000000)⟩, ⟨358, true, (102007/1000000)⟩, ⟨38, true, (105777/1000000)⟩, ⟨126, true, (55919/500000)⟩, ⟨234, true, (2139/12500)⟩, ⟨29, true, (15111/125000)⟩, ⟨68, true, (2091/12500)⟩, ⟨36, true, (22363/125000)⟩, ⟨356, true, (202259/500000)⟩, ⟨289, true, (433983/1000000)⟩, ⟨279, true, (5789/15625)⟩, ⟨89, true, (89707/200000)⟩, ⟨79, true, (180201/500000)⟩, ⟨17, true, (171249/500000)⟩, ⟨48, true, (6563/15625)⟩, ⟨14, true, (43629/100000)⟩, ⟨249, true, (30227/40000)⟩, ⟨124, true, (14351/20000)⟩, ⟨58, true, (17877/25000)⟩, ⟨35, true, (377449/500000)⟩, ⟨367, true, (19381/125000)⟩, ⟨137, true, (19701/100000)⟩, ⟨37, true, (15691/62500)⟩, ⟨167, true, (1177/10000)⟩, ⟨478, true, (132023/1000000)⟩, ⟨16, true, (65899/500000)⟩, ⟨369, false, (22573/62500)⟩, ⟨378, true, (9737/100000)⟩, ⟨679, true, (6233/40000)⟩, ⟨689, true, (84983/500000)⟩, ⟨379, false, (166171/500000)⟩, ⟨169, true, (49397/500000)⟩, ⟨246, true, (307671/1000000)⟩, ⟨57, true, (34247/100000)⟩, ⟨45, true, (403941/1000000)⟩, ⟨24, true, (175399/500000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (400494846197237/3937562500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29, 30, 31, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 57, 62, 65, 69, 71, 72, 73, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 26, [73, 35, 27, 79, 28, 17, 56], ⟨78, true, (197457/1000000)⟩⟩, ⟨.polynomial 27, [51, 79, 90, 83, 92, 81, 70], ⟨456, true, (108989/500000)⟩⟩, ⟨.polynomial 28, [91, 39, 89, 82, 51, 80, 71], ⟨567, true, (39257/250000)⟩⟩, ⟨.polynomial 86, [51, 14, 86, 85, 35, 81, 67], ⟨469, true, (10263/40000)⟩⟩, ⟨.polynomial 87, [78, 27, 92, 28, 17, 82, 46], ⟨15, true, (97427/500000)⟩⟩, ⟨.polynomial 88, [55, 48, 82, 43, 35, 84, 71], ⟨347, true, (116079/1000000)⟩⟩, ⟨.polynomial 90, [57, 53, 37, 89, 98, 2, 68], ⟨69, true, (3533/31250)⟩⟩, ⟨.polynomial 92, [27, 80, 88, 33, 93, 22, 53], ⟨248, true, (203521/1000000)⟩⟩]
def state56 : List Endpoint := [⟨248, true, (203521/1000000)⟩, ⟨69, true, (3533/31250)⟩, ⟨347, true, (116079/1000000)⟩, ⟨15, true, (97427/500000)⟩, ⟨469, true, (10263/40000)⟩, ⟨567, true, (39257/250000)⟩, ⟨456, true, (108989/500000)⟩, ⟨78, true, (197457/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 36, [59, 81, 93, 35, 98, 33, 61], ⟨27, true, (84149/500000)⟩⟩, ⟨.polynomial 39, [57, 82, 84, 34, 94, 54, 62], ⟨267, true, (124399/1000000)⟩⟩, ⟨.polynomial 40, [1, 100, 95], ⟨24, true, (177149/500000)⟩⟩, ⟨.polynomial 93, [49, 101, 5], ⟨34, true, (92027/200000)⟩⟩, ⟨.polynomial 42, [35, 5, 14], ⟨39, true, (44417/100000)⟩⟩, ⟨.polynomial 43, [104, 102, 11], ⟨45, true, (201989/500000)⟩⟩, ⟨.polynomial 44, [105, 55, 14], ⟨14, true, (54667/125000)⟩⟩, ⟨.polynomial 45, [105, 14, 55], ⟨48, true, (5281/12500)⟩⟩]
def state57 : List Endpoint := [⟨48, true, (5281/12500)⟩, ⟨14, true, (54667/125000)⟩, ⟨45, true, (201989/500000)⟩, ⟨39, true, (44417/100000)⟩, ⟨34, true, (92027/200000)⟩, ⟨24, true, (177149/500000)⟩, ⟨267, true, (124399/1000000)⟩, ⟨27, true, (84149/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 46, [105, 103, 13], ⟨57, true, (85757/250000)⟩⟩, ⟨.polynomial 94, [39, 10, 62], ⟨89, true, (225151/500000)⟩⟩, ⟨.polynomial 49, [28, 101, 20], ⟨239, true, (412661/1000000)⟩⟩, ⟨.polynomial 50, [104, 9, 94], ⟨246, true, (310399/1000000)⟩⟩, ⟨.polynomial 103, [0, 80, 103], ⟨469, false, (59137/125000)⟩⟩, ⟨.polynomial 53, [40, 11, 60], ⟨127, true, (353937/1000000)⟩⟩, ⟨.polynomial 54, [12, 105, 66], ⟨279, true, (46653/125000)⟩⟩, ⟨.polynomial 110, [32, 106, 68], ⟨289, true, (439369/1000000)⟩⟩]
def state58 : List Endpoint := [⟨289, true, (439369/1000000)⟩, ⟨279, true, (46653/125000)⟩, ⟨127, true, (353937/1000000)⟩, ⟨469, false, (59137/125000)⟩, ⟨246, true, (310399/1000000)⟩, ⟨239, true, (412661/1000000)⟩, ⟨89, true, (225151/500000)⟩, ⟨57, true, (85757/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 95, [18, 27, 39], ⟨349, true, (2267/5000)⟩⟩, ⟨.polynomial 55, [104, 61, 22], ⟨356, true, (101269/250000)⟩⟩, ⟨.polynomial 56, [105, 29, 33], ⟨359, true, (436537/1000000)⟩⟩, ⟨.polynomial 57, [67, 42, 100], ⟨489, true, (25669/62500)⟩⟩, ⟨.polynomial 111, [42], ⟨135, false, (872891/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [101, 114, 119, 20, 50, 89], ⟨279, false, (118899/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [102, 115, 120, 21, 15, 63], ⟨147, true, (86899/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [101, 5, 120, 54, 119, 42, 105], ⟨169, true, (49537/500000)⟩⟩]
def state59 : List Endpoint := [⟨169, true, (49537/500000)⟩, ⟨147, true, (86899/500000)⟩, ⟨279, false, (118899/200000)⟩, ⟨135, false, (872891/1000000)⟩, ⟨489, true, (25669/62500)⟩, ⟨359, true, (436537/1000000)⟩, ⟨356, true, (101269/250000)⟩, ⟨349, true, (2267/5000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [102, 111, 15, 70, 102], ⟨37, false, (440467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [103, 112, 16, 71, 51, 99], ⟨78, false, (399069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [104, 113, 17, 72, 21, 90], ⟨379, false, (41409/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [105, 114, 18, 73, 30, 115], ⟨157, true, (61417/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [106, 115, 19, 74, 124, 47, 110], ⟨179, true, (57703/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [106, 115, 78, 60, 36, 80, 38], ⟨678, true, (14537/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [107, 116, 79, 61, 20, 44, 50], ⟨689, true, (172323/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [107, 37, 128, 130, 27, 74], ⟨36, true, (89529/500000)⟩⟩]
def state60 : List Endpoint := [⟨36, true, (89529/500000)⟩, ⟨689, true, (172323/1000000)⟩, ⟨678, true, (14537/125000)⟩, ⟨179, true, (57703/500000)⟩, ⟨157, true, (61417/250000)⟩, ⟨379, false, (41409/125000)⟩, ⟨78, false, (399069/1000000)⟩, ⟨37, false, (440467/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨36, true, (89529/500000)⟩, ⟨689, true, (172323/1000000)⟩, ⟨678, true, (14537/125000)⟩, ⟨179, true, (57703/500000)⟩, ⟨157, true, (61417/250000)⟩, ⟨379, false, (41409/125000)⟩, ⟨78, false, (399069/1000000)⟩, ⟨37, false, (440467/1000000)⟩, ⟨169, true, (49537/500000)⟩, ⟨147, true, (86899/500000)⟩, ⟨279, false, (118899/200000)⟩, ⟨135, false, (872891/1000000)⟩, ⟨489, true, (25669/62500)⟩, ⟨359, true, (436537/1000000)⟩, ⟨356, true, (101269/250000)⟩, ⟨349, true, (2267/5000)⟩, ⟨289, true, (439369/1000000)⟩, ⟨279, true, (46653/125000)⟩, ⟨127, true, (353937/1000000)⟩, ⟨469, false, (59137/125000)⟩, ⟨246, true, (310399/1000000)⟩, ⟨239, true, (412661/1000000)⟩, ⟨57, true, (85757/250000)⟩, ⟨48, true, (5281/12500)⟩, ⟨45, true, (201989/500000)⟩, ⟨39, true, (44417/100000)⟩, ⟨24, true, (177149/500000)⟩, ⟨267, true, (124399/1000000)⟩, ⟨248, true, (203521/1000000)⟩, ⟨69, true, (3533/31250)⟩, ⟨347, true, (116079/1000000)⟩, ⟨15, true, (97427/500000)⟩, ⟨469, true, (10263/40000)⟩, ⟨567, true, (39257/250000)⟩, ⟨456, true, (108989/500000)⟩, ⟨78, true, (197457/1000000)⟩, ⟨146, true, (106269/500000)⟩, ⟨178, true, (115161/1000000)⟩, ⟨369, true, (15221/100000)⟩, ⟨379, true, (3791/25000)⟩, ⟨168, true, (28383/250000)⟩, ⟨149, true, (52947/500000)⟩, ⟨579, true, (191897/1000000)⟩, ⟨578, true, (29183/250000)⟩, ⟨236, true, (167451/1000000)⟩, ⟨139, true, (37563/250000)⟩, ⟨345, true, (127109/1000000)⟩, ⟨138, true, (136211/1000000)⟩, ⟨358, true, (102007/1000000)⟩, ⟨38, true, (105777/1000000)⟩, ⟨126, true, (55919/500000)⟩, ⟨17, true, (171249/500000)⟩, ⟨249, true, (30227/40000)⟩, ⟨58, true, (17877/25000)⟩, ⟨35, true, (377449/500000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (400494846197237/3937562500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 50, 51, 54, 56, 57, 58, 59, 69, 72, 74, 75, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [71, 34, 92, 94, 23, 53], ⟨68, true, (167641/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 82, 51, 45, 18, 40, 4], ⟨679, true, (1263/8000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 38, 52, 22, 91, 86, 49], ⟨368, true, (54151/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [68, 12, 21, 91, 92, 87, 50], ⟨378, true, (6099/62500)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [68, 82, 31, 92, 56, 36], ⟨479, true, (93039/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [68, 37, 91, 25, 33, 21], ⟨268, true, (177191/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [69, 38, 92, 26, 72, 21], ⟨369, false, (89581/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [70, 39, 93, 27, 72, 48], ⟨146, false, (87119/200000)⟩⟩]
def state61 : List Endpoint := [⟨146, false, (87119/200000)⟩, ⟨369, false, (89581/250000)⟩, ⟨268, true, (177191/1000000)⟩, ⟨479, true, (93039/500000)⟩, ⟨378, true, (6099/62500)⟩, ⟨368, true, (54151/500000)⟩, ⟨679, true, (1263/8000)⟩, ⟨68, true, (167641/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [71, 40, 94, 28, 70, 66, 85], ⟨156, false, (456859/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [19, 7, 95, 36, 104, 60, 100], ⟨16, true, (13203/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [69, 52, 49, 92, 94, 90, 22], ⟨478, true, (66119/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [67, 87, 6, 0, 47, 51, 19], ⟨167, true, (14813/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [67, 88, 54, 55, 66, 61, 37], ⟨37, true, (253277/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [68, 89, 55, 56, 96, 60, 58], ⟨137, true, (198887/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [69, 90, 56, 57, 28, 11, 52], ⟨367, true, (31327/200000)⟩⟩, ⟨.polynomial 0, [105, 0], ⟨35, true, (151297/200000)⟩⟩]
def state62 : List Endpoint := [⟨35, true, (151297/200000)⟩, ⟨367, true, (31327/200000)⟩, ⟨137, true, (198887/1000000)⟩, ⟨37, true, (253277/1000000)⟩, ⟨167, true, (14813/125000)⟩, ⟨478, true, (66119/500000)⟩, ⟨16, true, (13203/100000)⟩, ⟨156, false, (456859/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 59, [106, 18], ⟨58, true, (358073/500000)⟩⟩, ⟨.polynomial 60, [95, 5], ⟨124, true, (359177/500000)⟩⟩, ⟨.polynomial 1, [96, 16], ⟨249, true, (30309/40000)⟩⟩, ⟨.polynomial 96, [6, 112, 49], ⟨34, true, (115589/250000)⟩⟩, ⟨.polynomial 97, [20, 10, 101], ⟨13, true, (50511/125000)⟩⟩, ⟨.polynomial 62, [115, 11, 57], ⟨14, true, (6837/15625)⟩⟩, ⟨.polynomial 63, [115, 57, 11], ⟨48, true, (84539/200000)⟩⟩, ⟨.polynomial 64, [13, 113, 11], ⟨17, true, (171767/500000)⟩⟩]
def state63 : List Endpoint := [⟨17, true, (171767/500000)⟩, ⟨48, true, (84539/200000)⟩, ⟨14, true, (6837/15625)⟩, ⟨13, true, (50511/125000)⟩, ⟨34, true, (115589/250000)⟩, ⟨249, true, (30309/40000)⟩, ⟨124, true, (359177/500000)⟩, ⟨58, true, (358073/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 66, [114, 53, 22], ⟨79, true, (363931/1000000)⟩⟩, ⟨.polynomial 67, [24, 54, 26], ⟨89, true, (22651/50000)⟩⟩, ⟨.polynomial 72, [53, 112, 24], ⟨279, true, (187637/500000)⟩⟩, ⟨.polynomial 73, [21, 113, 28], ⟨289, true, (221257/500000)⟩⟩, ⟨.polynomial 74, [58, 13, 106], ⟨346, true, (182857/500000)⟩⟩, ⟨.polynomial 75, [111, 14, 62], ⟨356, true, (406663/1000000)⟩⟩, ⟨.polynomial 76, [108, 19, 32], ⟨468, true, (170767/500000)⟩⟩, ⟨.polynomial 77, [35, 74, 68], ⟨158, true, (477561/1000000)⟩⟩]
def state64 : List Endpoint := [⟨158, true, (477561/1000000)⟩, ⟨468, true, (170767/500000)⟩, ⟨356, true, (406663/1000000)⟩, ⟨346, true, (182857/500000)⟩, ⟨289, true, (221257/500000)⟩, ⟨279, true, (187637/500000)⟩, ⟨89, true, (22651/50000)⟩, ⟨79, true, (363931/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨158, true, (477561/1000000)⟩, ⟨468, true, (170767/500000)⟩, ⟨356, true, (406663/1000000)⟩, ⟨346, true, (182857/500000)⟩, ⟨289, true, (221257/500000)⟩, ⟨279, true, (187637/500000)⟩, ⟨89, true, (22651/50000)⟩, ⟨79, true, (363931/1000000)⟩, ⟨17, true, (171767/500000)⟩, ⟨48, true, (84539/200000)⟩, ⟨14, true, (6837/15625)⟩, ⟨13, true, (50511/125000)⟩, ⟨34, true, (115589/250000)⟩, ⟨249, true, (30309/40000)⟩, ⟨124, true, (359177/500000)⟩, ⟨58, true, (358073/500000)⟩, ⟨35, true, (151297/200000)⟩, ⟨367, true, (31327/200000)⟩, ⟨137, true, (198887/1000000)⟩, ⟨37, true, (253277/1000000)⟩, ⟨167, true, (14813/125000)⟩, ⟨478, true, (66119/500000)⟩, ⟨16, true, (13203/100000)⟩, ⟨156, false, (456859/1000000)⟩, ⟨146, false, (87119/200000)⟩, ⟨369, false, (89581/250000)⟩, ⟨378, true, (6099/62500)⟩, ⟨368, true, (54151/500000)⟩, ⟨679, true, (1263/8000)⟩, ⟨689, true, (172323/1000000)⟩, ⟨179, true, (57703/500000)⟩, ⟨379, false, (41409/125000)⟩, ⟨78, false, (399069/1000000)⟩, ⟨37, false, (440467/1000000)⟩, ⟨169, true, (49537/500000)⟩, ⟨135, false, (872891/1000000)⟩, ⟨359, true, (436537/1000000)⟩, ⟨469, false, (59137/125000)⟩, ⟨246, true, (310399/1000000)⟩, ⟨239, true, (412661/1000000)⟩, ⟨57, true, (85757/250000)⟩, ⟨45, true, (201989/500000)⟩, ⟨24, true, (177149/500000)⟩, ⟨248, true, (203521/1000000)⟩, ⟨15, true, (97427/500000)⟩, ⟨469, true, (10263/40000)⟩, ⟨78, true, (197457/1000000)⟩, ⟨369, true, (15221/100000)⟩, ⟨379, true, (3791/25000)⟩, ⟨168, true, (28383/250000)⟩, ⟨149, true, (52947/500000)⟩, ⟨345, true, (127109/1000000)⟩, ⟨358, true, (102007/1000000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (400494846197237/3937562500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 33, 35, 37, 38, 39, 40, 43, 45, 51, 52, 53, 54, 56, 58, 60, 63, 64, 67, 70, 71, 72, 73, 78, 80, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 6, [12, 90, 16, 92, 69], ⟨36, true, (179619/1000000)⟩⟩, ⟨.polynomial 79, [93, 16, 10, 91, 70], ⟨68, true, (167829/1000000)⟩⟩, ⟨.polynomial 80, [44, 87, 95, 15, 65], ⟨29, true, (15189/125000)⟩⟩, ⟨.polynomial 105, [90, 16, 42, 46, 61], ⟨234, true, (176217/1000000)⟩⟩, ⟨.polynomial 7, [18, 88, 42, 89, 65], ⟨126, true, (1403/12500)⟩⟩, ⟨.polynomial 8, [99, 57, 21, 92, 71], ⟨38, true, (10603/100000)⟩⟩, ⟨.polynomial 9, [22, 88, 0, 57, 78], ⟨358, true, (102291/1000000)⟩⟩, ⟨.polynomial 99, [18, 33, 1, 25, 40], ⟨138, true, (687/5000)⟩⟩]
def state65 : List Endpoint := [⟨138, true, (687/5000)⟩, ⟨358, true, (102291/1000000)⟩, ⟨38, true, (10603/100000)⟩, ⟨126, true, (1403/12500)⟩, ⟨234, true, (176217/1000000)⟩, ⟨29, true, (15189/125000)⟩, ⟨68, true, (167829/1000000)⟩, ⟨36, true, (179619/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 12, [94, 53, 21, 84, 70], ⟨479, true, (37291/200000)⟩⟩, ⟨.polynomial 100, [25, 87, 50, 2, 76], ⟨345, true, (31853/250000)⟩⟩, ⟨.polynomial 112, [26, 85, 54, 46, 45], ⟨59, true, (35609/200000)⟩⟩, ⟨.polynomial 114, [104, 61, 100, 25, 79], ⟨129, true, (101801/1000000)⟩⟩, ⟨.polynomial 16, [95, 46, 91, 62, 36], ⟨139, true, (30363/200000)⟩⟩, ⟨.polynomial 115, [13, 47, 88, 62, 36], ⟨189, true, (63337/500000)⟩⟩, ⟨.polynomial 106, [52, 61, 98, 17, 51], ⟨236, true, (42939/250000)⟩⟩, ⟨.polynomial 107, [53, 44, 99, 16, 52], ⟨268, true, (180199/1000000)⟩⟩]
def state66 : List Endpoint := [⟨268, true, (180199/1000000)⟩, ⟨236, true, (42939/250000)⟩, ⟨189, true, (63337/500000)⟩, ⟨139, true, (30363/200000)⟩, ⟨129, true, (101801/1000000)⟩, ⟨59, true, (35609/200000)⟩, ⟨345, true, (31853/250000)⟩, ⟨479, true, (37291/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 113, [56, 42, 62, 96, 49], ⟨578, true, (117687/1000000)⟩⟩, ⟨.polynomial 108, [57, 65, 24, 97, 50], ⟨579, true, (97467/500000)⟩⟩, ⟨.polynomial 101, [12, 92, 24, 44, 50], ⟨389, true, (67743/500000)⟩⟩, ⟨.polynomial 18, [32, 94, 7, 96, 78], ⟨149, true, (53079/500000)⟩⟩, ⟨.polynomial 21, [99, 35, 47, 64, 12, 110, 91], ⟨168, true, (114641/1000000)⟩⟩, ⟨.polynomial 84, [47, 10, 95, 37, 2, 61, 88], ⟨379, true, (153113/1000000)⟩⟩, ⟨.polynomial 23, [101, 35, 56, 18, 9, 60, 85], ⟨369, true, (154079/1000000)⟩⟩, ⟨.polynomial 109, [97, 37, 9, 109, 53, 66, 84], ⟨178, true, (58229/500000)⟩⟩]
def state67 : List Endpoint := [⟨178, true, (58229/500000)⟩, ⟨369, true, (154079/1000000)⟩, ⟨379, true, (153113/1000000)⟩, ⟨168, true, (114641/1000000)⟩, ⟨149, true, (53079/500000)⟩, ⟨389, true, (67743/500000)⟩, ⟨579, true, (97467/500000)⟩, ⟨578, true, (117687/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 25, [107, 108, 103, 37, 27, 12, 88], ⟨146, true, (21319/100000)⟩⟩, ⟨.polynomial 26, [99, 41, 31, 105, 32, 18, 82], ⟨78, true, (99411/500000)⟩⟩, ⟨.polynomial 27, [67, 105, 116, 109, 118, 107, 96], ⟨456, true, (217983/1000000)⟩⟩, ⟨.polynomial 28, [117, 45, 115, 108, 67, 106, 97], ⟨567, true, (157371/1000000)⟩⟩, ⟨.polynomial 86, [66, 15, 112, 111, 41, 107, 93], ⟨469, true, (12911/50000)⟩⟩, ⟨.polynomial 87, [104, 28, 118, 31, 18, 108, 54], ⟨15, true, (99187/500000)⟩⟩, ⟨.polynomial 88, [71, 56, 108, 49, 39, 110, 97], ⟨347, true, (1167/10000)⟩⟩, ⟨.polynomial 90, [73, 65, 41, 115, 124, 2, 94], ⟨69, true, (56937/500000)⟩⟩]
def state68 : List Endpoint := [⟨69, true, (56937/500000)⟩, ⟨347, true, (1167/10000)⟩, ⟨15, true, (99187/500000)⟩, ⟨469, true, (12911/50000)⟩, ⟨567, true, (157371/1000000)⟩, ⟨456, true, (217983/1000000)⟩, ⟨78, true, (99411/500000)⟩, ⟨146, true, (21319/100000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨69, true, (56937/500000)⟩, ⟨347, true, (1167/10000)⟩, ⟨15, true, (99187/500000)⟩, ⟨469, true, (12911/50000)⟩, ⟨567, true, (157371/1000000)⟩, ⟨456, true, (217983/1000000)⟩, ⟨78, true, (99411/500000)⟩, ⟨146, true, (21319/100000)⟩, ⟨178, true, (58229/500000)⟩, ⟨369, true, (154079/1000000)⟩, ⟨379, true, (153113/1000000)⟩, ⟨168, true, (114641/1000000)⟩, ⟨149, true, (53079/500000)⟩, ⟨389, true, (67743/500000)⟩, ⟨579, true, (97467/500000)⟩, ⟨578, true, (117687/1000000)⟩, ⟨268, true, (180199/1000000)⟩, ⟨236, true, (42939/250000)⟩, ⟨189, true, (63337/500000)⟩, ⟨139, true, (30363/200000)⟩, ⟨129, true, (101801/1000000)⟩, ⟨345, true, (31853/250000)⟩, ⟨479, true, (37291/200000)⟩, ⟨138, true, (687/5000)⟩, ⟨358, true, (102291/1000000)⟩, ⟨38, true, (10603/100000)⟩, ⟨126, true, (1403/12500)⟩, ⟨234, true, (176217/1000000)⟩, ⟨29, true, (15189/125000)⟩, ⟨68, true, (167829/1000000)⟩, ⟨36, true, (179619/1000000)⟩, ⟨289, true, (221257/500000)⟩, ⟨279, true, (187637/500000)⟩, ⟨89, true, (22651/50000)⟩, ⟨17, true, (171767/500000)⟩, ⟨249, true, (30309/40000)⟩, ⟨124, true, (359177/500000)⟩, ⟨58, true, (358073/500000)⟩, ⟨35, true, (151297/200000)⟩, ⟨367, true, (31327/200000)⟩, ⟨37, true, (253277/1000000)⟩, ⟨167, true, (14813/125000)⟩, ⟨478, true, (66119/500000)⟩, ⟨16, true, (13203/100000)⟩, ⟨378, true, (6099/62500)⟩, ⟨679, true, (1263/8000)⟩, ⟨689, true, (172323/1000000)⟩, ⟨379, false, (41409/125000)⟩, ⟨246, true, (310399/1000000)⟩, ⟨24, true, (177149/500000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 36, 37, 38, 40, 45, 46, 47, 48, 49, 51, 52, 53, 54, 58, 60, 61, 63, 70, 74, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 92, [27, 71, 79, 32, 83, 22, 47], ⟨248, true, (3237/15625)⟩⟩, ⟨.polynomial 36, [50, 72, 83, 34, 88, 32, 52], ⟨27, true, (21319/125000)⟩⟩, ⟨.polynomial 39, [50, 73, 75, 33, 84, 48, 53], ⟨267, true, (126257/1000000)⟩⟩, ⟨.polynomial 40, [1, 90, 85], ⟨24, true, (44569/125000)⟩⟩, ⟨.polynomial 93, [44, 91, 5], ⟨34, true, (462977/1000000)⟩⟩, ⟨.polynomial 42, [35, 5, 14], ⟨39, true, (111893/250000)⟩⟩, ⟨.polynomial 43, [94, 92, 11], ⟨45, true, (403983/1000000)⟩⟩, ⟨.polynomial 44, [95, 50, 14], ⟨14, true, (21911/50000)⟩⟩]
def state69 : List Endpoint := [⟨14, true, (21911/50000)⟩, ⟨45, true, (403983/1000000)⟩, ⟨39, true, (111893/250000)⟩, ⟨34, true, (462977/1000000)⟩, ⟨24, true, (44569/125000)⟩, ⟨267, true, (126257/1000000)⟩, ⟨27, true, (21319/125000)⟩, ⟨248, true, (3237/15625)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 45, [95, 14, 50], ⟨48, true, (21203/50000)⟩⟩, ⟨.polynomial 46, [95, 93, 13], ⟨57, true, (343371/1000000)⟩⟩, ⟨.polynomial 94, [39, 10, 56], ⟨89, true, (227013/500000)⟩⟩, ⟨.polynomial 49, [28, 92, 20], ⟨239, true, (83767/200000)⟩⟩, ⟨.polynomial 50, [94, 9, 85], ⟨246, true, (312257/1000000)⟩⟩, ⟨.polynomial 103, [0, 71, 94], ⟨469, false, (235619/500000)⟩⟩, ⟨.polynomial 53, [40, 11, 55], ⟨127, true, (357001/1000000)⟩⟩, ⟨.polynomial 54, [12, 96, 60], ⟨279, true, (94283/250000)⟩⟩]
def state70 : List Endpoint := [⟨279, true, (94283/250000)⟩, ⟨127, true, (357001/1000000)⟩, ⟨469, false, (235619/500000)⟩, ⟨246, true, (312257/1000000)⟩, ⟨239, true, (83767/200000)⟩, ⟨89, true, (227013/500000)⟩, ⟨57, true, (343371/1000000)⟩, ⟨48, true, (21203/50000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 110, [32, 97, 62], ⟨289, true, (222761/500000)⟩⟩, ⟨.polynomial 95, [18, 27, 39], ⟨349, true, (114067/250000)⟩⟩, ⟨.polynomial 55, [95, 57, 22], ⟨356, true, (203503/500000)⟩⟩, ⟨.polynomial 56, [96, 29, 33], ⟨359, true, (441047/1000000)⟩⟩, ⟨.polynomial 57, [62, 42, 91], ⟨489, true, (411693/1000000)⟩⟩, ⟨.polynomial 111, [42], ⟨135, false, (218147/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [92, 104, 109, 20, 50, 80], ⟨279, false, (594401/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [93, 105, 110, 21, 15, 59], ⟨147, true, (43513/250000)⟩⟩]
def state71 : List Endpoint := [⟨147, true, (43513/250000)⟩, ⟨279, false, (594401/1000000)⟩, ⟨135, false, (218147/250000)⟩, ⟨489, true, (411693/1000000)⟩, ⟨359, true, (441047/1000000)⟩, ⟨356, true, (203503/500000)⟩, ⟨349, true, (114067/250000)⟩, ⟨289, true, (222761/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 5, 110, 54, 109, 43, 96], ⟨169, true, (2481/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [93, 102, 15, 65, 93], ⟨37, false, (110031/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [94, 103, 16, 66, 51, 90], ⟨78, false, (199293/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [95, 104, 17, 67, 21, 81], ⟨379, false, (330617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [96, 105, 18, 68, 30, 106], ⟨157, true, (246267/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [97, 106, 19, 69, 114, 48, 101], ⟨179, true, (116041/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [97, 106, 73, 60, 36, 74, 38], ⟨678, true, (58493/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [98, 107, 74, 61, 20, 44, 49], ⟨689, true, (43641/250000)⟩⟩]
def state72 : List Endpoint := [⟨689, true, (43641/250000)⟩, ⟨678, true, (58493/500000)⟩, ⟨179, true, (116041/1000000)⟩, ⟨157, true, (246267/1000000)⟩, ⟨379, false, (330617/1000000)⟩, ⟨78, false, (199293/500000)⟩, ⟨37, false, (110031/250000)⟩, ⟨169, true, (2481/25000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [98, 37, 118, 120, 27, 70], ⟨36, true, (17971/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [99, 38, 119, 121, 24, 70], ⟨68, true, (168031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [96, 110, 60, 51, 18, 44, 4], ⟨679, true, (4973/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [95, 42, 61, 22, 118, 114, 58], ⟨368, true, (108817/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [96, 12, 21, 118, 119, 115, 59], ⟨378, true, (97711/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [96, 110, 34, 119, 72, 40], ⟨479, true, (186757/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [96, 41, 119, 25, 37, 21], ⟨268, true, (180701/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [97, 42, 120, 26, 100, 21], ⟨369, false, (44553/125000)⟩⟩]
def state73 : List Endpoint := [⟨369, false, (44553/125000)⟩, ⟨268, true, (180701/1000000)⟩, ⟨479, true, (186757/1000000)⟩, ⟨378, true, (97711/1000000)⟩, ⟨368, true, (108817/1000000)⟩, ⟨679, true, (4973/31250)⟩, ⟨68, true, (168031/1000000)⟩, ⟨36, true, (17971/100000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨369, false, (44553/125000)⟩, ⟨268, true, (180701/1000000)⟩, ⟨479, true, (186757/1000000)⟩, ⟨378, true, (97711/1000000)⟩, ⟨368, true, (108817/1000000)⟩, ⟨679, true, (4973/31250)⟩, ⟨68, true, (168031/1000000)⟩, ⟨36, true, (17971/100000)⟩, ⟨689, true, (43641/250000)⟩, ⟨678, true, (58493/500000)⟩, ⟨179, true, (116041/1000000)⟩, ⟨157, true, (246267/1000000)⟩, ⟨379, false, (330617/1000000)⟩, ⟨78, false, (199293/500000)⟩, ⟨37, false, (110031/250000)⟩, ⟨169, true, (2481/25000)⟩, ⟨279, false, (594401/1000000)⟩, ⟨135, false, (218147/250000)⟩, ⟨489, true, (411693/1000000)⟩, ⟨359, true, (441047/1000000)⟩, ⟨356, true, (203503/500000)⟩, ⟨469, false, (235619/500000)⟩, ⟨246, true, (312257/1000000)⟩, ⟨239, true, (83767/200000)⟩, ⟨57, true, (343371/1000000)⟩, ⟨45, true, (403983/1000000)⟩, ⟨39, true, (111893/250000)⟩, ⟨24, true, (44569/125000)⟩, ⟨267, true, (126257/1000000)⟩, ⟨248, true, (3237/15625)⟩, ⟨69, true, (56937/500000)⟩, ⟨347, true, (1167/10000)⟩, ⟨15, true, (99187/500000)⟩, ⟨469, true, (12911/50000)⟩, ⟨567, true, (157371/1000000)⟩, ⟨78, true, (99411/500000)⟩, ⟨146, true, (21319/100000)⟩, ⟨178, true, (58229/500000)⟩, ⟨369, true, (154079/1000000)⟩, ⟨379, true, (153113/1000000)⟩, ⟨168, true, (114641/1000000)⟩, ⟨149, true, (53079/500000)⟩, ⟨579, true, (97467/500000)⟩, ⟨578, true, (117687/1000000)⟩, ⟨139, true, (30363/200000)⟩, ⟨129, true, (101801/1000000)⟩, ⟨345, true, (31853/250000)⟩, ⟨138, true, (687/5000)⟩, ⟨358, true, (102291/1000000)⟩, ⟨38, true, (10603/100000)⟩, ⟨17, true, (171767/500000)⟩, ⟨35, true, (151297/200000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 26, 27, 28, 30, 33, 34, 36, 37, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 55, 59, 60, 61, 63, 64, 65, 74, 78, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [60, 33, 83, 22, 62, 41], ⟨146, false, (216709/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [61, 34, 84, 23, 60, 56, 75], ⟨156, false, (227459/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [18, 7, 85, 30, 93, 52, 89], ⟨16, true, (66099/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [59, 45, 42, 82, 84, 80, 21], ⟨478, true, (132361/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [57, 77, 6, 0, 40, 44, 19], ⟨167, true, (119009/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [57, 78, 47, 48, 56, 54, 31], ⟨37, true, (254737/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [58, 79, 48, 49, 86, 53, 50], ⟨137, true, (199997/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [59, 80, 49, 50, 27, 11, 45], ⟨367, true, (157641/1000000)⟩⟩]
def state74 : List Endpoint := [⟨367, true, (157641/1000000)⟩, ⟨137, true, (199997/1000000)⟩, ⟨37, true, (254737/1000000)⟩, ⟨167, true, (119009/1000000)⟩, ⟨478, true, (132361/1000000)⟩, ⟨16, true, (66099/500000)⟩, ⟨156, false, (227459/500000)⟩, ⟨146, false, (216709/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 0, [94, 0], ⟨35, true, (757491/1000000)⟩⟩, ⟨.polynomial 59, [95, 18], ⟨58, true, (179209/250000)⟩⟩, ⟨.polynomial 60, [85, 5], ⟨124, true, (718859/1000000)⟩⟩, ⟨.polynomial 1, [86, 16], ⟨249, true, (379493/500000)⟩⟩, ⟨.polynomial 96, [6, 101, 43], ⟨34, true, (464437/1000000)⟩⟩, ⟨.polynomial 97, [20, 10, 91], ⟨13, true, (101227/250000)⟩⟩, ⟨.polynomial 62, [104, 11, 50], ⟨14, true, (109597/250000)⟩⟩, ⟨.polynomial 63, [104, 50, 11], ⟨48, true, (424183/1000000)⟩⟩]
def state75 : List Endpoint := [⟨48, true, (424183/1000000)⟩, ⟨14, true, (109597/250000)⟩, ⟨13, true, (101227/250000)⟩, ⟨34, true, (464437/1000000)⟩, ⟨249, true, (379493/500000)⟩, ⟨124, true, (718859/1000000)⟩, ⟨58, true, (179209/250000)⟩, ⟨35, true, (757491/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 64, [13, 102, 11], ⟨17, true, (344207/1000000)⟩⟩, ⟨.polynomial 66, [103, 47, 22], ⟨79, true, (36601/100000)⟩⟩, ⟨.polynomial 67, [24, 48, 26], ⟨89, true, (456469/1000000)⟩⟩, ⟨.polynomial 72, [47, 102, 24], ⟨279, true, (378393/1000000)⟩⟩, ⟨.polynomial 73, [21, 103, 28], ⟨289, true, (89653/200000)⟩⟩, ⟨.polynomial 74, [52, 13, 96], ⟨346, true, (367341/1000000)⟩⟩, ⟨.polynomial 75, [101, 14, 56], ⟨356, true, (102003/250000)⟩⟩, ⟨.polynomial 76, [98, 19, 32], ⟨468, true, (342347/1000000)⟩⟩]
def state76 : List Endpoint := [⟨468, true, (342347/1000000)⟩, ⟨356, true, (102003/250000)⟩, ⟨346, true, (367341/1000000)⟩, ⟨289, true, (89653/200000)⟩, ⟨279, true, (378393/1000000)⟩, ⟨89, true, (456469/1000000)⟩, ⟨79, true, (36601/100000)⟩, ⟨17, true, (344207/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 77, [35, 67, 61], ⟨158, true, (120103/250000)⟩⟩, ⟨.polynomial 6, [12, 113, 16, 115, 93], ⟨36, true, (90037/500000)⟩⟩, ⟨.polynomial 79, [116, 16, 10, 114, 94], ⟨68, true, (3363/20000)⟩⟩, ⟨.polynomial 80, [54, 72, 118, 15, 89], ⟨29, true, (121943/1000000)⟩⟩, ⟨.polynomial 105, [113, 16, 51, 57, 85], ⟨234, true, (179527/1000000)⟩⟩, ⟨.polynomial 7, [18, 112, 51, 74, 89], ⟨126, true, (112541/1000000)⟩⟩, ⟨.polynomial 8, [122, 78, 21, 115, 95], ⟨38, true, (106189/1000000)⟩⟩, ⟨.polynomial 9, [22, 112, 0, 77, 102], ⟨358, true, (102469/1000000)⟩⟩]
def state77 : List Endpoint := [⟨358, true, (102469/1000000)⟩, ⟨38, true, (106189/1000000)⟩, ⟨126, true, (112541/1000000)⟩, ⟨234, true, (179527/1000000)⟩, ⟨29, true, (121943/1000000)⟩, ⟨68, true, (3363/20000)⟩, ⟨36, true, (90037/500000)⟩, ⟨158, true, (120103/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 99, [18, 35, 1, 25, 46], ⟨138, true, (69073/500000)⟩⟩, ⟨.polynomial 12, [117, 66, 21, 108, 94], ⟨479, true, (186989/1000000)⟩⟩, ⟨.polynomial 100, [25, 111, 59, 2, 100], ⟨345, true, (63801/500000)⟩⟩, ⟨.polynomial 112, [26, 109, 67, 54, 52], ⟨59, true, (181/1000)⟩⟩, ⟨.polynomial 114, [127, 77, 123, 25, 103], ⟨129, true, (12737/125000)⟩⟩, ⟨.polynomial 16, [119, 52, 115, 78, 36], ⟨139, true, (152851/1000000)⟩⟩, ⟨.polynomial 115, [13, 53, 112, 78, 36], ⟨189, true, (128237/1000000)⟩⟩, ⟨.polynomial 106, [61, 77, 122, 17, 60], ⟨236, true, (174593/1000000)⟩⟩]
def state78 : List Endpoint := [⟨236, true, (174593/1000000)⟩, ⟨189, true, (128237/1000000)⟩, ⟨139, true, (152851/1000000)⟩, ⟨129, true, (12737/125000)⟩, ⟨59, true, (181/1000)⟩, ⟨345, true, (63801/500000)⟩, ⟨479, true, (186989/1000000)⟩, ⟨138, true, (69073/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨236, true, (174593/1000000)⟩, ⟨189, true, (128237/1000000)⟩, ⟨139, true, (152851/1000000)⟩, ⟨129, true, (12737/125000)⟩, ⟨59, true, (181/1000)⟩, ⟨345, true, (63801/500000)⟩, ⟨479, true, (186989/1000000)⟩, ⟨138, true, (69073/500000)⟩, ⟨358, true, (102469/1000000)⟩, ⟨38, true, (106189/1000000)⟩, ⟨126, true, (112541/1000000)⟩, ⟨234, true, (179527/1000000)⟩, ⟨29, true, (121943/1000000)⟩, ⟨68, true, (3363/20000)⟩, ⟨36, true, (90037/500000)⟩, ⟨468, true, (342347/1000000)⟩, ⟨356, true, (102003/250000)⟩, ⟨346, true, (367341/1000000)⟩, ⟨289, true, (89653/200000)⟩, ⟨279, true, (378393/1000000)⟩, ⟨89, true, (456469/1000000)⟩, ⟨79, true, (36601/100000)⟩, ⟨17, true, (344207/1000000)⟩, ⟨48, true, (424183/1000000)⟩, ⟨14, true, (109597/250000)⟩, ⟨249, true, (379493/500000)⟩, ⟨124, true, (718859/1000000)⟩, ⟨58, true, (179209/250000)⟩, ⟨35, true, (757491/1000000)⟩, ⟨367, true, (157641/1000000)⟩, ⟨137, true, (199997/1000000)⟩, ⟨37, true, (254737/1000000)⟩, ⟨167, true, (119009/1000000)⟩, ⟨478, true, (132361/1000000)⟩, ⟨16, true, (66099/500000)⟩, ⟨369, false, (44553/125000)⟩, ⟨378, true, (97711/1000000)⟩, ⟨368, true, (108817/1000000)⟩, ⟨679, true, (4973/31250)⟩, ⟨689, true, (43641/250000)⟩, ⟨179, true, (116041/1000000)⟩, ⟨379, false, (330617/1000000)⟩, ⟨78, false, (199293/500000)⟩, ⟨37, false, (110031/250000)⟩, ⟨169, true, (2481/25000)⟩, ⟨469, false, (235619/500000)⟩, ⟨246, true, (312257/1000000)⟩, ⟨57, true, (343371/1000000)⟩, ⟨45, true, (403983/1000000)⟩, ⟨24, true, (44569/125000)⟩, ⟨248, true, (3237/15625)⟩, ⟨15, true, (99187/500000)⟩, ⟨78, true, (99411/500000)⟩, ⟨379, true, (153113/1000000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 40, 43, 44, 45, 48, 50, 52, 53, 54, 55, 61, 62, 64, 65, 67, 69, 72, 75, 79, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 107, [46, 39, 85, 15, 45], ⟨268, true, (91617/500000)⟩⟩, ⟨.polynomial 113, [48, 37, 53, 82, 44], ⟨578, true, (59121/500000)⟩⟩, ⟨.polynomial 108, [49, 55, 23, 83, 45], ⟨579, true, (196793/1000000)⟩⟩, ⟨.polynomial 101, [12, 78, 23, 39, 45], ⟨389, true, (136677/1000000)⟩⟩, ⟨.polynomial 18, [29, 80, 7, 82, 64], ⟨149, true, (4253/40000)⟩⟩, ⟨.polynomial 21, [85, 32, 42, 56, 12, 95, 77], ⟨168, true, (23069/200000)⟩⟩, ⟨.polynomial 84, [42, 10, 81, 34, 2, 53, 74], ⟨379, true, (77047/500000)⟩⟩, ⟨.polynomial 23, [87, 32, 51, 18, 9, 53, 71], ⟨369, true, (9707/62500)⟩⟩]
def state79 : List Endpoint := [⟨369, true, (9707/62500)⟩, ⟨379, true, (77047/500000)⟩, ⟨168, true, (23069/200000)⟩, ⟨149, true, (4253/40000)⟩, ⟨389, true, (136677/1000000)⟩, ⟨579, true, (196793/1000000)⟩, ⟨578, true, (59121/500000)⟩, ⟨268, true, (91617/500000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 109, [83, 34, 9, 94, 48, 58, 70], ⟨178, true, (29327/250000)⟩⟩, ⟨.polynomial 25, [93, 94, 89, 34, 26, 12, 74], ⟨146, true, (53403/250000)⟩⟩, ⟨.polynomial 26, [85, 38, 30, 91, 31, 18, 68], ⟨78, true, (199741/1000000)⟩⟩, ⟨.polynomial 27, [59, 91, 101, 95, 103, 93, 82], ⟨456, true, (3406/15625)⟩⟩, ⟨.polynomial 28, [102, 42, 100, 94, 59, 92, 83], ⟨567, true, (19697/125000)⟩⟩, ⟨.polynomial 86, [59, 15, 98, 97, 38, 93, 79], ⟨469, true, (51863/200000)⟩⟩, ⟨.polynomial 87, [90, 28, 103, 30, 18, 94, 49], ⟨15, true, (200673/1000000)⟩⟩, ⟨.polynomial 88, [63, 51, 94, 46, 38, 96, 83], ⟨347, true, (7317/62500)⟩⟩]
def state80 : List Endpoint := [⟨347, true, (7317/62500)⟩, ⟨15, true, (200673/1000000)⟩, ⟨469, true, (51863/200000)⟩, ⟨567, true, (19697/125000)⟩, ⟨456, true, (3406/15625)⟩, ⟨78, true, (199741/1000000)⟩, ⟨146, true, (53403/250000)⟩, ⟨178, true, (29327/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 90, [65, 60, 40, 101, 109, 2, 80], ⟨69, true, (114399/1000000)⟩⟩, ⟨.polynomial 92, [28, 92, 100, 36, 104, 23, 58], ⟨248, true, (209537/1000000)⟩⟩, ⟨.polynomial 36, [67, 93, 104, 38, 109, 36, 73], ⟨27, true, (34423/200000)⟩⟩, ⟨.polynomial 39, [65, 94, 96, 37, 105, 58, 74], ⟨267, true, (127601/1000000)⟩⟩, ⟨.polynomial 40, [1, 111, 106], ⟨24, true, (71623/200000)⟩⟩, ⟨.polynomial 93, [52, 112, 5], ⟨34, true, (464809/1000000)⟩⟩, ⟨.polynomial 42, [36, 5, 14], ⟨39, true, (89957/200000)⟩⟩, ⟨.polynomial 43, [115, 113, 11], ⟨45, true, (25249/62500)⟩⟩]
def state81 : List Endpoint := [⟨45, true, (25249/62500)⟩, ⟨39, true, (89957/200000)⟩, ⟨34, true, (464809/1000000)⟩, ⟨24, true, (71623/200000)⟩, ⟨267, true, (127601/1000000)⟩, ⟨27, true, (34423/200000)⟩, ⟨248, true, (209537/1000000)⟩, ⟨69, true, (114399/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 44, [116, 58, 14], ⟨14, true, (43881/100000)⟩⟩, ⟨.polynomial 45, [116, 14, 58], ⟨48, true, (212551/500000)⟩⟩, ⟨.polynomial 46, [116, 114, 13], ⟨57, true, (42947/125000)⟩⟩, ⟨.polynomial 94, [40, 10, 66], ⟨89, true, (457113/1000000)⟩⟩, ⟨.polynomial 49, [28, 113, 20], ⟨239, true, (84581/200000)⟩⟩, ⟨.polynomial 50, [115, 9, 106], ⟨246, true, (313601/1000000)⟩⟩, ⟨.polynomial 103, [0, 92, 115], ⟨469, false, (234947/500000)⟩⟩, ⟨.polynomial 53, [41, 11, 63], ⟨127, true, (359151/1000000)⟩⟩]
def state82 : List Endpoint := [⟨127, true, (359151/1000000)⟩, ⟨469, false, (234947/500000)⟩, ⟨246, true, (313601/1000000)⟩, ⟨239, true, (84581/200000)⟩, ⟨89, true, (457113/1000000)⟩, ⟨57, true, (42947/125000)⟩, ⟨48, true, (212551/500000)⟩, ⟨14, true, (43881/100000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 54, [12, 117, 70], ⟨279, true, (379737/1000000)⟩⟩, ⟨.polynomial 110, [32, 118, 72], ⟨289, true, (225399/500000)⟩⟩, ⟨.polynomial 95, [18, 27, 40], ⟨349, true, (91631/200000)⟩⟩, ⟨.polynomial 55, [116, 64, 22], ⟨356, true, (408217/1000000)⟩⟩, ⟨.polynomial 56, [117, 29, 33], ⟨359, true, (443887/1000000)⟩⟩, ⟨.polynomial 57, [70, 43, 112], ⟨489, true, (8247/20000)⟩⟩, ⟨.polynomial 111, [43], ⟨135, false, (436199/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [113, 125, 130, 20, 51, 101], ⟨279, false, (18573/31250)⟩⟩]
def state83 : List Endpoint := [⟨279, false, (18573/31250)⟩, ⟨135, false, (436199/500000)⟩, ⟨489, true, (8247/20000)⟩, ⟨359, true, (443887/1000000)⟩, ⟨356, true, (408217/1000000)⟩, ⟨349, true, (91631/200000)⟩, ⟨289, true, (225399/500000)⟩, ⟨279, true, (379737/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨279, false, (18573/31250)⟩, ⟨135, false, (436199/500000)⟩, ⟨489, true, (8247/20000)⟩, ⟨359, true, (443887/1000000)⟩, ⟨356, true, (408217/1000000)⟩, ⟨349, true, (91631/200000)⟩, ⟨289, true, (225399/500000)⟩, ⟨279, true, (379737/1000000)⟩, ⟨127, true, (359151/1000000)⟩, ⟨469, false, (234947/500000)⟩, ⟨246, true, (313601/1000000)⟩, ⟨239, true, (84581/200000)⟩, ⟨89, true, (457113/1000000)⟩, ⟨57, true, (42947/125000)⟩, ⟨48, true, (212551/500000)⟩, ⟨14, true, (43881/100000)⟩, ⟨45, true, (25249/62500)⟩, ⟨39, true, (89957/200000)⟩, ⟨34, true, (464809/1000000)⟩, ⟨24, true, (71623/200000)⟩, ⟨267, true, (127601/1000000)⟩, ⟨27, true, (34423/200000)⟩, ⟨248, true, (209537/1000000)⟩, ⟨69, true, (114399/1000000)⟩, ⟨347, true, (7317/62500)⟩, ⟨15, true, (200673/1000000)⟩, ⟨469, true, (51863/200000)⟩, ⟨567, true, (19697/125000)⟩, ⟨456, true, (3406/15625)⟩, ⟨78, true, (199741/1000000)⟩, ⟨146, true, (53403/250000)⟩, ⟨178, true, (29327/250000)⟩, ⟨369, true, (9707/62500)⟩, ⟨379, true, (77047/500000)⟩, ⟨168, true, (23069/200000)⟩, ⟨149, true, (4253/40000)⟩, ⟨389, true, (136677/1000000)⟩, ⟨579, true, (196793/1000000)⟩, ⟨578, true, (59121/500000)⟩, ⟨236, true, (174593/1000000)⟩, ⟨189, true, (128237/1000000)⟩, ⟨139, true, (152851/1000000)⟩, ⟨129, true, (12737/125000)⟩, ⟨345, true, (63801/500000)⟩, ⟨138, true, (69073/500000)⟩, ⟨358, true, (102469/1000000)⟩, ⟨38, true, (106189/1000000)⟩, ⟨126, true, (112541/1000000)⟩, ⟨36, true, (90037/500000)⟩, ⟨17, true, (344207/1000000)⟩, ⟨249, true, (379493/500000)⟩, ⟨124, true, (718859/1000000)⟩, ⟨58, true, (179209/250000)⟩, ⟨35, true, (757491/1000000)⟩, ⟨37, true, (254737/1000000)⟩, ⟨16, true, (66099/500000)⟩, ⟨378, true, (97711/1000000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨145, false, (108412293/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12954968499/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 47, 48, 49, 50, 54, 62, 65, 66, 67, 68, 71, 74, 76, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [77, 89, 94, 21, 15, 51], ⟨147, true, (174217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 5, 94, 49, 93, 42, 80], ⟨169, true, (1987/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [77, 86, 15, 56, 77], ⟨37, false, (439919/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [78, 87, 16, 57, 49, 74], ⟨78, false, (199147/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [79, 88, 17, 58, 21, 65], ⟨379, false, (165103/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [80, 89, 18, 59, 30, 90], ⟨157, true, (49329/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [81, 90, 19, 60, 98, 47, 85], ⟨179, true, (5823/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [81, 90, 62, 55, 36, 63, 38], ⟨678, true, (23487/200000)⟩⟩]
def state84 : List Endpoint := [⟨678, true, (23487/200000)⟩, ⟨179, true, (5823/50000)⟩, ⟨157, true, (49329/200000)⟩, ⟨379, false, (165103/500000)⟩, ⟨78, false, (199147/500000)⟩, ⟨37, false, (439919/1000000)⟩, ⟨169, true, (1987/20000)⟩, ⟨147, true, (174217/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [82, 91, 63, 56, 20, 44, 48], ⟨689, true, (176269/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [82, 37, 102, 104, 27, 62], ⟨36, true, (180129/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [83, 38, 103, 105, 24, 62], ⟨68, true, (84143/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [80, 94, 58, 50, 18, 44, 4], ⟨679, true, (19997/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [79, 42, 59, 22, 102, 98, 56], ⟨368, true, (3411/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [80, 12, 21, 102, 103, 99, 57], ⟨378, true, (9779/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [80, 94, 34, 103, 64, 40], ⟨479, true, (18719/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [80, 41, 103, 25, 37, 21], ⟨268, true, (183523/1000000)⟩⟩]
def state85 : List Endpoint := [⟨268, true, (183523/1000000)⟩, ⟨479, true, (18719/100000)⟩, ⟨378, true, (9779/100000)⟩, ⟨368, true, (3411/31250)⟩, ⟨679, true, (19997/125000)⟩, ⟨68, true, (84143/500000)⟩, ⟨36, true, (180129/1000000)⟩, ⟨689, true, (176269/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [81, 42, 104, 26, 84, 21], ⟨369, false, (355069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [82, 43, 105, 27, 84, 52], ⟨146, false, (431851/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [83, 44, 106, 28, 82, 78, 97], ⟨156, false, (90703/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [19, 7, 107, 39, 115, 68, 111], ⟨16, true, (33077/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [81, 57, 53, 104, 106, 102, 22], ⟨478, true, (66221/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [79, 99, 6, 0, 51, 55, 19], ⟨167, true, (23867/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [79, 100, 59, 60, 75, 68, 39], ⟨37, true, (255651/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [80, 101, 60, 61, 108, 67, 64], ⟨137, true, (200703/1000000)⟩⟩]
def state86 : List Endpoint := [⟨137, true, (200703/1000000)⟩, ⟨37, true, (255651/1000000)⟩, ⟨167, true, (23867/200000)⟩, ⟨478, true, (66221/500000)⟩, ⟨16, true, (33077/250000)⟩, ⟨156, false, (90703/200000)⟩, ⟨146, false, (431851/1000000)⟩, ⟨369, false, (355069/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨137, true, (200703/1000000)⟩, ⟨37, true, (255651/1000000)⟩, ⟨167, true, (23867/200000)⟩, ⟨478, true, (66221/500000)⟩, ⟨16, true, (33077/250000)⟩, ⟨156, false, (90703/200000)⟩, ⟨146, false, (431851/1000000)⟩, ⟨369, false, (355069/1000000)⟩, ⟨268, true, (183523/1000000)⟩, ⟨378, true, (9779/100000)⟩, ⟨368, true, (3411/31250)⟩, ⟨679, true, (19997/125000)⟩, ⟨68, true, (84143/500000)⟩, ⟨36, true, (180129/1000000)⟩, ⟨689, true, (176269/1000000)⟩, ⟨678, true, (23487/200000)⟩, ⟨179, true, (5823/50000)⟩, ⟨157, true, (49329/200000)⟩, ⟨379, false, (165103/500000)⟩, ⟨78, false, (199147/500000)⟩, ⟨37, false, (439919/1000000)⟩, ⟨169, true, (1987/20000)⟩, ⟨135, false, (436199/500000)⟩, ⟨359, true, (443887/1000000)⟩, ⟨356, true, (408217/1000000)⟩, ⟨469, false, (234947/500000)⟩, ⟨246, true, (313601/1000000)⟩, ⟨239, true, (84581/200000)⟩, ⟨57, true, (42947/125000)⟩, ⟨45, true, (25249/62500)⟩, ⟨24, true, (71623/200000)⟩, ⟨267, true, (127601/1000000)⟩, ⟨248, true, (209537/1000000)⟩, ⟨69, true, (114399/1000000)⟩, ⟨347, true, (7317/62500)⟩, ⟨15, true, (200673/1000000)⟩, ⟨469, true, (51863/200000)⟩, ⟨567, true, (19697/125000)⟩, ⟨456, true, (3406/15625)⟩, ⟨78, true, (199741/1000000)⟩, ⟨146, true, (53403/250000)⟩, ⟨178, true, (29327/250000)⟩, ⟨369, true, (9707/62500)⟩, ⟨379, true, (77047/500000)⟩, ⟨168, true, (23069/200000)⟩, ⟨149, true, (4253/40000)⟩, ⟨579, true, (196793/1000000)⟩, ⟨578, true, (59121/500000)⟩, ⟨129, true, (12737/125000)⟩, ⟨345, true, (63801/500000)⟩, ⟨358, true, (102469/1000000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 27, 28, 33, 34, 35, 37, 40, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 66, 67, 69, 81, 82, 83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [51, 70, 46, 47, 24, 10, 42], ⟨367, true, (15829/100000)⟩⟩, ⟨.polynomial 0, [84, 0], ⟨35, true, (37907/50000)⟩⟩, ⟨.polynomial 59, [85, 17], ⟨58, true, (143457/200000)⟩⟩, ⟨.polynomial 60, [75, 5], ⟨124, true, (143837/200000)⟩⟩, ⟨.polynomial 1, [76, 15], ⟨249, true, (379913/500000)⟩⟩, ⟨.polynomial 96, [6, 91, 39], ⟨34, true, (465723/1000000)⟩⟩, ⟨.polynomial 97, [19, 10, 81], ⟨13, true, (405437/1000000)⟩⟩, ⟨.polynomial 62, [94, 11, 47], ⟨14, true, (10973/25000)⟩⟩]
def state87 : List Endpoint := [⟨14, true, (10973/25000)⟩, ⟨13, true, (405437/1000000)⟩, ⟨34, true, (465723/1000000)⟩, ⟨249, true, (379913/500000)⟩, ⟨124, true, (143837/200000)⟩, ⟨58, true, (143457/200000)⟩, ⟨35, true, (37907/50000)⟩, ⟨367, true, (15829/100000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 63, [94, 47, 11], ⟨48, true, (425183/1000000)⟩⟩, ⟨.polynomial 64, [13, 92, 11], ⟨17, true, (344643/1000000)⟩⟩, ⟨.polynomial 66, [93, 43, 21], ⟨79, true, (2939/8000)⟩⟩, ⟨.polynomial 67, [23, 44, 25], ⟨89, true, (229477/500000)⟩⟩, ⟨.polynomial 72, [43, 92, 23], ⟨279, true, (380577/1000000)⟩⟩, ⟨.polynomial 73, [21, 93, 27], ⟨289, true, (56599/125000)⟩⟩, ⟨.polynomial 74, [48, 13, 86], ⟨346, true, (184181/500000)⟩⟩, ⟨.polynomial 75, [91, 14, 52], ⟨356, true, (204433/500000)⟩⟩]
def state88 : List Endpoint := [⟨356, true, (204433/500000)⟩, ⟨346, true, (184181/500000)⟩, ⟨289, true, (56599/125000)⟩, ⟨279, true, (380577/1000000)⟩, ⟨89, true, (229477/500000)⟩, ⟨79, true, (2939/8000)⟩, ⟨17, true, (344643/1000000)⟩, ⟨48, true, (425183/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 76, [88, 19, 31], ⟨468, true, (342877/1000000)⟩⟩, ⟨.polynomial 77, [34, 64, 58], ⟨158, true, (96439/200000)⟩⟩, ⟨.polynomial 6, [12, 103, 16, 105, 83], ⟨36, true, (180359/1000000)⟩⟩, ⟨.polynomial 79, [106, 16, 10, 104, 84], ⟨68, true, (42091/250000)⟩⟩, ⟨.polynomial 80, [50, 68, 108, 15, 79], ⟨29, true, (122253/1000000)⟩⟩, ⟨.polynomial 105, [103, 16, 48, 53, 76], ⟨234, true, (181721/1000000)⟩⟩, ⟨.polynomial 7, [18, 102, 48, 70, 79], ⟨126, true, (56383/500000)⟩⟩, ⟨.polynomial 8, [112, 73, 21, 105, 85], ⟨38, true, (26573/250000)⟩⟩]
def state89 : List Endpoint := [⟨38, true, (26573/250000)⟩, ⟨126, true, (56383/500000)⟩, ⟨234, true, (181721/1000000)⟩, ⟨29, true, (122253/1000000)⟩, ⟨68, true, (42091/250000)⟩, ⟨36, true, (180359/1000000)⟩, ⟨158, true, (96439/200000)⟩, ⟨468, true, (342877/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 9, [22, 102, 0, 73, 92], ⟨358, true, (102583/1000000)⟩⟩, ⟨.polynomial 99, [18, 34, 1, 25, 45], ⟨138, true, (69309/500000)⟩⟩, ⟨.polynomial 12, [107, 62, 21, 98, 84], ⟨479, true, (37469/200000)⟩⟩, ⟨.polynomial 100, [25, 101, 56, 2, 90], ⟨345, true, (127723/1000000)⟩⟩, ⟨.polynomial 112, [26, 99, 63, 51, 50], ⟨59, true, (45731/250000)⟩⟩, ⟨.polynomial 114, [117, 74, 113, 25, 93], ⟨129, true, (101957/1000000)⟩⟩, ⟨.polynomial 16, [109, 51, 105, 75, 36], ⟨139, true, (153587/1000000)⟩⟩, ⟨.polynomial 115, [13, 52, 102, 75, 36], ⟨189, true, (64643/500000)⟩⟩]
def state90 : List Endpoint := [⟨189, true, (64643/500000)⟩, ⟨139, true, (153587/1000000)⟩, ⟨129, true, (101957/1000000)⟩, ⟨59, true, (45731/250000)⟩, ⟨345, true, (127723/1000000)⟩, ⟨479, true, (37469/200000)⟩, ⟨138, true, (69309/500000)⟩, ⟨358, true, (102583/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 106, [58, 74, 112, 17, 57], ⟨236, true, (88279/500000)⟩⟩, ⟨.polynomial 107, [59, 47, 113, 16, 58], ⟨268, true, (371/2000)⟩⟩, ⟨.polynomial 113, [62, 43, 73, 110, 54], ⟨578, true, (118599/1000000)⟩⟩, ⟨.polynomial 108, [63, 78, 24, 111, 55], ⟨579, true, (198011/1000000)⟩⟩, ⟨.polynomial 101, [12, 106, 24, 45, 55], ⟨389, true, (68751/500000)⟩⟩, ⟨.polynomial 18, [32, 108, 7, 110, 93], ⟨149, true, (106437/1000000)⟩⟩, ⟨.polynomial 21, [113, 35, 48, 73, 12, 123, 105], ⟨168, true, (23161/200000)⟩⟩, ⟨.polynomial 84, [48, 10, 109, 37, 2, 67, 102], ⟨379, true, (619/4000)⟩⟩]
def state91 : List Endpoint := [⟨379, true, (619/4000)⟩, ⟨168, true, (23161/200000)⟩, ⟨149, true, (106437/1000000)⟩, ⟨389, true, (68751/500000)⟩, ⟨579, true, (198011/1000000)⟩, ⟨578, true, (118599/1000000)⟩, ⟨268, true, (371/2000)⟩, ⟨236, true, (88279/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨379, true, (619/4000)⟩, ⟨168, true, (23161/200000)⟩, ⟨149, true, (106437/1000000)⟩, ⟨389, true, (68751/500000)⟩, ⟨579, true, (198011/1000000)⟩, ⟨578, true, (118599/1000000)⟩, ⟨268, true, (371/2000)⟩, ⟨236, true, (88279/500000)⟩, ⟨189, true, (64643/500000)⟩, ⟨139, true, (153587/1000000)⟩, ⟨129, true, (101957/1000000)⟩, ⟨59, true, (45731/250000)⟩, ⟨345, true, (127723/1000000)⟩, ⟨479, true, (37469/200000)⟩, ⟨138, true, (69309/500000)⟩, ⟨358, true, (102583/1000000)⟩, ⟨38, true, (26573/250000)⟩, ⟨126, true, (56383/500000)⟩, ⟨234, true, (181721/1000000)⟩, ⟨29, true, (122253/1000000)⟩, ⟨68, true, (42091/250000)⟩, ⟨36, true, (180359/1000000)⟩, ⟨356, true, (204433/500000)⟩, ⟨346, true, (184181/500000)⟩, ⟨289, true, (56599/125000)⟩, ⟨279, true, (380577/1000000)⟩, ⟨89, true, (229477/500000)⟩, ⟨79, true, (2939/8000)⟩, ⟨17, true, (344643/1000000)⟩, ⟨48, true, (425183/1000000)⟩, ⟨14, true, (10973/25000)⟩, ⟨249, true, (379913/500000)⟩, ⟨124, true, (143837/200000)⟩, ⟨58, true, (143457/200000)⟩, ⟨35, true, (37907/50000)⟩, ⟨367, true, (15829/100000)⟩, ⟨137, true, (200703/1000000)⟩, ⟨37, true, (255651/1000000)⟩, ⟨167, true, (23867/200000)⟩, ⟨478, true, (66221/500000)⟩, ⟨16, true, (33077/250000)⟩, ⟨369, false, (355069/1000000)⟩, ⟨378, true, (9779/100000)⟩, ⟨679, true, (19997/125000)⟩, ⟨689, true, (176269/1000000)⟩, ⟨179, true, (5823/50000)⟩, ⟨379, false, (165103/500000)⟩, ⟨169, true, (1987/20000)⟩, ⟨246, true, (313601/1000000)⟩, ⟨57, true, (42947/125000)⟩, ⟨45, true, (25249/62500)⟩, ⟨24, true, (71623/200000)⟩, ⟨248, true, (209537/1000000)⟩, ⟨456, true, (3406/15625)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 47, 49, 51, 54, 56, 58, 61, 66, 68, 69, 70, 72, 78, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 23, [78, 31, 47, 18, 9, 48, 62], ⟨369, true, (15617/100000)⟩⟩, ⟨.polynomial 109, [74, 33, 9, 85, 46, 53, 61], ⟨178, true, (117867/1000000)⟩⟩, ⟨.polynomial 25, [84, 85, 80, 33, 25, 12, 65], ⟨146, true, (53471/250000)⟩⟩, ⟨.polynomial 26, [76, 37, 29, 82, 30, 18, 60], ⟨78, true, (200369/1000000)⟩⟩, ⟨.polynomial 28, [92, 40, 90, 84, 53, 82, 73], ⟨567, true, (19713/125000)⟩⟩, ⟨.polynomial 86, [53, 14, 88, 87, 36, 83, 69], ⟨469, true, (52019/200000)⟩⟩, ⟨.polynomial 87, [80, 27, 93, 28, 17, 84, 47], ⟨15, true, (202241/1000000)⟩⟩, ⟨.polynomial 88, [57, 49, 84, 44, 36, 86, 73], ⟨347, true, (117311/1000000)⟩⟩]
def state92 : List Endpoint := [⟨347, true, (117311/1000000)⟩, ⟨15, true, (202241/1000000)⟩, ⟨469, true, (52019/200000)⟩, ⟨567, true, (19713/125000)⟩, ⟨78, true, (200369/1000000)⟩, ⟨146, true, (53471/250000)⟩, ⟨178, true, (117867/1000000)⟩, ⟨369, true, (15617/100000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 90, [59, 55, 38, 91, 99, 2, 70], ⟨69, true, (2869/25000)⟩⟩, ⟨.polynomial 92, [27, 82, 90, 34, 94, 22, 55], ⟨248, true, (211131/1000000)⟩⟩, ⟨.polynomial 36, [61, 83, 94, 36, 99, 34, 65], ⟨27, true, (34657/200000)⟩⟩, ⟨.polynomial 39, [59, 84, 86, 35, 95, 55, 66], ⟨267, true, (25727/200000)⟩⟩, ⟨.polynomial 40, [1, 101, 96], ⟨24, true, (71857/200000)⟩⟩, ⟨.polynomial 93, [50, 102, 5], ⟨34, true, (232981/500000)⟩⟩, ⟨.polynomial 42, [35, 5, 13], ⟨39, true, (451289/1000000)⟩⟩, ⟨.polynomial 44, [105, 55, 12], ⟨14, true, (54899/125000)⟩⟩]
def state93 : List Endpoint := [⟨14, true, (54899/125000)⟩, ⟨39, true, (451289/1000000)⟩, ⟨34, true, (232981/500000)⟩, ⟨24, true, (71857/200000)⟩, ⟨267, true, (25727/200000)⟩, ⟨27, true, (34657/200000)⟩, ⟨248, true, (211131/1000000)⟩, ⟨69, true, (2869/25000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 45, [105, 12, 55], ⟨48, true, (425811/1000000)⟩⟩, ⟨.polynomial 46, [105, 103, 12], ⟨57, true, (42963/125000)⟩⟩, ⟨.polynomial 94, [38, 9, 62], ⟨89, true, (459393/1000000)⟩⟩, ⟨.polynomial 49, [26, 102, 18], ⟨239, true, (6652/15625)⟩⟩, ⟨.polynomial 50, [104, 8, 95], ⟨246, true, (62927/200000)⟩⟩, ⟨.polynomial 103, [0, 81, 104], ⟨469, false, (23443/50000)⟩⟩, ⟨.polynomial 53, [39, 10, 60], ⟨127, true, (11273/31250)⟩⟩, ⟨.polynomial 54, [11, 106, 66], ⟨279, true, (381611/1000000)⟩⟩]
def state94 : List Endpoint := [⟨279, true, (381611/1000000)⟩, ⟨127, true, (11273/31250)⟩, ⟨469, false, (23443/50000)⟩, ⟨246, true, (62927/200000)⟩, ⟨239, true, (6652/15625)⟩, ⟨89, true, (459393/1000000)⟩, ⟨57, true, (42963/125000)⟩, ⟨48, true, (425811/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 110, [30, 107, 68], ⟨289, true, (454769/1000000)⟩⟩, ⟨.polynomial 95, [17, 25, 38], ⟨349, true, (229703/500000)⟩⟩, ⟨.polynomial 55, [105, 61, 21], ⟨356, true, (204497/500000)⟩⟩, ⟨.polynomial 56, [106, 27, 31], ⟨359, true, (445761/1000000)⟩⟩, ⟨.polynomial 57, [67, 41, 101], ⟨489, true, (412787/1000000)⟩⟩, ⟨.polynomial 116, [34, 33, 102], ⟨589, true, (40961/100000)⟩⟩, ⟨.polynomial 111, [42], ⟨135, false, (872277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [103, 115, 120, 20, 50, 91], ⟨279, false, (59429/100000)⟩⟩]
def state95 : List Endpoint := [⟨279, false, (59429/100000)⟩, ⟨135, false, (872277/1000000)⟩, ⟨589, true, (40961/100000)⟩, ⟨489, true, (412787/1000000)⟩, ⟨359, true, (445761/1000000)⟩, ⟨356, true, (204497/500000)⟩, ⟨349, true, (229703/500000)⟩, ⟨289, true, (454769/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [104, 116, 121, 21, 16, 64], ⟨147, true, (43581/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [103, 6, 121, 54, 120, 42, 107], ⟨169, true, (24857/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [104, 113, 16, 71, 104], ⟨37, false, (439791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [105, 114, 17, 72, 51, 101], ⟨78, false, (39811/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [106, 115, 18, 73, 21, 93], ⟨379, false, (20621/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [107, 116, 19, 74, 124, 46, 111], ⟨179, true, (58379/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [107, 116, 78, 59, 34, 80, 36], ⟨678, true, (117731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [108, 117, 79, 60, 20, 42, 47], ⟨689, true, (22181/125000)⟩⟩]
def state96 : List Endpoint := [⟨689, true, (22181/125000)⟩, ⟨678, true, (117731/1000000)⟩, ⟨179, true, (58379/500000)⟩, ⟨379, false, (20621/62500)⟩, ⟨78, false, (39811/100000)⟩, ⟨37, false, (439791/1000000)⟩, ⟨169, true, (24857/250000)⟩, ⟨147, true, (43581/250000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨689, true, (22181/125000)⟩, ⟨678, true, (117731/1000000)⟩, ⟨179, true, (58379/500000)⟩, ⟨379, false, (20621/62500)⟩, ⟨78, false, (39811/100000)⟩, ⟨37, false, (439791/1000000)⟩, ⟨169, true, (24857/250000)⟩, ⟨147, true, (43581/250000)⟩, ⟨279, false, (59429/100000)⟩, ⟨135, false, (872277/1000000)⟩, ⟨589, true, (40961/100000)⟩, ⟨489, true, (412787/1000000)⟩, ⟨359, true, (445761/1000000)⟩, ⟨356, true, (204497/500000)⟩, ⟨349, true, (229703/500000)⟩, ⟨289, true, (454769/1000000)⟩, ⟨279, true, (381611/1000000)⟩, ⟨127, true, (11273/31250)⟩, ⟨469, false, (23443/50000)⟩, ⟨246, true, (62927/200000)⟩, ⟨239, true, (6652/15625)⟩, ⟨57, true, (42963/125000)⟩, ⟨48, true, (425811/1000000)⟩, ⟨39, true, (451289/1000000)⟩, ⟨34, true, (232981/500000)⟩, ⟨24, true, (71857/200000)⟩, ⟨267, true, (25727/200000)⟩, ⟨248, true, (211131/1000000)⟩, ⟨69, true, (2869/25000)⟩, ⟨347, true, (117311/1000000)⟩, ⟨15, true, (202241/1000000)⟩, ⟨469, true, (52019/200000)⟩, ⟨567, true, (19713/125000)⟩, ⟨78, true, (200369/1000000)⟩, ⟨146, true, (53471/250000)⟩, ⟨369, true, (15617/100000)⟩, ⟨379, true, (619/4000)⟩, ⟨168, true, (23161/200000)⟩, ⟨149, true, (106437/1000000)⟩, ⟨579, true, (198011/1000000)⟩, ⟨578, true, (118599/1000000)⟩, ⟨236, true, (88279/500000)⟩, ⟨139, true, (153587/1000000)⟩, ⟨129, true, (101957/1000000)⟩, ⟨345, true, (127723/1000000)⟩, ⟨138, true, (69309/500000)⟩, ⟨358, true, (102583/1000000)⟩, ⟨38, true, (26573/250000)⟩, ⟨126, true, (56383/500000)⟩, ⟨17, true, (344643/1000000)⟩, ⟨249, true, (379913/500000)⟩, ⟨58, true, (143457/200000)⟩, ⟨35, true, (37907/50000)⟩, ⟨45, true, (25249/62500)⟩, ⟨456, true, (3406/15625)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨459, false, (87262729/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 44, 45, 47, 49, 50, 52, 54, 55, 56, 57, 68, 71, 73, 74, 90, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [69, 54, 89, 91, 24, 52], ⟨36, true, (90197/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [70, 55, 90, 92, 23, 52], ⟨68, true, (21057/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 81, 50, 43, 18, 38, 4], ⟨679, true, (16057/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 37, 51, 22, 89, 85, 48], ⟨368, true, (7/64)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [67, 11, 21, 89, 90, 86, 49], ⟨378, true, (1223/12500)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [67, 81, 31, 90, 55, 36], ⟨479, true, (5859/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [67, 37, 90, 25, 33, 21], ⟨268, true, (3713/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [68, 38, 91, 26, 71, 21], ⟨369, false, (5532/15625)⟩⟩]
def state97 : List Endpoint := [⟨369, false, (5532/15625)⟩, ⟨268, true, (3713/20000)⟩, ⟨479, true, (5859/31250)⟩, ⟨378, true, (1223/12500)⟩, ⟨368, true, (7/64)⟩, ⟨679, true, (16057/100000)⟩, ⟨68, true, (21057/125000)⟩, ⟨36, true, (90197/500000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [69, 39, 92, 27, 71, 46], ⟨146, false, (107663/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, true⟩, [70, 40, 93, 28, 69, 66], ⟨569, false, (439681/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [18, 7, 94, 36, 102, 59, 98], ⟨16, true, (132379/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [69, 50, 47, 91, 93, 89, 22], ⟨478, true, (8281/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [68, 86, 6, 0, 46, 49, 18], ⟨167, true, (1868/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [68, 87, 52, 53, 65, 60, 36], ⟨37, true, (4004/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [69, 88, 53, 54, 95, 59, 56], ⟨137, true, (50291/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [70, 89, 54, 55, 28, 11, 50], ⟨367, true, (6349/40000)⟩⟩]
def state98 : List Endpoint := [⟨367, true, (6349/40000)⟩, ⟨137, true, (50291/250000)⟩, ⟨37, true, (4004/15625)⟩, ⟨167, true, (1868/15625)⟩, ⟨478, true, (8281/62500)⟩, ⟨16, true, (132379/1000000)⟩, ⟨569, false, (439681/1000000)⟩, ⟨146, false, (107663/250000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 0, [103, 0], ⟨35, true, (30343/40000)⟩⟩, ⟨.polynomial 59, [104, 18], ⟨58, true, (717581/1000000)⟩⟩, ⟨.polynomial 60, [94, 5], ⟨124, true, (359701/500000)⟩⟩, ⟨.polynomial 1, [95, 16], ⟨249, true, (38021/50000)⟩⟩, ⟨.polynomial 96, [6, 110, 49], ⟨34, true, (466567/1000000)⟩⟩, ⟨.polynomial 97, [20, 10, 100], ⟨13, true, (405773/1000000)⟩⟩, ⟨.polynomial 62, [113, 11, 56], ⟨14, true, (439263/1000000)⟩⟩, ⟨.polynomial 63, [113, 56, 11], ⟨48, true, (85173/200000)⟩⟩]
def state99 : List Endpoint := [⟨48, true, (85173/200000)⟩, ⟨14, true, (439263/1000000)⟩, ⟨13, true, (405773/1000000)⟩, ⟨34, true, (466567/1000000)⟩, ⟨249, true, (38021/50000)⟩, ⟨124, true, (359701/500000)⟩, ⟨58, true, (717581/1000000)⟩, ⟨35, true, (30343/40000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 64, [13, 111, 11], ⟨17, true, (344931/1000000)⟩⟩, ⟨.polynomial 66, [112, 53, 22], ⟨79, true, (36833/100000)⟩⟩, ⟨.polynomial 67, [24, 54, 26], ⟨89, true, (57583/125000)⟩⟩, ⟨.polynomial 72, [53, 111, 24], ⟨279, true, (76441/200000)⟩⟩, ⟨.polynomial 73, [21, 112, 28], ⟨289, true, (228049/500000)⟩⟩, ⟨.polynomial 74, [58, 13, 105], ⟨346, true, (92259/250000)⟩⟩, ⟨.polynomial 75, [110, 14, 62], ⟨356, true, (409429/1000000)⟩⟩, ⟨.polynomial 76, [107, 19, 32], ⟨468, true, (343227/1000000)⟩⟩]
def state100 : List Endpoint := [⟨468, true, (343227/1000000)⟩, ⟨356, true, (409429/1000000)⟩, ⟨346, true, (92259/250000)⟩, ⟨289, true, (228049/500000)⟩, ⟨279, true, (76441/200000)⟩, ⟨89, true, (57583/125000)⟩, ⟨79, true, (36833/100000)⟩, ⟨17, true, (344931/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨468, true, (343227/1000000)⟩, ⟨356, true, (409429/1000000)⟩, ⟨346, true, (92259/250000)⟩, ⟨289, true, (228049/500000)⟩, ⟨279, true, (76441/200000)⟩, ⟨89, true, (57583/125000)⟩, ⟨79, true, (36833/100000)⟩, ⟨17, true, (344931/1000000)⟩, ⟨48, true, (85173/200000)⟩, ⟨14, true, (439263/1000000)⟩, ⟨13, true, (405773/1000000)⟩, ⟨34, true, (466567/1000000)⟩, ⟨249, true, (38021/50000)⟩, ⟨124, true, (359701/500000)⟩, ⟨58, true, (717581/1000000)⟩, ⟨35, true, (30343/40000)⟩, ⟨367, true, (6349/40000)⟩, ⟨137, true, (50291/250000)⟩, ⟨37, true, (4004/15625)⟩, ⟨167, true, (1868/15625)⟩, ⟨478, true, (8281/62500)⟩, ⟨16, true, (132379/1000000)⟩, ⟨569, false, (439681/1000000)⟩, ⟨146, false, (107663/250000)⟩, ⟨369, false, (5532/15625)⟩, ⟨378, true, (1223/12500)⟩, ⟨368, true, (7/64)⟩, ⟨679, true, (16057/100000)⟩, ⟨689, true, (22181/125000)⟩, ⟨179, true, (58379/500000)⟩, ⟨379, false, (20621/62500)⟩, ⟨78, false, (39811/100000)⟩, ⟨37, false, (439791/1000000)⟩, ⟨169, true, (24857/250000)⟩, ⟨135, false, (872277/1000000)⟩, ⟨589, true, (40961/100000)⟩, ⟨359, true, (445761/1000000)⟩, ⟨469, false, (23443/50000)⟩, ⟨246, true, (62927/200000)⟩, ⟨239, true, (6652/15625)⟩, ⟨57, true, (42963/125000)⟩, ⟨24, true, (71857/200000)⟩, ⟨248, true, (211131/1000000)⟩, ⟨15, true, (202241/1000000)⟩, ⟨469, true, (52019/200000)⟩, ⟨78, true, (200369/1000000)⟩, ⟨369, true, (15617/100000)⟩, ⟨379, true, (619/4000)⟩, ⟨149, true, (106437/1000000)⟩, ⟨129, true, (101957/1000000)⟩, ⟨345, true, (127723/1000000)⟩, ⟨358, true, (102583/1000000)⟩, ⟨45, true, (25249/62500)⟩, ⟨456, true, (3406/15625)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51631161403/63001000000)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 32, 34, 35, 36, 37, 38, 41, 42, 44, 50, 51, 52, 53, 57, 59, 62, 63, 65, 67, 68, 70, 75, 76, 78, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 6, [11, 87, 15, 89, 67], ⟨36, true, (180547/1000000)⟩⟩, ⟨.polynomial 79, [90, 15, 9, 88, 68], ⟨68, true, (42127/250000)⟩⟩, ⟨.polynomial 80, [43, 51, 92, 14, 63], ⟨29, true, (122477/1000000)⟩⟩, ⟨.polynomial 105, [87, 15, 42, 45, 60], ⟨234, true, (183233/1000000)⟩⟩, ⟨.polynomial 7, [17, 86, 42, 53, 63], ⟨126, true, (112931/1000000)⟩⟩, ⟨.polynomial 8, [96, 56, 20, 89, 69], ⟨38, true, (106359/1000000)⟩⟩, ⟨.polynomial 9, [21, 86, 0, 56, 76], ⟨358, true, (51329/500000)⟩⟩, ⟨.polynomial 99, [17, 32, 1, 24, 39], ⟨138, true, (138921/1000000)⟩⟩]
def state101 : List Endpoint := [⟨138, true, (138921/1000000)⟩, ⟨358, true, (51329/500000)⟩, ⟨38, true, (106359/1000000)⟩, ⟨126, true, (112931/1000000)⟩, ⟨234, true, (183233/1000000)⟩, ⟨29, true, (122477/1000000)⟩, ⟨68, true, (42127/250000)⟩, ⟨36, true, (180547/1000000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 12, [91, 52, 20, 82, 68], ⟨479, true, (187597/1000000)⟩⟩, ⟨.polynomial 100, [24, 85, 61, 2, 74], ⟨345, true, (31951/250000)⟩⟩, ⟨.polynomial 112, [25, 83, 53, 46, 44], ⟨59, true, (46057/250000)⟩⟩, ⟨.polynomial 114, [101, 59, 97, 24, 77], ⟨129, true, (101997/1000000)⟩⟩, ⟨.polynomial 16, [93, 45, 89, 60, 35], ⟨139, true, (154141/1000000)⟩⟩, ⟨.polynomial 106, [51, 59, 95, 15, 50], ⟨236, true, (177999/1000000)⟩⟩, ⟨.polynomial 107, [52, 42, 96, 14, 51], ⟨268, true, (187159/1000000)⟩⟩, ⟨.polynomial 113, [55, 40, 60, 93, 47], ⟨578, true, (59417/500000)⟩⟩]
def state102 : List Endpoint := [⟨578, true, (59417/500000)⟩, ⟨268, true, (187159/1000000)⟩, ⟨236, true, (177999/1000000)⟩, ⟨139, true, (154141/1000000)⟩, ⟨129, true, (101997/1000000)⟩, ⟨59, true, (46057/250000)⟩, ⟨345, true, (31951/250000)⟩, ⟨479, true, (187597/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 108, [56, 63, 22, 94, 48], ⟨579, true, (49707/250000)⟩⟩, ⟨.polynomial 101, [11, 89, 22, 42, 48], ⟨389, true, (138059/1000000)⟩⟩, ⟨.polynomial 18, [30, 91, 6, 93, 76], ⟨149, true, (21303/200000)⟩⟩, ⟨.polynomial 117, [92, 47, 54, 52, 41], ⟨189, true, (130161/1000000)⟩⟩, ⟨.polynomial 21, [97, 34, 46, 63, 12, 107, 89], ⟨168, true, (23223/200000)⟩⟩, ⟨.polynomial 84, [46, 10, 93, 36, 3, 61, 86], ⟨379, true, (15519/100000)⟩⟩, ⟨.polynomial 23, [99, 34, 55, 18, 9, 60, 83], ⟨369, true, (156801/1000000)⟩⟩, ⟨.polynomial 109, [95, 36, 3, 106, 52, 65, 82], ⟨178, true, (118267/1000000)⟩⟩]
def state103 : List Endpoint := [⟨178, true, (118267/1000000)⟩, ⟨369, true, (156801/1000000)⟩, ⟨379, true, (15519/100000)⟩, ⟨168, true, (23223/200000)⟩, ⟨189, true, (130161/1000000)⟩, ⟨149, true, (21303/200000)⟩, ⟨389, true, (138059/1000000)⟩, ⟨579, true, (49707/250000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 25, [105, 106, 101, 36, 26, 12, 86], ⟨146, true, (53517/250000)⟩⟩, ⟨.polynomial 26, [97, 40, 30, 103, 31, 18, 81], ⟨78, true, (200801/1000000)⟩⟩, ⟨.polynomial 28, [113, 43, 111, 105, 66, 103, 94], ⟨567, true, (157787/1000000)⟩⟩, ⟨.polynomial 86, [65, 14, 109, 108, 39, 104, 90], ⟨469, true, (260683/1000000)⟩⟩, ⟨.polynomial 87, [101, 27, 114, 29, 17, 105, 52], ⟨15, true, (40673/200000)⟩⟩, ⟨.polynomial 88, [81, 54, 105, 47, 37, 107, 94], ⟨347, true, (117471/1000000)⟩⟩, ⟨.polynomial 90, [71, 63, 39, 112, 120, 2, 91], ⟨69, true, (7189/62500)⟩⟩, ⟨.polynomial 92, [27, 103, 111, 35, 115, 22, 61], ⟨248, true, (10613/50000)⟩⟩]
def state104 : List Endpoint := [⟨248, true, (10613/50000)⟩, ⟨69, true, (7189/62500)⟩, ⟨347, true, (117471/1000000)⟩, ⟨15, true, (40673/200000)⟩, ⟨469, true, (260683/1000000)⟩, ⟨567, true, (157787/1000000)⟩, ⟨78, true, (200801/1000000)⟩, ⟨146, true, (53517/250000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨248, true, (10613/50000)⟩, ⟨69, true, (7189/62500)⟩, ⟨347, true, (117471/1000000)⟩, ⟨15, true, (40673/200000)⟩, ⟨469, true, (260683/1000000)⟩, ⟨567, true, (157787/1000000)⟩, ⟨78, true, (200801/1000000)⟩, ⟨146, true, (53517/250000)⟩, ⟨178, true, (118267/1000000)⟩, ⟨369, true, (156801/1000000)⟩, ⟨379, true, (15519/100000)⟩, ⟨168, true, (23223/200000)⟩, ⟨189, true, (130161/1000000)⟩, ⟨149, true, (21303/200000)⟩, ⟨389, true, (138059/1000000)⟩, ⟨579, true, (49707/250000)⟩, ⟨578, true, (59417/500000)⟩, ⟨268, true, (187159/1000000)⟩, ⟨236, true, (177999/1000000)⟩, ⟨139, true, (154141/1000000)⟩, ⟨345, true, (31951/250000)⟩, ⟨479, true, (187597/1000000)⟩, ⟨138, true, (138921/1000000)⟩, ⟨358, true, (51329/500000)⟩, ⟨38, true, (106359/1000000)⟩, ⟨126, true, (112931/1000000)⟩, ⟨29, true, (122477/1000000)⟩, ⟨68, true, (42127/250000)⟩, ⟨36, true, (180547/1000000)⟩, ⟨289, true, (228049/500000)⟩, ⟨89, true, (57583/125000)⟩, ⟨17, true, (344931/1000000)⟩, ⟨249, true, (38021/50000)⟩, ⟨124, true, (359701/500000)⟩, ⟨58, true, (717581/1000000)⟩, ⟨35, true, (30343/40000)⟩, ⟨367, true, (6349/40000)⟩, ⟨37, true, (4004/15625)⟩, ⟨167, true, (1868/15625)⟩, ⟨478, true, (8281/62500)⟩, ⟨16, true, (132379/1000000)⟩, ⟨378, true, (1223/12500)⟩, ⟨679, true, (16057/100000)⟩, ⟨689, true, (22181/125000)⟩, ⟨246, true, (62927/200000)⟩, ⟨24, true, (71857/200000)⟩, ⟨456, true, (3406/15625)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (38778333772573/62750000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 29, 30, 31, 35, 37, 39, 44, 45, 46, 47, 48, 50, 51, 52, 53, 57, 59, 60, 70, 73, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 36, [45, 62, 72, 30, 77, 29, 48], ⟨27, true, (174129/1000000)⟩⟩, ⟨.polynomial 39, [45, 63, 65, 30, 73, 44, 49], ⟨267, true, (32347/250000)⟩⟩, ⟨.polynomial 93, [39, 79, 4], ⟨34, true, (466727/1000000)⟩⟩, ⟨.polynomial 42, [31, 4, 12], ⟨39, true, (113093/250000)⟩⟩, ⟨.polynomial 44, [82, 44, 11], ⟨14, true, (439447/1000000)⟩⟩, ⟨.polynomial 45, [82, 11, 44], ⟨48, true, (426297/1000000)⟩⟩, ⟨.polynomial 46, [82, 80, 11], ⟨57, true, (343787/1000000)⟩⟩, ⟨.polynomial 94, [34, 8, 50], ⟨89, true, (23049/50000)⟩⟩]
def state105 : List Endpoint := [⟨89, true, (23049/50000)⟩, ⟨57, true, (343787/1000000)⟩, ⟨48, true, (426297/1000000)⟩, ⟨14, true, (439447/1000000)⟩, ⟨39, true, (113093/250000)⟩, ⟨34, true, (466727/1000000)⟩, ⟨267, true, (32347/250000)⟩, ⟨27, true, (174129/1000000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 50, [80, 6, 72], ⟨246, true, (78847/250000)⟩⟩, ⟨.polynomial 53, [34, 7, 47], ⟨127, true, (361871/1000000)⟩⟩, ⟨.polynomial 54, [8, 81, 52], ⟨279, true, (191479/500000)⟩⟩, ⟨.polynomial 110, [28, 82, 54], ⟨289, true, (457607/1000000)⟩⟩, ⟨.polynomial 55, [79, 48, 17], ⟨356, true, (51189/125000)⟩⟩, ⟨.polynomial 56, [80, 23, 28], ⟨359, true, (223509/500000)⟩⟩, ⟨.polynomial 57, [53, 35, 76], ⟨489, true, (413093/1000000)⟩⟩, ⟨.polynomial 111, [35], ⟨135, false, (218049/250000)⟩⟩]
def state106 : List Endpoint := [⟨135, false, (218049/250000)⟩, ⟨489, true, (413093/1000000)⟩, ⟨359, true, (223509/500000)⟩, ⟨356, true, (51189/125000)⟩, ⟨289, true, (457607/1000000)⟩, ⟨279, true, (191479/500000)⟩, ⟨127, true, (361871/1000000)⟩, ⟨246, true, (78847/250000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 2,9, false⟩, [77, 88, 93, 15, 42, 66], ⟨279, false, (37141/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [78, 89, 94, 16, 12, 50], ⟨147, true, (34879/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 5, 94, 46, 93, 37, 81], ⟨169, true, (99487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [79, 86, 12, 56, 79], ⟨37, false, (109927/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [80, 87, 13, 57, 44, 76], ⟨78, false, (39799/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [81, 88, 14, 58, 96, 40, 84], ⟨179, true, (116981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [81, 88, 62, 50, 28, 63, 30], ⟨678, true, (7371/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [82, 89, 63, 51, 15, 37, 35], ⟨689, true, (178361/1000000)⟩⟩]
def state107 : List Endpoint := [⟨689, true, (178361/1000000)⟩, ⟨678, true, (7371/62500)⟩, ⟨179, true, (116981/1000000)⟩, ⟨78, false, (39799/100000)⟩, ⟨37, false, (109927/250000)⟩, ⟨169, true, (99487/1000000)⟩, ⟨147, true, (34879/200000)⟩, ⟨279, false, (37141/62500)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [82, 70, 100, 102, 21, 59], ⟨36, true, (180571/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [83, 71, 101, 103, 19, 59], ⟨68, true, (42143/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [80, 92, 51, 44, 15, 36, 4], ⟨679, true, (80499/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [79, 34, 52, 18, 100, 96, 49], ⟨368, true, (109523/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [80, 10, 18, 100, 101, 97, 50], ⟨378, true, (6117/62500)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [80, 93, 27, 101, 61, 33], ⟨479, true, (37541/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [80, 34, 101, 21, 30, 18], ⟨268, true, (93591/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [81, 35, 102, 22, 83, 44], ⟨146, false, (429779/1000000)⟩⟩]
def state108 : List Endpoint := [⟨146, false, (429779/1000000)⟩, ⟨268, true, (93591/500000)⟩, ⟨479, true, (37541/200000)⟩, ⟨378, true, (6117/62500)⟩, ⟨368, true, (109523/1000000)⟩, ⟨679, true, (80499/500000)⟩, ⟨68, true, (42143/250000)⟩, ⟨36, true, (180571/1000000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨146, false, (429779/1000000)⟩, ⟨268, true, (93591/500000)⟩, ⟨479, true, (37541/200000)⟩, ⟨378, true, (6117/62500)⟩, ⟨368, true, (109523/1000000)⟩, ⟨679, true, (80499/500000)⟩, ⟨68, true, (42143/250000)⟩, ⟨36, true, (180571/1000000)⟩, ⟨689, true, (178361/1000000)⟩, ⟨678, true, (7371/62500)⟩, ⟨78, false, (39799/100000)⟩, ⟨37, false, (109927/250000)⟩, ⟨169, true, (99487/1000000)⟩, ⟨279, false, (37141/62500)⟩, ⟨135, false, (218049/250000)⟩, ⟨489, true, (413093/1000000)⟩, ⟨359, true, (223509/500000)⟩, ⟨356, true, (51189/125000)⟩, ⟨246, true, (78847/250000)⟩, ⟨57, true, (343787/1000000)⟩, ⟨39, true, (113093/250000)⟩, ⟨267, true, (32347/250000)⟩, ⟨69, true, (7189/62500)⟩, ⟨347, true, (117471/1000000)⟩, ⟨15, true, (40673/200000)⟩, ⟨469, true, (260683/1000000)⟩, ⟨146, true, (53517/250000)⟩, ⟨369, true, (156801/1000000)⟩, ⟨379, true, (15519/100000)⟩, ⟨168, true, (23223/200000)⟩, ⟨149, true, (21303/200000)⟩, ⟨579, true, (49707/250000)⟩, ⟨578, true, (59417/500000)⟩, ⟨139, true, (154141/1000000)⟩, ⟨138, true, (138921/1000000)⟩, ⟨358, true, (51329/500000)⟩, ⟨38, true, (106359/1000000)⟩, ⟨17, true, (344931/1000000)⟩, ⟨35, true, (30343/40000)⟩, ⟨589, false, (10664199257/15750250000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (158398284577669/251000000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 23, 25, 28, 30, 33, 34, 35, 36, 39, 41, 42, 43, 45, 47, 48, 51, 54, 55, 56, 63, 67, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [13, 5, 60, 21, 68, 37, 64], ⟨16, true, (66213/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [42, 32, 29, 57, 59, 55, 16], ⟨478, true, (66267/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [42, 53, 4, 0, 28, 31, 14], ⟨167, true, (59851/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [42, 54, 34, 35, 41, 39, 23], ⟨37, true, (8021/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [43, 55, 35, 36, 61, 38, 37], ⟨137, true, (8059/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [44, 56, 36, 37, 22, 9, 32], ⟨367, true, (6361/40000)⟩⟩, ⟨.polynomial 0, [69, 0], ⟨35, true, (6071/8000)⟩⟩, ⟨.polynomial 59, [70, 16], ⟨58, true, (358893/500000)⟩⟩]
def state109 : List Endpoint := [⟨58, true, (358893/500000)⟩, ⟨35, true, (6071/8000)⟩, ⟨367, true, (6361/40000)⟩, ⟨137, true, (8059/40000)⟩, ⟨37, true, (8021/31250)⟩, ⟨167, true, (59851/500000)⟩, ⟨478, true, (66267/500000)⟩, ⟨16, true, (66213/500000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 60, [61, 5], ⟨124, true, (11243/15625)⟩⟩, ⟨.polynomial 1, [62, 14], ⟨249, true, (47553/62500)⟩⟩, ⟨.polynomial 96, [6, 76, 33], ⟨34, true, (467143/1000000)⟩⟩, ⟨.polynomial 97, [18, 10, 66], ⟨13, true, (405997/1000000)⟩⟩, ⟨.polynomial 66, [75, 34, 17], ⟨79, true, (184511/500000)⟩⟩, ⟨.polynomial 67, [19, 35, 21], ⟨89, true, (461957/1000000)⟩⟩, ⟨.polynomial 73, [15, 74, 22], ⟨289, true, (458543/1000000)⟩⟩, ⟨.polynomial 74, [38, 9, 68], ⟨346, true, (46187/125000)⟩⟩]
def state110 : List Endpoint := [⟨346, true, (46187/125000)⟩, ⟨289, true, (458543/1000000)⟩, ⟨89, true, (461957/1000000)⟩, ⟨79, true, (184511/500000)⟩, ⟨13, true, (405997/1000000)⟩, ⟨34, true, (467143/1000000)⟩, ⟨249, true, (47553/62500)⟩, ⟨124, true, (11243/15625)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 6, [5, 81, 9, 83, 64], ⟨36, true, (180677/1000000)⟩⟩, ⟨.polynomial 8, [86, 52, 10, 79, 62], ⟨38, true, (53203/500000)⟩⟩, ⟨.polynomial 99, [6, 21, 0, 13, 29], ⟨138, true, (139123/1000000)⟩⟩, ⟨.polynomial 12, [80, 44, 9, 72, 61], ⟨479, true, (23473/125000)⟩⟩, ⟨.polynomial 112, [13, 72, 44, 36, 34], ⟨59, true, (37029/200000)⟩⟩, ⟨.polynomial 114, [89, 51, 85, 12, 68], ⟨129, true, (4081/40000)⟩⟩, ⟨.polynomial 16, [81, 34, 77, 52, 22], ⟨139, true, (154549/1000000)⟩⟩, ⟨.polynomial 108, [42, 51, 10, 79, 34], ⟨579, true, (39877/200000)⟩⟩]
def state111 : List Endpoint := [⟨579, true, (39877/200000)⟩, ⟨139, true, (154549/1000000)⟩, ⟨129, true, (4081/40000)⟩, ⟨59, true, (37029/200000)⟩, ⟨479, true, (23473/125000)⟩, ⟨138, true, (139123/1000000)⟩, ⟨38, true, (53203/500000)⟩, ⟨36, true, (180677/1000000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def kept112 : List Endpoint := [⟨579, true, (39877/200000)⟩, ⟨139, true, (154549/1000000)⟩, ⟨129, true, (4081/40000)⟩, ⟨59, true, (37029/200000)⟩, ⟨479, true, (23473/125000)⟩, ⟨138, true, (139123/1000000)⟩, ⟨38, true, (53203/500000)⟩, ⟨36, true, (180677/1000000)⟩, ⟨346, true, (46187/125000)⟩, ⟨289, true, (458543/1000000)⟩, ⟨89, true, (461957/1000000)⟩, ⟨249, true, (47553/62500)⟩, ⟨58, true, (358893/500000)⟩, ⟨35, true, (6071/8000)⟩, ⟨367, true, (6361/40000)⟩, ⟨137, true, (8059/40000)⟩, ⟨478, true, (66267/500000)⟩, ⟨378, true, (6117/62500)⟩, ⟨368, true, (109523/1000000)⟩, ⟨689, true, (178361/1000000)⟩, ⟨78, false, (39799/100000)⟩, ⟨246, true, (78847/250000)⟩, ⟨57, true, (343787/1000000)⟩, ⟨15, true, (40673/200000)⟩, ⟨489, false, (42936329453/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨246, false, (6349189188267/12550000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (144299279/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142587707/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked112 : references state111 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 17, 18, 19, 22, 27, 28, 32, 34, 42, 43, 48, 64, 65, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 91] = some kept112 := by decide +kernel

def steps112 : List Step := [⟨.polynomial 101, [6, 33, 10, 17, 20], ⟨389, true, (69233/500000)⟩⟩, ⟨.polynomial 21, [38, 13, 19, 24, 6, 47, 33], ⟨168, true, (116333/1000000)⟩⟩, ⟨.polynomial 84, [19, 5, 35, 15, 1, 24, 31], ⟨379, true, (9719/62500)⟩⟩, ⟨.polynomial 25, [44, 45, 40, 14, 11, 5, 30], ⟨146, true, (214197/1000000)⟩⟩, ⟨.polynomial 28, [50, 19, 48, 43, 26, 41, 35], ⟨567, true, (157843/1000000)⟩⟩, ⟨.polynomial 86, [26, 6, 47, 46, 16, 42, 33], ⟨469, true, (130557/500000)⟩⟩, ⟨.polynomial 39, [27, 39, 41, 15, 49, 25, 30], ⟨267, true, (129949/1000000)⟩⟩, ⟨.polynomial 55, [45, 21, 2], ⟨356, true, (102467/250000)⟩⟩]
def state112 : List Endpoint := [⟨356, true, (102467/250000)⟩, ⟨267, true, (129949/1000000)⟩, ⟨469, true, (130557/500000)⟩, ⟨567, true, (157843/1000000)⟩, ⟨146, true, (214197/1000000)⟩, ⟨379, true, (9719/62500)⟩, ⟨168, true, (116333/1000000)⟩, ⟨389, true, (69233/500000)⟩] ++ kept112
theorem checked112 : replayWithCorners facts clauses kept112 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 57, [24, 12, 41], ⟨489, true, (206659/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [41, 1, 55, 16, 54, 10, 43], ⟨169, true, (9953/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,9, false⟩, [36, 45, 3, 53, 21, 4], ⟨479, true, (187863/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [36, 11, 8, 49, 51, 47, 2], ⟨478, true, (132561/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [36, 45, 1, 0, 8, 10, 2], ⟨167, true, (119809/1000000)⟩⟩]
def state113 : List Endpoint := [⟨167, true, (119809/1000000)⟩, ⟨478, true, (132561/1000000)⟩, ⟨479, true, (187863/1000000)⟩, ⟨169, true, (9953/100000)⟩, ⟨489, true, (206659/500000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor2 : Polynomial := [((42540907/55220000),[]), (-1,[6]), (-1,[7])]
def factor3 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor4 : Polynomial := [(1,[8]), (-1,[6]), ((-53415059/189000000),[])]
def factor5 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation6
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
end CoordinateRelation6
def factor6 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), (-2,[6, 9]), (1,[3, 6]), (1,[9]), (2,[7, 8]), (-1,[7]), (-1,[3, 8]), (-1,[8, 13]), (1,[6, 13]), (1,[9, 12]), (-1,[7, 12]), ((-10137/20000),[])]
namespace CoordinateRelation7
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (1,[(2,6,7)]), (-1,[(5,6,7)])]
end CoordinateRelation7
def factor7 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[1, 9]), (1,[1, 7]), (1,[6]), (1,[4, 9]), (-1,[4, 7]), (-1,[8])]
def factor8 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-132561/1000000),[])]
def factor16 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[0]), ((-31/251),[])]
def factor19 : Polynomial := [(1,[1]), ((-31/251),[])]
def factor20 : Polynomial := [(-1,[1]), ((109879/250000),[])]
def factor21 : Polynomial := [(1,[3]), ((-560991/1000000),[])]
def factor22 : Polynomial := [(-1,[4]), ((220/251),[])]
def factor23 : Polynomial := [(-1,[7]), ((110777/200000),[])]
def factor24 : Polynomial := [(1,[9]), ((-325511/1000000),[])]
def factor25 : Polynomial := [(1,[11]), ((-31/251),[])]
def factor26 : Polynomial := [(-1,[13]), (1,[])]
def factor27 : Polynomial := [(1,[12]), ((-31/251),[])]
def factor28 : Polynomial := [(1,[2]), ((-673589/1000000),[])]
def factor29 : Polynomial := [(-1,[2]), ((220/251),[])]
def factor30 : Polynomial := [(1,[4]), ((-560991/1000000),[])]
def factor31 : Polynomial := [(1,[6]), ((-43301/200000),[])]
def factor32 : Polynomial := [(-1,[8]), ((156699/200000),[])]
def factor33 : Polynomial := [(-1,[10]), (1,[])]
def factor34 : Polynomial := [(-1,[5]), ((220/251),[])]
def factor35 : Polynomial := [(-1,[9]), ((83581/125000),[])]
def factor36 : Polynomial := [(1,[5]), ((-618377/1000000),[])]
def factor37 : Polynomial := [(-1,[6]), ((108657/250000),[])]
def factor38 : Polynomial := [(1,[7]), ((-311223/1000000),[])]
def factor39 : Polynomial := [(1,[8]), ((-126321/250000),[])]
def factor40 : Polynomial := [(-1,[12]), ((331341/1000000),[])]
def factor41 : Polynomial := [(-1,[11]), ((407201/1000000),[])]
def factor42 : Polynomial := [(-1,[3]), ((220/251),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40, .physical 41, .physical 42], [(28,[18, 19]), (45,[20, 21]), (100,[18, 22]), (40,[19, 23]), (28,[19, 24]), (51,[19, 25]), (29,[20, 26]), (21,[18, 27]), (35,[28, 21]), (86,[29, 25]), (28,[21, 30]), (24,[21, 31]), (13,[21, 32]), (74,[21, 33]), (17,[21, 27]), (34,[22, 34]), (28,[30, 35]), (34,[30, 26]), (20,[36, 31]), (22,[34, 37]), (56,[34, 27]), (29,[31, 26]), (29,[38, 27]), (4,[39, 25]), (4,[24, 33]), (26,[39, 26]), (26,[24, 27]), (43,[33, 26]), (8,[25, 40]), (34,[41, 27]), (51,[0]), (21,[1]), (100,[2, 42]), (43,[3, 29]), (35,[4, 18]), (11,[5]), (100,[5, 38]), (17,[6]), (28,[7]), (69,[8]), (72,[9]), (72,[10]), (35,[11]), (12,[12]), (35,[13]), (43,[14]), (39,[15]), (34,[16]), (43,[17])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state113, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t3
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hh : h ≤ ((220/251) : ℝ) := by
      have hbnd := (hbox 5).2
      norm_num [Box.upper,Stage1.terminalBox,coords,physical] at hbnd
      linarith only [hbnd]
    have hc : c ≤ ((220/251) : ℝ) := by
      have hbnd := (hbox 2).2
      norm_num [Box.upper,Stage1.terminalBox,coords,physical] at hbnd
      linarith only [hbnd]
    have he := (p.sum_separation hh hc).1
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    linarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hd := p.ha_separation.1 (Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel))
    have hp : 0 ≤ (X 1).1-(X 0).1 := by linarith only [hd]
    have hu := hb (⟨14, false, (189/251)⟩) (by decide +kernel)
    change areaVars W (areaIndex (0,4,1)) ≤ (((189/251):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨167, true, (119809/1000000)⟩) (by decide +kernel)
    change (((119809/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,1)) at hl
    rw [← signed_areaVars_index (6,7,1) true hs (by decide) (by decide +kernel)] at hl
    have hr := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,0)) at hr
    rw [← signed_areaVars_index (6,7,0) false hs (by decide) (by decide +kernel)] at hr
    have hbnd : h-a ≤ (((189/251):ℚ):ℝ) := by
      norm_num [sgArea,Bracket.eval,sarea,vertices,sixConfig,nConfig] at hu ⊢
      linarith only [hu]
    have he := ha_line_difference a h (X 0) (X 1)
    have hm := mul_le_mul_of_nonneg_right hbnd hp
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hr he hm ⊢
    nlinarith only [hl,hr,he,hm]
  · have he := p.contact_order
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation6.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [CoordinateRelation6.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation6.terms) hs (by decide +kernel) hr
    unfold factor6
    norm_num [CoordinateRelation6.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation7.terms (by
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
      norm_num [CoordinateRelation7.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation7.terms) hs (by decide +kernel) hr
    unfold factor7
    norm_num [CoordinateRelation7.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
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
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (132561/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((132561/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (31/251) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (31/251) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (109879/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (560991/1000000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (110777/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (325511/1000000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (31/251) ≤ coords a h b c e f X 11 := by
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
  · have hbnd := (hbox 12).1
    have h' : (31/251) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (673589/1000000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (560991/1000000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (43301/200000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (156699/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (83581/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (618377/1000000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (108657/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (311223/1000000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (126321/250000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (331341/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (407201/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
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
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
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
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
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
  have hkept112 := retain_endpoints hstate111 retainChecked112
  have hstate112 := replayWithCorners_sound hs hx hr hkept112 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  exact weighted_false p hbox hs hstate113


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmpppmpppm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS
  exact Stage2.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmpppmm
