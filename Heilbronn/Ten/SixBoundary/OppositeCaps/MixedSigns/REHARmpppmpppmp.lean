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

/-! The scalar contradiction of the HA/RE route Rmpppmpppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmpppmp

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

def facts : List SFact := [Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨189, false, (154497570811341/251000000000000)⟩, ⟨568, false, (8371170289/12600200000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (153264018811341/251000000000000)⟩, ⟨138, false, (77584627185781/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (5972380859/12600200000)⟩, ⟨128, false, (25953938553/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41467976077429/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (4862933249/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (26027671309/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨39, false, (51520328839/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51829950391/63001000000)⟩, ⟨24, false, (163233181871539/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (166663967/1575025000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (46472144497607/125500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmpppmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (154497570811341/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((154497570811341/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,8) true (8371170289/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((8371170289/12600200000))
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
    cap_seed hs (4,6,8) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 4 6 8 true
              [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,6,8) false (5972380859/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 2 6 8 false
              [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((5972380859/12600200000))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (2,4,5) true (41467976077429/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41467976077429/62750000000000))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (4862933249/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((4862933249/12600200000))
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
    cap_seed hs (0,4,9) true (26027671309/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((26027671309/31500500000))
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
    cap_seed hs (0,2,4) true (163233181871539/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((163233181871539/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (166663967/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpppmpppm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-166663967/1575025000))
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,9)]), (-1,[(4,6,7)]), (-1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(1,[45, 68]), (-1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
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
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (1,[246, 147]), (-1,[247, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,2,3,6,9⟩
def clause : Clause := [[(-1,[238, 689]), (-1,[268, 389]), (1,[289, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨9,0,2,6,8⟩
def clause : Clause := [[(-1,[29, 689]), (1,[69, 289]), (-1,[89, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨9,2,3,1,8⟩
def clause : Clause := [[(-1,[239, 189]), (-1,[129, 389]), (1,[289, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨9,2,4,6,8⟩
def clause : Clause := [[(-1,[249, 689]), (-1,[269, 489]), (1,[289, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 3 2 1 8 9
def clause : Clause := [[(1,[128, 39]), (-1,[189, 23]), (-1,[289, 13]), (-1,[129, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (-1,[136, 24]), (-1,[126, 34]), (1,[236, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 4 2 6 8 9
def clause : Clause := [[(1,[268, 49]), (-1,[689, 24]), (-1,[289, 46]), (-1,[269, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 4 3 5 7 9
def clause : Clause := [[(-1,[357, 49]), (1,[579, 34]), (-1,[379, 45]), (-1,[359, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 0 5 1 7 8 9
def clause : Clause := [[(-1,[178, 59]), (-1,[789, 15]), (-1,[189, 57]), (1,[179, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 2 3 1 7 8 9
def clause : Clause := [[(-1,[178, 239]), (-1,[789, 123]), (1,[189, 237]), (-1,[179, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (1,[456, 13]), (-1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 6 0 1 8 9
def clause : Clause := [[(1,[18, 369]), (-1,[189, 36]), (-1,[89, 136]), (-1,[19, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 8 2 4 6 9
def clause : Clause := [[(-1,[246, 389]), (-1,[469, 238]), (-1,[269, 348]), (1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 4 7 2 6 8 9
def clause : Clause := [[(1,[268, 479]), (-1,[689, 247]), (-1,[289, 467]), (-1,[269, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 1 8 2 4 6 9
def clause : Clause := [[(-1,[246, 189]), (1,[469, 128]), (-1,[269, 148]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 1 8 4 6 7 9
def clause : Clause := [[(-1,[467, 189]), (1,[679, 148]), (-1,[479, 168]), (-1,[469, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 1 9 0 5 7 8
def clause : Clause := [[(-1,[57, 189]), (-1,[578, 19]), (-1,[78, 159]), (1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (-1,[289, 67]), (1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 7 8 2 4 6 9
def clause : Clause := [[(-1,[246, 789]), (1,[469, 278]), (-1,[269, 478]), (-1,[249, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.supportPent (4,8,3,2,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C76

namespace C77
def terms : SignedPoly := [((-10137/20000),[]), (1,[(5,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C78

namespace C79
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C79

namespace C80
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,0,7,8,9⟩
def clause : Clause := [[(-1,[67, 689]), (1,[68, 679]), (-1,[69, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,2,3,4,6⟩
def clause : Clause := [[(-1,[237, 467]), (-1,[247, 367]), (1,[267, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 4 2 3 6 9
def clause : Clause := [[(1,[236, 49]), (-1,[369, 24]), (-1,[269, 34]), (-1,[239, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (-1,[678, 29]), (-1,[78, 269]), (1,[68, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 1 8 2 4 6 7
def clause : Clause := [[(-1,[246, 178]), (-1,[467, 128]), (1,[267, 148]), (-1,[247, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.supportPent (8,4,5,9,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(1,[236, 469]), (-1,[246, 369]), (-1,[269, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,2,4,8,9⟩
def clause : Clause := [[(-1,[246, 689]), (1,[268, 469]), (-1,[269, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,2,5,8,9⟩
def clause : Clause := [[(-1,[256, 689]), (1,[268, 569]), (-1,[269, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (-1,[368, 169]), (1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,2,4,6,8⟩
def clause : Clause := [[(-1,[247, 678]), (1,[267, 478]), (-1,[278, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,5,6,8,9⟩
def clause : Clause := [[(-1,[567, 789]), (1,[578, 679]), (-1,[579, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨8,3,1,6,9⟩
def clause : Clause := [[(1,[138, 689]), (-1,[368, 189]), (-1,[389, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 2 6 0 1 8 9
def clause : Clause := [[(-1,[18, 269]), (-1,[189, 26]), (1,[89, 126]), (-1,[19, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 2 9 3 1 6 8
def clause : Clause := [[(-1,[136, 289]), (1,[168, 239]), (-1,[368, 129]), (-1,[138, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 2 9 4 1 6 8
def clause : Clause := [[(1,[146, 289]), (-1,[168, 249]), (-1,[468, 129]), (-1,[148, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.supportQuad (2,4,6,0) [7] true 0
def clause : Clause := [(rel.index facts true).getD []]
end C127

namespace C128
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(-1,[26, 678]), (-1,[67, 268]), (1,[68, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (-1,[68, 269]), (1,[69, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨7,0,2,4,9⟩
def clause : Clause := [[(1,[27, 479]), (-1,[47, 279]), (-1,[79, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨7,0,2,6,8⟩
def clause : Clause := [[(-1,[27, 678]), (-1,[67, 278]), (1,[78, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨8,2,6,7,9⟩
def clause : Clause := [[(-1,[268, 789]), (1,[278, 689]), (-1,[289, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨8,3,6,7,9⟩
def clause : Clause := [[(-1,[368, 789]), (1,[378, 689]), (-1,[389, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 0 4 2 6 7 8
def clause : Clause := [[(1,[267, 48]), (-1,[678, 24]), (-1,[278, 46]), (-1,[268, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 3 5 0 1 8 9
def clause : Clause := [[(-1,[18, 359]), (-1,[189, 35]), (1,[89, 135]), (-1,[19, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(-1,[246, 678]), (1,[267, 468]), (-1,[268, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(-1,[246, 679]), (1,[267, 469]), (-1,[269, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨7,0,2,4,6⟩
def clause : Clause := [[(1,[27, 467]), (-1,[47, 267]), (-1,[67, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨8,2,1,6,9⟩
def clause : Clause := [[(1,[128, 689]), (-1,[268, 189]), (-1,[289, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 0 4 6 7 8 9
def clause : Clause := [[(-1,[678, 49]), (-1,[789, 46]), (-1,[689, 47]), (1,[679, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 0 7 2 6 8 9
def clause : Clause := [[(1,[268, 79]), (-1,[689, 27]), (-1,[289, 67]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 2 4 0 6 7 9
def clause : Clause := [[(-1,[67, 249]), (-1,[679, 24]), (1,[79, 246]), (-1,[69, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 1 8 0 2 6 7
def clause : Clause := [[(-1,[26, 178]), (1,[267, 18]), (-1,[67, 128]), (-1,[27, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 2) (W 4) (W 9) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C76.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 5) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C76.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C77.terms (by
      have hS := p.triangle_spread (i := 5) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 5) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 5) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C77.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C78.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C78.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C79.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C79.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C80.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 2) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C80.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (2,4,6,0) [7] true 0 (by decide +kernel) (by decide +kernel),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 42], ⟨679, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [87, 84, 48], ⟨45, true, (36477/125000)⟩⟩, ⟨.polynomial 2, [15, 72, 64], ⟨469, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [98, 84, 96, 90, 33], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [94, 87, 93, 90, 31], ⟨36, true, (149777/1000000)⟩⟩, ⟨.polynomial 5, [94, 82, 93, 85, 33], ⟨15, true, (110653/1000000)⟩⟩, ⟨.polynomial 6, [92, 87, 90, 89, 33], ⟨68, true, (136929/1000000)⟩⟩, ⟨.polynomial 7, [101, 70, 99, 74, 22], ⟨29, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨29, true, (103239/1000000)⟩, ⟨68, true, (136929/1000000)⟩, ⟨15, true, (110653/1000000)⟩, ⟨36, true, (149777/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨469, false, (100899/200000)⟩, ⟨45, true, (36477/125000)⟩, ⟨679, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [79, 70, 78, 71, 21], ⟨126, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [79, 70, 77, 71, 22], ⟨268, true, (230777/1000000)⟩⟩, ⟨.polynomial 10, [105, 63, 99, 83, 29], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 11, [100, 67, 0, 71, 42], ⟨358, true, (18609/200000)⟩⟩, ⟨.polynomial 12, [86, 68, 85, 71, 18], ⟨234, true, (61137/500000)⟩⟩, ⟨.polynomial 13, [0, 56, 84, 69, 22], ⟨248, true, (56279/500000)⟩⟩, ⟨.polynomial 14, [0, 59, 81, 60, 30], ⟨489, true, (56753/500000)⟩⟩, ⟨.polynomial 15, [86, 57, 84, 59, 29], ⟨147, true, (140951/1000000)⟩⟩]
def state1 : List Endpoint := [⟨147, true, (140951/1000000)⟩, ⟨489, true, (56753/500000)⟩, ⟨248, true, (56279/500000)⟩, ⟨234, true, (61137/500000)⟩, ⟨358, true, (18609/200000)⟩, ⟨38, true, (243/2500)⟩, ⟨268, true, (230777/1000000)⟩, ⟨126, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [105, 55, 10, 68, 23], ⟨59, true, (54429/500000)⟩⟩, ⟨.polynomial 17, [99, 5, 98, 71, 47], ⟨578, true, (51627/500000)⟩⟩, ⟨.polynomial 18, [99, 63, 1, 64, 45], ⟨589, true, (22597/200000)⟩⟩, ⟨.polynomial 19, [107, 58, 96, 74, 24], ⟨15, true, (124689/1000000)⟩⟩, ⟨.polynomial 20, [16, 68, 95, 93, 30], ⟨38, true, (53249/500000)⟩⟩, ⟨.polynomial 21, [0, 67, 102, 77, 46], ⟨358, true, (98867/1000000)⟩⟩, ⟨.polynomial 22, [1, 58, 100, 70, 42], ⟨138, true, (122709/1000000)⟩⟩, ⟨.polynomial 23, [101, 56, 98, 60, 23], ⟨78, true, (14701/100000)⟩⟩]
def state2 : List Endpoint := [⟨78, true, (14701/100000)⟩, ⟨138, true, (122709/1000000)⟩, ⟨358, true, (98867/1000000)⟩, ⟨38, true, (53249/500000)⟩, ⟨15, true, (124689/1000000)⟩, ⟨589, true, (22597/200000)⟩, ⟨578, true, (51627/500000)⟩, ⟨59, true, (54429/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [97, 58, 14, 72, 34], ⟨368, true, (51531/500000)⟩⟩, ⟨.polynomial 25, [17, 61, 102, 86, 45], ⟨129, true, (53249/500000)⟩⟩, ⟨.polynomial 26, [18, 60, 101, 88, 36], ⟨69, true, (53249/500000)⟩⟩, ⟨.polynomial 27, [104, 8, 102, 66, 27], ⟨59, true, (121927/1000000)⟩⟩, ⟨.polynomial 28, [100, 64, 2, 76, 38], ⟨139, true, (122709/1000000)⟩⟩, ⟨.polynomial 29, [96, 63, 91, 14, 39], ⟨469, true, (232953/1000000)⟩⟩, ⟨.polynomial 30, [66, 125, 91, 118, 4, 9, 58], ⟨128, true, (282371/1000000)⟩⟩, ⟨.polynomial 31, [105, 117, 82, 125, 22, 121, 57], ⟨236, true, (119687/1000000)⟩⟩]
def state3 : List Endpoint := [⟨236, true, (119687/1000000)⟩, ⟨128, true, (282371/1000000)⟩, ⟨469, true, (232953/1000000)⟩, ⟨139, true, (122709/1000000)⟩, ⟨59, true, (121927/1000000)⟩, ⟨69, true, (53249/500000)⟩, ⟨129, true, (53249/500000)⟩, ⟨368, true, (51531/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [66, 126, 93, 118, 94, 116, 43], ⟨49, true, (355133/1000000)⟩⟩, ⟨.polynomial 33, [87, 0, 82, 31, 85, 118, 64], ⟨579, true, (104673/1000000)⟩⟩, ⟨.polynomial 34, [71, 123, 84, 14, 11, 116, 57], ⟨137, true, (62963/500000)⟩⟩, ⟨.polynomial 35, [72, 7, 68, 15, 71, 117, 58], ⟨179, true, (3593/31250)⟩⟩, ⟨.polynomial 36, [73, 108, 69, 110, 0, 109, 36], ⟨237, true, (101679/1000000)⟩⟩, ⟨.polynomial 37, [96, 99, 88, 104, 95, 11, 54], ⟨146, true, (191103/1000000)⟩⟩, ⟨.polynomial 38, [36, 89, 121, 97, 124, 93, 67], ⟨456, true, (38477/200000)⟩⟩, ⟨.polynomial 39, [122, 4, 115, 94, 121, 90, 68], ⟨567, true, (26621/200000)⟩⟩]
def state4 : List Endpoint := [⟨567, true, (26621/200000)⟩, ⟨456, true, (38477/200000)⟩, ⟨146, true, (191103/1000000)⟩, ⟨237, true, (101679/1000000)⟩, ⟨179, true, (3593/31250)⟩, ⟨137, true, (62963/500000)⟩, ⟨579, true, (104673/1000000)⟩, ⟨49, true, (355133/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨567, true, (26621/200000)⟩, ⟨456, true, (38477/200000)⟩, ⟨146, true, (191103/1000000)⟩, ⟨237, true, (101679/1000000)⟩, ⟨579, true, (104673/1000000)⟩, ⟨236, true, (119687/1000000)⟩, ⟨128, true, (282371/1000000)⟩, ⟨469, true, (232953/1000000)⟩, ⟨139, true, (122709/1000000)⟩, ⟨59, true, (121927/1000000)⟩, ⟨69, true, (53249/500000)⟩, ⟨129, true, (53249/500000)⟩, ⟨368, true, (51531/500000)⟩, ⟨78, true, (14701/100000)⟩, ⟨358, true, (98867/1000000)⟩, ⟨38, true, (53249/500000)⟩, ⟨578, true, (51627/500000)⟩, ⟨147, true, (140951/1000000)⟩, ⟨126, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨68, true, (136929/1000000)⟩, ⟨36, true, (149777/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨469, false, (100899/200000)⟩, ⟨679, false, (55329/200000)⟩, ⟨189, false, (154497570811341/251000000000000)⟩, ⟨568, false, (8371170289/12600200000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (5972380859/12600200000)⟩, ⟨128, false, (25953938553/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (4862933249/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (26027671309/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨39, false, (51520328839/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (163233181871539/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 24, 31, 32, 33, 35, 36, 37, 39, 40, 41, 42, 43, 44, 47, 48, 50, 51, 52, 53, 54, 55, 57, 58, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 88, 89, 91, 94, 95, 96, 97, 99, 100, 101, 102, 104, 105, 106, 107, 109, 110, 111, 113, 115, 116, 117, 118, 119, 121, 122, 123, 125, 126, 129, 131, 132, 133, 134, 135] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [77, 8, 74, 68, 75, 66, 39], ⟨569, true, (33163/250000)⟩⟩, ⟨.polynomial 41, [55, 22, 84, 67, 86, 13, 43], ⟨369, true, (153939/1000000)⟩⟩, ⟨.polynomial 42, [82, 66, 9, 84, 76, 71, 37], ⟨368, true, (61697/500000)⟩⟩, ⟨.polynomial 43, [55, 82, 76, 63, 77, 61, 36], ⟨479, true, (41831/200000)⟩⟩, ⟨.polynomial 44, [86, 60, 68, 22, 77, 70, 42], ⟨168, true, (135453/1000000)⟩⟩, ⟨.polynomial 45, [102, 60, 84, 91, 96, 11, 34], ⟨27, true, (6487/62500)⟩⟩, ⟨.polynomial 46, [86, 60, 80, 67, 84, 1, 40], ⟨469, true, (120031/500000)⟩⟩, ⟨.polynomial 47, [67, 61, 3, 2, 0, 62, 36], ⟨679, true, (25433/250000)⟩⟩]
def state5 : List Endpoint := [⟨679, true, (25433/250000)⟩, ⟨469, true, (120031/500000)⟩, ⟨27, true, (6487/62500)⟩, ⟨168, true, (135453/1000000)⟩, ⟨479, true, (41831/200000)⟩, ⟨368, true, (61697/500000)⟩, ⟨369, true, (153939/1000000)⟩, ⟨569, true, (33163/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [97, 62, 24, 93, 21, 65, 51], ⟨179, true, (115363/1000000)⟩⟩, ⟨.polynomial 49, [31, 1, 82, 93, 28, 62, 49], ⟨267, true, (96573/1000000)⟩⟩, ⟨.polynomial 50, [103, 63, 24, 94, 25, 10, 53], ⟨367, true, (100299/1000000)⟩⟩, ⟨.polynomial 51, [104, 64, 78, 31, 100, 8, 37], ⟨37, true, (84067/500000)⟩⟩, ⟨.polynomial 52, [92, 63, 86, 70, 90, 65, 35], ⟨278, true, (196509/1000000)⟩⟩, ⟨.polynomial 53, [7, 104, 92], ⟨24, true, (4528/15625)⟩⟩, ⟨.polynomial 54, [106, 104, 15], ⟨45, true, (75677/200000)⟩⟩, ⟨.polynomial 55, [107, 102, 17], ⟨14, true, (377103/1000000)⟩⟩]
def state6 : List Endpoint := [⟨14, true, (377103/1000000)⟩, ⟨45, true, (75677/200000)⟩, ⟨24, true, (4528/15625)⟩, ⟨278, true, (196509/1000000)⟩, ⟨37, true, (84067/500000)⟩, ⟨367, true, (100299/1000000)⟩, ⟨267, true, (96573/1000000)⟩, ⟨179, true, (115363/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [107, 29, 74], ⟨48, true, (33301/100000)⟩⟩, ⟨.polynomial 57, [107, 101, 17], ⟨57, true, (63821/200000)⟩⟩, ⟨.polynomial 58, [102, 28, 10], ⟨79, true, (30123/100000)⟩⟩, ⟨.polynomial 59, [32, 59, 70], ⟨79, false, (127297/200000)⟩⟩, ⟨.polynomial 60, [23, 96, 87], ⟨235, true, (287679/1000000)⟩⟩, ⟨.polynomial 61, [26, 39, 87], ⟨123, true, (157963/500000)⟩⟩, ⟨.polynomial 62, [27, 96, 20], ⟨239, true, (183313/500000)⟩⟩, ⟨.polynomial 63, [102, 13, 83], ⟨246, true, (282573/1000000)⟩⟩]
def state7 : List Endpoint := [⟨246, true, (282573/1000000)⟩, ⟨239, true, (183313/500000)⟩, ⟨123, true, (157963/500000)⟩, ⟨235, true, (287679/1000000)⟩, ⟨79, false, (127297/200000)⟩, ⟨79, true, (30123/100000)⟩, ⟨57, true, (63821/200000)⟩, ⟨48, true, (33301/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [0, 59, 98], ⟨469, false, (250461/500000)⟩⟩, ⟨.polynomial 65, [102, 99, 24], ⟨259, true, (79663/250000)⟩⟩, ⟨.polynomial 66, [16, 100, 18], ⟨279, true, (58261/200000)⟩⟩, ⟨.polynomial 67, [97, 92, 23], ⟨349, true, (79031/200000)⟩⟩, ⟨.polynomial 68, [95, 17, 28], ⟨356, true, (81601/250000)⟩⟩, ⟨.polynomial 69, [96, 94, 33], ⟨359, true, (290673/1000000)⟩⟩, ⟨.polynomial 70, [47, 88, 85], ⟨148, true, (326951/1000000)⟩⟩, ⟨.polynomial 71, [31, 47, 84], ⟨568, true, (329359/1000000)⟩⟩]
def state8 : List Endpoint := [⟨568, true, (329359/1000000)⟩, ⟨148, true, (326951/1000000)⟩, ⟨359, true, (290673/1000000)⟩, ⟨356, true, (81601/250000)⟩, ⟨349, true, (79031/200000)⟩, ⟨279, true, (58261/200000)⟩, ⟨259, true, (79663/250000)⟩, ⟨469, false, (250461/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 72, [87, 23, 83], ⟨189, true, (301363/1000000)⟩⟩, ⟨.polynomial 73, [17, 79], ⟨15, true, (133499/1000000)⟩⟩, ⟨.polynomial 74, [93, 70], ⟨248, true, (68691/500000)⟩⟩, ⟨.polynomial 75, [4, 60], ⟨489, true, (32557/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [86, 115, 127, 30, 51, 118, 105], ⟨378, true, (9493/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [86, 104, 19, 25, 86], ⟨37, false, (46439/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [87, 105, 20, 26, 4, 106], ⟨157, true, (42129/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [88, 106, 21, 27, 127, 53], ⟨578, true, (109631/1000000)⟩⟩]
def state9 : List Endpoint := [⟨578, true, (109631/1000000)⟩, ⟨157, true, (42129/200000)⟩, ⟨37, false, (46439/100000)⟩, ⟨378, true, (9493/100000)⟩, ⟨489, true, (32557/250000)⟩, ⟨248, true, (68691/500000)⟩, ⟨15, true, (133499/1000000)⟩, ⟨189, true, (301363/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨578, true, (109631/1000000)⟩, ⟨157, true, (42129/200000)⟩, ⟨37, false, (46439/100000)⟩, ⟨378, true, (9493/100000)⟩, ⟨489, true, (32557/250000)⟩, ⟨248, true, (68691/500000)⟩, ⟨189, true, (301363/1000000)⟩, ⟨568, true, (329359/1000000)⟩, ⟨359, true, (290673/1000000)⟩, ⟨356, true, (81601/250000)⟩, ⟨349, true, (79031/200000)⟩, ⟨279, true, (58261/200000)⟩, ⟨259, true, (79663/250000)⟩, ⟨469, false, (250461/500000)⟩, ⟨246, true, (282573/1000000)⟩, ⟨239, true, (183313/500000)⟩, ⟨123, true, (157963/500000)⟩, ⟨235, true, (287679/1000000)⟩, ⟨79, false, (127297/200000)⟩, ⟨79, true, (30123/100000)⟩, ⟨57, true, (63821/200000)⟩, ⟨48, true, (33301/100000)⟩, ⟨14, true, (377103/1000000)⟩, ⟨45, true, (75677/200000)⟩, ⟨24, true, (4528/15625)⟩, ⟨278, true, (196509/1000000)⟩, ⟨367, true, (100299/1000000)⟩, ⟨267, true, (96573/1000000)⟩, ⟨179, true, (115363/1000000)⟩, ⟨469, true, (120031/500000)⟩, ⟨168, true, (135453/1000000)⟩, ⟨479, true, (41831/200000)⟩, ⟨369, true, (153939/1000000)⟩, ⟨567, true, (26621/200000)⟩, ⟨456, true, (38477/200000)⟩, ⟨146, true, (191103/1000000)⟩, ⟨59, true, (121927/1000000)⟩, ⟨69, true, (53249/500000)⟩, ⟨129, true, (53249/500000)⟩, ⟨78, true, (14701/100000)⟩, ⟨38, true, (53249/500000)⟩, ⟨126, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨36, true, (149777/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨679, false, (55329/200000)⟩, ⟨189, false, (154497570811341/251000000000000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨468, false, (29616111/50200000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨246, false, (26066985710673/50200000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (4862933249/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (26027671309/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨39, false, (51520328839/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 35, 36, 38, 40, 41, 42, 49, 50, 51, 53, 55, 58, 59, 61, 62, 64, 65, 67, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 95, 97, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 117, 119, 121, 122, 123, 124, 125, 127, 128, 130, 131, 132, 133, 134, 135, 136, 138] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [66, 77, 93, 43, 19, 76, 28], ⟨679, true, (15927/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [67, 78, 94, 44, 91, 76, 7], ⟨689, true, (342553/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,8, false⟩, [66, 36, 97, 99, 23, 96], ⟨68, true, (14453/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 3,5, true⟩, [67, 37, 98, 100, 70, 86], ⟨356, false, (612417/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,8, false⟩, [68, 38, 99, 101, 65, 78], ⟨568, false, (61671/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [66, 12, 2, 100, 97, 75, 11], ⟨169, true, (28777/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [67, 6, 45, 26, 108, 23, 95], ⟨237, true, (31413/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [68, 7, 46, 27, 99, 77, 13], ⟨179, true, (84429/500000)⟩⟩]
def state10 : List Endpoint := [⟨179, true, (84429/500000)⟩, ⟨237, true, (31413/250000)⟩, ⟨169, true, (28777/250000)⟩, ⟨568, false, (61671/100000)⟩, ⟨356, false, (612417/1000000)⟩, ⟨68, true, (14453/100000)⟩, ⟨689, true, (342553/1000000)⟩, ⟨679, true, (15927/125000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [26, 7, 45, 99, 110, 1, 23], ⟨236, true, (34611/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [67, 7, 46, 6, 32, 83, 82], ⟨456, true, (102267/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [67, 87, 51, 1, 22, 18, 80], ⟨569, true, (155717/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [68, 88, 52, 2, 36, 14, 80], ⟨678, true, (107887/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 89, 53, 3, 23, 88, 4], ⟨679, true, (27371/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [67, 85, 40, 100, 25, 86, 2], ⟨579, true, (72323/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [67, 43, 99, 28, 114, 36, 106], ⟨16, true, (15393/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [68, 44, 100, 29, 103, 53], ⟨126, true, (10797/100000)⟩⟩]
def state11 : List Endpoint := [⟨126, true, (10797/100000)⟩, ⟨16, true, (15393/125000)⟩, ⟨579, true, (72323/500000)⟩, ⟨679, true, (27371/200000)⟩, ⟨678, true, (107887/1000000)⟩, ⟨569, true, (155717/1000000)⟩, ⟨456, true, (102267/500000)⟩, ⟨236, true, (34611/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [69, 45, 101, 30, 21, 100], ⟨268, true, (47663/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [70, 46, 102, 31, 106, 97, 92], ⟨368, true, (38241/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [71, 47, 103, 32, 74, 28], ⟨369, false, (388409/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [72, 48, 104, 33, 71, 23], ⟨689, false, (7611/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [73, 51, 31, 107, 109, 100, 95], ⟨378, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,9, true⟩, [73, 19, 106, 4, 63, 111], ⟨69, true, (1781/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,4, true⟩, [74, 20, 107, 5, 27, 75], ⟨246, false, (85273/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [75, 21, 108, 6, 75], ⟨268, false, (220471/500000)⟩⟩]
def state12 : List Endpoint := [⟨268, false, (220471/500000)⟩, ⟨246, false, (85273/200000)⟩, ⟨69, true, (1781/15625)⟩, ⟨378, true, (22547/200000)⟩, ⟨689, false, (7611/15625)⟩, ⟨369, false, (388409/1000000)⟩, ⟨368, true, (38241/250000)⟩, ⟨268, true, (47663/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 2,9, false⟩, [76, 22, 109, 7, 76], ⟨269, false, (295627/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [76, 56, 101, 106, 102, 60, 19], ⟨167, true, (106687/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [22, 59, 52, 104, 106, 100, 97], ⟨478, true, (24249/200000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [75, 15, 0, 99, 51, 126, 71], ⟨27, true, (130601/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [75, 97, 28, 29, 37, 105, 10], ⟨367, true, (67369/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [24, 17, 29, 62, 127, 72, 69], ⟨37, true, (27121/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [76, 98, 22, 99, 46, 119, 45], ⟨237, true, (168023/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, false⟩, [11, 99, 18, 19, 28, 121], ⟨78, true, (36261/200000)⟩⟩]
def state13 : List Endpoint := [⟨78, true, (36261/200000)⟩, ⟨237, true, (168023/1000000)⟩, ⟨37, true, (27121/125000)⟩, ⟨367, true, (67369/500000)⟩, ⟨27, true, (130601/1000000)⟩, ⟨478, true, (24249/200000)⟩, ⟨167, true, (106687/1000000)⟩, ⟨269, false, (295627/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨78, true, (36261/200000)⟩, ⟨237, true, (168023/1000000)⟩, ⟨37, true, (27121/125000)⟩, ⟨367, true, (67369/500000)⟩, ⟨27, true, (130601/1000000)⟩, ⟨478, true, (24249/200000)⟩, ⟨167, true, (106687/1000000)⟩, ⟨269, false, (295627/1000000)⟩, ⟨268, false, (220471/500000)⟩, ⟨246, false, (85273/200000)⟩, ⟨69, true, (1781/15625)⟩, ⟨378, true, (22547/200000)⟩, ⟨689, false, (7611/15625)⟩, ⟨369, false, (388409/1000000)⟩, ⟨368, true, (38241/250000)⟩, ⟨268, true, (47663/200000)⟩, ⟨126, true, (10797/100000)⟩, ⟨16, true, (15393/125000)⟩, ⟨579, true, (72323/500000)⟩, ⟨679, true, (27371/200000)⟩, ⟨678, true, (107887/1000000)⟩, ⟨569, true, (155717/1000000)⟩, ⟨456, true, (102267/500000)⟩, ⟨236, true, (34611/250000)⟩, ⟨179, true, (84429/500000)⟩, ⟨169, true, (28777/250000)⟩, ⟨568, false, (61671/100000)⟩, ⟨68, true, (14453/100000)⟩, ⟨689, true, (342553/1000000)⟩, ⟨37, false, (46439/100000)⟩, ⟨489, true, (32557/250000)⟩, ⟨469, false, (250461/500000)⟩, ⟨246, true, (282573/1000000)⟩, ⟨57, true, (63821/200000)⟩, ⟨267, true, (96573/1000000)⟩, ⟨168, true, (135453/1000000)⟩, ⟨369, true, (153939/1000000)⟩, ⟨567, true, (26621/200000)⟩, ⟨59, true, (121927/1000000)⟩, ⟨129, true, (53249/500000)⟩, ⟨38, true, (53249/500000)⟩, ⟨36, true, (149777/1000000)⟩, ⟨679, false, (55329/200000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (4862933249/12600200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (26027671309/31500500000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨39, false, (51520328839/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (133983699/251000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 34, 36, 45, 46, 52, 59, 62, 64, 65, 68, 70, 72, 75, 77, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 117, 118, 119, 121, 123, 124, 127, 128, 129, 131, 132, 133, 134] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,9, false⟩, [12, 62, 19, 20, 53, 52], ⟨79, false, (18397/31250)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,6, false⟩, [13, 63, 20, 21, 9, 76], ⟨267, false, (47699/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, false⟩, [14, 64, 21, 22, 9, 49], ⟨279, false, (571461/1000000)⟩⟩, ⟨.polynomial 76, [82, 6], ⟨35, true, (183647/250000)⟩⟩, ⟨.polynomial 77, [83, 24], ⟨58, true, (707737/1000000)⟩⟩, ⟨.polynomial 78, [84, 25], ⟨89, true, (707737/1000000)⟩⟩, ⟨.polynomial 79, [71, 12], ⟨124, true, (706537/1000000)⟩⟩, ⟨.polynomial 0, [72, 26], ⟨249, true, (147341/200000)⟩⟩]
def state14 : List Endpoint := [⟨249, true, (147341/200000)⟩, ⟨124, true, (706537/1000000)⟩, ⟨89, true, (707737/1000000)⟩, ⟨58, true, (707737/1000000)⟩, ⟨35, true, (183647/250000)⟩, ⟨279, false, (571461/1000000)⟩, ⟨267, false, (47699/200000)⟩, ⟨79, false, (18397/31250)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [42, 28], ⟨289, true, (71131/100000)⟩⟩, ⟨.polynomial 81, [13, 91, 86], ⟨24, true, (316601/1000000)⟩⟩, ⟨.polynomial 82, [12, 92, 83], ⟨34, true, (50371/125000)⟩⟩, ⟨.polynomial 83, [52, 28, 80], ⟨13, true, (365921/1000000)⟩⟩, ⟨.polynomial 1, [95, 93, 34], ⟨45, true, (195267/500000)⟩⟩, ⟨.polynomial 84, [30, 92, 19], ⟨17, true, (322831/1000000)⟩⟩, ⟨.polynomial 85, [31, 41, 49], ⟨18, true, (403127/1000000)⟩⟩, ⟨.polynomial 86, [38, 90, 51], ⟨239, true, (385383/1000000)⟩⟩]
def state15 : List Endpoint := [⟨239, true, (385383/1000000)⟩, ⟨18, true, (403127/1000000)⟩, ⟨17, true, (322831/1000000)⟩, ⟨45, true, (195267/500000)⟩, ⟨13, true, (365921/1000000)⟩, ⟨34, true, (50371/125000)⟩, ⟨24, true, (316601/1000000)⟩, ⟨289, true, (71131/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 87, [92, 91, 37], ⟨259, true, (341717/1000000)⟩⟩, ⟨.polynomial 88, [33, 32, 52], ⟨128, true, (240869/500000)⟩⟩, ⟨.polynomial 89, [91, 21, 83], ⟨346, true, (160369/500000)⟩⟩, ⟨.polynomial 90, [89, 22, 56], ⟨356, true, (360843/1000000)⟩⟩, ⟨.polynomial 91, [90, 88, 38], ⟨359, true, (165323/500000)⟩⟩, ⟨.polynomial 92, [32, 89, 83], ⟨389, true, (59747/200000)⟩⟩, ⟨.polynomial 93, [87, 27, 42], ⟨468, true, (80533/250000)⟩⟩, ⟨.polynomial 94, [86, 47, 85], ⟨189, true, (177429/500000)⟩⟩]
def state16 : List Endpoint := [⟨189, true, (177429/500000)⟩, ⟨468, true, (80533/250000)⟩, ⟨389, true, (59747/200000)⟩, ⟨359, true, (165323/500000)⟩, ⟨356, true, (360843/1000000)⟩, ⟨346, true, (160369/500000)⟩, ⟨128, true, (240869/500000)⟩, ⟨259, true, (341717/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 3, [111, 19, 110, 64, 85], ⟨28, true, (108993/1000000)⟩⟩, ⟨.polynomial 4, [14, 106, 21, 108, 83], ⟨36, true, (160087/1000000)⟩⟩, ⟨.polynomial 5, [22, 106, 14, 64, 85], ⟨15, true, (138097/1000000)⟩⟩, ⟨.polynomial 7, [17, 66, 112, 19, 76], ⟨29, true, (29159/250000)⟩⟩, ⟨.polynomial 8, [21, 103, 60, 67, 76], ⟨126, true, (1093/10000)⟩⟩, ⟨.polynomial 16, [25, 93, 2, 8, 74], ⟨59, true, (65019/500000)⟩⟩, ⟨.polynomial 95, [109, 58, 40, 50, 72], ⟨68, true, (19951/125000)⟩⟩, ⟨.polynomial 96, [64, 42, 31, 101, 60], ⟨578, true, (56887/500000)⟩⟩]
def state17 : List Endpoint := [⟨578, true, (56887/500000)⟩, ⟨68, true, (19951/125000)⟩, ⟨59, true, (65019/500000)⟩, ⟨126, true, (1093/10000)⟩, ⟨29, true, (29159/250000)⟩, ⟨15, true, (138097/1000000)⟩, ⟨36, true, (160087/1000000)⟩, ⟨28, true, (108993/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 97, [33, 97, 109, 35, 30], ⟨347, true, (5903/50000)⟩⟩, ⟨.polynomial 20, [8, 11, 27, 111, 80], ⟨38, true, (56121/500000)⟩⟩, ⟨.polynomial 21, [0, 101, 29, 106, 91], ⟨358, true, (101273/1000000)⟩⟩, ⟨.polynomial 98, [4, 97, 29, 55, 47], ⟨78, true, (187227/1000000)⟩⟩, ⟨.polynomial 99, [114, 12, 18, 14, 83], ⟨138, true, (100921/500000)⟩⟩, ⟨.polynomial 25, [9, 13, 117, 28, 89], ⟨129, true, (61347/500000)⟩⟩, ⟨.polynomial 26, [10, 66, 32, 113, 85], ⟨69, true, (60339/500000)⟩⟩, ⟨.polynomial 29, [31, 67, 114, 69, 86], ⟨469, true, (150869/500000)⟩⟩]
def state18 : List Endpoint := [⟨469, true, (150869/500000)⟩, ⟨69, true, (60339/500000)⟩, ⟨129, true, (61347/500000)⟩, ⟨138, true, (100921/500000)⟩, ⟨78, true, (187227/1000000)⟩, ⟨358, true, (101273/1000000)⟩, ⟨38, true, (56121/500000)⟩, ⟨347, true, (5903/50000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 100, [76, 30, 115, 29, 24, 123, 96], ⟨236, true, (73859/500000)⟩⟩, ⟨.polynomial 34, [104, 37, 52, 14, 4, 74, 96], ⟨137, true, (169189/1000000)⟩⟩, ⟨.polynomial 101, [121, 33, 62, 14, 6, 117, 39], ⟨68, true, (21031/125000)⟩⟩, ⟨.polynomial 37, [117, 118, 112, 35, 24, 5, 93], ⟨146, true, (209179/1000000)⟩⟩, ⟨.polynomial 38, [31, 113, 125, 118, 127, 115, 104], ⟨456, true, (41259/200000)⟩⟩, ⟨.polynomial 39, [126, 3, 124, 116, 78, 114, 105], ⟨567, true, (36213/250000)⟩⟩, ⟨.polynomial 102, [110, 20, 126, 26, 16, 115, 59], ⟨15, true, (77933/500000)⟩⟩, ⟨.polynomial 41, [23, 21, 41, 116, 127, 61, 101], ⟨369, true, (181747/1000000)⟩⟩]
def state19 : List Endpoint := [⟨369, true, (181747/1000000)⟩, ⟨15, true, (77933/500000)⟩, ⟨567, true, (36213/250000)⟩, ⟨456, true, (41259/200000)⟩, ⟨146, true, (209179/1000000)⟩, ⟨68, true, (21031/125000)⟩, ⟨137, true, (169189/1000000)⟩, ⟨236, true, (73859/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨369, true, (181747/1000000)⟩, ⟨15, true, (77933/500000)⟩, ⟨567, true, (36213/250000)⟩, ⟨456, true, (41259/200000)⟩, ⟨146, true, (209179/1000000)⟩, ⟨68, true, (21031/125000)⟩, ⟨236, true, (73859/500000)⟩, ⟨469, true, (150869/500000)⟩, ⟨69, true, (60339/500000)⟩, ⟨129, true, (61347/500000)⟩, ⟨78, true, (187227/1000000)⟩, ⟨358, true, (101273/1000000)⟩, ⟨38, true, (56121/500000)⟩, ⟨347, true, (5903/50000)⟩, ⟨578, true, (56887/500000)⟩, ⟨59, true, (65019/500000)⟩, ⟨126, true, (1093/10000)⟩, ⟨29, true, (29159/250000)⟩, ⟨36, true, (160087/1000000)⟩, ⟨189, true, (177429/500000)⟩, ⟨468, true, (80533/250000)⟩, ⟨389, true, (59747/200000)⟩, ⟨359, true, (165323/500000)⟩, ⟨128, true, (240869/500000)⟩, ⟨259, true, (341717/1000000)⟩, ⟨18, true, (403127/1000000)⟩, ⟨17, true, (322831/1000000)⟩, ⟨24, true, (316601/1000000)⟩, ⟨289, true, (71131/100000)⟩, ⟨249, true, (147341/200000)⟩, ⟨124, true, (706537/1000000)⟩, ⟨89, true, (707737/1000000)⟩, ⟨35, true, (183647/250000)⟩, ⟨79, false, (18397/31250)⟩, ⟨237, true, (168023/1000000)⟩, ⟨367, true, (67369/500000)⟩, ⟨478, true, (24249/200000)⟩, ⟨268, false, (220471/500000)⟩, ⟨246, false, (85273/200000)⟩, ⟨378, true, (22547/200000)⟩, ⟨689, false, (7611/15625)⟩, ⟨368, true, (38241/250000)⟩, ⟨16, true, (15393/125000)⟩, ⟨679, true, (27371/200000)⟩, ⟨678, true, (107887/1000000)⟩, ⟨179, true, (84429/500000)⟩, ⟨169, true, (28777/250000)⟩, ⟨568, false, (61671/100000)⟩, ⟨689, true, (342553/1000000)⟩, ⟨469, false, (250461/500000)⟩, ⟨246, true, (282573/1000000)⟩, ⟨57, true, (63821/200000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (41467976077429/62750000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 26, 27, 30, 31, 33, 34, 38, 39, 40, 41, 42, 44, 47, 49, 51, 53, 56, 57, 59, 60, 62, 65, 67, 68, 72, 73, 74, 76, 79, 80, 81, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 43, [48, 81, 28, 71, 79, 36, 37], ⟨479, true, (61961/250000)⟩⟩, ⟨.polynomial 44, [83, 47, 22, 17, 29, 76, 60], ⟨168, true, (18179/125000)⟩⟩, ⟨.polynomial 45, [29, 71, 83, 27, 88, 25, 55], ⟨27, true, (14839/100000)⟩⟩, ⟨.polynomial 103, [53, 72, 74, 26, 84, 1, 56], ⟨267, true, (2809/25000)⟩⟩, ⟨.polynomial 51, [36, 48, 80, 9, 55, 45, 51], ⟨37, true, (58257/250000)⟩⟩, ⟨.polynomial 52, [55, 73, 84, 41, 34, 49, 54], ⟨278, true, (233641/1000000)⟩⟩, ⟨.polynomial 53, [3, 92, 87], ⟨24, true, (33439/100000)⟩⟩, ⟨.polynomial 104, [2, 93, 20], ⟨34, true, (55511/125000)⟩⟩]
def state20 : List Endpoint := [⟨34, true, (55511/125000)⟩, ⟨24, true, (33439/100000)⟩, ⟨278, true, (233641/1000000)⟩, ⟨37, true, (58257/250000)⟩, ⟨267, true, (2809/25000)⟩, ⟨27, true, (14839/100000)⟩, ⟨168, true, (18179/125000)⟩, ⟨479, true, (61961/250000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 105, [75, 3, 84], ⟨57, false, (550467/1000000)⟩⟩, ⟨.polynomial 57, [94, 92, 11], ⟨57, true, (82713/250000)⟩⟩, ⟨.polynomial 106, [95, 73, 15], ⟨568, false, (615247/1000000)⟩⟩, ⟨.polynomial 58, [94, 19, 54], ⟨79, true, (350533/1000000)⟩⟩, ⟨.polynomial 62, [18, 91, 12], ⟨239, true, (84493/200000)⟩⟩, ⟨.polynomial 63, [94, 9, 84], ⟨246, true, (7459/25000)⟩⟩, ⟨.polynomial 64, [0, 71, 93], ⟨469, false, (97027/200000)⟩⟩, ⟨.polynomial 107, [96, 72, 14], ⟨279, false, (535651/1000000)⟩⟩]
def state21 : List Endpoint := [⟨279, false, (535651/1000000)⟩, ⟨469, false, (97027/200000)⟩, ⟨246, true, (7459/25000)⟩, ⟨239, true, (84493/200000)⟩, ⟨79, true, (350533/1000000)⟩, ⟨568, false, (615247/1000000)⟩, ⟨57, true, (82713/250000)⟩, ⟨57, false, (550467/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 66, [12, 95, 59], ⟨279, true, (68443/200000)⟩⟩, ⟨.polynomial 67, [30, 91, 16], ⟨349, true, (57363/125000)⟩⟩, ⟨.polynomial 68, [94, 53, 20], ⟨356, true, (37259/100000)⟩⟩, ⟨.polynomial 71, [21, 33, 63], ⟨568, true, (366513/1000000)⟩⟩, ⟨.polynomial 74, [40, 58], ⟨248, true, (93937/500000)⟩⟩, ⟨.polynomial 108, [41, 61], ⟨489, true, (42187/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [89, 98, 12, 17, 23, 99], ⟨157, true, (220251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [89, 98, 65, 41, 11, 97, 68], ⟨679, true, (147689/1000000)⟩⟩]
def state22 : List Endpoint := [⟨679, true, (147689/1000000)⟩, ⟨157, true, (220251/1000000)⟩, ⟨489, true, (42187/250000)⟩, ⟨248, true, (93937/500000)⟩, ⟨568, true, (366513/1000000)⟩, ⟨356, true, (37259/100000)⟩, ⟨349, true, (57363/125000)⟩, ⟨279, true, (68443/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [90, 99, 66, 42, 55, 45, 43], ⟨689, true, (369981/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [90, 28, 110, 112, 17, 57], ⟨36, true, (165873/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [89, 6, 31, 111, 93, 37], ⟨356, false, (604501/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [90, 7, 32, 112, 111, 97, 46], ⟨169, true, (7549/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [91, 42, 38, 18, 112, 98, 47], ⟨179, true, (47961/250000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,5, false⟩, [62, 5, 37, 112, 20, 44], ⟨56, false, (304869/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 2,3, false⟩, [63, 6, 38, 113, 121, 64, 17], ⟨236, true, (6417/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [92, 6, 39, 36, 92], ⟨69, false, (169133/500000)⟩⟩]
def state23 : List Endpoint := [⟨69, false, (169133/500000)⟩, ⟨236, true, (6417/40000)⟩, ⟨56, false, (304869/1000000)⟩, ⟨179, true, (47961/250000)⟩, ⟨169, true, (7549/62500)⟩, ⟨356, false, (604501/1000000)⟩, ⟨36, true, (165873/1000000)⟩, ⟨689, true, (369981/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨69, false, (169133/500000)⟩, ⟨236, true, (6417/40000)⟩, ⟨56, false, (304869/1000000)⟩, ⟨179, true, (47961/250000)⟩, ⟨169, true, (7549/62500)⟩, ⟨356, false, (604501/1000000)⟩, ⟨36, true, (165873/1000000)⟩, ⟨157, true, (220251/1000000)⟩, ⟨489, true, (42187/250000)⟩, ⟨248, true, (93937/500000)⟩, ⟨356, true, (37259/100000)⟩, ⟨349, true, (57363/125000)⟩, ⟨279, true, (68443/200000)⟩, ⟨279, false, (535651/1000000)⟩, ⟨469, false, (97027/200000)⟩, ⟨246, true, (7459/25000)⟩, ⟨239, true, (84493/200000)⟩, ⟨568, false, (615247/1000000)⟩, ⟨57, true, (82713/250000)⟩, ⟨24, true, (33439/100000)⟩, ⟨278, true, (233641/1000000)⟩, ⟨267, true, (2809/25000)⟩, ⟨168, true, (18179/125000)⟩, ⟨479, true, (61961/250000)⟩, ⟨369, true, (181747/1000000)⟩, ⟨15, true, (77933/500000)⟩, ⟨567, true, (36213/250000)⟩, ⟨146, true, (209179/1000000)⟩, ⟨68, true, (21031/125000)⟩, ⟨469, true, (150869/500000)⟩, ⟨129, true, (61347/500000)⟩, ⟨38, true, (56121/500000)⟩, ⟨347, true, (5903/50000)⟩, ⟨578, true, (56887/500000)⟩, ⟨59, true, (65019/500000)⟩, ⟨126, true, (1093/10000)⟩, ⟨29, true, (29159/250000)⟩, ⟨189, true, (177429/500000)⟩, ⟨468, true, (80533/250000)⟩, ⟨389, true, (59747/200000)⟩, ⟨359, true, (165323/500000)⟩, ⟨259, true, (341717/1000000)⟩, ⟨17, true, (322831/1000000)⟩, ⟨289, true, (71131/100000)⟩, ⟨124, true, (706537/1000000)⟩, ⟨89, true, (707737/1000000)⟩, ⟨35, true, (183647/250000)⟩, ⟨367, true, (67369/500000)⟩, ⟨246, false, (85273/200000)⟩, ⟨378, true, (22547/200000)⟩, ⟨158, false, (51829950391/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 26, 28, 30, 31, 32, 33, 34, 36, 37, 39, 41, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 56, 58, 60, 62, 63, 64, 67, 70, 71, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [58, 72, 35, 1, 41, 40, 67], ⟨569, true, (167403/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [59, 73, 36, 2, 21, 50, 67], ⟨678, true, (58043/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [60, 74, 37, 3, 14, 73, 5], ⟨679, true, (152143/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [61, 75, 38, 4, 46, 42, 40], ⟨689, true, (370513/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [52, 72, 25, 82, 48, 31], ⟨147, true, (99869/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [53, 73, 26, 83, 46, 74, 4], ⟨579, true, (163479/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 6,9, false⟩, [54, 74, 27, 84, 82, 20], ⟨679, false, (63303/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [62, 36, 83, 22, 51, 37], ⟨126, true, (29183/250000)⟩⟩]
def state24 : List Endpoint := [⟨126, true, (29183/250000)⟩, ⟨679, false, (63303/250000)⟩, ⟨579, true, (163479/1000000)⟩, ⟨147, true, (99869/500000)⟩, ⟨689, true, (370513/1000000)⟩, ⟨679, true, (152143/1000000)⟩, ⟨678, true, (58043/500000)⟩, ⟨569, true, (167403/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [63, 37, 84, 23, 17, 51], ⟨268, true, (52413/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [64, 38, 85, 24, 88, 84, 48], ⟨368, true, (20379/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [65, 39, 86, 25, 67, 21], ⟨369, false, (368083/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [66, 40, 87, 26, 65, 19], ⟨689, false, (46723/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [67, 35, 24, 90, 91, 87, 51], ⟨378, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [26, 10, 89, 34, 99, 55, 94], ⟨16, true, (132903/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,9, true⟩, [68, 10, 90, 5, 50, 59], ⟨69, true, (62199/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,4, true⟩, [69, 11, 91, 6, 24, 70], ⟨246, false, (393047/1000000)⟩⟩]
def state25 : List Endpoint := [⟨246, false, (393047/1000000)⟩, ⟨69, true, (62199/500000)⟩, ⟨16, true, (132903/1000000)⟩, ⟨378, true, (114829/1000000)⟩, ⟨689, false, (46723/100000)⟩, ⟨369, false, (368083/1000000)⟩, ⟨368, true, (20379/125000)⟩, ⟨268, true, (52413/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [70, 12, 92, 7, 70], ⟨268, false, (206491/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,9, false⟩, [71, 13, 93, 8, 71], ⟨269, false, (243917/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [71, 41, 89, 50, 90, 45, 22], ⟨167, true, (110243/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [24, 45, 66, 92, 94, 89, 57], ⟨478, true, (128251/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [70, 86, 53, 27, 30, 92, 10], ⟨367, true, (28671/200000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [38, 19, 54, 47, 67, 27, 52], ⟨37, true, (47917/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,5, false⟩, [10, 87, 19, 20, 24, 83, 56], ⟨57, false, (128159/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,9, false⟩, [11, 88, 20, 21, 23, 82], ⟨79, false, (551593/1000000)⟩⟩]
def state26 : List Endpoint := [⟨79, false, (551593/1000000)⟩, ⟨57, false, (128159/250000)⟩, ⟨37, true, (47917/200000)⟩, ⟨367, true, (28671/200000)⟩, ⟨478, true, (128251/1000000)⟩, ⟨167, true, (110243/1000000)⟩, ⟨269, false, (243917/1000000)⟩, ⟨268, false, (206491/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [12, 89, 21, 22, 25, 103, 40], ⟨237, true, (94139/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,6, false⟩, [13, 90, 22, 23, 8, 101], ⟨267, false, (102533/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, false⟩, [14, 91, 23, 24, 8, 80], ⟨279, false, (532813/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 8,9, true⟩, [15, 92, 24, 25, 15], ⟨789, false, (199001/1000000)⟩⟩, ⟨.polynomial 76, [108, 7], ⟨35, true, (148641/200000)⟩⟩, ⟨.polynomial 77, [109, 27], ⟨58, true, (22373/31250)⟩⟩, ⟨.polynomial 78, [110, 28], ⟨89, true, (22373/31250)⟩⟩, ⟨.polynomial 79, [99, 12], ⟨124, true, (710093/1000000)⟩⟩]
def state27 : List Endpoint := [⟨124, true, (710093/1000000)⟩, ⟨89, true, (22373/31250)⟩, ⟨58, true, (22373/31250)⟩, ⟨35, true, (148641/200000)⟩, ⟨789, false, (199001/1000000)⟩, ⟨279, false, (532813/1000000)⟩, ⟨267, false, (102533/500000)⟩, ⟨237, true, (94139/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨124, true, (710093/1000000)⟩, ⟨89, true, (22373/31250)⟩, ⟨58, true, (22373/31250)⟩, ⟨35, true, (148641/200000)⟩, ⟨789, false, (199001/1000000)⟩, ⟨279, false, (532813/1000000)⟩, ⟨267, false, (102533/500000)⟩, ⟨237, true, (94139/500000)⟩, ⟨79, false, (551593/1000000)⟩, ⟨57, false, (128159/250000)⟩, ⟨37, true, (47917/200000)⟩, ⟨367, true, (28671/200000)⟩, ⟨478, true, (128251/1000000)⟩, ⟨167, true, (110243/1000000)⟩, ⟨268, false, (206491/500000)⟩, ⟨246, false, (393047/1000000)⟩, ⟨69, true, (62199/500000)⟩, ⟨16, true, (132903/1000000)⟩, ⟨378, true, (114829/1000000)⟩, ⟨689, false, (46723/100000)⟩, ⟨369, false, (368083/1000000)⟩, ⟨368, true, (20379/125000)⟩, ⟨268, true, (52413/200000)⟩, ⟨126, true, (29183/250000)⟩, ⟨679, false, (63303/250000)⟩, ⟨579, true, (163479/1000000)⟩, ⟨147, true, (99869/500000)⟩, ⟨689, true, (370513/1000000)⟩, ⟨679, true, (152143/1000000)⟩, ⟨678, true, (58043/500000)⟩, ⟨236, true, (6417/40000)⟩, ⟨179, true, (47961/250000)⟩, ⟨169, true, (7549/62500)⟩, ⟨248, true, (93937/500000)⟩, ⟨469, false, (97027/200000)⟩, ⟨246, true, (7459/25000)⟩, ⟨568, false, (615247/1000000)⟩, ⟨57, true, (82713/250000)⟩, ⟨24, true, (33439/100000)⟩, ⟨278, true, (233641/1000000)⟩, ⟨267, true, (2809/25000)⟩, ⟨168, true, (18179/125000)⟩, ⟨369, true, (181747/1000000)⟩, ⟨15, true, (77933/500000)⟩, ⟨567, true, (36213/250000)⟩, ⟨68, true, (21031/125000)⟩, ⟨129, true, (61347/500000)⟩, ⟨38, true, (56121/500000)⟩, ⟨347, true, (5903/50000)⟩, ⟨578, true, (56887/500000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 35, 36, 41, 46, 47, 49, 50, 51, 52, 53, 54, 56, 57, 58, 60, 62, 63, 64, 65, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 0, [67, 28], ⟨249, true, (751993/1000000)⟩⟩, ⟨.polynomial 80, [41, 30], ⟨289, true, (11489/15625)⟩⟩, ⟨.polynomial 84, [19, 81, 15], ⟨17, true, (168073/500000)⟩⟩, ⟨.polynomial 85, [20, 48, 44], ⟨18, true, (446583/1000000)⟩⟩, ⟨.polynomial 86, [34, 79, 46], ⟨239, true, (108793/250000)⟩⟩, ⟨.polynomial 88, [28, 27, 46], ⟨128, true, (524229/1000000)⟩⟩, ⟨.polynomial 89, [54, 17, 73], ⟨346, true, (70883/200000)⟩⟩, ⟨.polynomial 90, [79, 18, 51], ⟨356, true, (381207/1000000)⟩⟩]
def state28 : List Endpoint := [⟨356, true, (381207/1000000)⟩, ⟨346, true, (70883/200000)⟩, ⟨128, true, (524229/1000000)⟩, ⟨239, true, (108793/250000)⟩, ⟨18, true, (446583/1000000)⟩, ⟨17, true, (168073/500000)⟩, ⟨289, true, (11489/15625)⟩, ⟨249, true, (751993/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 91, [80, 78, 33], ⟨359, true, (349479/1000000)⟩⟩, ⟨.polynomial 92, [27, 79, 73], ⟨389, true, (300829/1000000)⟩⟩, ⟨.polynomial 109, [36, 22, 75], ⟨148, true, (420989/1000000)⟩⟩, ⟨.polynomial 93, [78, 23, 40], ⟨468, true, (337337/1000000)⟩⟩, ⟨.polynomial 110, [56, 61, 41], ⟨568, true, (46839/125000)⟩⟩, ⟨.polynomial 94, [78, 44, 77], ⟨189, true, (94461/250000)⟩⟩, ⟨.polynomial 3, [101, 16, 100, 61, 77], ⟨28, true, (27923/250000)⟩⟩, ⟨.polynomial 111, [18, 94, 25, 96, 24], ⟨36, true, (178293/1000000)⟩⟩]
def state29 : List Endpoint := [⟨36, true, (178293/1000000)⟩, ⟨28, true, (27923/250000)⟩, ⟨189, true, (94461/250000)⟩, ⟨568, true, (46839/125000)⟩, ⟨468, true, (337337/1000000)⟩, ⟨148, true, (420989/1000000)⟩, ⟨389, true, (300829/1000000)⟩, ⟨359, true, (349479/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 7, [54, 62, 101, 15, 71], ⟨29, true, (63299/500000)⟩⟩, ⟨.polynomial 112, [95, 16, 12, 50, 70], ⟨234, true, (173067/1000000)⟩⟩, ⟨.polynomial 16, [21, 84, 61, 9, 69], ⟨59, true, (35251/250000)⟩⟩, ⟨.polynomial 95, [98, 46, 35, 48, 43], ⟨68, true, (193113/1000000)⟩⟩, ⟨.polynomial 113, [55, 62, 95, 13, 54], ⟨236, true, (44929/250000)⟩⟩, ⟨.polynomial 114, [56, 48, 96, 9, 55], ⟨268, true, (146267/500000)⟩⟩, ⟨.polynomial 114, [57, 49, 97, 10, 36], ⟨469, true, (343643/1000000)⟩⟩, ⟨.polynomial 115, [99, 50, 98, 10, 37], ⟨569, true, (83909/500000)⟩⟩]
def state30 : List Endpoint := [⟨569, true, (83909/500000)⟩, ⟨469, true, (343643/1000000)⟩, ⟨268, true, (146267/500000)⟩, ⟨236, true, (44929/250000)⟩, ⟨68, true, (193113/1000000)⟩, ⟨59, true, (35251/250000)⟩, ⟨234, true, (173067/1000000)⟩, ⟨29, true, (63299/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 116, [95, 51, 45, 56, 44], ⟨168, true, (147111/1000000)⟩⟩, ⟨.polynomial 97, [32, 92, 102, 36, 31], ⟨347, true, (150399/1000000)⟩⟩, ⟨.polynomial 117, [103, 55, 65, 93, 32], ⟨478, true, (31721/200000)⟩⟩, ⟨.polynomial 118, [71, 91, 52, 56, 51], ⟨578, true, (32037/250000)⟩⟩, ⟨.polynomial 20, [13, 18, 29, 106, 81], ⟨38, true, (57149/500000)⟩⟩, ⟨.polynomial 98, [9, 93, 30, 58, 48], ⟨78, true, (54079/250000)⟩⟩, ⟨.polynomial 119, [51, 16, 20, 5, 49], ⟨138, true, (708/3125)⟩⟩, ⟨.polynomial 25, [14, 17, 111, 29, 89], ⟨129, true, (8287/62500)⟩⟩]
def state31 : List Endpoint := [⟨129, true, (8287/62500)⟩, ⟨138, true, (708/3125)⟩, ⟨78, true, (54079/250000)⟩, ⟨38, true, (57149/500000)⟩, ⟨578, true, (32037/250000)⟩, ⟨478, true, (31721/200000)⟩, ⟨347, true, (150399/1000000)⟩, ⟨168, true, (147111/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨129, true, (8287/62500)⟩, ⟨138, true, (708/3125)⟩, ⟨78, true, (54079/250000)⟩, ⟨38, true, (57149/500000)⟩, ⟨578, true, (32037/250000)⟩, ⟨478, true, (31721/200000)⟩, ⟨347, true, (150399/1000000)⟩, ⟨569, true, (83909/500000)⟩, ⟨469, true, (343643/1000000)⟩, ⟨268, true, (146267/500000)⟩, ⟨236, true, (44929/250000)⟩, ⟨59, true, (35251/250000)⟩, ⟨234, true, (173067/1000000)⟩, ⟨29, true, (63299/500000)⟩, ⟨36, true, (178293/1000000)⟩, ⟨189, true, (94461/250000)⟩, ⟨468, true, (337337/1000000)⟩, ⟨148, true, (420989/1000000)⟩, ⟨389, true, (300829/1000000)⟩, ⟨359, true, (349479/1000000)⟩, ⟨356, true, (381207/1000000)⟩, ⟨128, true, (524229/1000000)⟩, ⟨18, true, (446583/1000000)⟩, ⟨17, true, (168073/500000)⟩, ⟨289, true, (11489/15625)⟩, ⟨249, true, (751993/1000000)⟩, ⟨124, true, (710093/1000000)⟩, ⟨89, true, (22373/31250)⟩, ⟨35, true, (148641/200000)⟩, ⟨789, false, (199001/1000000)⟩, ⟨279, false, (532813/1000000)⟩, ⟨79, false, (551593/1000000)⟩, ⟨57, false, (128159/250000)⟩, ⟨367, true, (28671/200000)⟩, ⟨268, false, (206491/500000)⟩, ⟨246, false, (393047/1000000)⟩, ⟨16, true, (132903/1000000)⟩, ⟨378, true, (114829/1000000)⟩, ⟨369, false, (368083/1000000)⟩, ⟨368, true, (20379/125000)⟩, ⟨689, true, (370513/1000000)⟩, ⟨679, true, (152143/1000000)⟩, ⟨678, true, (58043/500000)⟩, ⟨179, true, (47961/250000)⟩, ⟨169, true, (7549/62500)⟩, ⟨469, false, (97027/200000)⟩, ⟨246, true, (7459/25000)⟩, ⟨568, false, (615247/1000000)⟩, ⟨57, true, (82713/250000)⟩, ⟨24, true, (33439/100000)⟩, ⟨15, true, (77933/500000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (135459237/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32, 33, 35, 36, 37, 40, 41, 43, 46, 47, 49, 50, 52, 53, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 75, 82, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 26, [13, 40, 27, 74, 53], ⟨69, true, (129479/1000000)⟩⟩, ⟨.polynomial 34, [65, 29, 38, 51, 2, 49, 60], ⟨137, true, (184797/1000000)⟩⟩, ⟨.polynomial 120, [24, 76, 17, 85, 81, 11, 59], ⟨126, true, (59257/500000)⟩⟩, ⟨.polynomial 101, [81, 27, 45, 16, 5, 77, 33], ⟨68, true, (193681/1000000)⟩⟩, ⟨.polynomial 121, [74, 28, 43, 4, 5, 78, 59], ⟨168, true, (9219/62500)⟩⟩, ⟨.polynomial 122, [0, 30, 21, 5, 22, 79, 58], ⟨146, true, (222251/1000000)⟩⟩, ⟨.polynomial 39, [86, 4, 84, 78, 54, 76, 67], ⟨567, true, (148707/1000000)⟩⟩, ⟨.polynomial 102, [72, 21, 86, 27, 18, 77, 45], ⟨15, true, (176989/1000000)⟩⟩]
def state32 : List Endpoint := [⟨15, true, (176989/1000000)⟩, ⟨567, true, (148707/1000000)⟩, ⟨146, true, (222251/1000000)⟩, ⟨168, true, (9219/62500)⟩, ⟨68, true, (193681/1000000)⟩, ⟨126, true, (59257/500000)⟩, ⟨137, true, (184797/1000000)⟩, ⟨69, true, (129479/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 41, [23, 22, 35, 78, 87, 47, 66], ⟨369, true, (7921/40000)⟩⟩, ⟨.polynomial 43, [49, 85, 33, 75, 83, 14, 43], ⟨479, true, (56947/200000)⟩⟩, ⟨.polynomial 44, [87, 54, 28, 7, 34, 80, 65], ⟨168, true, (3827/25000)⟩⟩, ⟨.polynomial 45, [60, 75, 87, 33, 92, 32, 62], ⟨27, true, (80601/500000)⟩⟩, ⟨.polynomial 103, [58, 76, 78, 33, 88, 1, 63], ⟨267, true, (60251/500000)⟩⟩, ⟨.polynomial 51, [41, 55, 84, 9, 61, 52, 60], ⟨37, true, (257177/1000000)⟩⟩, ⟨.polynomial 52, [60, 77, 88, 19, 39, 56, 59], ⟨278, true, (267541/1000000)⟩⟩, ⟨.polynomial 53, [3, 96, 91], ⟨24, true, (173601/500000)⟩⟩]
def state33 : List Endpoint := [⟨24, true, (173601/500000)⟩, ⟨278, true, (267541/1000000)⟩, ⟨37, true, (257177/1000000)⟩, ⟨267, true, (60251/500000)⟩, ⟨27, true, (80601/500000)⟩, ⟨168, true, (3827/25000)⟩, ⟨479, true, (56947/200000)⟩, ⟨369, true, (7921/40000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 57, [96, 94, 9], ⟨57, true, (334707/1000000)⟩⟩, ⟨.polynomial 106, [97, 76, 13], ⟨568, false, (294907/500000)⟩⟩, ⟨.polynomial 58, [96, 17, 59], ⟨79, true, (187311/500000)⟩⟩, ⟨.polynomial 62, [29, 93, 10], ⟨239, true, (470741/1000000)⟩⟩, ⟨.polynomial 63, [96, 7, 86], ⟨246, true, (153251/500000)⟩⟩, ⟨.polynomial 63, [56, 8, 87], ⟨247, false, (35909/200000)⟩⟩, ⟨.polynomial 64, [1, 76, 96], ⟨469, false, (476993/1000000)⟩⟩, ⟨.polynomial 123, [1, 8, 28], ⟨248, true, (246601/1000000)⟩⟩]
def state34 : List Endpoint := [⟨248, true, (246601/1000000)⟩, ⟨469, false, (476993/1000000)⟩, ⟨247, false, (35909/200000)⟩, ⟨246, true, (153251/500000)⟩, ⟨239, true, (470741/1000000)⟩, ⟨79, true, (187311/500000)⟩, ⟨568, false, (294907/500000)⟩, ⟨57, true, (334707/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 107, [100, 78, 14], ⟨279, false, (12469/25000)⟩⟩, ⟨.polynomial 65, [100, 99, 32], ⟨259, true, (176909/500000)⟩⟩, ⟨.polynomial 66, [13, 100, 67], ⟨279, true, (73129/200000)⟩⟩, ⟨.polynomial 124, [36, 101, 67], ⟨289, true, (756047/1000000)⟩⟩, ⟨.polynomial 125, [34, 61, 94], ⟨346, true, (193377/500000)⟩⟩, ⟨.polynomial 67, [35, 98, 19], ⟨349, true, (264067/500000)⟩⟩, ⟨.polynomial 126, [35, 20, 59], ⟨489, true, (244339/1000000)⟩⟩, ⟨.polynomial 71, [24, 35, 73], ⟨568, true, (392941/1000000)⟩⟩]
def state35 : List Endpoint := [⟨568, true, (392941/1000000)⟩, ⟨489, true, (244339/1000000)⟩, ⟨349, true, (264067/500000)⟩, ⟨346, true, (193377/500000)⟩, ⟨289, true, (756047/1000000)⟩, ⟨279, true, (73129/200000)⟩, ⟨259, true, (176909/500000)⟩, ⟨279, false, (12469/25000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨568, true, (392941/1000000)⟩, ⟨489, true, (244339/1000000)⟩, ⟨349, true, (264067/500000)⟩, ⟨346, true, (193377/500000)⟩, ⟨289, true, (756047/1000000)⟩, ⟨279, true, (73129/200000)⟩, ⟨259, true, (176909/500000)⟩, ⟨279, false, (12469/25000)⟩, ⟨248, true, (246601/1000000)⟩, ⟨469, false, (476993/1000000)⟩, ⟨246, true, (153251/500000)⟩, ⟨239, true, (470741/1000000)⟩, ⟨79, true, (187311/500000)⟩, ⟨568, false, (294907/500000)⟩, ⟨57, true, (334707/1000000)⟩, ⟨24, true, (173601/500000)⟩, ⟨278, true, (267541/1000000)⟩, ⟨37, true, (257177/1000000)⟩, ⟨267, true, (60251/500000)⟩, ⟨168, true, (3827/25000)⟩, ⟨479, true, (56947/200000)⟩, ⟨369, true, (7921/40000)⟩, ⟨15, true, (176989/1000000)⟩, ⟨567, true, (148707/1000000)⟩, ⟨146, true, (222251/1000000)⟩, ⟨68, true, (193681/1000000)⟩, ⟨126, true, (59257/500000)⟩, ⟨69, true, (129479/1000000)⟩, ⟨129, true, (8287/62500)⟩, ⟨78, true, (54079/250000)⟩, ⟨38, true, (57149/500000)⟩, ⟨578, true, (32037/250000)⟩, ⟨478, true, (31721/200000)⟩, ⟨347, true, (150399/1000000)⟩, ⟨469, true, (343643/1000000)⟩, ⟨268, true, (146267/500000)⟩, ⟨236, true, (44929/250000)⟩, ⟨59, true, (35251/250000)⟩, ⟨234, true, (173067/1000000)⟩, ⟨29, true, (63299/500000)⟩, ⟨36, true, (178293/1000000)⟩, ⟨189, true, (94461/250000)⟩, ⟨389, true, (300829/1000000)⟩, ⟨359, true, (349479/1000000)⟩, ⟨17, true, (168073/500000)⟩, ⟨124, true, (710093/1000000)⟩, ⟨89, true, (22373/31250)⟩, ⟨35, true, (148641/200000)⟩, ⟨79, false, (551593/1000000)⟩, ⟨57, false, (128159/250000)⟩, ⟨246, false, (393047/1000000)⟩, ⟨16, true, (132903/1000000)⟩, ⟨378, true, (114829/1000000)⟩, ⟨179, true, (47961/250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (51459590353/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 50, 51, 55, 58, 59, 60, 63, 64, 67, 68, 69, 75, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 127, [15, 50], ⟨26, true, (23551/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [64, 73, 52, 41, 13, 72, 54], ⟨679, true, (31877/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [51, 25, 81, 83, 49, 19], ⟨36, true, (45371/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [64, 3, 28, 84, 83, 70, 44], ⟨169, true, (123223/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [65, 35, 33, 18, 84, 71, 45], ⟨179, true, (201773/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,9), 6, 0,5, false⟩, [53, 3, 32, 84, 54, 42], ⟨56, false, (254303/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [65, 78, 32, 42, 12, 49, 73], ⟨569, true, (2747/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [66, 79, 33, 43, 23, 59, 73], ⟨678, true, (60757/500000)⟩⟩]
def state36 : List Endpoint := [⟨678, true, (60757/500000)⟩, ⟨569, true, (2747/15625)⟩, ⟨56, false, (254303/1000000)⟩, ⟨179, true, (201773/1000000)⟩, ⟨169, true, (123223/1000000)⟩, ⟨36, true, (45371/250000)⟩, ⟨679, true, (31877/200000)⟩, ⟨26, true, (23551/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 80, 34, 44, 13, 79, 3], ⟨679, true, (161037/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [68, 81, 35, 45, 13, 51, 50], ⟨689, true, (77189/200000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 4,1, false⟩, [60, 78, 28, 87, 55, 34], ⟨147, true, (55151/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 5,9, false⟩, [61, 79, 29, 88, 17, 80, 4], ⟨579, true, (87153/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 6,9, false⟩, [62, 80, 30, 89, 87, 21], ⟨679, false, (229263/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,3, false⟩, [70, 47, 88, 23, 51, 24], ⟨236, true, (182977/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [71, 48, 89, 24, 59, 42], ⟨126, true, (12171/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [72, 49, 90, 25, 93, 89, 57], ⟨368, true, (6627/40000)⟩⟩]
def state37 : List Endpoint := [⟨368, true, (6627/40000)⟩, ⟨126, true, (12171/100000)⟩, ⟨236, true, (182977/1000000)⟩, ⟨679, false, (229263/1000000)⟩, ⟨579, true, (87153/500000)⟩, ⟨147, true, (55151/250000)⟩, ⟨689, true, (77189/200000)⟩, ⟨679, true, (161037/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [73, 50, 91, 26, 74, 18], ⟨369, false, (353743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [74, 51, 92, 27, 73, 18], ⟨689, false, (451067/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [75, 38, 23, 95, 75], ⟨479, false, (8357/20000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,1, true⟩, [26, 10, 94, 37, 103, 63, 99], ⟨16, true, (138337/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,9, true⟩, [76, 10, 95, 55, 59, 66], ⟨69, true, (32927/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,4, true⟩, [77, 11, 96, 56, 29, 78], ⟨246, false, (46423/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [78, 12, 97, 57, 78], ⟨268, false, (7951/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [78, 43, 94, 56, 95, 47, 19], ⟨167, true, (113281/1000000)⟩⟩]
def state38 : List Endpoint := [⟨167, true, (113281/1000000)⟩, ⟨268, false, (7951/20000)⟩, ⟨246, false, (46423/125000)⟩, ⟨69, true, (32927/250000)⟩, ⟨16, true, (138337/1000000)⟩, ⟨479, false, (8357/20000)⟩, ⟨689, false, (451067/1000000)⟩, ⟨369, false, (353743/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨167, true, (113281/1000000)⟩, ⟨268, false, (7951/20000)⟩, ⟨246, false, (46423/125000)⟩, ⟨69, true, (32927/250000)⟩, ⟨16, true, (138337/1000000)⟩, ⟨479, false, (8357/20000)⟩, ⟨689, false, (451067/1000000)⟩, ⟨369, false, (353743/1000000)⟩, ⟨368, true, (6627/40000)⟩, ⟨126, true, (12171/100000)⟩, ⟨236, true, (182977/1000000)⟩, ⟨679, false, (229263/1000000)⟩, ⟨579, true, (87153/500000)⟩, ⟨147, true, (55151/250000)⟩, ⟨689, true, (77189/200000)⟩, ⟨679, true, (161037/1000000)⟩, ⟨678, true, (60757/500000)⟩, ⟨56, false, (254303/1000000)⟩, ⟨179, true, (201773/1000000)⟩, ⟨169, true, (123223/1000000)⟩, ⟨36, true, (45371/250000)⟩, ⟨26, true, (23551/250000)⟩, ⟨346, true, (193377/500000)⟩, ⟨248, true, (246601/1000000)⟩, ⟨469, false, (476993/1000000)⟩, ⟨246, true, (153251/500000)⟩, ⟨239, true, (470741/1000000)⟩, ⟨568, false, (294907/500000)⟩, ⟨57, true, (334707/1000000)⟩, ⟨24, true, (173601/500000)⟩, ⟨278, true, (267541/1000000)⟩, ⟨267, true, (60251/500000)⟩, ⟨168, true, (3827/25000)⟩, ⟨369, true, (7921/40000)⟩, ⟨15, true, (176989/1000000)⟩, ⟨567, true, (148707/1000000)⟩, ⟨68, true, (193681/1000000)⟩, ⟨129, true, (8287/62500)⟩, ⟨38, true, (57149/500000)⟩, ⟨578, true, (32037/250000)⟩, ⟨478, true, (31721/200000)⟩, ⟨347, true, (150399/1000000)⟩, ⟨268, true, (146267/500000)⟩, ⟨59, true, (35251/250000)⟩, ⟨389, true, (300829/1000000)⟩, ⟨35, true, (148641/200000)⟩, ⟨148, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 27, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 45, 46, 47, 49, 52, 54, 55, 56, 57, 59, 61, 66, 71, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [46, 57, 40, 13, 22, 62, 8], ⟨367, true, (37643/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,3, false⟩, [28, 17, 40, 36, 46, 21, 39], ⟨37, true, (258463/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,5, false⟩, [8, 58, 17, 18, 19, 54, 45], ⟨57, false, (237053/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,3, false⟩, [9, 59, 18, 19, 13, 71, 29], ⟨237, true, (213311/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,6, false⟩, [10, 60, 19, 20, 5, 69], ⟨267, false, (91717/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 3,8, false⟩, [11, 61, 20, 21, 13, 49], ⟨378, true, (115199/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 8,9, true⟩, [12, 62, 21, 22, 12], ⟨789, false, (42129/250000)⟩⟩, ⟨.polynomial 76, [76, 6], ⟨35, true, (375211/500000)⟩⟩]
def state39 : List Endpoint := [⟨35, true, (375211/500000)⟩, ⟨789, false, (42129/250000)⟩, ⟨378, true, (115199/1000000)⟩, ⟨267, false, (91717/500000)⟩, ⟨237, true, (213311/1000000)⟩, ⟨57, false, (237053/500000)⟩, ⟨37, true, (258463/1000000)⟩, ⟨367, true, (37643/250000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 77, [77, 24], ⟨58, true, (180341/250000)⟩⟩, ⟨.polynomial 78, [78, 25], ⟨89, true, (180341/250000)⟩⟩, ⟨.polynomial 79, [69, 10], ⟨124, true, (713131/1000000)⟩⟩, ⟨.polynomial 0, [70, 26], ⟨249, true, (760887/1000000)⟩⟩, ⟨.polynomial 128, [33, 83, 78], ⟨25, true, (70051/250000)⟩⟩, ⟨.polynomial 85, [17, 49, 45], ⟨18, true, (242549/500000)⟩⟩, ⟨.polynomial 129, [83, 17, 29], ⟨79, true, (77149/200000)⟩⟩, ⟨.polynomial 88, [24, 57, 47], ⟨128, true, (141831/250000)⟩⟩]
def state40 : List Endpoint := [⟨128, true, (141831/250000)⟩, ⟨79, true, (77149/200000)⟩, ⟨18, true, (242549/500000)⟩, ⟨25, true, (70051/250000)⟩, ⟨249, true, (760887/1000000)⟩, ⟨124, true, (713131/1000000)⟩, ⟨89, true, (180341/250000)⟩, ⟨58, true, (180341/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 130, [47, 81, 31], ⟨279, true, (374539/1000000)⟩⟩, ⟨.polynomial 131, [59, 82, 31], ⟨289, true, (771479/1000000)⟩⟩, ⟨.polynomial 89, [59, 17, 77], ⟨346, true, (393971/1000000)⟩⟩, ⟨.polynomial 91, [82, 80, 31], ⟨359, true, (180153/500000)⟩⟩, ⟨.polynomial 92, [14, 81, 76], ⟨389, true, (301199/1000000)⟩⟩, ⟨.polynomial 93, [80, 61, 37], ⟨468, true, (373119/1000000)⟩⟩, ⟨.polynomial 94, [79, 40, 78], ⟨189, true, (387773/1000000)⟩⟩, ⟨.polynomial 3, [97, 14, 10, 61, 78], ⟨28, true, (113079/1000000)⟩⟩]
def state41 : List Endpoint := [⟨28, true, (113079/1000000)⟩, ⟨189, true, (387773/1000000)⟩, ⟨468, true, (373119/1000000)⟩, ⟨389, true, (301199/1000000)⟩, ⟨359, true, (180153/500000)⟩, ⟨346, true, (393971/1000000)⟩, ⟨289, true, (771479/1000000)⟩, ⟨279, true, (374539/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 111, [16, 93, 22, 95, 21], ⟨36, true, (197901/1000000)⟩⟩, ⟨.polynomial 8, [14, 90, 50, 62, 73], ⟨126, true, (7627/62500)⟩⟩, ⟨.polynomial 9, [51, 8, 49, 91, 74], ⟨268, true, (36993/125000)⟩⟩, ⟨.polynomial 132, [48, 43, 96, 0, 22], ⟨68, true, (106223/500000)⟩⟩, ⟨.polynomial 133, [49, 42, 0, 93, 29], ⟨69, true, (4411/31250)⟩⟩, ⟨.polynomial 95, [98, 43, 0, 45, 40], ⟨68, true, (231371/1000000)⟩⟩, ⟨.polynomial 113, [55, 63, 95, 11, 54], ⟨236, true, (102029/500000)⟩⟩, ⟨.polynomial 134, [56, 31, 5, 90, 26], ⟨146, true, (15697/62500)⟩⟩]
def state42 : List Endpoint := [⟨146, true, (15697/62500)⟩, ⟨236, true, (102029/500000)⟩, ⟨68, true, (231371/1000000)⟩, ⟨69, true, (4411/31250)⟩, ⟨68, true, (106223/500000)⟩, ⟨268, true, (36993/125000)⟩, ⟨126, true, (7627/62500)⟩, ⟨36, true, (197901/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨146, true, (15697/62500)⟩, ⟨236, true, (102029/500000)⟩, ⟨68, true, (231371/1000000)⟩, ⟨69, true, (4411/31250)⟩, ⟨36, true, (197901/1000000)⟩, ⟨28, true, (113079/1000000)⟩, ⟨189, true, (387773/1000000)⟩, ⟨468, true, (373119/1000000)⟩, ⟨389, true, (301199/1000000)⟩, ⟨359, true, (180153/500000)⟩, ⟨289, true, (771479/1000000)⟩, ⟨279, true, (374539/1000000)⟩, ⟨128, true, (141831/250000)⟩, ⟨79, true, (77149/200000)⟩, ⟨18, true, (242549/500000)⟩, ⟨249, true, (760887/1000000)⟩, ⟨89, true, (180341/250000)⟩, ⟨58, true, (180341/250000)⟩, ⟨35, true, (375211/500000)⟩, ⟨789, false, (42129/250000)⟩, ⟨267, false, (91717/500000)⟩, ⟨237, true, (213311/1000000)⟩, ⟨367, true, (37643/250000)⟩, ⟨268, false, (7951/20000)⟩, ⟨246, false, (46423/125000)⟩, ⟨16, true, (138337/1000000)⟩, ⟨479, false, (8357/20000)⟩, ⟨689, false, (451067/1000000)⟩, ⟨369, false, (353743/1000000)⟩, ⟨368, true, (6627/40000)⟩, ⟨679, false, (229263/1000000)⟩, ⟨579, true, (87153/500000)⟩, ⟨689, true, (77189/200000)⟩, ⟨678, true, (60757/500000)⟩, ⟨169, true, (123223/1000000)⟩, ⟨469, false, (476993/1000000)⟩, ⟨246, true, (153251/500000)⟩, ⟨57, true, (334707/1000000)⟩, ⟨24, true, (173601/500000)⟩, ⟨278, true, (267541/1000000)⟩, ⟨15, true, (176989/1000000)⟩, ⟨567, true, (148707/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 27, 28, 31, 33, 34, 36, 37, 38, 39, 40, 43, 44, 46, 48, 51, 56, 57, 60, 61, 62, 66, 67, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 96, 97, 99, 100, 101, 102, 103, 104, 105] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 135, [36, 34, 59, 0, 35], ⟨126, true, (128147/1000000)⟩⟩, ⟨.polynomial 114, [37, 33, 60, 8, 36], ⟨268, true, (40093/125000)⟩⟩, ⟨.polynomial 114, [38, 34, 61, 9, 25], ⟨469, true, (384839/1000000)⟩⟩, ⟨.polynomial 116, [60, 35, 32, 37, 31], ⟨168, true, (159177/1000000)⟩⟩, ⟨.polynomial 136, [69, 15, 17, 64, 30], ⟨27, true, (84607/500000)⟩⟩, ⟨.polynomial 137, [0, 38, 67, 44, 25], ⟨78, true, (49547/200000)⟩⟩, ⟨.polynomial 97, [27, 60, 66, 28, 26], ⟨347, true, (92243/500000)⟩⟩, ⟨.polynomial 117, [67, 40, 46, 61, 27], ⟨478, true, (3082/15625)⟩⟩]
def state43 : List Endpoint := [⟨478, true, (3082/15625)⟩, ⟨347, true, (92243/500000)⟩, ⟨78, true, (49547/200000)⟩, ⟨27, true, (84607/500000)⟩, ⟨168, true, (159177/1000000)⟩, ⟨469, true, (384839/1000000)⟩, ⟨268, true, (40093/125000)⟩, ⟨126, true, (128147/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 118, [49, 59, 39, 41, 38], ⟨578, true, (38177/250000)⟩⟩, ⟨.polynomial 20, [14, 17, 25, 70, 52], ⟨38, true, (57699/500000)⟩⟩, ⟨.polynomial 21, [0, 65, 27, 68, 59], ⟨358, true, (51673/500000)⟩⟩, ⟨.polynomial 138, [9, 62, 21, 44, 38], ⟨278, true, (6849/25000)⟩⟩, ⟨.polynomial 119, [41, 18, 20, 8, 39], ⟨138, true, (248717/1000000)⟩⟩, ⟨.polynomial 139, [42, 64, 21, 46, 40], ⟨378, true, (115299/1000000)⟩⟩, ⟨.polynomial 140, [47, 52, 2, 80, 12, 79, 63], ⟨267, true, (3237/25000)⟩⟩, ⟨.polynomial 34, [67, 33, 1, 55, 2, 52, 63], ⟨137, true, (98941/500000)⟩⟩]
def state44 : List Endpoint := [⟨137, true, (98941/500000)⟩, ⟨267, true, (3237/25000)⟩, ⟨378, true, (115299/1000000)⟩, ⟨138, true, (248717/1000000)⟩, ⟨278, true, (6849/25000)⟩, ⟨358, true, (51673/500000)⟩, ⟨38, true, (57699/500000)⟩, ⟨578, true, (38177/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 141, [30, 25, 22, 34, 79, 5, 63], ⟨135, true, (271187/500000)⟩⟩, ⟨.polynomial 39, [81, 1, 79, 0, 54, 74, 67], ⟨567, true, (75737/500000)⟩⟩, ⟨.polynomial 43, [50, 78, 28, 72, 77, 10, 41], ⟨479, true, (158451/500000)⟩⟩, ⟨.polynomial 44, [80, 53, 27, 18, 29, 76, 64], ⟨168, true, (80881/500000)⟩⟩, ⟨.polynomial 45, [58, 72, 80, 34, 85, 32, 62], ⟨27, true, (2701/15625)⟩⟩, ⟨.polynomial 47, [75, 27, 2, 1, 18, 73, 63], ⟨679, true, (81751/500000)⟩⟩, ⟨.polynomial 52, [58, 73, 81, 14, 37, 55, 57], ⟨278, true, (73013/250000)⟩⟩, ⟨.polynomial 53, [2, 88, 83], ⟨24, true, (22429/62500)⟩⟩]
def state45 : List Endpoint := [⟨24, true, (22429/62500)⟩, ⟨278, true, (73013/250000)⟩, ⟨679, true, (81751/500000)⟩, ⟨27, true, (2701/15625)⟩, ⟨168, true, (80881/500000)⟩, ⟨479, true, (158451/500000)⟩, ⟨567, true, (75737/500000)⟩, ⟨135, true, (271187/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨24, true, (22429/62500)⟩, ⟨278, true, (73013/250000)⟩, ⟨679, true, (81751/500000)⟩, ⟨479, true, (158451/500000)⟩, ⟨567, true, (75737/500000)⟩, ⟨267, true, (3237/25000)⟩, ⟨378, true, (115299/1000000)⟩, ⟨578, true, (38177/250000)⟩, ⟨478, true, (3082/15625)⟩, ⟨347, true, (92243/500000)⟩, ⟨78, true, (49547/200000)⟩, ⟨469, true, (384839/1000000)⟩, ⟨268, true, (40093/125000)⟩, ⟨126, true, (128147/1000000)⟩, ⟨236, true, (102029/500000)⟩, ⟨68, true, (231371/1000000)⟩, ⟨69, true, (4411/31250)⟩, ⟨36, true, (197901/1000000)⟩, ⟨28, true, (113079/1000000)⟩, ⟨189, true, (387773/1000000)⟩, ⟨789, false, (42129/250000)⟩, ⟨246, false, (46423/125000)⟩, ⟨16, true, (138337/1000000)⟩, ⟨689, true, (77189/200000)⟩, ⟨678, true, (60757/500000)⟩, ⟨148, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 5, 6, 9, 10, 15, 16, 17, 18, 21, 22, 23, 25, 26, 27, 28, 29, 30, 43, 48, 49, 56, 57, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 57, [46, 44, 4], ⟨57, true, (168737/500000)⟩⟩, ⟨.polynomial 142, [16, 17, 24], ⟨89, true, (189617/250000)⟩⟩, ⟨.polynomial 63, [44, 7, 39], ⟨246, true, (7887/25000)⟩⟩, ⟨.polynomial 63, [24, 8, 40], ⟨247, false, (18613/125000)⟩⟩, ⟨.polynomial 64, [1, 45, 15], ⟨249, true, (793319/1000000)⟩⟩, ⟨.polynomial 64, [2, 32, 46], ⟨469, false, (93603/200000)⟩⟩, ⟨.polynomial 123, [2, 7, 14], ⟨248, true, (85099/250000)⟩⟩, ⟨.polynomial 66, [12, 48, 9], ⟨279, true, (192991/500000)⟩⟩]
def state46 : List Endpoint := [⟨279, true, (192991/500000)⟩, ⟨248, true, (85099/250000)⟩, ⟨469, false, (93603/200000)⟩, ⟨249, true, (793319/1000000)⟩, ⟨247, false, (18613/125000)⟩, ⟨246, true, (7887/25000)⟩, ⟨89, true, (189617/250000)⟩, ⟨57, true, (168737/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 124, [20, 49, 31], ⟨289, true, (799689/1000000)⟩⟩, ⟨.polynomial 67, [18, 47, 12], ⟨349, true, (148597/250000)⟩⟩, ⟨.polynomial 143, [16, 48, 44], ⟨389, true, (301299/1000000)⟩⟩, ⟨.polynomial 126, [19, 14, 31], ⟨489, true, (172817/500000)⟩⟩, ⟨.polynomial 71, [16, 19, 36], ⟨568, true, (13303/31250)⟩⟩, ⟨.polynomial 127, [13, 34], ⟨26, true, (111781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [47, 53, 36, 31, 12, 3, 33], ⟨689, true, (12239/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [46, 2, 30, 61, 60, 51, 34], ⟨169, true, (31069/250000)⟩⟩]
def state47 : List Endpoint := [⟨169, true, (31069/250000)⟩, ⟨689, true, (12239/31250)⟩, ⟨26, true, (111781/1000000)⟩, ⟨568, true, (13303/31250)⟩, ⟨489, true, (172817/500000)⟩, ⟨389, true, (301299/1000000)⟩, ⟨349, true, (148597/250000)⟩, ⟨289, true, (799689/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [47, 23, 26, 15, 61, 52, 35], ⟨179, true, (41299/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [47, 2, 33, 32, 47], ⟨69, false, (63369/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [47, 57, 31, 32, 19, 24, 53], ⟨678, true, (62689/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [48, 58, 32, 33, 11, 57, 2], ⟨679, true, (271/1600)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [49, 59, 33, 34, 11, 9, 39], ⟨689, true, (49783/125000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 6,9, false⟩, [42, 58, 26, 63, 62, 15], ⟨679, false, (210331/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [49, 33, 63, 19, 15, 13], ⟨268, true, (20247/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [50, 34, 64, 20, 66, 63, 12], ⟨368, true, (167973/1000000)⟩⟩]
def state48 : List Endpoint := [⟨368, true, (167973/1000000)⟩, ⟨268, true, (20247/62500)⟩, ⟨679, false, (210331/1000000)⟩, ⟨689, true, (49783/125000)⟩, ⟨679, true, (271/1600)⟩, ⟨678, true, (62689/500000)⟩, ⟨69, false, (63369/250000)⟩, ⟨179, true, (41299/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [51, 35, 65, 21, 52, 14], ⟨369, false, (339/1000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [52, 36, 66, 22, 51, 13], ⟨689, false, (431341/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,9, true⟩, [53, 29, 18, 68, 53], ⟨479, false, (397513/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,8, true⟩, [53, 6, 68, 4, 45, 57], ⟨68, false, (333849/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,4, true⟩, [54, 7, 69, 5, 21, 55], ⟨246, false, (349113/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 2,8, true⟩, [55, 8, 70, 6, 55], ⟨268, false, (385231/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,7, false⟩, [56, 9, 71, 7, 72, 38, 3], ⟨467, false, (55763/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,9, false⟩, [57, 10, 72, 8, 26, 19], ⟨469, true, (49643/125000)⟩⟩]
def state49 : List Endpoint := [⟨469, true, (49643/125000)⟩, ⟨467, false, (55763/500000)⟩, ⟨268, false, (385231/1000000)⟩, ⟨246, false, (349113/1000000)⟩, ⟨68, false, (333849/1000000)⟩, ⟨479, false, (397513/1000000)⟩, ⟨689, false, (431341/1000000)⟩, ⟨369, false, (339/1000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨469, true, (49643/125000)⟩, ⟨467, false, (55763/500000)⟩, ⟨268, false, (385231/1000000)⟩, ⟨246, false, (349113/1000000)⟩, ⟨68, false, (333849/1000000)⟩, ⟨689, false, (431341/1000000)⟩, ⟨369, false, (339/1000)⟩, ⟨368, true, (167973/1000000)⟩, ⟨268, true, (20247/62500)⟩, ⟨679, false, (210331/1000000)⟩, ⟨689, true, (49783/125000)⟩, ⟨679, true, (271/1600)⟩, ⟨678, true, (62689/500000)⟩, ⟨69, false, (63369/250000)⟩, ⟨179, true, (41299/200000)⟩, ⟨169, true, (31069/250000)⟩, ⟨26, true, (111781/1000000)⟩, ⟨389, true, (301299/1000000)⟩, ⟨289, true, (799689/1000000)⟩, ⟨248, true, (85099/250000)⟩, ⟨469, false, (93603/200000)⟩, ⟨246, true, (7887/25000)⟩, ⟨24, true, (22429/62500)⟩, ⟨68, true, (231371/1000000)⟩, ⟨69, true, (4411/31250)⟩, ⟨148, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 23, 25, 26, 29, 32, 47, 48, 57, 59, 60, 62, 64, 66, 67, 69, 70, 71, 73, 74, 75, 76, 77, 79, 80] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,9, false⟩, [5, 30, 11, 12, 13, 28], ⟨79, false, (487397/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, false⟩, [6, 31, 12, 13, 9, 19], ⟨278, true, (75573/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 3,8, false⟩, [7, 32, 13, 14, 9, 19], ⟨378, true, (61897/500000)⟩⟩, ⟨.polynomial 144, [26, 27, 13], ⟨89, true, (770787/1000000)⟩⟩, ⟨.polynomial 145, [7, 40, 36], ⟨267, false, (163113/1000000)⟩⟩, ⟨.polynomial 2, [26, 40, 5], ⟨249, true, (100703/125000)⟩⟩, ⟨.polynomial 131, [14, 41, 16], ⟨289, true, (50951/62500)⟩⟩, ⟨.polynomial 92, [4, 40, 37], ⟨389, true, (154897/500000)⟩⟩]
def state50 : List Endpoint := [⟨389, true, (154897/500000)⟩, ⟨289, true, (50951/62500)⟩, ⟨249, true, (100703/125000)⟩, ⟨267, false, (163113/1000000)⟩, ⟨89, true, (770787/1000000)⟩, ⟨378, true, (61897/500000)⟩, ⟨278, true, (75573/250000)⟩, ⟨79, false, (487397/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 94, [39, 22, 38], ⟨189, true, (78499/200000)⟩⟩, ⟨.polynomial 9, [30, 2, 28, 44, 35], ⟨268, true, (329541/1000000)⟩⟩, ⟨.polynomial 132, [26, 22, 48, 0, 5], ⟨68, true, (273811/1000000)⟩⟩, ⟨.polynomial 133, [27, 21, 0, 46, 13], ⟨69, true, (5677/31250)⟩⟩, ⟨.polynomial 95, [50, 22, 0, 24, 21], ⟨68, true, (142193/500000)⟩⟩, ⟨.polynomial 95, [51, 23, 1, 25, 17], ⟨679, true, (5599/31250)⟩⟩, ⟨.polynomial 146, [35, 26, 4, 46, 9], ⟨468, true, (215193/500000)⟩⟩, ⟨.polynomial 147, [36, 1, 50, 47, 35], ⟨267, true, (139253/1000000)⟩⟩]
def state51 : List Endpoint := [⟨267, true, (139253/1000000)⟩, ⟨468, true, (215193/500000)⟩, ⟨679, true, (5599/31250)⟩, ⟨68, true, (142193/500000)⟩, ⟨69, true, (5677/31250)⟩, ⟨68, true, (273811/1000000)⟩, ⟨268, true, (329541/1000000)⟩, ⟨189, true, (78499/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 114, [37, 26, 51, 1, 36], ⟨268, true, (5531/15625)⟩⟩, ⟨.polynomial 116, [51, 27, 24, 32, 23], ⟨168, true, (42709/250000)⟩⟩, ⟨.polynomial 148, [58, 2, 56, 54, 19], ⟨27, true, (24209/125000)⟩⟩, ⟨.polynomial 137, [0, 31, 57, 17, 14], ⟨78, true, (321221/1000000)⟩⟩, ⟨.polynomial 149, [7, 11, 16, 2, 25], ⟨18, true, (11281/20000)⟩⟩, ⟨.polynomial 150, [4, 12, 14, 3, 26], ⟨128, true, (644977/1000000)⟩⟩, ⟨.polynomial 138, [5, 52, 15, 34, 27], ⟨278, true, (979/3125)⟩⟩, ⟨.polynomial 140, [35, 45, 0, 64, 6, 63, 18], ⟨48, true, (20509/31250)⟩⟩]
def state52 : List Endpoint := [⟨48, true, (20509/31250)⟩, ⟨278, true, (979/3125)⟩, ⟨128, true, (644977/1000000)⟩, ⟨18, true, (11281/20000)⟩, ⟨78, true, (321221/1000000)⟩, ⟨27, true, (24209/125000)⟩, ⟨168, true, (42709/250000)⟩, ⟨268, true, (5531/15625)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨48, true, (20509/31250)⟩, ⟨128, true, (644977/1000000)⟩, ⟨18, true, (11281/20000)⟩, ⟨78, true, (321221/1000000)⟩, ⟨27, true, (24209/125000)⟩, ⟨69, true, (5677/31250)⟩, ⟨189, true, (78499/200000)⟩, ⟨389, true, (154897/500000)⟩, ⟨289, true, (50951/62500)⟩, ⟨249, true, (100703/125000)⟩, ⟨267, false, (163113/1000000)⟩, ⟨79, false, (487397/1000000)⟩, ⟨268, false, (385231/1000000)⟩, ⟨689, true, (49783/125000)⟩, ⟨678, true, (62689/500000)⟩, ⟨169, true, (31069/250000)⟩, ⟨26, true, (111781/1000000)⟩, ⟨469, false, (93603/200000)⟩, ⟨24, true, (22429/62500)⟩, ⟨148, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 2, 3, 4, 5, 12, 15, 16, 17, 18, 19, 23, 26, 34, 36, 39, 40, 44, 46, 49, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 65] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 32, [13, 18, 8, 32, 26, 0, 12], ⟨49, true, (363123/500000)⟩⟩, ⟨.polynomial 151, [15, 0, 24, 33, 14, 32, 23], ⟨679, true, (227/1250)⟩⟩, ⟨.polynomial 152, [15, 6, 10, 31, 28, 5, 13], ⟨268, true, (375097/1000000)⟩⟩, ⟨.polynomial 152, [15, 14, 11, 32, 29, 6, 16], ⟨27, false, (103037/500000)⟩⟩, ⟨.polynomial 153, [33, 13, 2, 22, 9, 31, 15], ⟨246, true, (322093/1000000)⟩⟩, ⟨.polynomial 120, [7, 31, 11, 21, 35, 2, 26], ⟨126, true, (149703/1000000)⟩⟩, ⟨.polynomial 44, [34, 21, 13, 0, 14, 31, 26], ⟨168, true, (1421/8000)⟩⟩, ⟨.polynomial 45, [3, 26, 25, 31, 38, 8, 34], ⟨18, false, (166167/250000)⟩⟩]
def state53 : List Endpoint := [⟨18, false, (166167/250000)⟩, ⟨168, true, (1421/8000)⟩, ⟨126, true, (149703/1000000)⟩, ⟨246, true, (322093/1000000)⟩, ⟨27, false, (103037/500000)⟩, ⟨268, true, (375097/1000000)⟩, ⟨679, true, (227/1250)⟩, ⟨49, true, (363123/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 45, [26, 32, 35, 10, 39, 9, 4], ⟨148, true, (35379/50000)⟩⟩, ⟨.polynomial 154, [19, 1, 25, 33, 13, 2, 38], ⟨128, false, (8551/12500)⟩⟩, ⟨.polynomial 46, [27, 0, 36, 1, 19, 3, 16], ⟨246, false, (141729/500000)⟩⟩]
def state54 : List Endpoint := [⟨246, false, (141729/500000)⟩, ⟨128, false, (8551/12500)⟩, ⟨148, true, (35379/50000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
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
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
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
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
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
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  exact false_of_endpoints (index := areaIndex (2,4,6))
    (l := 6) (u := 0) (low := (322093/1000000)) (high := (141729/500000))
    hstate54 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRmpppmpppm.bounds_hold p hc  hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR
  exact Stage0.excluded p hc hbox hAFP hAEP hBEQ hBFP hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmpppmpppmp
