module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmpm

/-! The scalar contradiction of the CR/SH route Rppmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmpm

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

open UpperSigns.CR_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (9,2,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (7,4,0) false, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (3,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (0,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (0,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-6756999/251000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((21094693026079/2761000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((15840230607/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-3030181/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((9201579/138050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-5057997160989/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((18511/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((69406025139/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1120737585407/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (2,7,9) false) :: (Bracket.fact (2,7,5) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 3, .central true, .hull 2, false, false⟩, ⟨6, .hull 4, .central true, .hull 2, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (7,4,0) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb19 := (Bracket.fact (3,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb20 := (Bracket.fact (8,1,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    change 0 < sarea (W 9) (W 2) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 2 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,2,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,2,6) false) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,2,6) false hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (2,1,9)) (sg := false) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 9 false
          [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (9,2,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (232313/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (26007627453/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((26007627453/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (232313/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((232313/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (26007627453/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26007627453/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (135386599/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((135386599/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (267687/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-267687/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (267687/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-267687/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (21586590322219/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-21586590322219/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,8,9⟩
def clause : Clause := [[(-1,[13, 189]), (1,[18, 139]), (-1,[19, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,3,1,8⟩
def clause : Clause := [[(-1,[39, 189]), (-1,[19, 389]), (1,[89, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 3 5 1 7 8
def clause : Clause := [[(-1,[157, 38]), (-1,[178, 35]), (-1,[578, 13]), (1,[158, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 7 3 4 1 9
def clause : Clause := [[(-1,[134, 79]), (-1,[149, 37]), (1,[139, 47]), (-1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(-1,[135, 79]), (-1,[159, 37]), (1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 9 4 1 7 8
def clause : Clause := [[(-1,[147, 89]), (-1,[178, 49]), (1,[478, 19]), (-1,[148, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 4 0 1 6 8
def clause : Clause := [[(-1,[16, 348]), (1,[168, 34]), (-1,[68, 134]), (-1,[18, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(-1,[168, 349]), (1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 0 3 7 9
def clause : Clause := [[(-1,[37, 149]), (1,[379, 14]), (-1,[79, 134]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 8 0 1 7 9
def clause : Clause := [[(-1,[17, 589]), (-1,[179, 58]), (-1,[79, 158]), (1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 8 9 0 3 5 1
def clause : Clause := [[(-1,[35, 189]), (1,[135, 89]), (-1,[15, 389]), (-1,[13, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (0,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(1,[36, 378]), (-1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨4,3,1,6,9⟩
def clause : Clause := [[(1,[134, 469]), (-1,[346, 149]), (-1,[349, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(-1,[347, 178]), (1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 1 7 0 3 4 8
def clause : Clause := [[(-1,[34, 178]), (-1,[348, 17]), (1,[48, 137]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (0,1,7,9)
def clause : Clause := [[(-1,[17]), (-1,[79]), (1,[19]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [[(-1,[14, 167]), (-1,[16, 147]), (1,[17, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,3,1,6,8⟩
def clause : Clause := [[(1,[134, 468]), (-1,[346, 148]), (-1,[348, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [[(-1,[37, 479]), (1,[47, 379]), (-1,[79, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (1,[136, 467]), (-1,[367, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(1,[136, 689]), (-1,[368, 169]), (-1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(-1,[347, 167]), (1,[137, 467]), (-1,[367, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,0,3,1,8⟩
def clause : Clause := [[(1,[36, 168]), (-1,[16, 368]), (-1,[68, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.1
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [58, 51, 57, 55, 14], ⟨13, true, (109763/1000000)⟩⟩, ⟨.polynomial 1, [56, 48, 0, 51, 11], ⟨39, true, (241787/1000000)⟩⟩, ⟨.polynomial 2, [45, 37, 44, 39, 9], ⟨136, true, (137/1250)⟩⟩, ⟨.polynomial 3, [47, 26, 42, 33, 6], ⟨359, true, (65941/500000)⟩⟩, ⟨.polynomial 4, [3, 31, 51, 47, 8], ⟨14, true, (295411/1000000)⟩⟩, ⟨.polynomial 5, [4, 20, 52, 43, 9], ⟨18, true, (31439/200000)⟩⟩, ⟨.polynomial 6, [49, 29, 43, 38, 12], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 7, [50, 24, 45, 36, 9], ⟨137, true, (120173/1000000)⟩⟩]
def state0 : List Endpoint := [⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨18, true, (31439/200000)⟩, ⟨14, true, (295411/1000000)⟩, ⟨359, true, (65941/500000)⟩, ⟨136, true, (137/1250)⟩, ⟨39, true, (241787/1000000)⟩, ⟨13, true, (109763/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [6, 1, 55, 48, 12], ⟨49, true, (19049/125000)⟩⟩, ⟨.polynomial 9, [7, 24, 56, 42, 13], ⟨89, true, (210579/1000000)⟩⟩, ⟨.polynomial 10, [35, 63, 27, 65, 31, 9, 11], ⟨37, true, (3253/31250)⟩⟩, ⟨.polynomial 11, [39, 66, 49, 63, 52, 62, 19], ⟨58, true, (255301/1000000)⟩⟩, ⟨.polynomial 12, [55, 58, 40, 66, 53, 61, 17], ⟨46, true, (71839/500000)⟩⟩, ⟨.polynomial 13, [56, 58, 6, 2, 53, 61, 17], ⟨47, true, (148183/1000000)⟩⟩, ⟨.polynomial 14, [53, 59, 37, 3, 10, 62, 18], ⟨57, true, (25991/250000)⟩⟩, ⟨.polynomial 15, [44, 5, 32, 6, 43, 60, 24], ⟨478, true, (137753/1000000)⟩⟩]
def state1 : List Endpoint := [⟨478, true, (137753/1000000)⟩, ⟨57, true, (25991/250000)⟩, ⟨47, true, (148183/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨58, true, (255301/1000000)⟩, ⟨37, true, (3253/31250)⟩, ⟨89, true, (210579/1000000)⟩, ⟨49, true, (19049/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [65, 57, 62, 59, 10, 58, 29], ⟨168, true, (21253/200000)⟩⟩, ⟨.polynomial 17, [0, 57, 32, 59, 35, 58, 25], ⟨689, true, (93031/1000000)⟩⟩, ⟨.polynomial 18, [7, 11, 63, 61, 16, 47, 29], ⟨379, true, (131191/1000000)⟩⟩, ⟨.polynomial 19, [53, 12, 52, 48, 0, 47, 27], ⟨789, true, (26829/250000)⟩⟩, ⟨.polynomial 20, [68, 39, 36, 8, 65, 44, 29], ⟨578, true, (26921/200000)⟩⟩, ⟨.polynomial 21, [63, 36, 56, 49, 61, 4, 26], ⟨469, true, (3693/31250)⟩⟩, ⟨.polynomial 22, [65, 68, 17, 58, 21, 48, 35], ⟨168, true, (123707/1000000)⟩⟩, ⟨.polynomial 23, [78, 41, 74, 58, 22, 45, 29], ⟨69, true, (105833/500000)⟩⟩]
def state2 : List Endpoint := [⟨69, true, (105833/500000)⟩, ⟨168, true, (123707/1000000)⟩, ⟨469, true, (3693/31250)⟩, ⟨578, true, (26921/200000)⟩, ⟨789, true, (26829/250000)⟩, ⟨379, true, (131191/1000000)⟩, ⟨689, true, (93031/1000000)⟩, ⟨168, true, (21253/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [79, 40, 63, 69, 23, 44, 34], ⟨379, true, (166347/1000000)⟩⟩, ⟨.polynomial 25, [80, 40, 76, 58, 24, 44, 31], ⟨89, true, (33859/125000)⟩⟩, ⟨.polynomial 26, [12, 74, 55], ⟨14, true, (334183/1000000)⟩⟩, ⟨.polynomial 27, [12, 75, 52], ⟨15, true, (72491/250000)⟩⟩, ⟨.polynomial 28, [70, 63, 6], ⟨349, true, (19011/62500)⟩⟩, ⟨.polynomial 29, [26, 65, 6], ⟨138, true, (326307/1000000)⟩⟩, ⟨.polynomial 30, [22, 5, 46], ⟨139, true, (1186/3125)⟩⟩, ⟨.polynomial 31, [67, 66, 13], ⟨389, true, (279031/1000000)⟩⟩]
def state3 : List Endpoint := [⟨389, true, (279031/1000000)⟩, ⟨139, true, (1186/3125)⟩, ⟨138, true, (326307/1000000)⟩, ⟨349, true, (19011/62500)⟩, ⟨15, true, (72491/250000)⟩, ⟨14, true, (334183/1000000)⟩, ⟨89, true, (33859/125000)⟩, ⟨379, true, (166347/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨389, true, (279031/1000000)⟩, ⟨139, true, (1186/3125)⟩, ⟨138, true, (326307/1000000)⟩, ⟨349, true, (19011/62500)⟩, ⟨15, true, (72491/250000)⟩, ⟨14, true, (334183/1000000)⟩, ⟨89, true, (33859/125000)⟩, ⟨379, true, (166347/1000000)⟩, ⟨69, true, (105833/500000)⟩, ⟨168, true, (123707/1000000)⟩, ⟨578, true, (26921/200000)⟩, ⟨789, true, (26829/250000)⟩, ⟨478, true, (137753/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨58, true, (255301/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨359, true, (65941/500000)⟩, ⟨136, true, (137/1250)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 16, 19, 20, 24, 25, 28, 29, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 48, 49, 51, 55, 57, 58, 61, 62, 63, 64, 67, 68, 71, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [38, 12, 33], ⟨148, true, (323753/1000000)⟩⟩, ⟨.polynomial 33, [37, 11, 34], ⟨158, true, (64121/200000)⟩⟩, ⟨.polynomial 34, [35, 34, 13], ⟨189, true, (73329/250000)⟩⟩, ⟨.polynomial 35, [8, 30], ⟨49, true, (96301/500000)⟩⟩, ⟨.polynomial 36, [3, 23], ⟨489, true, (21077/200000)⟩⟩, ⟨.polynomial 37, [9], ⟨13, true, (72491/250000)⟩⟩, ⟨.polynomial 38, [53], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 39, [], ⟨348, false, (249/1000)⟩⟩]
def state4 : List Endpoint := [⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (72491/250000)⟩, ⟨489, true, (21077/200000)⟩, ⟨49, true, (96301/500000)⟩, ⟨189, true, (73329/250000)⟩, ⟨158, true, (64121/200000)⟩, ⟨148, true, (323753/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [39, 54, 21, 64, 61, 25, 47], ⟨569, true, (1247/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [39, 52, 59, 65, 66, 23], ⟨56, true, (68163/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [40, 53, 60, 66, 64, 58, 50], ⟨456, true, (14021/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [41, 54, 61, 67, 16, 58, 10], ⟨146, true, (97347/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [42, 55, 62, 68, 8, 15, 7], ⟨469, true, (154697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [43, 56, 63, 69, 17, 57, 11], ⟨156, true, (337559/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [44, 57, 64, 70, 66, 29, 47], ⟨167, true, (19537/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [45, 58, 65, 71, 66, 16, 12], ⟨169, true, (298799/1000000)⟩⟩]
def state5 : List Endpoint := [⟨169, true, (298799/1000000)⟩, ⟨167, true, (19537/200000)⟩, ⟨156, true, (337559/1000000)⟩, ⟨469, true, (154697/1000000)⟩, ⟨146, true, (97347/250000)⟩, ⟨456, true, (14021/125000)⟩, ⟨56, true, (68163/500000)⟩, ⟨569, true, (1247/12500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [46, 59, 66, 72, 22, 16], ⟨689, true, (23703/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [44, 49, 66, 69, 75, 64, 20], ⟨347, true, (396371/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [45, 50, 67, 70, 75, 62, 35], ⟨357, true, (76261/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [46, 51, 68, 71, 13, 41], ⟨137, false, (331661/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [47, 52, 69, 72, 76, 38, 62], ⟨367, true, (48281/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [48, 53, 70, 73, 75, 62, 60], ⟨457, true, (14607/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [49, 54, 71, 74, 35, 10, 9], ⟨467, true, (99383/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [50, 55, 72, 75, 13, 9, 14], ⟨567, true, (158633/1000000)⟩⟩]
def state6 : List Endpoint := [⟨567, true, (158633/1000000)⟩, ⟨467, true, (99383/500000)⟩, ⟨457, true, (14607/125000)⟩, ⟨367, true, (48281/500000)⟩, ⟨137, false, (331661/1000000)⟩, ⟨357, true, (76261/250000)⟩, ⟨347, true, (396371/1000000)⟩, ⟨689, true, (23703/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [51, 56, 73, 76, 38, 22, 58], ⟨578, true, (35333/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,8, false⟩, [52, 57, 74, 77, 75, 34, 8], ⟨678, true, (99977/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [53, 58, 75, 78, 34, 10], ⟨679, true, (21907/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [54, 59, 76, 79, 33, 24], ⟨789, true, (121063/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [54, 66, 43, 10, 45, 67, 63], ⟨579, true, (777/8000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [54, 16, 71, 75, 23, 34, 80], ⟨16, true, (28727/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [55, 17, 72, 76, 77, 31], ⟨136, true, (120923/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [56, 18, 73, 77, 57, 47], ⟨146, false, (83289/125000)⟩⟩]
def state7 : List Endpoint := [⟨146, false, (83289/125000)⟩, ⟨136, true, (120923/1000000)⟩, ⟨16, true, (28727/100000)⟩, ⟨579, true, (777/8000)⟩, ⟨789, true, (121063/1000000)⟩, ⟨679, true, (21907/200000)⟩, ⟨678, true, (99977/1000000)⟩, ⟨578, true, (35333/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [56, 68, 47, 13, 77, 72, 31], ⟨478, true, (43327/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,9, true⟩, [1, 18, 10, 71, 36, 55, 75], ⟨379, false, (217481/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [55, 67, 1, 72, 60, 79], ⟨347, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [56, 68, 2, 73, 82, 37], ⟨137, true, (1969/15625)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,8, true⟩, [57, 69, 3, 74, 28, 59], ⟨378, false, (550313/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [57, 70, 12, 73, 94, 31, 92], ⟨37, true, (19389/62500)⟩⟩, ⟨.polynomial 40, [84, 80, 25], ⟨349, true, (340697/1000000)⟩⟩, ⟨.polynomial 41, [8, 82, 48], ⟨138, true, (33763/100000)⟩⟩]
def state8 : List Endpoint := [⟨138, true, (33763/100000)⟩, ⟨349, true, (340697/1000000)⟩, ⟨37, true, (19389/62500)⟩, ⟨378, false, (550313/1000000)⟩, ⟨137, true, (1969/15625)⟩, ⟨347, false, (1297/2000)⟩, ⟨379, false, (217481/500000)⟩, ⟨478, true, (43327/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨138, true, (33763/100000)⟩, ⟨349, true, (340697/1000000)⟩, ⟨37, true, (19389/62500)⟩, ⟨378, false, (550313/1000000)⟩, ⟨137, true, (1969/15625)⟩, ⟨347, false, (1297/2000)⟩, ⟨379, false, (217481/500000)⟩, ⟨478, true, (43327/250000)⟩, ⟨16, true, (28727/100000)⟩, ⟨579, true, (777/8000)⟩, ⟨789, true, (121063/1000000)⟩, ⟨679, true, (21907/200000)⟩, ⟨678, true, (99977/1000000)⟩, ⟨578, true, (35333/200000)⟩, ⟨567, true, (158633/1000000)⟩, ⟨467, true, (99383/500000)⟩, ⟨457, true, (14607/125000)⟩, ⟨367, true, (48281/500000)⟩, ⟨137, false, (331661/1000000)⟩, ⟨357, true, (76261/250000)⟩, ⟨347, true, (396371/1000000)⟩, ⟨689, true, (23703/250000)⟩, ⟨167, true, (19537/200000)⟩, ⟨456, true, (14021/125000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (72491/250000)⟩, ⟨15, true, (72491/250000)⟩, ⟨14, true, (334183/1000000)⟩, ⟨379, true, (166347/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨359, true, (65941/500000)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 29, 32, 33, 34, 44, 45, 47, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 94, 95, 97, 98] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [4, 29, 44], ⟨139, true, (385363/1000000)⟩⟩, ⟨.polynomial 43, [18, 55, 13], ⟨378, true, (289539/1000000)⟩⟩, ⟨.polynomial 44, [56, 55, 23], ⟨389, true, (70203/250000)⟩⟩, ⟨.polynomial 45, [52, 18, 25], ⟨146, true, (389451/1000000)⟩⟩, ⟨.polynomial 46, [53, 11, 49], ⟨148, true, (89827/250000)⟩⟩, ⟨.polynomial 47, [52, 19, 27], ⟨156, true, (174659/500000)⟩⟩, ⟨.polynomial 48, [53, 19, 51], ⟨158, true, (72533/200000)⟩⟩, ⟨.polynomial 49, [29, 51, 18], ⟨169, true, (15011/50000)⟩⟩]
def state9 : List Endpoint := [⟨169, true, (15011/50000)⟩, ⟨158, true, (72533/200000)⟩, ⟨156, true, (174659/500000)⟩, ⟨148, true, (89827/250000)⟩, ⟨146, true, (389451/1000000)⟩, ⟨389, true, (70203/250000)⟩, ⟨378, true, (289539/1000000)⟩, ⟨139, true, (385363/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [53, 52, 18], ⟨189, true, (307063/1000000)⟩⟩, ⟨.polynomial 51, [74, 8, 35, 40, 45], ⟨39, true, (139507/500000)⟩⟩, ⟨.polynomial 52, [12, 64, 74, 27, 13], ⟨36, true, (101381/1000000)⟩⟩, ⟨.polynomial 2, [69, 64, 68, 10, 48], ⟨136, true, (121581/1000000)⟩⟩, ⟨.polynomial 53, [69, 42, 13, 8, 50], ⟨469, true, (32673/200000)⟩⟩, ⟨.polynomial 54, [64, 43, 63, 8, 38], ⟨489, true, (143529/1000000)⟩⟩, ⟨.polynomial 3, [73, 60, 69, 64, 39], ⟨359, true, (200247/1000000)⟩⟩, ⟨.polynomial 55, [38, 61, 65, 9, 40], ⟨569, true, (28051/200000)⟩⟩]
def state10 : List Endpoint := [⟨569, true, (28051/200000)⟩, ⟨359, true, (200247/1000000)⟩, ⟨489, true, (143529/1000000)⟩, ⟨469, true, (32673/200000)⟩, ⟨136, true, (121581/1000000)⟩, ⟨36, true, (101381/1000000)⟩, ⟨39, true, (139507/500000)⟩, ⟨189, true, (307063/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [67, 62, 66, 9, 41], ⟨589, true, (69243/500000)⟩⟩, ⟨.polynomial 5, [43, 8, 79, 17, 51], ⟨18, true, (265559/1000000)⟩⟩, ⟨.polynomial 6, [76, 64, 17, 70, 54], ⟨149, true, (127937/1000000)⟩⟩, ⟨.polynomial 7, [77, 64, 19, 68, 52], ⟨137, true, (63707/500000)⟩⟩, ⟨.polynomial 57, [22, 64, 80, 0, 26], ⟨17, true, (23393/250000)⟩⟩, ⟨.polynomial 58, [41, 66, 19, 70, 39], ⟨478, true, (192333/1000000)⟩⟩, ⟨.polynomial 11, [17, 87, 22, 85, 78, 49, 60], ⟨58, true, (63427/200000)⟩⟩, ⟨.polynomial 12, [81, 84, 18, 12, 79, 31, 58], ⟨46, true, (3701/20000)⟩⟩]
def state11 : List Endpoint := [⟨46, true, (3701/20000)⟩, ⟨58, true, (63427/200000)⟩, ⟨478, true, (192333/1000000)⟩, ⟨17, true, (23393/250000)⟩, ⟨137, true, (63707/500000)⟩, ⟨149, true, (127937/1000000)⟩, ⟨18, true, (265559/1000000)⟩, ⟨589, true, (69243/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 13, [82, 84, 5, 26, 25, 3, 58], ⟨47, true, (98631/500000)⟩⟩, ⟨.polynomial 14, [80, 85, 71, 27, 10, 4, 59], ⟨57, true, (141127/1000000)⟩⟩, ⟨.polynomial 16, [34, 82, 87, 84, 8, 83, 69], ⟨168, true, (5613/40000)⟩⟩, ⟨.polynomial 17, [0, 28, 18, 84, 19, 83, 65], ⟨689, true, (5949/50000)⟩⟩, ⟨.polynomial 18, [30, 9, 88, 86, 18, 77, 69], ⟨379, true, (172883/1000000)⟩⟩, ⟨.polynomial 19, [27, 10, 26, 78, 0, 24, 67], ⟨789, true, (142929/1000000)⟩⟩, ⟨.polynomial 59, [95, 11, 57, 31, 56, 80, 66], ⟨49, true, (110811/500000)⟩⟩, ⟨.polynomial 60, [26, 50, 31, 47, 87, 78, 69], ⟨578, true, (17993/100000)⟩⟩]
def state12 : List Endpoint := [⟨578, true, (17993/100000)⟩, ⟨49, true, (110811/500000)⟩, ⟨789, true, (142929/1000000)⟩, ⟨379, true, (172883/1000000)⟩, ⟨689, true, (5949/50000)⟩, ⟨168, true, (5613/40000)⟩, ⟨57, true, (141127/1000000)⟩, ⟨47, true, (98631/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨578, true, (17993/100000)⟩, ⟨49, true, (110811/500000)⟩, ⟨789, true, (142929/1000000)⟩, ⟨689, true, (5949/50000)⟩, ⟨57, true, (141127/1000000)⟩, ⟨47, true, (98631/500000)⟩, ⟨46, true, (3701/20000)⟩, ⟨58, true, (63427/200000)⟩, ⟨478, true, (192333/1000000)⟩, ⟨17, true, (23393/250000)⟩, ⟨137, true, (63707/500000)⟩, ⟨149, true, (127937/1000000)⟩, ⟨589, true, (69243/500000)⟩, ⟨569, true, (28051/200000)⟩, ⟨359, true, (200247/1000000)⟩, ⟨489, true, (143529/1000000)⟩, ⟨469, true, (32673/200000)⟩, ⟨136, true, (121581/1000000)⟩, ⟨36, true, (101381/1000000)⟩, ⟨169, true, (15011/50000)⟩, ⟨37, true, (19389/62500)⟩, ⟨378, false, (550313/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨579, true, (777/8000)⟩, ⟨137, false, (331661/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (72491/250000)⟩, ⟨15, true, (72491/250000)⟩, ⟨14, true, (334183/1000000)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 24, 34, 35, 37, 41, 50, 56, 57, 58, 59, 60, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 61, [63, 43, 54, 9, 61, 47, 24], ⟨48, true, (100467/500000)⟩⟩, ⟨.polynomial 22, [57, 60, 30, 53, 28, 47, 42], ⟨168, true, (148351/1000000)⟩⟩, ⟨.polynomial 23, [64, 21, 30, 53, 29, 15, 36], ⟨69, true, (4071/15625)⟩⟩, ⟨.polynomial 24, [65, 45, 56, 61, 30, 26, 41], ⟨379, true, (12097/62500)⟩⟩, ⟨.polynomial 62, [22, 10, 59], ⟨34, true, (379431/1000000)⟩⟩, ⟨.polynomial 63, [23, 64, 57], ⟨38, true, (287381/1000000)⟩⟩, ⟨.polynomial 26, [11, 15, 53], ⟨14, true, (191917/500000)⟩⟩, ⟨.polynomial 27, [11, 16, 52], ⟨15, true, (327699/1000000)⟩⟩]
def state13 : List Endpoint := [⟨15, true, (327699/1000000)⟩, ⟨14, true, (191917/500000)⟩, ⟨38, true, (287381/1000000)⟩, ⟨34, true, (379431/1000000)⟩, ⟨379, true, (12097/62500)⟩, ⟨69, true, (4071/15625)⟩, ⟨168, true, (148351/1000000)⟩, ⟨48, true, (100467/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 64, [17, 66, 50], ⟨19, true, (69893/250000)⟩⟩, ⟨.polynomial 28, [64, 60, 25], ⟨349, true, (69873/200000)⟩⟩, ⟨.polynomial 29, [27, 62, 8], ⟨138, true, (90733/250000)⟩⟩, ⟨.polynomial 30, [21, 7, 53], ⟨139, true, (206983/500000)⟩⟩, ⟨.polynomial 31, [64, 63, 15], ⟨389, true, (15249/50000)⟩⟩, ⟨.polynomial 32, [60, 21, 56], ⟨148, true, (378333/1000000)⟩⟩, ⟨.polynomial 33, [59, 14, 57], ⟨158, true, (36593/100000)⟩⟩, ⟨.polynomial 34, [58, 57, 17], ⟨189, true, (328929/1000000)⟩⟩]
def state14 : List Endpoint := [⟨189, true, (328929/1000000)⟩, ⟨158, true, (36593/100000)⟩, ⟨148, true, (378333/1000000)⟩, ⟨389, true, (15249/50000)⟩, ⟨139, true, (206983/500000)⟩, ⟨138, true, (90733/250000)⟩, ⟨349, true, (69873/200000)⟩, ⟨19, true, (69893/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 37, [8], ⟨13, true, (327699/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [57, 69, 76, 35, 10, 73, 3], ⟨146, true, (433707/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [58, 70, 77, 36, 19, 8, 33], ⟨469, true, (192483/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [59, 71, 78, 37, 28, 29, 62], ⟨167, true, (12379/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [60, 72, 79, 38, 11, 8, 4], ⟨169, true, (15601/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [58, 63, 79, 30, 16, 77, 11], ⟨347, true, (53721/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [59, 64, 80, 31, 84, 75, 36], ⟨357, true, (344069/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [60, 65, 81, 32, 6, 55], ⟨137, false, (80891/250000)⟩⟩]
def state15 : List Endpoint := [⟨137, false, (80891/250000)⟩, ⟨357, true, (344069/1000000)⟩, ⟨347, true, (53721/125000)⟩, ⟨169, true, (15601/50000)⟩, ⟨167, true, (12379/125000)⟩, ⟨469, true, (192483/1000000)⟩, ⟨146, true, (433707/1000000)⟩, ⟨13, true, (327699/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [61, 66, 82, 33, 42, 41, 75], ⟨367, true, (100931/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,8, false⟩, [62, 67, 83, 34, 19, 14, 12], ⟨378, true, (4803/15625)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [63, 68, 84, 35, 32, 8, 7], ⟨467, true, (240011/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [64, 69, 85, 36, 26, 13, 42], ⟨478, true, (20623/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [65, 70, 86, 37, 35, 13, 40], ⟨578, true, (361/1600)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,8, false⟩, [66, 71, 87, 38, 88, 27, 32], ⟨678, true, (55243/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [67, 72, 88, 39, 27, 9], ⟨679, true, (6143/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [67, 78, 41, 9, 67], ⟨147, false, (319313/1000000)⟩⟩]
def state16 : List Endpoint := [⟨147, false, (319313/1000000)⟩, ⟨679, true, (6143/50000)⟩, ⟨678, true, (55243/500000)⟩, ⟨578, true, (361/1600)⟩, ⟨478, true, (20623/100000)⟩, ⟨467, true, (240011/1000000)⟩, ⟨378, true, (4803/15625)⟩, ⟨367, true, (100931/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [68, 79, 42, 10, 46, 80, 76], ⟨579, true, (104379/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [55, 6, 8, 88, 89, 43], ⟨136, true, (31571/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [56, 7, 9, 89, 70, 2], ⟨146, false, (26407/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [70, 16, 86, 90, 18, 28, 26], ⟨16, true, (37817/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [57, 6, 88, 11, 56, 30], ⟨36, true, (105133/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [2, 17, 10, 84, 30, 1], ⟨17, true, (100197/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,9, true⟩, [3, 18, 11, 85, 28, 70, 89], ⟨379, false, (52973/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [70, 82, 11, 86, 95, 28], ⟨137, true, (130539/1000000)⟩⟩]
def state17 : List Endpoint := [⟨137, true, (130539/1000000)⟩, ⟨379, false, (52973/125000)⟩, ⟨17, true, (100197/1000000)⟩, ⟨36, true, (105133/1000000)⟩, ⟨16, true, (37817/125000)⟩, ⟨146, false, (26407/40000)⟩, ⟨136, true, (31571/250000)⟩, ⟨579, true, (104379/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨137, true, (130539/1000000)⟩, ⟨379, false, (52973/125000)⟩, ⟨17, true, (100197/1000000)⟩, ⟨36, true, (105133/1000000)⟩, ⟨16, true, (37817/125000)⟩, ⟨136, true, (31571/250000)⟩, ⟨579, true, (104379/1000000)⟩, ⟨679, true, (6143/50000)⟩, ⟨578, true, (361/1600)⟩, ⟨478, true, (20623/100000)⟩, ⟨467, true, (240011/1000000)⟩, ⟨378, true, (4803/15625)⟩, ⟨367, true, (100931/1000000)⟩, ⟨137, false, (80891/250000)⟩, ⟨357, true, (344069/1000000)⟩, ⟨167, true, (12379/125000)⟩, ⟨469, true, (192483/1000000)⟩, ⟨146, true, (433707/1000000)⟩, ⟨13, true, (327699/1000000)⟩, ⟨189, true, (328929/1000000)⟩, ⟨389, true, (15249/50000)⟩, ⟨38, true, (287381/1000000)⟩, ⟨379, true, (12097/62500)⟩, ⟨168, true, (148351/1000000)⟩, ⟨57, true, (141127/1000000)⟩, ⟨47, true, (98631/500000)⟩, ⟨46, true, (3701/20000)⟩, ⟨149, true, (127937/1000000)⟩, ⟨378, false, (550313/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 27, 34, 36, 38, 44, 45, 46, 51, 61, 62, 65, 66, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 102] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [32, 45, 8, 47, 62, 18, 21], ⟨37, true, (326333/1000000)⟩⟩, ⟨.polynomial 65, [4, 27, 57], ⟨34, true, (383183/1000000)⟩⟩, ⟨.polynomial 66, [5, 62, 56], ⟨38, true, (291133/1000000)⟩⟩, ⟨.polynomial 67, [28, 5, 52], ⟨14, true, (390459/1000000)⟩⟩, ⟨.polynomial 68, [28, 6, 51], ⟨15, true, (83581/250000)⟩⟩, ⟨.polynomial 69, [43, 61, 10], ⟨146, false, (657211/1000000)⟩⟩, ⟨.polynomial 70, [62, 18, 16], ⟨347, true, (216971/500000)⟩⟩, ⟨.polynomial 40, [63, 60, 23], ⟨349, true, (378483/1000000)⟩⟩]
def state18 : List Endpoint := [⟨349, true, (378483/1000000)⟩, ⟨347, true, (216971/500000)⟩, ⟨146, false, (657211/1000000)⟩, ⟨15, true, (83581/250000)⟩, ⟨14, true, (390459/1000000)⟩, ⟨38, true, (291133/1000000)⟩, ⟨34, true, (383183/1000000)⟩, ⟨37, true, (326333/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 71, [22, 8, 55], ⟨135, true, (70951/125000)⟩⟩, ⟨.polynomial 41, [14, 63, 32], ⟨138, true, (73527/200000)⟩⟩, ⟨.polynomial 42, [10, 32, 54], ⟨139, true, (417091/1000000)⟩⟩, ⟨.polynomial 46, [60, 20, 56], ⟨148, true, (39223/100000)⟩⟩, ⟨.polynomial 48, [59, 20, 57], ⟨158, true, (3293/8000)⟩⟩, ⟨.polynomial 49, [28, 57, 20], ⟨169, true, (78723/250000)⟩⟩, ⟨.polynomial 52, [13, 68, 11, 26, 42], ⟨36, true, (1696/15625)⟩⟩, ⟨.polynomial 72, [72, 27, 71, 15, 44], ⟨136, true, (31683/250000)⟩⟩]
def state19 : List Endpoint := [⟨136, true, (31683/250000)⟩, ⟨36, true, (1696/15625)⟩, ⟨169, true, (78723/250000)⟩, ⟨158, true, (3293/8000)⟩, ⟨148, true, (39223/100000)⟩, ⟨139, true, (417091/1000000)⟩, ⟨138, true, (73527/200000)⟩, ⟨135, true, (70951/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 53, [72, 43, 8, 33, 54], ⟨469, true, (40171/200000)⟩⟩, ⟨.polynomial 54, [68, 44, 67, 5, 48], ⟨489, true, (158089/1000000)⟩⟩, ⟨.polynomial 3, [76, 64, 9, 68, 49], ⟨359, true, (52511/250000)⟩⟩, ⟨.polynomial 56, [70, 65, 69, 6, 50], ⟨589, true, (76683/500000)⟩⟩, ⟨.polynomial 73, [16, 35, 24, 69, 14], ⟨17, true, (101647/1000000)⟩⟩, ⟨.polynomial 6, [78, 67, 10, 73, 57], ⟨149, true, (16551/125000)⟩⟩, ⟨.polynomial 7, [79, 67, 12, 71, 55], ⟨137, true, (1639/12500)⟩⟩, ⟨.polynomial 74, [22, 29, 82, 37, 24], ⟨57, true, (155883/1000000)⟩⟩]
def state20 : List Endpoint := [⟨57, true, (155883/1000000)⟩, ⟨137, true, (1639/12500)⟩, ⟨149, true, (16551/125000)⟩, ⟨17, true, (101647/1000000)⟩, ⟨589, true, (76683/500000)⟩, ⟨359, true, (52511/250000)⟩, ⟨489, true, (158089/1000000)⟩, ⟨469, true, (40171/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 58, [17, 69, 35, 73, 37], ⟨478, true, (213077/1000000)⟩⟩, ⟨.polynomial 11, [13, 87, 15, 86, 80, 20, 63], ⟨58, true, (43487/125000)⟩⟩, ⟨.polynomial 12, [83, 86, 14, 11, 81, 30, 61], ⟨46, true, (196017/1000000)⟩⟩, ⟨.polynomial 13, [84, 86, 5, 26, 19, 6, 61], ⟨47, true, (211917/1000000)⟩⟩, ⟨.polynomial 17, [51, 20, 47, 84, 14, 83, 66], ⟨689, true, (33093/250000)⟩⟩, ⟨.polynomial 19, [40, 7, 49, 78, 51, 17, 67], ⟨789, true, (16541/100000)⟩⟩, ⟨.polynomial 59, [92, 8, 25, 22, 48, 80, 66], ⟨49, true, (65003/250000)⟩⟩, ⟨.polynomial 61, [29, 76, 86, 10, 28, 80, 44], ⟨48, true, (22303/100000)⟩⟩]
def state21 : List Endpoint := [⟨48, true, (22303/100000)⟩, ⟨49, true, (65003/250000)⟩, ⟨789, true, (16541/100000)⟩, ⟨689, true, (33093/250000)⟩, ⟨47, true, (211917/1000000)⟩, ⟨46, true, (196017/1000000)⟩, ⟨58, true, (43487/125000)⟩, ⟨478, true, (213077/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨48, true, (22303/100000)⟩, ⟨49, true, (65003/250000)⟩, ⟨789, true, (16541/100000)⟩, ⟨689, true, (33093/250000)⟩, ⟨47, true, (211917/1000000)⟩, ⟨46, true, (196017/1000000)⟩, ⟨58, true, (43487/125000)⟩, ⟨478, true, (213077/1000000)⟩, ⟨57, true, (155883/1000000)⟩, ⟨137, true, (1639/12500)⟩, ⟨149, true, (16551/125000)⟩, ⟨17, true, (101647/1000000)⟩, ⟨589, true, (76683/500000)⟩, ⟨359, true, (52511/250000)⟩, ⟨489, true, (158089/1000000)⟩, ⟨469, true, (40171/200000)⟩, ⟨136, true, (31683/250000)⟩, ⟨36, true, (1696/15625)⟩, ⟨158, true, (3293/8000)⟩, ⟨135, true, (70951/125000)⟩, ⟨14, true, (390459/1000000)⟩, ⟨37, true, (326333/1000000)⟩, ⟨579, true, (104379/1000000)⟩, ⟨357, true, (344069/1000000)⟩, ⟨13, true, (327699/1000000)⟩, ⟨378, false, (550313/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 23, 28, 31, 38, 46, 50, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 22, [54, 57, 20, 51, 24, 45, 40], ⟨168, true, (39733/250000)⟩⟩, ⟨.polynomial 24, [60, 42, 20, 57, 25, 23, 38], ⟨379, true, (207249/1000000)⟩⟩, ⟨.polynomial 62, [19, 7, 55], ⟨34, true, (397561/1000000)⟩⟩, ⟨.polynomial 63, [20, 60, 54], ⟨38, true, (18409/62500)⟩⟩, ⟨.polynomial 26, [8, 15, 50], ⟨14, true, (101641/250000)⟩⟩, ⟨.polynomial 27, [13, 16, 49], ⟨15, true, (35053/100000)⟩⟩, ⟨.polynomial 64, [17, 62, 47], ⟨19, true, (287647/1000000)⟩⟩, ⟨.polynomial 28, [60, 57, 22], ⟨349, true, (77371/200000)⟩⟩]
def state22 : List Endpoint := [⟨349, true, (77371/200000)⟩, ⟨19, true, (287647/1000000)⟩, ⟨15, true, (35053/100000)⟩, ⟨14, true, (101641/250000)⟩, ⟨38, true, (18409/62500)⟩, ⟨34, true, (397561/1000000)⟩, ⟨379, true, (207249/1000000)⟩, ⟨168, true, (39733/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 75, [31, 17, 52], ⟨135, true, (568189/1000000)⟩⟩, ⟨.polynomial 29, [25, 60, 8], ⟨138, true, (47333/125000)⟩⟩, ⟨.polynomial 30, [19, 8, 51], ⟨139, true, (431369/1000000)⟩⟩, ⟨.polynomial 31, [62, 61, 14], ⟨389, true, (79593/250000)⟩⟩, ⟨.polynomial 32, [58, 19, 54], ⟨148, true, (399077/1000000)⟩⟩, ⟨.polynomial 34, [55, 54, 15], ⟨189, true, (35141/100000)⟩⟩, ⟨.polynomial 37, [8], ⟨13, true, (35053/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [54, 66, 72, 32, 10, 69, 2], ⟨146, true, (451217/1000000)⟩⟩]
def state23 : List Endpoint := [⟨146, true, (451217/1000000)⟩, ⟨13, true, (35053/100000)⟩, ⟨189, true, (35141/100000)⟩, ⟨148, true, (399077/1000000)⟩, ⟨389, true, (79593/250000)⟩, ⟨139, true, (431369/1000000)⟩, ⟨138, true, (47333/125000)⟩, ⟨135, true, (568189/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [55, 67, 73, 33, 17, 8, 30], ⟨469, true, (43021/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [56, 68, 74, 34, 28, 26, 59], ⟨167, true, (101063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [57, 69, 75, 35, 11, 7, 4], ⟨169, true, (162629/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [55, 60, 75, 30, 16, 73, 11], ⟨347, true, (455059/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [56, 61, 76, 31, 79, 11, 33], ⟨357, true, (356703/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [57, 62, 77, 32, 6, 52], ⟨137, false, (63733/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [58, 63, 78, 33, 39, 38, 72], ⟨367, true, (103573/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,8, false⟩, [59, 64, 79, 34, 19, 13, 11], ⟨378, true, (159091/500000)⟩⟩]
def state24 : List Endpoint := [⟨378, true, (159091/500000)⟩, ⟨367, true, (103573/1000000)⟩, ⟨137, false, (63733/200000)⟩, ⟨357, true, (356703/1000000)⟩, ⟨347, true, (455059/1000000)⟩, ⟨169, true, (162629/500000)⟩, ⟨167, true, (101063/1000000)⟩, ⟨469, true, (43021/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [60, 65, 80, 35, 29, 8, 7], ⟨467, true, (127627/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [61, 66, 81, 36, 25, 12, 39], ⟨478, true, (44747/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [62, 67, 82, 37, 32, 44, 38], ⟨578, true, (10021/40000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,8, false⟩, [63, 68, 83, 38, 84, 26, 30], ⟨678, true, (116381/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [63, 74, 37, 8, 63], ⟨147, false, (72579/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [64, 75, 38, 9, 42, 76, 72], ⟨579, true, (52709/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [56, 5, 7, 83, 84, 39], ⟨136, true, (129643/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [57, 6, 8, 84, 66, 2], ⟨146, false, (326223/500000)⟩⟩]
def state25 : List Endpoint := [⟨146, false, (326223/500000)⟩, ⟨136, true, (129643/1000000)⟩, ⟨579, true, (52709/500000)⟩, ⟨147, false, (72579/250000)⟩, ⟨678, true, (116381/1000000)⟩, ⟨578, true, (10021/40000)⟩, ⟨478, true, (44747/200000)⟩, ⟨467, true, (127627/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [66, 15, 82, 85, 17, 27, 25], ⟨16, true, (12697/40000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [58, 5, 84, 10, 54, 29], ⟨36, true, (110583/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [2, 16, 9, 80, 29, 1], ⟨17, true, (54111/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,9, true⟩, [3, 17, 10, 81, 27, 66, 85], ⟨379, false, (102897/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [66, 78, 10, 82, 90, 26], ⟨137, true, (66241/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [66, 79, 10, 81, 96, 22, 33], ⟨37, true, (338659/1000000)⟩⟩, ⟨.polynomial 65, [4, 43, 91], ⟨34, true, (999/2500)⟩⟩, ⟨.polynomial 66, [5, 96, 90], ⟨38, true, (296583/1000000)⟩⟩]
def state26 : List Endpoint := [⟨38, true, (296583/1000000)⟩, ⟨34, true, (999/2500)⟩, ⟨37, true, (338659/1000000)⟩, ⟨137, true, (66241/500000)⟩, ⟨379, false, (102897/250000)⟩, ⟨17, true, (54111/500000)⟩, ⟨36, true, (110583/1000000)⟩, ⟨16, true, (12697/40000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨38, true, (296583/1000000)⟩, ⟨34, true, (999/2500)⟩, ⟨37, true, (338659/1000000)⟩, ⟨137, true, (66241/500000)⟩, ⟨379, false, (102897/250000)⟩, ⟨17, true, (54111/500000)⟩, ⟨16, true, (12697/40000)⟩, ⟨146, false, (326223/500000)⟩, ⟨136, true, (129643/1000000)⟩, ⟨579, true, (52709/500000)⟩, ⟨578, true, (10021/40000)⟩, ⟨478, true, (44747/200000)⟩, ⟨378, true, (159091/500000)⟩, ⟨367, true, (103573/1000000)⟩, ⟨137, false, (63733/200000)⟩, ⟨357, true, (356703/1000000)⟩, ⟨347, true, (455059/1000000)⟩, ⟨169, true, (162629/500000)⟩, ⟨167, true, (101063/1000000)⟩, ⟨469, true, (43021/200000)⟩, ⟨146, true, (451217/1000000)⟩, ⟨13, true, (35053/100000)⟩, ⟨189, true, (35141/100000)⟩, ⟨389, true, (79593/250000)⟩, ⟨379, true, (207249/1000000)⟩, ⟨168, true, (39733/250000)⟩, ⟨47, true, (211917/1000000)⟩, ⟨57, true, (155883/1000000)⟩, ⟨149, true, (16551/125000)⟩, ⟨378, false, (550313/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 38, 39, 44, 48, 50, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 67, [26, 5, 50], ⟨14, true, (413139/1000000)⟩⟩, ⟨.polynomial 68, [28, 6, 49], ⟨15, true, (71421/200000)⟩⟩, ⟨.polynomial 40, [59, 56, 21], ⟨349, true, (80221/200000)⟩⟩, ⟨.polynomial 71, [18, 6, 51], ⟨135, true, (116437/200000)⟩⟩, ⟨.polynomial 41, [12, 59, 29], ⟨138, true, (15263/40000)⟩⟩, ⟨.polynomial 42, [8, 29, 50], ⟨139, true, (432731/1000000)⟩⟩, ⟨.polynomial 46, [56, 17, 52], ⟨148, true, (81947/200000)⟩⟩, ⟨.polynomial 48, [55, 17, 53], ⟨158, true, (17461/40000)⟩⟩]
def state27 : List Endpoint := [⟨158, true, (17461/40000)⟩, ⟨148, true, (81947/200000)⟩, ⟨139, true, (432731/1000000)⟩, ⟨138, true, (15263/40000)⟩, ⟨135, true, (116437/200000)⟩, ⟨349, true, (80221/200000)⟩, ⟨15, true, (71421/200000)⟩, ⟨14, true, (413139/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 52, [10, 63, 8, 21, 37], ⟨36, true, (2261/20000)⟩⟩, ⟨.polynomial 72, [67, 22, 66, 12, 39], ⟨136, true, (64919/500000)⟩⟩, ⟨.polynomial 53, [67, 38, 7, 30, 49], ⟨469, true, (27567/125000)⟩⟩, ⟨.polynomial 54, [63, 39, 62, 4, 43], ⟨489, true, (5149/31250)⟩⟩, ⟨.polynomial 3, [71, 59, 8, 63, 44], ⟨359, true, (107237/500000)⟩⟩, ⟨.polynomial 56, [65, 60, 64, 5, 45], ⟨589, true, (80467/500000)⟩⟩, ⟨.polynomial 73, [13, 32, 20, 64, 21], ⟨17, true, (2731/25000)⟩⟩, ⟨.polynomial 6, [73, 62, 9, 68, 52], ⟨149, true, (33653/250000)⟩⟩]
def state28 : List Endpoint := [⟨149, true, (33653/250000)⟩, ⟨17, true, (2731/25000)⟩, ⟨589, true, (80467/500000)⟩, ⟨359, true, (107237/500000)⟩, ⟨489, true, (5149/31250)⟩, ⟨469, true, (27567/125000)⟩, ⟨136, true, (64919/500000)⟩, ⟨36, true, (2261/20000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 7, [74, 62, 11, 66, 50], ⟨137, true, (66421/500000)⟩⟩, ⟨.polynomial 74, [19, 26, 77, 32, 21], ⟨57, true, (167337/1000000)⟩⟩, ⟨.polynomial 58, [34, 64, 30, 68, 32], ⟨478, true, (3526/15625)⟩⟩, ⟨.polynomial 11, [12, 82, 14, 81, 75, 17, 58], ⟨58, true, (363767/1000000)⟩⟩, ⟨.polynomial 12, [78, 81, 13, 11, 76, 26, 56], ⟨46, true, (203453/1000000)⟩⟩, ⟨.polynomial 13, [79, 81, 5, 23, 18, 6, 56], ⟨47, true, (22311/100000)⟩⟩, ⟨.polynomial 17, [47, 19, 44, 79, 39, 78, 61], ⟨689, true, (9033/62500)⟩⟩, ⟨.polynomial 19, [35, 7, 46, 73, 47, 16, 62], ⟨789, true, (179529/1000000)⟩⟩]
def state29 : List Endpoint := [⟨789, true, (179529/1000000)⟩, ⟨689, true, (9033/62500)⟩, ⟨47, true, (22311/100000)⟩, ⟨46, true, (203453/1000000)⟩, ⟨58, true, (363767/1000000)⟩, ⟨478, true, (3526/15625)⟩, ⟨57, true, (167337/1000000)⟩, ⟨137, true, (66421/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 59, [87, 8, 22, 21, 45, 75, 61], ⟨49, true, (56567/200000)⟩⟩, ⟨.polynomial 61, [26, 71, 81, 10, 25, 75, 39], ⟨48, true, (14691/62500)⟩⟩, ⟨.polynomial 22, [84, 87, 25, 81, 47, 75, 70], ⟨168, true, (82027/500000)⟩⟩, ⟨.polynomial 24, [90, 72, 23, 87, 48, 36, 68], ⟨379, true, (42693/200000)⟩⟩, ⟨.polynomial 25, [91, 50, 26, 51, 49, 14, 65], ⟨89, true, (408719/1000000)⟩⟩, ⟨.polynomial 62, [20, 8, 86], ⟨34, true, (409503/1000000)⟩⟩, ⟨.polynomial 63, [21, 91, 85], ⟨38, true, (5981/20000)⟩⟩, ⟨.polynomial 26, [9, 16, 81], ⟨14, true, (8507/20000)⟩⟩]
def state30 : List Endpoint := [⟨14, true, (8507/20000)⟩, ⟨38, true, (5981/20000)⟩, ⟨34, true, (409503/1000000)⟩, ⟨89, true, (408719/1000000)⟩, ⟨379, true, (42693/200000)⟩, ⟨168, true, (82027/500000)⟩, ⟨48, true, (14691/62500)⟩, ⟨49, true, (56567/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨14, true, (8507/20000)⟩, ⟨38, true, (5981/20000)⟩, ⟨34, true, (409503/1000000)⟩, ⟨89, true, (408719/1000000)⟩, ⟨379, true, (42693/200000)⟩, ⟨168, true, (82027/500000)⟩, ⟨48, true, (14691/62500)⟩, ⟨49, true, (56567/200000)⟩, ⟨789, true, (179529/1000000)⟩, ⟨689, true, (9033/62500)⟩, ⟨47, true, (22311/100000)⟩, ⟨46, true, (203453/1000000)⟩, ⟨58, true, (363767/1000000)⟩, ⟨478, true, (3526/15625)⟩, ⟨57, true, (167337/1000000)⟩, ⟨137, true, (66421/500000)⟩, ⟨149, true, (33653/250000)⟩, ⟨17, true, (2731/25000)⟩, ⟨589, true, (80467/500000)⟩, ⟨359, true, (107237/500000)⟩, ⟨489, true, (5149/31250)⟩, ⟨469, true, (27567/125000)⟩, ⟨136, true, (64919/500000)⟩, ⟨36, true, (2261/20000)⟩, ⟨158, true, (17461/40000)⟩, ⟨138, true, (15263/40000)⟩, ⟨37, true, (338659/1000000)⟩, ⟨357, true, (356703/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 34, 47, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 27, [14, 17, 45], ⟨15, true, (369577/1000000)⟩⟩, ⟨.polynomial 64, [18, 57, 43], ⟨19, true, (7381/25000)⟩⟩, ⟨.polynomial 76, [38, 31, 27], ⟨148, false, (9299/12500)⟩⟩, ⟨.polynomial 28, [56, 53, 24], ⟨349, true, (50817/125000)⟩⟩, ⟨.polynomial 75, [31, 19, 49], ⟨135, true, (116509/200000)⟩⟩, ⟨.polynomial 29, [27, 56, 10], ⟨138, true, (96723/250000)⟩⟩, ⟨.polynomial 30, [21, 10, 48], ⟨139, true, (439307/1000000)⟩⟩, ⟨.polynomial 31, [58, 57, 16], ⟨389, true, (10329/31250)⟩⟩]
def state31 : List Endpoint := [⟨389, true, (10329/31250)⟩, ⟨139, true, (439307/1000000)⟩, ⟨138, true, (96723/250000)⟩, ⟨135, true, (116509/200000)⟩, ⟨349, true, (50817/125000)⟩, ⟨148, false, (9299/12500)⟩, ⟨19, true, (7381/25000)⟩, ⟨15, true, (369577/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 32, [54, 21, 51], ⟨148, true, (25729/62500)⟩⟩, ⟨.polynomial 34, [52, 51, 17], ⟨189, true, (365529/1000000)⟩⟩, ⟨.polynomial 37, [9], ⟨13, true, (369577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [51, 62, 68, 34, 11, 65, 2], ⟨146, true, (462703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [52, 63, 69, 35, 19, 8, 32], ⟨469, true, (226809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [53, 64, 70, 36, 30, 28, 56], ⟨167, true, (102669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [54, 65, 71, 37, 12, 7, 4], ⟨169, true, (334811/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [52, 57, 71, 32, 17, 69, 11], ⟨347, true, (58607/125000)⟩⟩]
def state32 : List Endpoint := [⟨347, true, (58607/125000)⟩, ⟨169, true, (334811/1000000)⟩, ⟨167, true, (102669/1000000)⟩, ⟨469, true, (226809/1000000)⟩, ⟨146, true, (462703/1000000)⟩, ⟨13, true, (369577/1000000)⟩, ⟨189, true, (365529/1000000)⟩, ⟨148, true, (25729/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [53, 58, 72, 33, 75, 11, 35], ⟨357, true, (45289/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [54, 59, 73, 34, 40, 39, 67], ⟨367, true, (52603/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,8, false⟩, [55, 60, 74, 35, 19, 12, 10], ⟨378, true, (325833/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [56, 61, 75, 36, 30, 7, 6], ⟨467, true, (264969/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [57, 62, 76, 37, 26, 11, 40], ⟨478, true, (232829/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [58, 63, 77, 38, 33, 45, 39], ⟨578, true, (263593/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [58, 10, 44, 75, 18, 38], ⟨469, true, (114447/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [59, 69, 38, 7, 59], ⟨147, false, (274797/1000000)⟩⟩]
def state33 : List Endpoint := [⟨147, false, (274797/1000000)⟩, ⟨469, true, (114447/500000)⟩, ⟨578, true, (263593/1000000)⟩, ⟨478, true, (232829/1000000)⟩, ⟨467, true, (264969/1000000)⟩, ⟨378, true, (325833/1000000)⟩, ⟨367, true, (52603/500000)⟩, ⟨357, true, (45289/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 70, 39, 8, 43, 71, 68], ⟨579, true, (3309/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [53, 5, 7, 78, 27, 51], ⟨36, true, (114999/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [54, 6, 8, 79, 80, 41], ⟨136, true, (65819/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [55, 7, 9, 80, 63, 3], ⟨146, false, (648013/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [63, 5, 78, 81, 17, 28, 26], ⟨16, true, (41313/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [1, 15, 9, 75, 29, 0], ⟨17, true, (114823/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,9, true⟩, [2, 16, 10, 76, 26, 62, 80], ⟨379, false, (50487/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [28, 74, 10, 77, 67, 83], ⟨347, false, (645721/1000000)⟩⟩]
def state34 : List Endpoint := [⟨347, false, (645721/1000000)⟩, ⟨379, false, (50487/125000)⟩, ⟨17, true, (114823/1000000)⟩, ⟨16, true, (41313/125000)⟩, ⟨146, false, (648013/1000000)⟩, ⟨136, true, (65819/500000)⟩, ⟨36, true, (114999/1000000)⟩, ⟨579, true, (3309/31250)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [29, 75, 11, 78, 86, 26], ⟨137, true, (67563/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [64, 76, 11, 78, 92, 22, 34], ⟨37, true, (174093/500000)⟩⟩, ⟨.polynomial 65, [8, 45, 87], ⟨34, true, (102863/250000)⟩⟩, ⟨.polynomial 67, [45, 5, 81], ⟨14, true, (430933/1000000)⟩⟩, ⟨.polynomial 68, [50, 6, 81], ⟨15, true, (9379/25000)⟩⟩, ⟨.polynomial 77, [21, 4, 83], ⟨134, true, (348491/500000)⟩⟩, ⟨.polynomial 40, [91, 88, 15], ⟨349, true, (207447/500000)⟩⟩, ⟨.polynomial 71, [22, 6, 84], ⟨135, true, (295219/500000)⟩⟩]
def state35 : List Endpoint := [⟨135, true, (295219/500000)⟩, ⟨349, true, (207447/500000)⟩, ⟨134, true, (348491/500000)⟩, ⟨15, true, (9379/25000)⟩, ⟨14, true, (430933/1000000)⟩, ⟨34, true, (102863/250000)⟩, ⟨37, true, (174093/500000)⟩, ⟨137, true, (67563/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨135, true, (295219/500000)⟩, ⟨349, true, (207447/500000)⟩, ⟨134, true, (348491/500000)⟩, ⟨15, true, (9379/25000)⟩, ⟨14, true, (430933/1000000)⟩, ⟨34, true, (102863/250000)⟩, ⟨37, true, (174093/500000)⟩, ⟨137, true, (67563/500000)⟩, ⟨347, false, (645721/1000000)⟩, ⟨379, false, (50487/125000)⟩, ⟨16, true, (41313/125000)⟩, ⟨146, false, (648013/1000000)⟩, ⟨136, true, (65819/500000)⟩, ⟨579, true, (3309/31250)⟩, ⟨578, true, (263593/1000000)⟩, ⟨478, true, (232829/1000000)⟩, ⟨378, true, (325833/1000000)⟩, ⟨367, true, (52603/500000)⟩, ⟨357, true, (45289/125000)⟩, ⟨347, true, (58607/125000)⟩, ⟨169, true, (334811/1000000)⟩, ⟨167, true, (102669/1000000)⟩, ⟨146, true, (462703/1000000)⟩, ⟨13, true, (369577/1000000)⟩, ⟨189, true, (365529/1000000)⟩, ⟨389, true, (10329/31250)⟩, ⟨148, false, (9299/12500)⟩, ⟨89, true, (408719/1000000)⟩, ⟨379, true, (42693/200000)⟩, ⟨168, true, (82027/500000)⟩, ⟨49, true, (56567/200000)⟩, ⟨149, true, (33653/250000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 37, 43, 44, 45, 47, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 41, [12, 54, 29], ⟨138, true, (97173/250000)⟩⟩, ⟨.polynomial 42, [8, 29, 46], ⟨139, true, (441591/1000000)⟩⟩, ⟨.polynomial 46, [51, 17, 48], ⟨148, true, (418829/1000000)⟩⟩, ⟨.polynomial 48, [51, 17, 49], ⟨158, true, (449593/1000000)⟩⟩, ⟨.polynomial 78, [9, 21, 10, 60, 12], ⟨36, true, (1831/15625)⟩⟩, ⟨.polynomial 72, [7, 22, 61, 12, 13], ⟨136, true, (133019/1000000)⟩⟩, ⟨.polynomial 79, [62, 3, 61, 28, 45], ⟨468, true, (46767/500000)⟩⟩, ⟨.polynomial 53, [63, 38, 8, 29, 46], ⟨469, true, (116653/500000)⟩⟩]
def state36 : List Endpoint := [⟨469, true, (116653/500000)⟩, ⟨468, true, (46767/500000)⟩, ⟨136, true, (133019/1000000)⟩, ⟨36, true, (1831/15625)⟩, ⟨158, true, (449593/1000000)⟩, ⟨148, true, (418829/1000000)⟩, ⟨139, true, (441591/1000000)⟩, ⟨138, true, (97173/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 3, [65, 55, 8, 58, 41], ⟨359, true, (108491/500000)⟩⟩, ⟨.polynomial 56, [60, 56, 59, 5, 42], ⟨589, true, (32981/200000)⟩⟩, ⟨.polynomial 73, [14, 31, 20, 59, 21], ⟨17, true, (28927/250000)⟩⟩, ⟨.polynomial 6, [13, 58, 9, 63, 48], ⟨149, true, (136177/1000000)⟩⟩, ⟨.polynomial 7, [14, 58, 11, 61, 38], ⟨137, true, (135723/1000000)⟩⟩, ⟨.polynomial 74, [19, 26, 71, 31, 22], ⟨57, true, (174707/1000000)⟩⟩, ⟨.polynomial 11, [11, 75, 13, 74, 69, 17, 53], ⟨58, true, (46581/125000)⟩⟩, ⟨.polynomial 12, [17, 74, 12, 10, 70, 25, 51], ⟨46, true, (209617/1000000)⟩⟩]
def state37 : List Endpoint := [⟨46, true, (209617/1000000)⟩, ⟨58, true, (46581/125000)⟩, ⟨57, true, (174707/1000000)⟩, ⟨137, true, (135723/1000000)⟩, ⟨149, true, (136177/1000000)⟩, ⟨17, true, (28927/250000)⟩, ⟨589, true, (32981/200000)⟩, ⟨359, true, (108491/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 13, [18, 74, 4, 22, 17, 5, 51], ⟨47, true, (232233/1000000)⟩⟩, ⟨.polynomial 15, [66, 44, 63, 47, 14, 75, 57], ⟨478, true, (47653/200000)⟩⟩, ⟨.polynomial 17, [47, 19, 42, 74, 38, 73, 57], ⟨689, true, (30393/200000)⟩⟩, ⟨.polynomial 19, [35, 7, 44, 68, 47, 16, 58], ⟨789, true, (187697/1000000)⟩⟩, ⟨.polynomial 59, [81, 8, 23, 21, 43, 70, 57], ⟨49, true, (37497/125000)⟩⟩, ⟨.polynomial 22, [23, 80, 25, 75, 44, 14, 65], ⟨168, true, (6751/40000)⟩⟩, ⟨.polynomial 24, [83, 67, 22, 80, 45, 35, 63], ⟨379, true, (108967/500000)⟩⟩, ⟨.polynomial 25, [84, 47, 26, 48, 46, 13, 60], ⟨89, true, (108569/250000)⟩⟩]
def state38 : List Endpoint := [⟨89, true, (108569/250000)⟩, ⟨379, true, (108967/500000)⟩, ⟨168, true, (6751/40000)⟩, ⟨49, true, (37497/125000)⟩, ⟨789, true, (187697/1000000)⟩, ⟨689, true, (30393/200000)⟩, ⟨478, true, (47653/200000)⟩, ⟨47, true, (232233/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨89, true, (108569/250000)⟩, ⟨379, true, (108967/500000)⟩, ⟨168, true, (6751/40000)⟩, ⟨49, true, (37497/125000)⟩, ⟨789, true, (187697/1000000)⟩, ⟨689, true, (30393/200000)⟩, ⟨478, true, (47653/200000)⟩, ⟨47, true, (232233/1000000)⟩, ⟨46, true, (209617/1000000)⟩, ⟨58, true, (46581/125000)⟩, ⟨57, true, (174707/1000000)⟩, ⟨137, true, (135723/1000000)⟩, ⟨149, true, (136177/1000000)⟩, ⟨17, true, (28927/250000)⟩, ⟨589, true, (32981/200000)⟩, ⟨359, true, (108491/500000)⟩, ⟨469, true, (116653/500000)⟩, ⟨136, true, (133019/1000000)⟩, ⟨36, true, (1831/15625)⟩, ⟨158, true, (449593/1000000)⟩, ⟨138, true, (97173/250000)⟩, ⟨37, true, (174093/500000)⟩, ⟨347, false, (645721/1000000)⟩, ⟨357, true, (45289/125000)⟩, ⟨347, true, (58607/125000)⟩, ⟨348, false, (249/1000)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 23, 30, 32, 42, 43, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 62, [18, 8, 48], ⟨34, true, (419801/1000000)⟩⟩, ⟨.polynomial 63, [19, 52, 47], ⟨38, true, (18949/62500)⟩⟩, ⟨.polynomial 26, [9, 15, 43], ⟨14, true, (440941/1000000)⟩⟩, ⟨.polynomial 27, [13, 16, 43], ⟨15, true, (76683/200000)⟩⟩, ⟨.polynomial 64, [17, 54, 41], ⟨19, true, (75427/250000)⟩⟩, ⟨.polynomial 80, [29, 16, 46], ⟨134, true, (697579/1000000)⟩⟩, ⟨.polynomial 76, [37, 31, 26], ⟨148, false, (736803/1000000)⟩⟩, ⟨.polynomial 28, [55, 52, 23], ⟨349, true, (209653/500000)⟩⟩]
def state39 : List Endpoint := [⟨349, true, (209653/500000)⟩, ⟨148, false, (736803/1000000)⟩, ⟨134, true, (697579/1000000)⟩, ⟨19, true, (75427/250000)⟩, ⟨15, true, (76683/200000)⟩, ⟨14, true, (440941/1000000)⟩, ⟨38, true, (18949/62500)⟩, ⟨34, true, (419801/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 75, [31, 19, 48], ⟨135, true, (118207/200000)⟩⟩, ⟨.polynomial 29, [26, 55, 11], ⟨138, true, (197397/500000)⟩⟩, ⟨.polynomial 30, [21, 11, 47], ⟨139, true, (446657/1000000)⟩⟩, ⟨.polynomial 31, [57, 56, 16], ⟨389, true, (67593/200000)⟩⟩, ⟨.polynomial 32, [53, 18, 50], ⟨148, true, (84853/200000)⟩⟩, ⟨.polynomial 34, [51, 50, 17], ⟨189, true, (373697/1000000)⟩⟩, ⟨.polynomial 37, [10], ⟨13, true, (76683/200000)⟩⟩, ⟨.polynomial 38, [9], ⟨145, false, (302421/1000000)⟩⟩]
def state40 : List Endpoint := [⟨145, false, (302421/1000000)⟩, ⟨13, true, (76683/200000)⟩, ⟨189, true, (373697/1000000)⟩, ⟨148, true, (84853/200000)⟩, ⟨389, true, (67593/200000)⟩, ⟨139, true, (446657/1000000)⟩, ⟨138, true, (197397/500000)⟩, ⟨135, true, (118207/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [51, 62, 67, 34, 13, 10, 3], ⟨146, true, (59283/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [52, 63, 68, 35, 24, 41, 23], ⟨467, true, (274341/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [53, 64, 69, 36, 31, 29, 56], ⟨167, true, (104281/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [54, 65, 70, 37, 14, 8, 5], ⟨169, true, (342339/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [52, 57, 70, 33, 19, 14, 12], ⟨347, true, (479123/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [53, 58, 71, 34, 74, 12, 36], ⟨357, true, (182783/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [54, 59, 72, 35, 40, 39, 67], ⟨367, true, (13347/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,8, false⟩, [55, 60, 73, 36, 21, 13, 11], ⟨378, true, (332127/1000000)⟩⟩]
def state41 : List Endpoint := [⟨378, true, (332127/1000000)⟩, ⟨367, true, (13347/125000)⟩, ⟨357, true, (182783/500000)⟩, ⟨347, true, (479123/1000000)⟩, ⟨169, true, (342339/1000000)⟩, ⟨167, true, (104281/1000000)⟩, ⟨467, true, (274341/1000000)⟩, ⟨146, true, (59283/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [56, 61, 74, 37, 33, 43, 38], ⟨578, true, (27057/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [56, 8, 42, 73, 17, 37], ⟨469, true, (60333/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [57, 67, 37, 5, 57], ⟨147, false, (261649/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [58, 68, 38, 6, 74, 14], ⟨478, true, (120893/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [59, 69, 39, 7, 43, 70, 67], ⟨579, true, (21231/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [51, 11, 6, 77, 28, 50], ⟨36, true, (23913/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [52, 12, 7, 78, 24, 41], ⟨136, true, (67449/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [53, 13, 8, 79, 62, 4], ⟨146, false, (128601/200000)⟩⟩]
def state42 : List Endpoint := [⟨146, false, (128601/200000)⟩, ⟨136, true, (67449/500000)⟩, ⟨36, true, (23913/200000)⟩, ⟨579, true, (21231/200000)⟩, ⟨478, true, (120893/500000)⟩, ⟨147, false, (261649/1000000)⟩, ⟨469, true, (60333/250000)⟩, ⟨578, true, (27057/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [62, 6, 77, 80, 17, 29, 27], ⟨16, true, (170637/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [1, 14, 15, 74, 30, 0], ⟨17, true, (12087/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,9, true⟩, [2, 15, 16, 75, 26, 61, 79], ⟨379, false, (24803/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [28, 73, 7, 76, 66, 82], ⟨347, false, (160873/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [29, 74, 8, 77, 30, 26], ⟨137, true, (3447/25000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [63, 75, 12, 77, 90, 22, 35], ⟨37, true, (355631/1000000)⟩⟩, ⟨.polynomial 65, [8, 46, 86], ⟨34, true, (211091/500000)⟩⟩, ⟨.polynomial 67, [46, 5, 80], ⟨14, true, (446103/1000000)⟩⟩]
def state43 : List Endpoint := [⟨14, true, (446103/1000000)⟩, ⟨34, true, (211091/500000)⟩, ⟨37, true, (355631/1000000)⟩, ⟨137, true, (3447/25000)⟩, ⟨347, false, (160873/250000)⟩, ⟨379, false, (24803/62500)⟩, ⟨17, true, (12087/100000)⟩, ⟨16, true, (170637/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨14, true, (446103/1000000)⟩, ⟨34, true, (211091/500000)⟩, ⟨37, true, (355631/1000000)⟩, ⟨137, true, (3447/25000)⟩, ⟨347, false, (160873/250000)⟩, ⟨379, false, (24803/62500)⟩, ⟨17, true, (12087/100000)⟩, ⟨16, true, (170637/500000)⟩, ⟨146, false, (128601/200000)⟩, ⟨136, true, (67449/500000)⟩, ⟨579, true, (21231/200000)⟩, ⟨478, true, (120893/500000)⟩, ⟨469, true, (60333/250000)⟩, ⟨578, true, (27057/100000)⟩, ⟨378, true, (332127/1000000)⟩, ⟨367, true, (13347/125000)⟩, ⟨357, true, (182783/500000)⟩, ⟨347, true, (479123/1000000)⟩, ⟨169, true, (342339/1000000)⟩, ⟨167, true, (104281/1000000)⟩, ⟨146, true, (59283/125000)⟩, ⟨145, false, (302421/1000000)⟩, ⟨13, true, (76683/200000)⟩, ⟨189, true, (373697/1000000)⟩, ⟨389, true, (67593/200000)⟩, ⟨148, false, (736803/1000000)⟩, ⟨89, true, (108569/250000)⟩, ⟨379, true, (108967/500000)⟩, ⟨168, true, (6751/40000)⟩, ⟨49, true, (37497/125000)⟩, ⟨57, true, (174707/1000000)⟩, ⟨149, true, (136177/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 33, 40, 41, 42, 43, 50, 52, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 68, [30, 6, 47], ⟨15, true, (388577/1000000)⟩⟩, ⟨.polynomial 77, [18, 4, 49], ⟨134, true, (710003/1000000)⟩⟩, ⟨.polynomial 40, [57, 54, 14], ⟨349, true, (106833/250000)⟩⟩, ⟨.polynomial 71, [19, 6, 50], ⟨135, true, (298223/500000)⟩⟩, ⟨.polynomial 41, [13, 57, 32], ⟨138, true, (396673/1000000)⟩⟩, ⟨.polynomial 42, [8, 32, 49], ⟨139, true, (224407/500000)⟩⟩, ⟨.polynomial 46, [54, 17, 51], ⟨148, true, (213893/500000)⟩⟩, ⟨.polynomial 48, [54, 20, 52], ⟨158, true, (45657/100000)⟩⟩]
def state44 : List Endpoint := [⟨158, true, (45657/100000)⟩, ⟨148, true, (213893/500000)⟩, ⟨139, true, (224407/500000)⟩, ⟨138, true, (396673/1000000)⟩, ⟨135, true, (298223/500000)⟩, ⟨349, true, (106833/250000)⟩, ⟨134, true, (710003/1000000)⟩, ⟨15, true, (388577/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 78, [9, 23, 10, 63, 12], ⟨36, true, (2429/20000)⟩⟩, ⟨.polynomial 72, [7, 24, 64, 12, 13], ⟨136, true, (137739/1000000)⟩⟩, ⟨.polynomial 79, [65, 3, 64, 30, 48], ⟨468, true, (95711/1000000)⟩⟩, ⟨.polynomial 53, [66, 42, 8, 31, 49], ⟨469, true, (122837/500000)⟩⟩, ⟨.polynomial 3, [68, 58, 8, 61, 33], ⟨359, true, (110699/500000)⟩⟩, ⟨.polynomial 56, [63, 59, 62, 5, 34], ⟨589, true, (84501/500000)⟩⟩, ⟨.polynomial 73, [14, 33, 21, 62, 22], ⟨17, true, (121707/1000000)⟩⟩, ⟨.polynomial 6, [13, 61, 9, 66, 51], ⟨149, true, (8661/62500)⟩⟩]
def state45 : List Endpoint := [⟨149, true, (8661/62500)⟩, ⟨17, true, (121707/1000000)⟩, ⟨589, true, (84501/500000)⟩, ⟨359, true, (110699/500000)⟩, ⟨469, true, (122837/500000)⟩, ⟨468, true, (95711/1000000)⟩, ⟨136, true, (137739/1000000)⟩, ⟨36, true, (2429/20000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 7, [14, 61, 11, 64, 41], ⟨137, true, (27937/200000)⟩⟩, ⟨.polynomial 74, [19, 27, 74, 33, 22], ⟨57, true, (90399/500000)⟩⟩, ⟨.polynomial 11, [11, 78, 13, 77, 72, 17, 56], ⟨58, true, (95281/250000)⟩⟩, ⟨.polynomial 12, [17, 77, 12, 10, 73, 26, 54], ⟨46, true, (21699/100000)⟩⟩, ⟨.polynomial 13, [18, 77, 4, 22, 17, 5, 54], ⟨47, true, (121247/500000)⟩⟩, ⟨.polynomial 15, [69, 47, 66, 50, 14, 78, 60], ⟨478, true, (249349/1000000)⟩⟩, ⟨.polynomial 17, [50, 19, 45, 77, 40, 76, 60], ⟨689, true, (7913/50000)⟩⟩, ⟨.polynomial 19, [37, 7, 47, 71, 50, 16, 61], ⟨789, true, (38947/200000)⟩⟩]
def state46 : List Endpoint := [⟨789, true, (38947/200000)⟩, ⟨689, true, (7913/50000)⟩, ⟨478, true, (249349/1000000)⟩, ⟨47, true, (121247/500000)⟩, ⟨46, true, (21699/100000)⟩, ⟨58, true, (95281/250000)⟩, ⟨57, true, (90399/500000)⟩, ⟨137, true, (27937/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 22, [22, 82, 24, 77, 46, 13, 67], ⟨168, true, (43631/250000)⟩⟩, ⟨.polynomial 24, [85, 69, 21, 82, 47, 35, 65], ⟨379, true, (55289/250000)⟩⟩, ⟨.polynomial 62, [17, 6, 81], ⟨34, true, (5393/12500)⟩⟩, ⟨.polynomial 63, [18, 85, 80], ⟨38, true, (6149/20000)⟩⟩, ⟨.polynomial 26, [7, 13, 76], ⟨14, true, (457201/1000000)⟩⟩, ⟨.polynomial 27, [11, 14, 76], ⟨15, true, (79101/200000)⟩⟩, ⟨.polynomial 64, [15, 87, 74], ⟨19, true, (307707/1000000)⟩⟩, ⟨.polynomial 80, [48, 14, 79], ⟨134, true, (11122/15625)⟩⟩]
def state47 : List Endpoint := [⟨134, true, (11122/15625)⟩, ⟨19, true, (307707/1000000)⟩, ⟨15, true, (79101/200000)⟩, ⟨14, true, (457201/1000000)⟩, ⟨38, true, (6149/20000)⟩, ⟨34, true, (5393/12500)⟩, ⟨379, true, (55289/250000)⟩, ⟨168, true, (43631/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨134, true, (11122/15625)⟩, ⟨19, true, (307707/1000000)⟩, ⟨15, true, (79101/200000)⟩, ⟨14, true, (457201/1000000)⟩, ⟨38, true, (6149/20000)⟩, ⟨34, true, (5393/12500)⟩, ⟨379, true, (55289/250000)⟩, ⟨168, true, (43631/250000)⟩, ⟨789, true, (38947/200000)⟩, ⟨689, true, (7913/50000)⟩, ⟨478, true, (249349/1000000)⟩, ⟨47, true, (121247/500000)⟩, ⟨46, true, (21699/100000)⟩, ⟨58, true, (95281/250000)⟩, ⟨57, true, (90399/500000)⟩, ⟨137, true, (27937/200000)⟩, ⟨149, true, (8661/62500)⟩, ⟨17, true, (121707/1000000)⟩, ⟨589, true, (84501/500000)⟩, ⟨359, true, (110699/500000)⟩, ⟨469, true, (122837/500000)⟩, ⟨136, true, (137739/1000000)⟩, ⟨36, true, (2429/20000)⟩, ⟨158, true, (45657/100000)⟩, ⟨138, true, (396673/1000000)⟩, ⟨37, true, (355631/1000000)⟩, ⟨347, false, (160873/250000)⟩, ⟨357, true, (182783/500000)⟩, ⟨347, true, (479123/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 27, 34, 36, 48, 49, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 76, [35, 29, 24], ⟨148, false, (364411/500000)⟩⟩, ⟨.polynomial 28, [53, 50, 21], ⟨349, true, (215837/500000)⟩⟩, ⟨.polynomial 75, [29, 17, 46], ⟨135, true, (598251/1000000)⟩⟩, ⟨.polynomial 29, [24, 53, 10], ⟨138, true, (405263/1000000)⟩⟩, ⟨.polynomial 30, [19, 10, 45], ⟨139, true, (453841/1000000)⟩⟩, ⟨.polynomial 31, [55, 54, 14], ⟨389, true, (17213/50000)⟩⟩, ⟨.polynomial 32, [51, 16, 48], ⟨148, true, (435349/1000000)⟩⟩, ⟨.polynomial 34, [49, 48, 15], ⟨189, true, (76147/200000)⟩⟩]
def state48 : List Endpoint := [⟨189, true, (76147/200000)⟩, ⟨148, true, (435349/1000000)⟩, ⟨389, true, (17213/50000)⟩, ⟨139, true, (453841/1000000)⟩, ⟨138, true, (405263/1000000)⟩, ⟨135, true, (598251/1000000)⟩, ⟨349, true, (215837/500000)⟩, ⟨148, false, (364411/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 37, [10], ⟨13, true, (79101/200000)⟩⟩, ⟨.polynomial 38, [9], ⟨145, false, (4503/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [49, 60, 65, 32, 13, 10, 3], ⟨146, true, (243391/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [50, 61, 66, 33, 22, 39, 21], ⟨467, true, (71209/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [51, 62, 67, 34, 29, 27, 54], ⟨167, true, (52999/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [52, 63, 68, 35, 14, 8, 5], ⟨169, true, (174673/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [50, 55, 68, 31, 19, 14, 12], ⟨347, true, (245833/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [51, 56, 69, 32, 72, 12, 34], ⟨357, true, (73927/200000)⟩⟩]
def state49 : List Endpoint := [⟨357, true, (73927/200000)⟩, ⟨347, true, (245833/500000)⟩, ⟨169, true, (174673/500000)⟩, ⟨167, true, (52999/500000)⟩, ⟨467, true, (71209/250000)⟩, ⟨146, true, (243391/500000)⟩, ⟨145, false, (4503/15625)⟩, ⟨13, true, (79101/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [52, 57, 70, 33, 38, 37, 65], ⟨367, true, (3397/31250)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,8, false⟩, [53, 58, 71, 34, 21, 13, 11], ⟨378, true, (13551/40000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [54, 59, 72, 35, 31, 41, 36], ⟨578, true, (11049/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [54, 8, 40, 71, 54], ⟨136, false, (296713/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [55, 9, 41, 72, 18, 36], ⟨469, true, (63611/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [56, 66, 36, 6, 56], ⟨137, false, (291829/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [57, 67, 37, 7, 57], ⟨147, false, (30643/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [58, 68, 38, 8, 74, 16], ⟨478, true, (10163/40000)⟩⟩]
def state50 : List Endpoint := [⟨478, true, (10163/40000)⟩, ⟨147, false, (30643/125000)⟩, ⟨137, false, (291829/1000000)⟩, ⟨469, true, (63611/250000)⟩, ⟨136, false, (296713/1000000)⟩, ⟨578, true, (11049/40000)⟩, ⟨378, true, (13551/40000)⟩, ⟨367, true, (3397/31250)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [59, 69, 39, 9, 43, 70, 67], ⟨579, true, (106623/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [51, 13, 8, 77, 30, 50], ⟨36, true, (124279/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,4, true⟩, [52, 14, 9, 78, 52], ⟨346, false, (7811/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [53, 15, 10, 79, 27, 42], ⟨136, true, (8777/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [54, 16, 11, 80, 63, 5], ⟨146, false, (127437/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [63, 8, 78, 81, 20, 32, 30], ⟨16, true, (87901/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, true⟩, [1, 17, 18, 75, 68, 42], ⟨47, false, (243077/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [2, 18, 19, 76, 34, 1], ⟨17, true, (1019/8000)⟩⟩]
def state51 : List Endpoint := [⟨17, true, (1019/8000)⟩, ⟨47, false, (243077/500000)⟩, ⟨16, true, (87901/250000)⟩, ⟨146, false, (127437/200000)⟩, ⟨136, true, (8777/62500)⟩, ⟨346, false, (7811/31250)⟩, ⟨36, true, (124279/1000000)⟩, ⟨579, true, (106623/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [3, 19, 20, 77, 67, 5], ⟨347, false, (15981/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,9, true⟩, [4, 20, 21, 78, 31, 64, 82], ⟨379, false, (97281/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [33, 76, 10, 79, 34, 30], ⟨137, true, (142541/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [65, 77, 16, 79, 92, 26, 39], ⟨37, true, (362583/1000000)⟩⟩, ⟨.polynomial 65, [10, 48, 88], ⟨34, true, (434269/1000000)⟩⟩, ⟨.polynomial 67, [48, 5, 82], ⟨14, true, (462869/1000000)⟩⟩, ⟨.polynomial 68, [52, 6, 82], ⟨15, true, (401173/1000000)⟩⟩, ⟨.polynomial 77, [24, 4, 84], ⟨134, true, (727207/1000000)⟩⟩]
def state52 : List Endpoint := [⟨134, true, (727207/1000000)⟩, ⟨15, true, (401173/1000000)⟩, ⟨14, true, (462869/1000000)⟩, ⟨34, true, (434269/1000000)⟩, ⟨37, true, (362583/1000000)⟩, ⟨137, true, (142541/1000000)⟩, ⟨379, false, (97281/250000)⟩, ⟨347, false, (15981/25000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨134, true, (727207/1000000)⟩, ⟨15, true, (401173/1000000)⟩, ⟨14, true, (462869/1000000)⟩, ⟨34, true, (434269/1000000)⟩, ⟨37, true, (362583/1000000)⟩, ⟨137, true, (142541/1000000)⟩, ⟨379, false, (97281/250000)⟩, ⟨347, false, (15981/25000)⟩, ⟨47, false, (243077/500000)⟩, ⟨16, true, (87901/250000)⟩, ⟨146, false, (127437/200000)⟩, ⟨136, true, (8777/62500)⟩, ⟨579, true, (106623/1000000)⟩, ⟨478, true, (10163/40000)⟩, ⟨137, false, (291829/1000000)⟩, ⟨469, true, (63611/250000)⟩, ⟨136, false, (296713/1000000)⟩, ⟨578, true, (11049/40000)⟩, ⟨378, true, (13551/40000)⟩, ⟨367, true, (3397/31250)⟩, ⟨357, true, (73927/200000)⟩, ⟨347, true, (245833/500000)⟩, ⟨169, true, (174673/500000)⟩, ⟨167, true, (52999/500000)⟩, ⟨146, true, (243391/500000)⟩, ⟨145, false, (4503/15625)⟩, ⟨13, true, (79101/200000)⟩, ⟨189, true, (76147/200000)⟩, ⟨389, true, (17213/50000)⟩, ⟨148, false, (364411/500000)⟩, ⟨379, true, (55289/250000)⟩, ⟨168, true, (43631/250000)⟩, ⟨348, false, (249/1000)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 39, 46, 47, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 40, [54, 51, 15], ⟨349, true, (110111/250000)⟩⟩, ⟨.polynomial 71, [21, 6, 47], ⟨135, true, (75647/125000)⟩⟩, ⟨.polynomial 41, [13, 54, 33], ⟨138, true, (101989/250000)⟩⟩, ⟨.polynomial 42, [8, 33, 46], ⟨139, true, (456697/1000000)⟩⟩, ⟨.polynomial 46, [51, 17, 48], ⟨148, true, (17603/40000)⟩⟩, ⟨.polynomial 48, [51, 22, 49], ⟨158, true, (18489/40000)⟩⟩, ⟨.polynomial 78, [9, 25, 10, 60, 13], ⟨36, true, (63299/500000)⟩⟩, ⟨.polynomial 72, [7, 26, 61, 12, 14], ⟨136, true, (361/2500)⟩⟩]
def state53 : List Endpoint := [⟨136, true, (361/2500)⟩, ⟨36, true, (63299/500000)⟩, ⟨158, true, (18489/40000)⟩, ⟨148, true, (17603/40000)⟩, ⟨139, true, (456697/1000000)⟩, ⟨138, true, (101989/250000)⟩, ⟨135, true, (75647/125000)⟩, ⟨349, true, (110111/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 79, [62, 3, 61, 32, 45], ⟨468, true, (98343/1000000)⟩⟩, ⟨.polynomial 3, [64, 54, 7, 57, 34], ⟨359, true, (117573/500000)⟩⟩, ⟨.polynomial 56, [59, 55, 58, 4, 35], ⟨589, true, (179171/1000000)⟩⟩, ⟨.polynomial 73, [13, 34, 20, 58, 21], ⟨17, true, (64159/500000)⟩⟩, ⟨.polynomial 6, [12, 57, 8, 62, 48], ⟨149, true, (17689/125000)⟩⟩, ⟨.polynomial 7, [13, 57, 10, 60, 42], ⟨137, true, (2897/20000)⟩⟩, ⟨.polynomial 81, [68, 36, 65, 38, 30], ⟨469, true, (262071/1000000)⟩⟩, ⟨.polynomial 82, [23, 21, 71, 36, 19], ⟨479, false, (24727/62500)⟩⟩]
def state54 : List Endpoint := [⟨479, false, (24727/62500)⟩, ⟨469, true, (262071/1000000)⟩, ⟨137, true, (2897/20000)⟩, ⟨149, true, (17689/125000)⟩, ⟨17, true, (64159/500000)⟩, ⟨589, true, (179171/1000000)⟩, ⟨359, true, (117573/500000)⟩, ⟨468, true, (98343/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 74, [20, 28, 72, 36, 22], ⟨57, true, (46923/250000)⟩⟩, ⟨.polynomial 58, [38, 61, 35, 64, 31], ⟨478, true, (66161/250000)⟩⟩, ⟨.polynomial 11, [13, 77, 15, 76, 71, 19, 55], ⟨58, true, (196101/500000)⟩⟩, ⟨.polynomial 12, [19, 76, 14, 12, 72, 28, 54], ⟨46, true, (226147/1000000)⟩⟩, ⟨.polynomial 13, [20, 76, 7, 24, 19, 8, 54], ⟨47, true, (50857/200000)⟩⟩, ⟨.polynomial 17, [52, 20, 48, 75, 43, 74, 58], ⟨689, true, (41291/250000)⟩⟩, ⟨.polynomial 19, [40, 9, 50, 69, 52, 17, 59], ⟨789, true, (101131/500000)⟩⟩, ⟨.polynomial 22, [23, 80, 25, 75, 49, 14, 65], ⟨168, true, (181007/1000000)⟩⟩]
def state55 : List Endpoint := [⟨168, true, (181007/1000000)⟩, ⟨789, true, (101131/500000)⟩, ⟨689, true, (41291/250000)⟩, ⟨47, true, (50857/200000)⟩, ⟨46, true, (226147/1000000)⟩, ⟨58, true, (196101/500000)⟩, ⟨478, true, (66161/250000)⟩, ⟨57, true, (46923/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨168, true, (181007/1000000)⟩, ⟨789, true, (101131/500000)⟩, ⟨689, true, (41291/250000)⟩, ⟨47, true, (50857/200000)⟩, ⟨46, true, (226147/1000000)⟩, ⟨58, true, (196101/500000)⟩, ⟨478, true, (66161/250000)⟩, ⟨57, true, (46923/250000)⟩, ⟨479, false, (24727/62500)⟩, ⟨469, true, (262071/1000000)⟩, ⟨137, true, (2897/20000)⟩, ⟨149, true, (17689/125000)⟩, ⟨17, true, (64159/500000)⟩, ⟨589, true, (179171/1000000)⟩, ⟨359, true, (117573/500000)⟩, ⟨136, true, (361/2500)⟩, ⟨36, true, (63299/500000)⟩, ⟨158, true, (18489/40000)⟩, ⟨148, true, (17603/40000)⟩, ⟨138, true, (101989/250000)⟩, ⟨135, true, (75647/125000)⟩, ⟨37, true, (362583/1000000)⟩, ⟨579, true, (106623/1000000)⟩, ⟨357, true, (73927/200000)⟩, ⟨347, true, (245833/500000)⟩, ⟨13, true, (79101/200000)⟩, ⟨348, false, (249/1000)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 28, 36, 44, 45, 50, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 81, 83] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 24, [49, 36, 20, 47, 25, 22, 32], ⟨379, true, (224611/1000000)⟩⟩, ⟨.polynomial 62, [17, 5, 47], ⟨34, true, (89149/200000)⟩⟩, ⟨.polynomial 63, [18, 50, 46], ⟨38, true, (156299/500000)⟩⟩, ⟨.polynomial 26, [6, 15, 43], ⟨14, true, (475603/1000000)⟩⟩, ⟨.polynomial 27, [11, 16, 43], ⟨15, true, (40901/100000)⟩⟩, ⟨.polynomial 64, [17, 52, 41], ⟨19, true, (157159/500000)⟩⟩, ⟨.polynomial 80, [30, 16, 46], ⟨134, true, (182379/250000)⟩⟩, ⟨.polynomial 80, [37, 17, 47], ⟨347, false, (127729/200000)⟩⟩]
def state56 : List Endpoint := [⟨347, false, (127729/200000)⟩, ⟨134, true, (182379/250000)⟩, ⟨19, true, (157159/500000)⟩, ⟨15, true, (40901/100000)⟩, ⟨14, true, (475603/1000000)⟩, ⟨38, true, (156299/500000)⟩, ⟨34, true, (89149/200000)⟩, ⟨379, true, (224611/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 76, [38, 34, 26], ⟨138, false, (34271/50000)⟩⟩, ⟨.polynomial 76, [39, 35, 28], ⟨148, false, (717539/1000000)⟩⟩, ⟨.polynomial 28, [56, 53, 19], ⟨349, true, (448071/1000000)⟩⟩, ⟨.polynomial 83, [3, 10, 19], ⟨349, false, (404833/500000)⟩⟩, ⟨.polynomial 75, [35, 22, 51], ⟨135, true, (121497/200000)⟩⟩, ⟨.polynomial 29, [28, 57, 13], ⟨138, true, (418407/1000000)⟩⟩, ⟨.polynomial 30, [24, 13, 50], ⟨139, true, (462461/1000000)⟩⟩, ⟨.polynomial 31, [59, 58, 17], ⟨389, true, (87791/250000)⟩⟩]
def state57 : List Endpoint := [⟨389, true, (87791/250000)⟩, ⟨139, true, (462461/1000000)⟩, ⟨138, true, (418407/1000000)⟩, ⟨135, true, (121497/200000)⟩, ⟨349, false, (404833/500000)⟩, ⟨349, true, (448071/1000000)⟩, ⟨148, false, (717539/1000000)⟩, ⟨138, false, (34271/50000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 32, [56, 22, 53], ⟨148, true, (112661/250000)⟩⟩, ⟨.polynomial 34, [54, 53, 18], ⟨189, true, (194131/500000)⟩⟩, ⟨.polynomial 37, [13], ⟨13, true, (40901/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [53, 63, 67, 35, 15, 12, 2], ⟨146, true, (503029/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [54, 64, 68, 36, 23, 44, 26], ⟨467, true, (74411/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [55, 65, 69, 37, 33, 31, 58], ⟨167, true, (108029/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [56, 66, 70, 38, 16, 7, 4], ⟨169, true, (71443/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [54, 59, 70, 35, 21, 16, 12], ⟨347, true, (20293/40000)⟩⟩]
def state58 : List Endpoint := [⟨347, true, (20293/40000)⟩, ⟨169, true, (71443/200000)⟩, ⟨167, true, (108029/1000000)⟩, ⟨467, true, (74411/250000)⟩, ⟨146, true, (503029/1000000)⟩, ⟨13, true, (40901/100000)⟩, ⟨189, true, (194131/500000)⟩, ⟨148, true, (112661/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [55, 60, 71, 36, 73, 11, 38], ⟨357, true, (47433/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [56, 61, 72, 37, 41, 40, 68], ⟨367, true, (55619/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,8, false⟩, [57, 62, 73, 38, 23, 12, 10], ⟨378, true, (2167/6250)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [58, 63, 74, 39, 32, 44, 40], ⟨578, true, (14281/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [58, 8, 43, 74, 58], ⟨346, false, (114533/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [59, 9, 44, 75, 59], ⟨136, false, (140233/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [60, 10, 45, 76, 19, 41], ⟨469, true, (272167/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [61, 71, 41, 7, 61], ⟨137, false, (27617/100000)⟩⟩]
def state59 : List Endpoint := [⟨137, false, (27617/100000)⟩, ⟨469, true, (272167/1000000)⟩, ⟨136, false, (140233/500000)⟩, ⟨346, false, (114533/500000)⟩, ⟨578, true, (14281/50000)⟩, ⟨378, true, (2167/6250)⟩, ⟨367, true, (55619/500000)⟩, ⟨357, true, (47433/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [62, 72, 42, 8, 62], ⟨147, false, (701/3125)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [63, 73, 43, 9, 78, 16], ⟨478, true, (54141/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [64, 74, 44, 10, 48, 75, 72], ⟨579, true, (54041/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [27, 14, 9, 81, 33, 56], ⟨36, true, (65219/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [28, 15, 10, 82, 29, 46], ⟨136, true, (74079/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [29, 16, 11, 83, 67, 4], ⟨146, false, (314429/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [26, 7, 81, 84, 19, 34, 32], ⟨16, true, (182337/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, true⟩, [1, 17, 18, 79, 72, 43], ⟨47, false, (239417/500000)⟩⟩]
def state60 : List Endpoint := [⟨47, false, (239417/500000)⟩, ⟨16, true, (182337/500000)⟩, ⟨146, false, (314429/500000)⟩, ⟨136, true, (74079/500000)⟩, ⟨36, true, (65219/500000)⟩, ⟨579, true, (54041/500000)⟩, ⟨478, true, (54141/200000)⟩, ⟨147, false, (701/3125)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨47, false, (239417/500000)⟩, ⟨16, true, (182337/500000)⟩, ⟨146, false, (314429/500000)⟩, ⟨136, true, (74079/500000)⟩, ⟨36, true, (65219/500000)⟩, ⟨579, true, (54041/500000)⟩, ⟨478, true, (54141/200000)⟩, ⟨137, false, (27617/100000)⟩, ⟨469, true, (272167/1000000)⟩, ⟨136, false, (140233/500000)⟩, ⟨346, false, (114533/500000)⟩, ⟨578, true, (14281/50000)⟩, ⟨378, true, (2167/6250)⟩, ⟨367, true, (55619/500000)⟩, ⟨357, true, (47433/125000)⟩, ⟨347, true, (20293/40000)⟩, ⟨169, true, (71443/200000)⟩, ⟨167, true, (108029/1000000)⟩, ⟨467, true, (74411/250000)⟩, ⟨146, true, (503029/1000000)⟩, ⟨13, true, (40901/100000)⟩, ⟨389, true, (87791/250000)⟩, ⟨138, true, (418407/1000000)⟩, ⟨349, true, (448071/1000000)⟩, ⟨148, false, (717539/1000000)⟩, ⟨138, false, (34271/50000)⟩, ⟨134, true, (182379/250000)⟩, ⟨14, true, (475603/1000000)⟩, ⟨38, true, (156299/500000)⟩, ⟨379, true, (224611/1000000)⟩, ⟨168, true, (181007/1000000)⟩, ⟨47, true, (50857/200000)⟩, ⟨46, true, (226147/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨158, false, (26007627453/31500500000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 29, 30, 31, 33, 36, 37, 39, 40, 43, 44, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [2, 17, 18, 46, 27, 1], ⟨17, true, (8477/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [3, 18, 19, 47, 38, 11], ⟨347, false, (630179/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,9, true⟩, [4, 19, 20, 48, 25, 37, 50], ⟨379, false, (3787/10000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [27, 46, 9, 49, 29, 25], ⟨137, true, (148781/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [38, 47, 15, 49, 58, 24, 32], ⟨37, true, (74209/200000)⟩⟩, ⟨.polynomial 65, [9, 37, 56], ⟨34, true, (89917/200000)⟩⟩, ⟨.polynomial 67, [37, 5, 52], ⟨14, true, (482917/1000000)⟩⟩, ⟨.polynomial 77, [22, 3, 53], ⟨134, true, (374553/500000)⟩⟩]
def state61 : List Endpoint := [⟨134, true, (374553/500000)⟩, ⟨14, true, (482917/1000000)⟩, ⟨34, true, (89917/200000)⟩, ⟨37, true, (74209/200000)⟩, ⟨137, true, (148781/1000000)⟩, ⟨379, false, (3787/10000)⟩, ⟨347, false, (630179/1000000)⟩, ⟨17, true, (8477/62500)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 70, [6, 59, 21], ⟨467, false, (425941/1000000)⟩⟩, ⟨.polynomial 40, [60, 57, 17], ⟨349, true, (458167/1000000)⟩⟩, ⟨.polynomial 71, [24, 6, 55], ⟨135, true, (124249/200000)⟩⟩, ⟨.polynomial 41, [14, 60, 41], ⟨138, true, (84433/200000)⟩⟩, ⟨.polynomial 42, [8, 41, 54], ⟨139, true, (58299/125000)⟩⟩, ⟨.polynomial 46, [59, 19, 56], ⟨148, true, (91341/200000)⟩⟩, ⟨.polynomial 78, [8, 27, 9, 65, 12], ⟨36, true, (134117/1000000)⟩⟩, ⟨.polynomial 79, [66, 1, 65, 34, 52], ⟨468, true, (12729/125000)⟩⟩]
def state62 : List Endpoint := [⟨468, true, (12729/125000)⟩, ⟨36, true, (134117/1000000)⟩, ⟨148, true, (91341/200000)⟩, ⟨139, true, (58299/125000)⟩, ⟨138, true, (84433/200000)⟩, ⟨135, true, (124249/200000)⟩, ⟨349, true, (458167/1000000)⟩, ⟨467, false, (425941/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 73, [9, 33, 17, 62, 18], ⟨17, true, (17111/125000)⟩⟩, ⟨.polynomial 6, [9, 61, 4, 64, 53], ⟨149, true, (72601/500000)⟩⟩, ⟨.polynomial 84, [69, 35, 31, 37, 9], ⟨136, true, (154957/1000000)⟩⟩, ⟨.polynomial 81, [70, 35, 67, 38, 28], ⟨469, true, (285249/1000000)⟩⟩, ⟨.polynomial 85, [69, 36, 68, 50, 29], ⟨689, true, (178469/1000000)⟩⟩, ⟨.polynomial 82, [21, 18, 73, 36, 16], ⟨479, false, (90389/250000)⟩⟩, ⟨.polynomial 74, [17, 27, 74, 36, 19], ⟨57, true, (49771/250000)⟩⟩, ⟨.polynomial 86, [38, 40, 36, 69, 14], ⟨137, true, (152957/1000000)⟩⟩]
def state63 : List Endpoint := [⟨137, true, (152957/1000000)⟩, ⟨57, true, (49771/250000)⟩, ⟨479, false, (90389/250000)⟩, ⟨689, true, (178469/1000000)⟩, ⟨469, true, (285249/1000000)⟩, ⟨136, true, (154957/1000000)⟩, ⟨149, true, (72601/500000)⟩, ⟨17, true, (17111/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 58, [39, 67, 36, 70, 31], ⟨478, true, (143799/500000)⟩⟩, ⟨.polynomial 12, [17, 78, 11, 10, 75, 26, 50], ⟨46, true, (48097/200000)⟩⟩, ⟨.polynomial 13, [18, 78, 8, 21, 16, 9, 61], ⟨47, true, (269943/1000000)⟩⟩, ⟨.polynomial 19, [39, 9, 48, 73, 56, 13, 64], ⟨789, true, (105867/500000)⟩⟩, ⟨.polynomial 22, [20, 81, 21, 77, 48, 12, 69], ⟨168, true, (94531/500000)⟩⟩, ⟨.polynomial 24, [83, 71, 18, 81, 49, 34, 68], ⟨379, true, (229961/1000000)⟩⟩, ⟨.polynomial 62, [15, 4, 81], ⟨34, true, (233801/500000)⟩⟩, ⟨.polynomial 63, [16, 84, 80], ⟨38, true, (320117/1000000)⟩⟩]
def state64 : List Endpoint := [⟨38, true, (320117/1000000)⟩, ⟨34, true, (233801/500000)⟩, ⟨379, true, (229961/1000000)⟩, ⟨168, true, (94531/500000)⟩, ⟨789, true, (105867/500000)⟩, ⟨47, true, (269943/1000000)⟩, ⟨46, true, (48097/200000)⟩, ⟨478, true, (143799/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨38, true, (320117/1000000)⟩, ⟨34, true, (233801/500000)⟩, ⟨379, true, (229961/1000000)⟩, ⟨168, true, (94531/500000)⟩, ⟨789, true, (105867/500000)⟩, ⟨47, true, (269943/1000000)⟩, ⟨46, true, (48097/200000)⟩, ⟨478, true, (143799/500000)⟩, ⟨137, true, (152957/1000000)⟩, ⟨57, true, (49771/250000)⟩, ⟨479, false, (90389/250000)⟩, ⟨689, true, (178469/1000000)⟩, ⟨469, true, (285249/1000000)⟩, ⟨136, true, (154957/1000000)⟩, ⟨149, true, (72601/500000)⟩, ⟨17, true, (17111/125000)⟩, ⟨36, true, (134117/1000000)⟩, ⟨148, true, (91341/200000)⟩, ⟨138, true, (84433/200000)⟩, ⟨347, false, (630179/1000000)⟩, ⟨347, true, (20293/40000)⟩, ⟨348, false, (249/1000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 30, 47, 65, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 26, [5, 15, 31], ⟨14, true, (499831/1000000)⟩⟩, ⟨.polynomial 27, [10, 16, 31], ⟨15, true, (107243/250000)⟩⟩, ⟨.polynomial 64, [17, 39, 29], ⟨19, true, (40361/125000)⟩⟩, ⟨.polynomial 80, [23, 11, 34], ⟨134, true, (376641/500000)⟩⟩, ⟨.polynomial 76, [28, 25, 21], ⟨138, false, (66879/100000)⟩⟩, ⟨.polynomial 76, [29, 26, 23], ⟨148, false, (70333/100000)⟩⟩, ⟨.polynomial 28, [42, 39, 18], ⟨349, true, (471249/1000000)⟩⟩, ⟨.polynomial 83, [26, 9, 17], ⟨349, false, (380887/500000)⟩⟩]
def state65 : List Endpoint := [⟨349, false, (380887/500000)⟩, ⟨349, true, (471249/1000000)⟩, ⟨148, false, (70333/100000)⟩, ⟨138, false, (66879/100000)⟩, ⟨134, true, (376641/500000)⟩, ⟨19, true, (40361/125000)⟩, ⟨15, true, (107243/250000)⟩, ⟨14, true, (499831/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 29, [21, 42, 11], ⟨138, true, (437019/1000000)⟩⟩, ⟨.polynomial 30, [17, 11, 36], ⟨139, true, (237959/500000)⟩⟩, ⟨.polynomial 31, [44, 43, 21], ⟨389, true, (364469/1000000)⟩⟩, ⟨.polynomial 32, [42, 18, 39], ⟨148, true, (236799/500000)⟩⟩, ⟨.polynomial 34, [40, 39, 16], ⟨189, true, (198867/500000)⟩⟩, ⟨.polynomial 37, [11], ⟨13, true, (107243/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [40, 48, 52, 30, 13, 10, 2], ⟨146, true, (526343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [41, 49, 53, 31, 30, 23, 43], ⟨167, true, (13863/125000)⟩⟩]
def state66 : List Endpoint := [⟨167, true, (13863/125000)⟩, ⟨146, true, (526343/1000000)⟩, ⟨13, true, (107243/250000)⟩, ⟨189, true, (198867/500000)⟩, ⟨148, true, (236799/500000)⟩, ⟨389, true, (364469/1000000)⟩, ⟨139, true, (237959/500000)⟩, ⟨138, true, (437019/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [42, 50, 54, 32, 13, 6, 3], ⟨169, true, (367883/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [42, 44, 54, 32, 18, 13, 10], ⟨347, true, (265027/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [43, 45, 55, 33, 34, 31, 51], ⟨367, true, (115117/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,8, false⟩, [44, 46, 56, 34, 19, 10, 8], ⟨378, true, (359209/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [45, 47, 57, 35, 26, 5, 32], ⟨467, true, (157981/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [45, 6, 34, 57, 45], ⟨346, false, (39039/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [46, 7, 35, 58, 46], ⟨136, false, (4018/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [47, 8, 36, 59, 16, 37], ⟨469, true, (74599/250000)⟩⟩]
def state67 : List Endpoint := [⟨469, true, (74599/250000)⟩, ⟨136, false, (4018/15625)⟩, ⟨346, false, (39039/200000)⟩, ⟨467, true, (157981/500000)⟩, ⟨378, true, (359209/1000000)⟩, ⟨367, true, (115117/1000000)⟩, ⟨347, true, (265027/500000)⟩, ⟨169, true, (367883/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [48, 55, 32, 6, 48], ⟨137, false, (253441/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [49, 56, 33, 7, 49], ⟨147, false, (48371/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,8, true⟩, [50, 57, 34, 8, 61, 14], ⟨478, true, (296273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [46, 6, 8, 63, 23, 35], ⟨136, true, (160177/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [47, 7, 9, 64, 52, 2], ⟨146, false, (307793/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,8, false⟩, [48, 8, 10, 65, 24, 17, 57], ⟨168, false, (86921/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [22, 6, 63, 66, 16, 29, 27], ⟨16, true, (96511/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [2, 15, 10, 62, 30, 0], ⟨17, true, (148371/1000000)⟩⟩]
def state68 : List Endpoint := [⟨17, true, (148371/1000000)⟩, ⟨16, true, (96511/250000)⟩, ⟨168, false, (86921/250000)⟩, ⟨146, false, (307793/500000)⟩, ⟨136, true, (160177/1000000)⟩, ⟨478, true, (296273/1000000)⟩, ⟨147, false, (48371/250000)⟩, ⟨137, false, (253441/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [3, 16, 11, 63, 56, 10], ⟨347, false, (307829/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [4, 17, 12, 64, 29, 5], ⟨137, true, (15991/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,3, false⟩, [28, 62, 7, 65, 35, 20, 34], ⟨37, true, (385473/1000000)⟩⟩, ⟨.polynomial 67, [40, 3, 66], ⟨14, true, (255657/500000)⟩⟩, ⟨.polynomial 77, [18, 2, 67], ⟨134, true, (195741/250000)⟩⟩, ⟨.polynomial 70, [4, 73, 18], ⟨467, false, (407541/1000000)⟩⟩, ⟨.polynomial 40, [74, 71, 14], ⟨349, true, (121099/250000)⟩⟩, ⟨.polynomial 42, [5, 41, 66], ⟨139, true, (482871/1000000)⟩⟩]
def state69 : List Endpoint := [⟨139, true, (482871/1000000)⟩, ⟨349, true, (121099/250000)⟩, ⟨467, false, (407541/1000000)⟩, ⟨134, true, (195741/250000)⟩, ⟨14, true, (255657/500000)⟩, ⟨37, true, (385473/1000000)⟩, ⟨137, true, (15991/100000)⟩, ⟨347, false, (307829/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨139, true, (482871/1000000)⟩, ⟨349, true, (121099/250000)⟩, ⟨467, false, (407541/1000000)⟩, ⟨134, true, (195741/250000)⟩, ⟨14, true, (255657/500000)⟩, ⟨37, true, (385473/1000000)⟩, ⟨137, true, (15991/100000)⟩, ⟨347, false, (307829/500000)⟩, ⟨16, true, (96511/250000)⟩, ⟨168, false, (86921/250000)⟩, ⟨146, false, (307793/500000)⟩, ⟨478, true, (296273/1000000)⟩, ⟨137, false, (253441/1000000)⟩, ⟨136, false, (4018/15625)⟩, ⟨378, true, (359209/1000000)⟩, ⟨367, true, (115117/1000000)⟩, ⟨347, true, (265027/500000)⟩, ⟨169, true, (367883/1000000)⟩, ⟨167, true, (13863/125000)⟩, ⟨146, true, (526343/1000000)⟩, ⟨138, false, (66879/100000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨38, false, (135386599/251000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 15, 17, 20, 21, 22, 23, 24, 25, 35, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 46, [29, 11, 27], ⟨148, true, (482273/1000000)⟩⟩, ⟨.polynomial 72, [4, 16, 35, 7, 8], ⟨136, true, (34111/200000)⟩⟩, ⟨.polynomial 73, [6, 20, 10, 31, 12], ⟨17, true, (3761/25000)⟩⟩, ⟨.polynomial 6, [6, 31, 3, 33, 25], ⟨149, true, (37779/250000)⟩⟩, ⟨.polynomial 87, [12, 36, 40, 2, 13], ⟨36, true, (148881/1000000)⟩⟩, ⟨.polynomial 84, [39, 23, 20, 24, 7], ⟨136, true, (86991/500000)⟩⟩, ⟨.polynomial 81, [40, 23, 37, 25, 19], ⟨469, true, (1617/5000)⟩⟩, ⟨.polynomial 86, [23, 25, 22, 36, 9], ⟨137, true, (10657/62500)⟩⟩]
def state70 : List Endpoint := [⟨137, true, (10657/62500)⟩, ⟨469, true, (1617/5000)⟩, ⟨136, true, (86991/500000)⟩, ⟨36, true, (148881/1000000)⟩, ⟨149, true, (37779/250000)⟩, ⟨17, true, (3761/25000)⟩, ⟨136, true, (34111/200000)⟩, ⟨148, true, (482273/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 58, [24, 35, 22, 37, 20], ⟨478, true, (163157/500000)⟩⟩, ⟨.polynomial 12, [12, 45, 8, 4, 42, 17, 29], ⟨46, true, (134959/500000)⟩⟩, ⟨.polynomial 13, [13, 45, 6, 15, 11, 7, 31], ⟨47, true, (73891/250000)⟩⟩, ⟨.polynomial 62, [6, 1, 45], ⟨34, true, (511799/1000000)⟩⟩, ⟨.polynomial 26, [1, 9, 41], ⟨14, true, (134751/250000)⟩⟩, ⟨.polynomial 80, [29, 5, 42], ⟨134, true, (396783/500000)⟩⟩, ⟨.polynomial 80, [37, 6, 43], ⟨347, false, (612983/1000000)⟩⟩, ⟨.polynomial 28, [49, 46, 8], ⟨349, true, (2547/5000)⟩⟩]
def state71 : List Endpoint := [⟨349, true, (2547/5000)⟩, ⟨347, false, (612983/1000000)⟩, ⟨134, true, (396783/500000)⟩, ⟨14, true, (134751/250000)⟩, ⟨34, true, (511799/1000000)⟩, ⟨47, true, (73891/250000)⟩, ⟨46, true, (134959/500000)⟩, ⟨478, true, (163157/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 32, [45, 7, 43], ⟨148, true, (256157/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [42, 49, 53, 12, 4, 3, 0], ⟨146, true, (17669/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [43, 50, 54, 13, 15, 10, 45], ⟨167, true, (29067/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [43, 45, 54, 16, 7, 5, 3], ⟨347, true, (57089/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [44, 46, 55, 17, 15, 14, 51], ⟨367, true, (122367/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [45, 47, 56, 18, 11, 3, 14], ⟨467, true, (21993/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [45, 4, 16, 56, 45], ⟨136, false, (218087/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [46, 52, 15, 3, 46], ⟨147, false, (135093/1000000)⟩⟩]
def state72 : List Endpoint := [⟨147, false, (135093/1000000)⟩, ⟨136, false, (218087/1000000)⟩, ⟨467, true, (21993/62500)⟩, ⟨367, true, (122367/1000000)⟩, ⟨347, true, (57089/100000)⟩, ⟨167, true, (29067/250000)⟩, ⟨146, true, (17669/31250)⟩, ⟨148, true, (256157/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨147, false, (135093/1000000)⟩, ⟨136, false, (218087/1000000)⟩, ⟨467, true, (21993/62500)⟩, ⟨367, true, (122367/1000000)⟩, ⟨167, true, (29067/250000)⟩, ⟨347, false, (612983/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨147, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 5, 9, 47, 53, 58] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [5, 2, 3, 8, 6, 0], ⟨146, false, (589041/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,6, true⟩, [0, 5, 3, 8, 9, 2], ⟨367, false, (122251/1000000)⟩⟩]
def state73 : List Endpoint := [⟨367, false, (122251/1000000)⟩, ⟨146, false, (589041/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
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
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  exact false_of_endpoints (index := areaIndex (3,6,7))
    (l := 5) (u := 0) (low := (122367/1000000)) (high := (122251/1000000))
    hstate73 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9))) : False := by
  have hbox := BoundsRppmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmpm
