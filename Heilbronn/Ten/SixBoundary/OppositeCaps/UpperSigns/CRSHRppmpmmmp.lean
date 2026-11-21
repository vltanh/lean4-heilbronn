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

/-! The scalar contradiction of the CR/SH route Rppmpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmmp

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

def facts : List SFact := [Bracket.fact (9,2,6) true, Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (5,6,8) true, Bracket.fact (7,4,0) false, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (6,0,3) true, Bracket.fact (3,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (2,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 3, .central true, .hull 2, false, false⟩, ⟨6, .hull 4, .central true, .hull 2, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (5,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .central true, false, true⟩]) ht17 (by rfl)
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
  have hf20 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (8,1,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    change 0 < sarea (W 9) (W 2) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 2 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,2,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,2,6) false) :: tb21
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,2,6) false hp,ht21⟩
    have hl := p.domain.triangle_checked (t := (2,1,9)) (sg := false) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 9 false
          [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb22 := (Bracket.fact (9,2,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (232313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (232313/500000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨278, false, (1723689/2510000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (232313/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((232313/500000))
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
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (2,7,8) false (1723689/2510000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 7 8 false
              [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((1723689/2510000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (267687/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-267687/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,9) 7
def clause : Clause := [[(1,[19]), (-1,[17]), (-1,[179]), (-1,[79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (1,[17, 578]), (-1,[78, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(1,[17, 789]), (-1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,3,1,6⟩
def clause : Clause := [[(-1,[39, 169]), (-1,[19, 369]), (1,[69, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 7 2 4 1 9
def clause : Clause := [[(-1,[124, 79]), (-1,[149, 27]), (1,[129, 47]), (-1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 9 4 1 6 7
def clause : Clause := [[(-1,[146, 79]), (-1,[167, 49]), (1,[467, 19]), (-1,[147, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 9 4 1 7 8
def clause : Clause := [[(-1,[147, 89]), (-1,[178, 49]), (1,[478, 19]), (-1,[148, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 9 5 1 6 7
def clause : Clause := [[(-1,[156, 79]), (-1,[167, 59]), (1,[567, 19]), (-1,[157, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 1 6 8 9
def clause : Clause := [[(-1,[168, 249]), (1,[689, 124]), (-1,[189, 246]), (-1,[169, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 5 7 9
def clause : Clause := [[(1,[57, 139]), (-1,[579, 13]), (-1,[79, 135]), (-1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 7 2 4 1 6
def clause : Clause := [[(-1,[124, 367]), (-1,[146, 237]), (1,[126, 347]), (-1,[246, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (-1,[124, 79]), (1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (-1,[145, 279]), (1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,2,1,6,9⟩
def clause : Clause := [[(-1,[123, 369]), (-1,[236, 139]), (1,[239, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,0,6,7,9⟩
def clause : Clause := [[(-1,[16, 179]), (1,[17, 169]), (-1,[19, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨9,0,1,6,7⟩
def clause : Clause := [[(1,[19, 679]), (-1,[69, 179]), (-1,[79, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (-1,[16, 234]), (1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (-1,[369, 124]), (1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 1 6 0 5 7 9
def clause : Clause := [[(1,[57, 169]), (-1,[579, 16]), (-1,[79, 156]), (-1,[59, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 1 7 2 4 6 8
def clause : Clause := [[(-1,[246, 178]), (1,[468, 127]), (-1,[268, 147]), (-1,[248, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 1 7 2 4 6 9
def clause : Clause := [[(-1,[246, 179]), (1,[469, 127]), (-1,[269, 147]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(1,[15, 789]), (-1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(-1,[23]), (-1,[13]), (1,[12]), (1,[123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,1,7,9)
def clause : Clause := [[(-1,[17]), (-1,[79]), (1,[19]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (4,5,1,9)
def clause : Clause := [[(1,[145]), (-1,[149]), (-1,[459]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.supportPent (1,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.supportPent (6,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [[(-1,[14, 167]), (-1,[16, 147]), (1,[17, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [[(1,[15, 679]), (-1,[156, 79]), (-1,[16, 579]), (-1,[56, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨6,2,3,1,9⟩
def clause : Clause := [[(-1,[236, 169]), (-1,[126, 369]), (1,[269, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (1,[136, 467]), (-1,[367, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(1,[136, 689]), (-1,[368, 169]), (-1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(-1,[347, 167]), (1,[137, 467]), (-1,[367, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨3,0,4,1,9⟩
def clause : Clause := [[(-1,[34, 139]), (-1,[13, 349]), (1,[39, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨1,4,6,7,9⟩
def clause : Clause := [[(1,[146, 179]), (-1,[147, 169]), (-1,[149, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,0,2,3,1⟩
def clause : Clause := [[(-1,[26, 136]), (1,[36, 126]), (-1,[16, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨6,0,3,1,7⟩
def clause : Clause := [[(-1,[36, 167]), (-1,[16, 367]), (1,[67, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (-1,[16, 369]), (1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(-1,[457, 167]), (-1,[147, 567]), (1,[467, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨9,0,3,5,7⟩
def clause : Clause := [[(-1,[39, 579]), (1,[59, 379]), (-1,[79, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(-1,[145, 79]), (-1,[159, 47]), (1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 2 6 0 1 7 9
def clause : Clause := [[(-1,[17, 269]), (-1,[179, 26]), (-1,[79, 126]), (1,[19, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 2 6 4 1 7 9
def clause : Clause := [[(-1,[147, 269]), (-1,[179, 246]), (1,[479, 126]), (-1,[149, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(-1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 3 6 0 4 7 9
def clause : Clause := [[(-1,[47, 369]), (-1,[479, 36]), (-1,[79, 346]), (1,[49, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(-1,[13]), (1,[16]), (1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C53.terms (by simpa [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C54.terms (by
      have h := p.upper_area.1
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 69, 25], ⟨17, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [10, 53, 41], ⟨347, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [90, 79, 88, 84, 23], ⟨13, true, (109763/1000000)⟩⟩, ⟨.polynomial 3, [85, 75, 0, 78, 20], ⟨39, true, (241787/1000000)⟩⟩, ⟨.polynomial 4, [92, 67, 90, 71, 26], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [92, 64, 91, 66, 19], ⟨29, true, (29603/250000)⟩⟩, ⟨.polynomial 6, [1, 61, 71, 62, 12], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 7, [0, 48, 69, 63, 21], ⟨346, true, (107961/1000000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (107961/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨29, true, (29603/250000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨39, true, (241787/1000000)⟩, ⟨13, true, (109763/1000000)⟩, ⟨347, false, (138099/200000)⟩, ⟨17, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [1, 47, 71, 63, 17], ⟨248, true, (107961/1000000)⟩⟩, ⟨.polynomial 9, [66, 43, 62, 51, 12], ⟨359, true, (65941/500000)⟩⟩, ⟨.polynomial 10, [73, 44, 69, 55, 22], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 11, [74, 37, 71, 51, 13], ⟨127, true, (120173/1000000)⟩⟩, ⟨.polynomial 12, [68, 38, 63, 52, 14], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 13, [89, 39, 83, 48, 12], ⟨578, true, (69917/500000)⟩⟩, ⟨.polynomial 14, [84, 39, 83, 40, 13], ⟨789, true, (69917/500000)⟩⟩, ⟨.polynomial 15, [9, 4, 87, 76, 26], ⟨49, true, (9969/62500)⟩⟩]
def state1 : List Endpoint := [⟨49, true, (9969/62500)⟩, ⟨789, true, (69917/500000)⟩, ⟨578, true, (69917/500000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨359, true, (65941/500000)⟩, ⟨248, true, (107961/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [12, 43, 88, 63, 21], ⟨69, true, (13537/100000)⟩⟩, ⟨.polynomial 17, [80, 86, 6, 101, 78, 91, 28], ⟨47, true, (176271/1000000)⟩⟩, ⟨.polynomial 18, [59, 87, 47, 2, 58, 1, 33], ⟨467, true, (123141/1000000)⟩⟩, ⟨.polynomial 19, [59, 87, 45, 3, 58, 88, 34], ⟨478, true, (153961/1000000)⟩⟩, ⟨.polynomial 20, [56, 89, 49, 95, 55, 3, 35], ⟨567, true, (108871/1000000)⟩⟩, ⟨.polynomial 21, [48, 14, 68, 84, 71, 83, 34], ⟨136, true, (27513/200000)⟩⟩, ⟨.polynomial 22, [50, 83, 46, 84, 49, 13, 36], ⟨689, true, (93571/1000000)⟩⟩, ⟨.polynomial 23, [103, 1, 67, 20, 102, 76, 32], ⟨56, true, (95709/1000000)⟩⟩]
def state2 : List Endpoint := [⟨56, true, (95709/1000000)⟩, ⟨689, true, (93571/1000000)⟩, ⟨136, true, (27513/200000)⟩, ⟨567, true, (108871/1000000)⟩, ⟨478, true, (153961/1000000)⟩, ⟨467, true, (123141/1000000)⟩, ⟨47, true, (176271/1000000)⟩, ⟨69, true, (13537/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [55, 21, 93, 77, 99, 11, 29], ⟨57, true, (2063/20000)⟩⟩, ⟨.polynomial 25, [88, 74, 66, 91, 87, 12, 23], ⟨126, true, (29447/200000)⟩⟩, ⟨.polynomial 26, [54, 22, 97, 76, 99, 73, 30], ⟨16, true, (107797/1000000)⟩⟩, ⟨.polynomial 27, [19, 51, 74, 66, 81, 55, 33], ⟨469, true, (59431/500000)⟩⟩, ⟨.polynomial 28, [110, 57, 105, 77, 25, 7, 35], ⟨67, true, (50021/500000)⟩⟩, ⟨.polynomial 29, [111, 56, 106, 76, 26, 61, 36], ⟨69, true, (105833/500000)⟩⟩, ⟨.polynomial 30, [23, 57, 93, 77, 25, 2, 39], ⟨269, true, (61173/500000)⟩⟩, ⟨.polynomial 31, [118, 56, 94, 100, 117, 68, 50], ⟨279, true, (131659/1000000)⟩⟩]
def state3 : List Endpoint := [⟨279, true, (131659/1000000)⟩, ⟨269, true, (61173/500000)⟩, ⟨69, true, (105833/500000)⟩, ⟨67, true, (50021/500000)⟩, ⟨469, true, (59431/500000)⟩, ⟨16, true, (107797/1000000)⟩, ⟨126, true, (29447/200000)⟩, ⟨57, true, (2063/20000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨279, true, (131659/1000000)⟩, ⟨269, true, (61173/500000)⟩, ⟨69, true, (105833/500000)⟩, ⟨67, true, (50021/500000)⟩, ⟨469, true, (59431/500000)⟩, ⟨16, true, (107797/1000000)⟩, ⟨126, true, (29447/200000)⟩, ⟨57, true, (2063/20000)⟩, ⟨56, true, (95709/1000000)⟩, ⟨689, true, (93571/1000000)⟩, ⟨136, true, (27513/200000)⟩, ⟨567, true, (108871/1000000)⟩, ⟨478, true, (153961/1000000)⟩, ⟨467, true, (123141/1000000)⟩, ⟨47, true, (176271/1000000)⟩, ⟨789, true, (69917/500000)⟩, ⟨578, true, (69917/500000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨359, true, (65941/500000)⟩, ⟨346, true, (107961/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨13, true, (109763/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (232313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨278, false, (1723689/2510000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 24, 25, 29, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 70, 72, 74, 75, 77, 78, 79, 80, 85, 87, 88, 89, 90, 94, 95, 96, 97, 101, 103, 104, 106, 107, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [81, 45, 63, 72, 23, 51, 40], ⟨379, true, (166347/1000000)⟩⟩, ⟨.polynomial 33, [71, 46, 60, 1, 70, 52, 36], ⟨479, true, (114073/1000000)⟩⟩, ⟨.polynomial 34, [16, 77, 58], ⟨14, true, (362271/1000000)⟩⟩, ⟨.polynomial 35, [10, 78, 57], ⟨15, true, (5783/20000)⟩⟩, ⟨.polynomial 36, [12, 77, 56], ⟨58, true, (281709/1000000)⟩⟩, ⟨.polynomial 37, [78, 7, 14], ⟨89, true, (398237/1000000)⟩⟩, ⟨.polynomial 38, [43, 24, 62], ⟨247, false, (331661/500000)⟩⟩, ⟨.polynomial 39, [75, 8, 11], ⟨249, true, (5222/15625)⟩⟩]
def state4 : List Endpoint := [⟨249, true, (5222/15625)⟩, ⟨247, false, (331661/500000)⟩, ⟨89, true, (398237/1000000)⟩, ⟨58, true, (281709/1000000)⟩, ⟨15, true, (5783/20000)⟩, ⟨14, true, (362271/1000000)⟩, ⟨479, true, (114073/1000000)⟩, ⟨379, true, (166347/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [26, 8, 53], ⟨129, true, (5388/15625)⟩⟩, ⟨.polynomial 41, [41, 26, 65], ⟨347, false, (331661/500000)⟩⟩, ⟨.polynomial 42, [31, 71, 14], ⟨349, true, (319823/1000000)⟩⟩, ⟨.polynomial 43, [21, 73, 59], ⟨138, true, (64713/200000)⟩⟩, ⟨.polynomial 44, [74, 73, 21], ⟨389, true, (279571/1000000)⟩⟩, ⟨.polynomial 45, [69, 26, 62], ⟨146, true, (309141/1000000)⟩⟩, ⟨.polynomial 46, [70, 26, 60], ⟨148, true, (339961/1000000)⟩⟩, ⟨.polynomial 47, [69, 26, 64], ⟨156, true, (294871/1000000)⟩⟩]
def state5 : List Endpoint := [⟨156, true, (294871/1000000)⟩, ⟨148, true, (339961/1000000)⟩, ⟨146, true, (309141/1000000)⟩, ⟨389, true, (279571/1000000)⟩, ⟨138, true, (64713/200000)⟩, ⟨349, true, (319823/1000000)⟩, ⟨347, false, (331661/500000)⟩, ⟨129, true, (5388/15625)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [70, 32, 62], ⟨158, true, (162917/500000)⟩⟩, ⟨.polynomial 49, [63, 62, 32], ⟨189, true, (162917/500000)⟩⟩, ⟨.polynomial 50, [15, 56], ⟨49, true, (20879/100000)⟩⟩, ⟨.polynomial 51, [4, 43], ⟨489, true, (110661/1000000)⟩⟩, ⟨.polynomial 52, [42], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 53, [17], ⟨13, true, (5783/20000)⟩⟩, ⟨.polynomial 54, [87], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 55, [], ⟨348, false, (249/1000)⟩⟩]
def state6 : List Endpoint := [⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (5783/20000)⟩, ⟨123, true, (21567/200000)⟩, ⟨489, true, (110661/1000000)⟩, ⟨49, true, (20879/100000)⟩, ⟨189, true, (162917/500000)⟩, ⟨158, true, (162917/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [], ⟨159, false, (249/1000)⟩⟩, ⟨.polynomial 57, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [69, 47, 104, 106, 102, 46, 83], ⟨569, true, (3043/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [69, 83, 102, 41, 68, 66], ⟨78, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [69, 83, 101, 106, 114, 50, 99], ⟨236, true, (5927/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [68, 77, 102, 34, 10, 48, 9], ⟨469, true, (123681/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,1, false⟩, [68, 75, 102, 105, 114, 64], ⟨127, false, (308611/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [69, 76, 103, 106, 114, 37, 32], ⟨267, true, (55467/500000)⟩⟩]
def state7 : List Endpoint := [⟨267, true, (55467/500000)⟩, ⟨127, false, (308611/1000000)⟩, ⟨469, true, (123681/1000000)⟩, ⟨236, true, (5927/62500)⟩, ⟨78, false, (659989/1000000)⟩, ⟨569, true, (3043/31250)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [70, 77, 104, 107, 114, 97, 21], ⟨347, true, (405303/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [71, 78, 105, 108, 112, 92, 90], ⟨457, true, (14607/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [72, 79, 106, 109, 112, 20, 4], ⟨467, true, (72981/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [73, 80, 107, 110, 112, 20, 15], ⟨478, true, (97993/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [74, 81, 108, 111, 44, 20, 9], ⟨567, true, (69401/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [75, 82, 109, 112, 32, 20, 87], ⟨578, true, (91727/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [76, 83, 110, 113, 40, 85], ⟨679, true, (52643/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [77, 84, 111, 114, 33, 21], ⟨789, true, (15537/100000)⟩⟩]
def state8 : List Endpoint := [⟨789, true, (15537/100000)⟩, ⟨679, true, (52643/500000)⟩, ⟨578, true, (91727/500000)⟩, ⟨567, true, (69401/500000)⟩, ⟨478, true, (97993/500000)⟩, ⟨467, true, (72981/500000)⟩, ⟨457, true, (14607/125000)⟩, ⟨347, true, (405303/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨789, true, (15537/100000)⟩, ⟨679, true, (52643/500000)⟩, ⟨578, true, (91727/500000)⟩, ⟨567, true, (69401/500000)⟩, ⟨478, true, (97993/500000)⟩, ⟨467, true, (72981/500000)⟩, ⟨457, true, (14607/125000)⟩, ⟨347, true, (405303/1000000)⟩, ⟨267, true, (55467/500000)⟩, ⟨127, false, (308611/1000000)⟩, ⟨236, true, (5927/62500)⟩, ⟨78, false, (659989/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (5783/20000)⟩, ⟨123, true, (21567/200000)⟩, ⟨489, true, (110661/1000000)⟩, ⟨189, true, (162917/500000)⟩, ⟨146, true, (309141/1000000)⟩, ⟨389, true, (279571/1000000)⟩, ⟨138, true, (64713/200000)⟩, ⟨349, true, (319823/1000000)⟩, ⟨347, false, (331661/500000)⟩, ⟨129, true, (5388/15625)⟩, ⟨249, true, (5222/15625)⟩, ⟨247, false, (331661/500000)⟩, ⟨14, true, (362271/1000000)⟩, ⟨479, true, (114073/1000000)⟩, ⟨379, true, (166347/1000000)⟩, ⟨279, true, (131659/1000000)⟩, ⟨269, true, (61173/500000)⟩, ⟨69, true, (105833/500000)⟩, ⟨67, true, (50021/500000)⟩, ⟨126, true, (29447/200000)⟩, ⟨57, true, (2063/20000)⟩, ⟨136, true, (27513/200000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨359, true, (65941/500000)⟩, ⟨234, true, (21567/200000)⟩, ⟨149, false, (232313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨278, false, (1723689/2510000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 26, 27, 28, 29, 30, 31, 32, 33, 37, 38, 39, 40, 41, 42, 43, 46, 47, 50, 57, 58, 59, 60, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 93, 94, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 118, 119, 121, 122, 124, 125, 126] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [11, 61, 83, 34, 86, 6, 70], ⟨456, true, (6733/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [56, 21, 36, 80, 43, 77], ⟨346, true, (11167/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,1, false⟩, [57, 22, 37, 81, 19, 52], ⟨136, false, (2727/6250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [58, 23, 38, 82, 55, 46], ⟨169, false, (7748/15625)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [31, 9, 12, 83, 85, 79, 76], ⟨368, true, (119077/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [57, 67, 36, 44, 15, 42, 78], ⟨367, true, (103489/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [57, 67, 84, 14, 32, 35, 24], ⟨469, true, (35349/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [57, 27, 44, 5, 57], ⟨146, false, (31363/50000)⟩⟩]
def state9 : List Endpoint := [⟨146, false, (31363/50000)⟩, ⟨469, true, (35349/250000)⟩, ⟨367, true, (103489/1000000)⟩, ⟨368, true, (119077/1000000)⟩, ⟨169, false, (7748/15625)⟩, ⟨136, false, (2727/6250)⟩, ⟨346, true, (11167/100000)⟩, ⟨456, true, (6733/62500)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [58, 76, 46, 15, 99, 98, 97], ⟨27, true, (118501/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,8, true⟩, [59, 77, 47, 16, 23, 56], ⟨378, false, (139081/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 78, 48, 17, 51, 79, 76], ⟨579, true, (777/8000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [35, 16, 5, 9, 102, 101, 2], ⟨26, true, (15789/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [61, 5, 85, 10, 28, 40, 96], ⟨16, true, (145059/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [62, 6, 86, 11, 30, 93, 38], ⟨126, true, (51479/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 8,9, false⟩, [61, 78, 9, 51, 35, 33], ⟨689, true, (11739/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [5, 76, 10, 9, 38, 44, 33], ⟨469, true, (36589/250000)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (36589/250000)⟩, ⟨689, true, (11739/125000)⟩, ⟨126, true, (51479/250000)⟩, ⟨16, true, (145059/500000)⟩, ⟨26, true, (15789/125000)⟩, ⟨579, true, (777/8000)⟩, ⟨378, false, (139081/250000)⟩, ⟨27, true, (118501/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [8, 81, 21, 84, 106, 105, 4], ⟨27, true, (31379/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [9, 82, 22, 85, 97, 3], ⟨127, true, (5337/40000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [62, 81, 22, 86, 68, 93], ⟨347, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [63, 82, 23, 87, 95, 41], ⟨137, true, (125677/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,1, true⟩, [16, 21, 82, 85, 7, 104], ⟨17, true, (106737/1000000)⟩⟩, ⟨.polynomial 58, [9, 106, 100], ⟨24, true, (39039/125000)⟩⟩, ⟨.polynomial 59, [58, 1, 89], ⟨15, true, (302887/1000000)⟩⟩, ⟨.polynomial 60, [10, 106, 87], ⟨18, true, (238059/500000)⟩⟩]
def state11 : List Endpoint := [⟨18, true, (238059/500000)⟩, ⟨15, true, (302887/1000000)⟩, ⟨24, true, (39039/125000)⟩, ⟨17, true, (106737/1000000)⟩, ⟨137, true, (125677/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨127, true, (5337/40000)⟩, ⟨27, true, (31379/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨18, true, (238059/500000)⟩, ⟨15, true, (302887/1000000)⟩, ⟨24, true, (39039/125000)⟩, ⟨17, true, (106737/1000000)⟩, ⟨137, true, (125677/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨127, true, (5337/40000)⟩, ⟨27, true, (31379/250000)⟩, ⟨469, true, (36589/250000)⟩, ⟨689, true, (11739/125000)⟩, ⟨126, true, (51479/250000)⟩, ⟨16, true, (145059/500000)⟩, ⟨26, true, (15789/125000)⟩, ⟨579, true, (777/8000)⟩, ⟨367, true, (103489/1000000)⟩, ⟨368, true, (119077/1000000)⟩, ⟨169, false, (7748/15625)⟩, ⟨136, false, (2727/6250)⟩, ⟨456, true, (6733/62500)⟩, ⟨789, true, (15537/100000)⟩, ⟨679, true, (52643/500000)⟩, ⟨578, true, (91727/500000)⟩, ⟨567, true, (69401/500000)⟩, ⟨478, true, (97993/500000)⟩, ⟨467, true, (72981/500000)⟩, ⟨457, true, (14607/125000)⟩, ⟨347, true, (405303/1000000)⟩, ⟨127, false, (308611/1000000)⟩, ⟨236, true, (5927/62500)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (5783/20000)⟩, ⟨379, true, (166347/1000000)⟩, ⟨279, true, (131659/1000000)⟩, ⟨269, true, (61173/500000)⟩, ⟨69, true, (105833/500000)⟩, ⟨136, true, (27513/200000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 36, 37, 39, 40, 54, 55, 56, 57, 61, 64, 66, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 115] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 0, [3, 74, 56], ⟨19, true, (292737/1000000)⟩⟩, ⟨.polynomial 61, [76, 37, 10], ⟨89, true, (199289/500000)⟩⟩, ⟨.polynomial 62, [51, 73, 12], ⟨146, false, (577579/1000000)⟩⟩, ⟨.polynomial 63, [74, 38, 11], ⟨249, true, (180851/500000)⟩⟩, ⟨.polynomial 64, [10, 38, 60], ⟨129, true, (89521/250000)⟩⟩, ⟨.polynomial 65, [42, 20, 63], ⟨138, true, (174821/500000)⟩⟩, ⟨.polynomial 66, [10, 39, 62], ⟨139, true, (6016/15625)⟩⟩, ⟨.polynomial 67, [21, 22, 62], ⟨378, true, (157783/500000)⟩⟩]
def state12 : List Endpoint := [⟨378, true, (157783/500000)⟩, ⟨139, true, (6016/15625)⟩, ⟨138, true, (174821/500000)⟩, ⟨129, true, (89521/250000)⟩, ⟨249, true, (180851/500000)⟩, ⟨146, false, (577579/1000000)⟩, ⟨89, true, (199289/500000)⟩, ⟨19, true, (292737/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [70, 32, 67], ⟨146, true, (165981/500000)⟩⟩, ⟨.polynomial 69, [71, 32, 66], ⟨148, true, (190993/500000)⟩⟩, ⟨.polynomial 70, [71, 32, 69], ⟨156, true, (162401/500000)⟩⟩, ⟨.polynomial 71, [72, 32, 68], ⟨158, true, (184727/500000)⟩⟩, ⟨.polynomial 72, [71, 68, 32], ⟨169, true, (145643/500000)⟩⟩, ⟨.polynomial 73, [70, 69, 32], ⟨189, true, (34137/100000)⟩⟩, ⟨.polynomial 5, [16, 9, 94, 10, 63], ⟨29, true, (16597/100000)⟩⟩, ⟨.polynomial 74, [96, 84, 47, 54, 69], ⟨123, true, (362/3125)⟩⟩]
def state13 : List Endpoint := [⟨123, true, (362/3125)⟩, ⟨29, true, (16597/100000)⟩, ⟨189, true, (34137/100000)⟩, ⟨169, true, (145643/500000)⟩, ⟨158, true, (184727/500000)⟩, ⟨156, true, (162401/500000)⟩, ⟨148, true, (190993/500000)⟩, ⟨146, true, (165981/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 6, [0, 84, 89, 85, 58], ⟨234, true, (3411/31250)⟩⟩, ⟨.polynomial 75, [1, 83, 45, 10, 34], ⟨239, true, (108373/1000000)⟩⟩, ⟨.polynomial 7, [1, 9, 89, 87, 67], ⟨346, true, (3593/31250)⟩⟩, ⟨.polynomial 8, [2, 9, 91, 87, 64], ⟨248, true, (60603/500000)⟩⟩, ⟨.polynomial 76, [84, 58, 83, 10, 51], ⟨489, true, (151941/1000000)⟩⟩, ⟨.polynomial 77, [98, 81, 22, 84, 52], ⟨59, true, (28967/200000)⟩⟩, ⟨.polynomial 9, [92, 82, 89, 85, 53], ⟨359, true, (200247/1000000)⟩⟩, ⟨.polynomial 78, [41, 83, 86, 12, 54], ⟨569, true, (26291/200000)⟩⟩]
def state14 : List Endpoint := [⟨569, true, (26291/200000)⟩, ⟨359, true, (200247/1000000)⟩, ⟨59, true, (28967/200000)⟩, ⟨489, true, (151941/1000000)⟩, ⟨248, true, (60603/500000)⟩, ⟨346, true, (3593/31250)⟩, ⟨239, true, (108373/1000000)⟩, ⟨234, true, (3411/31250)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [35, 80, 23, 83, 40], ⟨17, true, (109313/1000000)⟩⟩, ⟨.polynomial 10, [97, 85, 20, 90, 72], ⟨149, true, (32397/250000)⟩⟩, ⟨.polynomial 80, [98, 85, 36, 88, 23], ⟨127, true, (144901/1000000)⟩⟩, ⟨.polynomial 81, [96, 86, 64, 89, 24], ⟨137, true, (16737/125000)⟩⟩, ⟨.polynomial 15, [13, 2, 27, 24, 74], ⟨49, true, (110663/500000)⟩⟩, ⟨.polynomial 82, [65, 85, 103, 16, 79], ⟨679, true, (107923/1000000)⟩⟩, ⟨.polynomial 83, [20, 108, 24, 107, 98, 31, 75], ⟨58, true, (167369/500000)⟩⟩, ⟨.polynomial 17, [103, 105, 5, 38, 27, 6, 77], ⟨47, true, (41817/200000)⟩⟩]
def state15 : List Endpoint := [⟨47, true, (41817/200000)⟩, ⟨58, true, (167369/500000)⟩, ⟨679, true, (107923/1000000)⟩, ⟨49, true, (110663/500000)⟩, ⟨137, true, (16737/125000)⟩, ⟨127, true, (144901/1000000)⟩, ⟨149, true, (32397/250000)⟩, ⟨17, true, (109313/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 18, [23, 106, 91, 3, 94, 68, 82], ⟨467, true, (164143/1000000)⟩⟩, ⟨.polynomial 19, [95, 31, 90, 4, 23, 107, 83], ⟨478, true, (26873/125000)⟩⟩, ⟨.polynomial 20, [23, 108, 93, 12, 95, 70, 84], ⟨567, true, (146193/1000000)⟩⟩, ⟨.polynomial 84, [67, 106, 72, 37, 46, 18, 84], ⟨36, true, (57913/500000)⟩⟩, ⟨.polynomial 21, [23, 19, 102, 108, 29, 107, 84], ⟨136, true, (150763/1000000)⟩⟩, ⟨.polynomial 22, [95, 33, 23, 108, 24, 17, 86], ⟨689, true, (114879/1000000)⟩⟩, ⟨.polynomial 85, [28, 66, 32, 109, 106, 48, 83], ⟨268, true, (25069/250000)⟩⟩, ⟨.polynomial 23, [116, 2, 57, 71, 115, 106, 84], ⟨56, true, (15277/125000)⟩⟩]
def state16 : List Endpoint := [⟨56, true, (15277/125000)⟩, ⟨268, true, (25069/250000)⟩, ⟨689, true, (114879/1000000)⟩, ⟨136, true, (150763/1000000)⟩, ⟨36, true, (57913/500000)⟩, ⟨567, true, (146193/1000000)⟩, ⟨478, true, (26873/125000)⟩, ⟨467, true, (164143/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨56, true, (15277/125000)⟩, ⟨268, true, (25069/250000)⟩, ⟨689, true, (114879/1000000)⟩, ⟨136, true, (150763/1000000)⟩, ⟨36, true, (57913/500000)⟩, ⟨567, true, (146193/1000000)⟩, ⟨478, true, (26873/125000)⟩, ⟨467, true, (164143/1000000)⟩, ⟨47, true, (41817/200000)⟩, ⟨58, true, (167369/500000)⟩, ⟨679, true, (107923/1000000)⟩, ⟨137, true, (16737/125000)⟩, ⟨127, true, (144901/1000000)⟩, ⟨149, true, (32397/250000)⟩, ⟨17, true, (109313/1000000)⟩, ⟨569, true, (26291/200000)⟩, ⟨359, true, (200247/1000000)⟩, ⟨59, true, (28967/200000)⟩, ⟨489, true, (151941/1000000)⟩, ⟨248, true, (60603/500000)⟩, ⟨346, true, (3593/31250)⟩, ⟨239, true, (108373/1000000)⟩, ⟨234, true, (3411/31250)⟩, ⟨123, true, (362/3125)⟩, ⟨169, true, (145643/500000)⟩, ⟨158, true, (184727/500000)⟩, ⟨156, true, (162401/500000)⟩, ⟨146, true, (165981/500000)⟩, ⟨378, true, (157783/500000)⟩, ⟨139, true, (6016/15625)⟩, ⟨249, true, (180851/500000)⟩, ⟨18, true, (238059/500000)⟩, ⟨15, true, (302887/1000000)⟩, ⟨24, true, (39039/125000)⟩, ⟨347, false, (1297/2000)⟩, ⟨16, true, (145059/500000)⟩, ⟨26, true, (15789/125000)⟩, ⟨579, true, (777/8000)⟩, ⟨169, false, (7748/15625)⟩, ⟨456, true, (6733/62500)⟩, ⟨457, true, (14607/125000)⟩, ⟨347, true, (405303/1000000)⟩, ⟨127, false, (308611/1000000)⟩, ⟨236, true, (5927/62500)⟩, ⟨12, false, (249/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (5783/20000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 31, 32, 33, 36, 40, 41, 42, 45, 51, 52, 53, 56, 58, 65, 66, 67, 68, 69, 70, 71, 72, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 86, [43, 13, 71, 77, 21, 27, 53], ⟨269, true, (64351/500000)⟩⟩, ⟨.polynomial 87, [67, 42, 30, 41, 17, 69, 52], ⟨479, true, (115583/1000000)⟩⟩, ⟨.polynomial 88, [39, 37, 81, 28, 19, 67, 40], ⟨57, true, (18113/125000)⟩⟩, ⟨.polynomial 89, [79, 66, 4, 71, 22, 68, 45], ⟨468, true, (94769/1000000)⟩⟩, ⟨.polynomial 90, [80, 66, 3, 72, 34, 69, 46], ⟨469, true, (2747/15625)⟩⟩, ⟨.polynomial 29, [88, 29, 37, 76, 52, 20, 56], ⟨69, true, (10137/40000)⟩⟩, ⟨.polynomial 30, [28, 30, 83, 77, 29, 1, 59], ⟨269, true, (66573/500000)⟩⟩, ⟨.polynomial 31, [40, 69, 84, 86, 92, 5, 67], ⟨279, true, (69281/500000)⟩⟩]
def state17 : List Endpoint := [⟨279, true, (69281/500000)⟩, ⟨269, true, (66573/500000)⟩, ⟨69, true, (10137/40000)⟩, ⟨469, true, (2747/15625)⟩, ⟨468, true, (94769/1000000)⟩, ⟨57, true, (18113/125000)⟩, ⟨479, true, (115583/1000000)⟩, ⟨269, true, (64351/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 32, [91, 70, 80, 87, 55, 45, 67], ⟨379, true, (24179/125000)⟩⟩, ⟨.polynomial 91, [34, 88, 40, 46, 18, 71, 68], ⟨789, true, (84647/500000)⟩⟩, ⟨.polynomial 92, [96, 54, 57], ⟨123, true, (2663/20000)⟩⟩, ⟨.polynomial 34, [19, 25, 79], ⟨14, true, (205699/500000)⟩⟩, ⟨.polynomial 93, [93, 92, 8], ⟨48, true, (280769/1000000)⟩⟩, ⟨.polynomial 35, [10, 27, 80], ⟨15, true, (347217/1000000)⟩⟩, ⟨.polynomial 94, [28, 93, 76], ⟨19, true, (295313/1000000)⟩⟩, ⟨.polynomial 37, [95, 9, 17], ⟨89, true, (57663/125000)⟩⟩]
def state18 : List Endpoint := [⟨89, true, (57663/125000)⟩, ⟨19, true, (295313/1000000)⟩, ⟨15, true, (347217/1000000)⟩, ⟨48, true, (280769/1000000)⟩, ⟨14, true, (205699/500000)⟩, ⟨123, true, (2663/20000)⟩, ⟨789, true, (84647/500000)⟩, ⟨379, true, (24179/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 38, [72, 28, 84], ⟨247, false, (319297/500000)⟩⟩, ⟨.polynomial 40, [29, 9, 79], ⟨129, true, (376463/1000000)⟩⟩, ⟨.polynomial 42, [38, 89, 13], ⟨349, true, (47973/125000)⟩⟩, ⟨.polynomial 95, [65, 88, 64], ⟨149, false, (231/500)⟩⟩, ⟨.polynomial 45, [88, 27, 85], ⟨146, true, (350143/1000000)⟩⟩, ⟨.polynomial 46, [89, 27, 84], ⟨148, true, (50123/125000)⟩⟩, ⟨.polynomial 47, [89, 27, 87], ⟨156, true, (332193/1000000)⟩⟩, ⟨.polynomial 96, [88, 85, 33], ⟨169, true, (293923/1000000)⟩⟩]
def state19 : List Endpoint := [⟨169, true, (293923/1000000)⟩, ⟨156, true, (332193/1000000)⟩, ⟨148, true, (50123/125000)⟩, ⟨146, true, (350143/1000000)⟩, ⟨149, false, (231/500)⟩, ⟨349, true, (47973/125000)⟩, ⟨129, true, (376463/1000000)⟩, ⟨247, false, (319297/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 49, [87, 86, 14], ⟨189, true, (177647/500000)⟩⟩, ⟨.polynomial 97, [60, 69], ⟨126, true, (109751/500000)⟩⟩, ⟨.polynomial 98, [5, 64], ⟨469, true, (9021/50000)⟩⟩, ⟨.polynomial 53, [13], ⟨13, true, (347217/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [86, 92, 108, 63, 114, 17, 106], ⟨236, true, (48979/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [86, 91, 108, 43, 65, 3, 22], ⟨267, true, (2313/15625)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [87, 92, 109, 44, 114, 104, 11], ⟨347, true, (214571/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [88, 93, 110, 45, 114, 103, 47], ⟨357, true, (344069/1000000)⟩⟩]
def state20 : List Endpoint := [⟨357, true, (344069/1000000)⟩, ⟨347, true, (214571/500000)⟩, ⟨267, true, (2313/15625)⟩, ⟨236, true, (48979/500000)⟩, ⟨13, true, (347217/1000000)⟩, ⟨469, true, (9021/50000)⟩, ⟨126, true, (109751/500000)⟩, ⟨189, true, (177647/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨357, true, (344069/1000000)⟩, ⟨347, true, (214571/500000)⟩, ⟨267, true, (2313/15625)⟩, ⟨236, true, (48979/500000)⟩, ⟨13, true, (347217/1000000)⟩, ⟨469, true, (9021/50000)⟩, ⟨126, true, (109751/500000)⟩, ⟨189, true, (177647/500000)⟩, ⟨169, true, (293923/1000000)⟩, ⟨156, true, (332193/1000000)⟩, ⟨148, true, (50123/125000)⟩, ⟨146, true, (350143/1000000)⟩, ⟨149, false, (231/500)⟩, ⟨129, true, (376463/1000000)⟩, ⟨247, false, (319297/500000)⟩, ⟨89, true, (57663/125000)⟩, ⟨19, true, (295313/1000000)⟩, ⟨48, true, (280769/1000000)⟩, ⟨14, true, (205699/500000)⟩, ⟨123, true, (2663/20000)⟩, ⟨379, true, (24179/125000)⟩, ⟨279, true, (69281/500000)⟩, ⟨269, true, (66573/500000)⟩, ⟨69, true, (10137/40000)⟩, ⟨57, true, (18113/125000)⟩, ⟨56, true, (15277/125000)⟩, ⟨689, true, (114879/1000000)⟩, ⟨136, true, (150763/1000000)⟩, ⟨36, true, (57913/500000)⟩, ⟨47, true, (41817/200000)⟩, ⟨137, true, (16737/125000)⟩, ⟨17, true, (109313/1000000)⟩, ⟨569, true, (26291/200000)⟩, ⟨359, true, (200247/1000000)⟩, ⟨489, true, (151941/1000000)⟩, ⟨234, true, (3411/31250)⟩, ⟨378, true, (157783/500000)⟩, ⟨18, true, (238059/500000)⟩, ⟨24, true, (39039/125000)⟩, ⟨347, false, (1297/2000)⟩, ⟨456, true, (6733/62500)⟩, ⟨457, true, (14607/125000)⟩, ⟨127, false, (308611/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 29, 32, 34, 35, 36, 40, 43, 46, 47, 48, 50, 54, 60, 63, 65, 66, 71, 72, 74, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [54, 59, 75, 31, 28, 27, 68], ⟨367, true, (27573/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [55, 60, 76, 32, 78, 12, 6], ⟨467, true, (85113/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [56, 61, 77, 33, 19, 12, 36], ⟨478, true, (3641/15625)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [57, 62, 78, 34, 28, 12, 35], ⟨567, true, (84801/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [58, 63, 79, 35, 27, 12], ⟨679, true, (117449/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [59, 64, 80, 36, 20, 12], ⟨789, true, (7009/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [59, 17, 12, 78, 41, 76], ⟨346, true, (2931/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,1, false⟩, [60, 18, 13, 79, 26, 57], ⟨136, false, (380161/1000000)⟩⟩]
def state21 : List Endpoint := [⟨136, false, (380161/1000000)⟩, ⟨346, true, (2931/25000)⟩, ⟨789, true, (7009/40000)⟩, ⟨679, true, (117449/1000000)⟩, ⟨567, true, (84801/500000)⟩, ⟨478, true, (3641/15625)⟩, ⟨467, true, (85113/500000)⟩, ⟨367, true, (27573/250000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [61, 19, 14, 80, 61], ⟨146, false, (563993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [62, 20, 15, 81, 60, 21], ⟨169, false, (243033/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [24, 8, 12, 82, 84, 79, 46], ⟨368, true, (31353/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [61, 76, 41, 12, 92, 49, 91], ⟨27, true, (63251/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [62, 77, 42, 13, 45, 78, 75], ⟨579, true, (104379/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [52, 11, 12, 6, 94, 51, 1], ⟨26, true, (27271/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [63, 19, 82, 7, 33, 87, 27], ⟨126, true, (1847/8000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [60, 41, 83, 4, 19, 52, 31], ⟨16, true, (328323/1000000)⟩⟩]
def state22 : List Endpoint := [⟨16, true, (328323/1000000)⟩, ⟨126, true, (1847/8000)⟩, ⟨26, true, (27271/200000)⟩, ⟨579, true, (104379/1000000)⟩, ⟨27, true, (63251/500000)⟩, ⟨368, true, (31353/250000)⟩, ⟨169, false, (243033/500000)⟩, ⟨146, false, (563993/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [7, 78, 14, 81, 54, 96, 2], ⟨27, true, (17039/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [8, 79, 15, 82, 35, 1], ⟨17, true, (15247/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [9, 80, 16, 83, 91, 3], ⟨127, true, (152507/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [10, 81, 17, 84, 89, 46], ⟨137, true, (139297/1000000)⟩⟩, ⟨.polynomial 58, [6, 97, 92], ⟨24, true, (64471/200000)⟩⟩, ⟨.polynomial 99, [50, 3, 86], ⟨14, true, (424061/1000000)⟩⟩, ⟨.polynomial 59, [46, 4, 86], ⟨15, true, (8997/25000)⟩⟩, ⟨.polynomial 60, [7, 99, 84], ⟨18, true, (514323/1000000)⟩⟩]
def state23 : List Endpoint := [⟨18, true, (514323/1000000)⟩, ⟨15, true, (8997/25000)⟩, ⟨14, true, (424061/1000000)⟩, ⟨24, true, (64471/200000)⟩, ⟨137, true, (139297/1000000)⟩, ⟨127, true, (152507/1000000)⟩, ⟨17, true, (15247/125000)⟩, ⟨27, true, (17039/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 0, [6, 99, 83], ⟨19, true, (38497/125000)⟩⟩, ⟨.polynomial 62, [78, 97, 10], ⟨146, false, (27631/50000)⟩⟩, ⟨.polynomial 100, [79, 7, 91], ⟨247, false, (157747/250000)⟩⟩, ⟨.polynomial 63, [99, 49, 32], ⟨249, true, (203283/500000)⟩⟩, ⟨.polynomial 64, [9, 49, 87], ⟨129, true, (384069/1000000)⟩⟩, ⟨.polynomial 101, [29, 9, 93], ⟨135, true, (288183/500000)⟩⟩, ⟨.polynomial 66, [10, 50, 89], ⟨139, true, (425729/1000000)⟩⟩, ⟨.polynomial 67, [30, 20, 89], ⟨378, true, (5136/15625)⟩⟩]
def state24 : List Endpoint := [⟨378, true, (5136/15625)⟩, ⟨139, true, (425729/1000000)⟩, ⟨135, true, (288183/500000)⟩, ⟨129, true, (384069/1000000)⟩, ⟨249, true, (203283/500000)⟩, ⟨247, false, (157747/250000)⟩, ⟨146, false, (27631/50000)⟩, ⟨19, true, (38497/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨378, true, (5136/15625)⟩, ⟨139, true, (425729/1000000)⟩, ⟨135, true, (288183/500000)⟩, ⟨129, true, (384069/1000000)⟩, ⟨249, true, (203283/500000)⟩, ⟨247, false, (157747/250000)⟩, ⟨146, false, (27631/50000)⟩, ⟨19, true, (38497/125000)⟩, ⟨18, true, (514323/1000000)⟩, ⟨15, true, (8997/25000)⟩, ⟨14, true, (424061/1000000)⟩, ⟨24, true, (64471/200000)⟩, ⟨27, true, (17039/125000)⟩, ⟨16, true, (328323/1000000)⟩, ⟨126, true, (1847/8000)⟩, ⟨26, true, (27271/200000)⟩, ⟨579, true, (104379/1000000)⟩, ⟨169, false, (243033/500000)⟩, ⟨136, false, (380161/1000000)⟩, ⟨789, true, (7009/40000)⟩, ⟨679, true, (117449/1000000)⟩, ⟨567, true, (84801/500000)⟩, ⟨478, true, (3641/15625)⟩, ⟨467, true, (85113/500000)⟩, ⟨367, true, (27573/250000)⟩, ⟨357, true, (344069/1000000)⟩, ⟨347, true, (214571/500000)⟩, ⟨236, true, (48979/500000)⟩, ⟨13, true, (347217/1000000)⟩, ⟨149, false, (231/500)⟩, ⟨123, true, (2663/20000)⟩, ⟨69, true, (10137/40000)⟩, ⟨136, true, (150763/1000000)⟩, ⟨456, true, (6733/62500)⟩, ⟨457, true, (14607/125000)⟩, ⟨127, false, (308611/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 44, 51, 55, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 68, [58, 23, 55], ⟨146, true, (178113/500000)⟩⟩, ⟨.polynomial 69, [59, 23, 54], ⟨148, true, (26189/62500)⟩⟩, ⟨.polynomial 70, [59, 23, 57], ⟨156, true, (177801/500000)⟩⟩, ⟨.polynomial 72, [58, 55, 23], ⟨169, true, (303449/1000000)⟩⟩, ⟨.polynomial 73, [57, 56, 23], ⟨189, true, (14449/40000)⟩⟩, ⟨.polynomial 5, [16, 8, 78, 9, 51], ⟨29, true, (18439/100000)⟩⟩, ⟨.polynomial 6, [36, 68, 73, 69, 46], ⟨234, true, (22297/200000)⟩⟩, ⟨.polynomial 75, [37, 68, 34, 8, 25], ⟨239, true, (2223/15625)⟩⟩]
def state25 : List Endpoint := [⟨239, true, (2223/15625)⟩, ⟨234, true, (22297/200000)⟩, ⟨29, true, (18439/100000)⟩, ⟨189, true, (14449/40000)⟩, ⟨169, true, (303449/1000000)⟩, ⟨156, true, (177801/500000)⟩, ⟨148, true, (26189/62500)⟩, ⟨146, true, (178113/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 7, [1, 7, 73, 71, 54], ⟨346, true, (59473/500000)⟩⟩, ⟨.polynomial 8, [2, 7, 75, 71, 52], ⟨248, true, (126933/1000000)⟩⟩, ⟨.polynomial 77, [81, 66, 19, 69, 47], ⟨59, true, (162157/1000000)⟩⟩, ⟨.polynomial 9, [75, 67, 13, 70, 48], ⟨359, true, (106353/500000)⟩⟩, ⟨.polynomial 78, [45, 68, 71, 9, 49], ⟨569, true, (28163/200000)⟩⟩, ⟨.polynomial 102, [23, 68, 26, 71, 19], ⟨17, true, (63309/500000)⟩⟩, ⟨.polynomial 80, [80, 69, 28, 72, 20], ⟨127, true, (77823/500000)⟩⟩, ⟨.polynomial 103, [78, 71, 16, 75, 56], ⟨149, true, (1069/8000)⟩⟩]
def state26 : List Endpoint := [⟨149, true, (1069/8000)⟩, ⟨127, true, (77823/500000)⟩, ⟨17, true, (63309/500000)⟩, ⟨569, true, (28163/200000)⟩, ⟨359, true, (106353/500000)⟩, ⟨59, true, (162157/1000000)⟩, ⟨248, true, (126933/1000000)⟩, ⟨346, true, (59473/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 81, [79, 71, 48, 74, 22], ⟨137, true, (35541/250000)⟩⟩, ⟨.polynomial 15, [11, 1, 24, 21, 61], ⟨49, true, (65087/250000)⟩⟩, ⟨.polynomial 17, [84, 86, 2, 30, 22, 4, 62], ⟨47, true, (3644/15625)⟩⟩, ⟨.polynomial 18, [18, 87, 74, 1, 77, 50, 66], ⟨467, true, (186683/1000000)⟩⟩, ⟨.polynomial 84, [48, 85, 52, 31, 33, 13, 66], ⟨36, true, (134049/1000000)⟩⟩, ⟨.polynomial 104, [76, 14, 45, 87, 4, 86, 26], ⟨136, true, (15869/100000)⟩⟩, ⟨.polynomial 22, [76, 26, 17, 87, 18, 12, 68], ⟨689, true, (125411/1000000)⟩⟩, ⟨.polynomial 23, [94, 1, 56, 51, 93, 25, 66], ⟨56, true, (135273/1000000)⟩⟩]
def state27 : List Endpoint := [⟨56, true, (135273/1000000)⟩, ⟨689, true, (125411/1000000)⟩, ⟨136, true, (15869/100000)⟩, ⟨36, true, (134049/1000000)⟩, ⟨467, true, (186683/1000000)⟩, ⟨47, true, (3644/15625)⟩, ⟨49, true, (65087/250000)⟩, ⟨137, true, (35541/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 86, [51, 8, 85, 90, 16, 23, 67], ⟨269, true, (146393/1000000)⟩⟩, ⟨.polynomial 87, [81, 51, 26, 59, 13, 83, 66], ⟨479, true, (62431/500000)⟩⟩, ⟨.polynomial 88, [42, 39, 94, 23, 15, 81, 43], ⟨57, true, (5299/31250)⟩⟩, ⟨.polynomial 90, [92, 79, 2, 85, 31, 82, 62], ⟨469, true, (194659/1000000)⟩⟩, ⟨.polynomial 29, [100, 24, 37, 89, 56, 15, 69], ⟨69, true, (139659/500000)⟩⟩, ⟨.polynomial 31, [40, 81, 95, 97, 102, 3, 79], ⟨279, true, (140949/1000000)⟩⟩, ⟨.polynomial 32, [102, 82, 32, 98, 58, 46, 79], ⟨379, true, (211569/1000000)⟩⟩, ⟨.polynomial 105, [28, 99, 44, 47, 7, 83, 80], ⟨679, true, (60547/500000)⟩⟩]
def state28 : List Endpoint := [⟨679, true, (60547/500000)⟩, ⟨379, true, (211569/1000000)⟩, ⟨279, true, (140949/1000000)⟩, ⟨69, true, (139659/500000)⟩, ⟨469, true, (194659/1000000)⟩, ⟨57, true, (5299/31250)⟩, ⟨479, true, (62431/500000)⟩, ⟨269, true, (146393/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨679, true, (60547/500000)⟩, ⟨379, true, (211569/1000000)⟩, ⟨279, true, (140949/1000000)⟩, ⟨69, true, (139659/500000)⟩, ⟨469, true, (194659/1000000)⟩, ⟨57, true, (5299/31250)⟩, ⟨269, true, (146393/1000000)⟩, ⟨56, true, (135273/1000000)⟩, ⟨689, true, (125411/1000000)⟩, ⟨136, true, (15869/100000)⟩, ⟨36, true, (134049/1000000)⟩, ⟨467, true, (186683/1000000)⟩, ⟨47, true, (3644/15625)⟩, ⟨137, true, (35541/250000)⟩, ⟨127, true, (77823/500000)⟩, ⟨17, true, (63309/500000)⟩, ⟨569, true, (28163/200000)⟩, ⟨359, true, (106353/500000)⟩, ⟨346, true, (59473/500000)⟩, ⟨234, true, (22297/200000)⟩, ⟨156, true, (177801/500000)⟩, ⟨378, true, (5136/15625)⟩, ⟨146, false, (27631/50000)⟩, ⟨18, true, (514323/1000000)⟩, ⟨24, true, (64471/200000)⟩, ⟨27, true, (17039/125000)⟩, ⟨16, true, (328323/1000000)⟩, ⟨26, true, (27271/200000)⟩, ⟨357, true, (344069/1000000)⟩, ⟨13, true, (347217/1000000)⟩, ⟨149, false, (231/500)⟩, ⟨456, true, (6733/62500)⟩, ⟨457, true, (14607/125000)⟩, ⟨12, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 23, 25, 29, 32, 38, 40, 43, 44, 45, 47, 57, 60, 61, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 92, [70, 33, 29], ⟨123, true, (191217/1000000)⟩⟩, ⟨.polynomial 106, [11, 67, 19], ⟨34, true, (69199/200000)⟩⟩, ⟨.polynomial 34, [14, 17, 56], ⟨14, true, (226417/500000)⟩⟩, ⟨.polynomial 35, [8, 18, 56], ⟨15, true, (194593/500000)⟩⟩, ⟨.polynomial 94, [19, 68, 53], ⟨19, true, (156309/500000)⟩⟩, ⟨.polynomial 38, [48, 19, 59], ⟨247, false, (627849/1000000)⟩⟩, ⟨.polynomial 39, [67, 12, 10], ⟨249, true, (108513/250000)⟩⟩, ⟨.polynomial 40, [21, 9, 56], ⟨129, true, (77919/200000)⟩⟩]
def state29 : List Endpoint := [⟨129, true, (77919/200000)⟩, ⟨249, true, (108513/250000)⟩, ⟨247, false, (627849/1000000)⟩, ⟨19, true, (156309/500000)⟩, ⟨15, true, (194593/500000)⟩, ⟨14, true, (226417/500000)⟩, ⟨34, true, (69199/200000)⟩, ⟨123, true, (191217/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 41, [48, 21, 62], ⟨347, false, (641331/1000000)⟩⟩, ⟨.polynomial 42, [27, 66, 13], ⟨349, true, (81321/200000)⟩⟩, ⟨.polynomial 107, [38, 23, 63], ⟨135, true, (579233/1000000)⟩⟩, ⟨.polynomial 45, [65, 22, 62], ⟨146, true, (372683/1000000)⟩⟩, ⟨.polynomial 96, [63, 61, 12], ⟨169, true, (153547/500000)⟩⟩, ⟨.polynomial 97, [39, 46], ⟨126, true, (31051/125000)⟩⟩, ⟨.polynomial 108, [1, 36], ⟨149, true, (141203/1000000)⟩⟩, ⟨.polynomial 53, [11], ⟨13, true, (194593/500000)⟩⟩]
def state30 : List Endpoint := [⟨13, true, (194593/500000)⟩, ⟨149, true, (141203/1000000)⟩, ⟨126, true, (31051/125000)⟩, ⟨169, true, (153547/500000)⟩, ⟨146, true, (372683/1000000)⟩, ⟨135, true, (579233/1000000)⟩, ⟨349, true, (81321/200000)⟩, ⟨347, false, (641331/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [61, 66, 81, 42, 86, 15, 79], ⟨236, true, (10513/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [61, 66, 81, 32, 44, 3, 23], ⟨267, true, (163331/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [62, 67, 82, 33, 16, 77, 8], ⟨347, true, (54797/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [63, 68, 83, 34, 87, 8, 36], ⟨357, true, (22537/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [64, 69, 84, 35, 30, 29, 77], ⟨367, true, (115903/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [65, 70, 85, 36, 28, 41, 37], ⟨567, true, (18417/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [66, 71, 86, 37, 25, 9], ⟨679, true, (125831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [66, 11, 9, 84, 66], ⟨126, false, (102703/250000)⟩⟩]
def state31 : List Endpoint := [⟨126, false, (102703/250000)⟩, ⟨679, true, (125831/1000000)⟩, ⟨567, true, (18417/100000)⟩, ⟨367, true, (115903/1000000)⟩, ⟨357, true, (22537/62500)⟩, ⟨347, true, (54797/125000)⟩, ⟨267, true, (163331/1000000)⟩, ⟨236, true, (10513/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [67, 12, 10, 85, 43, 83], ⟨346, true, (121039/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,1, false⟩, [68, 13, 11, 86, 24, 65], ⟨136, false, (329507/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [69, 14, 12, 87, 69], ⟨146, false, (535087/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [70, 15, 13, 88, 20, 12], ⟨469, true, (9977/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [71, 16, 14, 89, 69, 58], ⟨169, false, (6029/12500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [23, 40, 11, 90, 92, 87, 50], ⟨368, true, (127913/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [70, 84, 43, 11, 47, 85, 82], ⟨579, true, (105701/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [22, 42, 10, 6, 101, 55, 56], ⟨26, true, (142623/1000000)⟩⟩]
def state32 : List Endpoint := [⟨26, true, (142623/1000000)⟩, ⟨579, true, (105701/1000000)⟩, ⟨368, true, (127913/1000000)⟩, ⟨169, false, (6029/12500)⟩, ⟨469, true, (9977/50000)⟩, ⟨146, false, (535087/1000000)⟩, ⟨136, false, (329507/1000000)⟩, ⟨346, true, (121039/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [71, 4, 89, 7, 31, 94, 24], ⟨126, true, (138467/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [68, 41, 90, 3, 17, 56, 28], ⟨16, true, (8843/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [7, 85, 45, 88, 58, 103, 2], ⟨27, true, (141487/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [8, 86, 46, 89, 32, 1], ⟨17, true, (140181/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [9, 87, 47, 90, 98, 3], ⟨127, true, (168751/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [10, 88, 48, 91, 96, 46], ⟨137, true, (741/5000)⟩⟩, ⟨.polynomial 58, [6, 104, 99], ⟨24, true, (328623/1000000)⟩⟩, ⟨.polynomial 99, [51, 3, 93], ⟨14, true, (466397/1000000)⟩⟩]
def state33 : List Endpoint := [⟨14, true, (466397/1000000)⟩, ⟨24, true, (328623/1000000)⟩, ⟨137, true, (741/5000)⟩, ⟨127, true, (168751/1000000)⟩, ⟨17, true, (140181/1000000)⟩, ⟨27, true, (141487/1000000)⟩, ⟨16, true, (8843/25000)⟩, ⟨126, true, (138467/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨14, true, (466397/1000000)⟩, ⟨24, true, (328623/1000000)⟩, ⟨137, true, (741/5000)⟩, ⟨127, true, (168751/1000000)⟩, ⟨17, true, (140181/1000000)⟩, ⟨27, true, (141487/1000000)⟩, ⟨16, true, (8843/25000)⟩, ⟨126, true, (138467/500000)⟩, ⟨26, true, (142623/1000000)⟩, ⟨579, true, (105701/1000000)⟩, ⟨368, true, (127913/1000000)⟩, ⟨169, false, (6029/12500)⟩, ⟨469, true, (9977/50000)⟩, ⟨136, false, (329507/1000000)⟩, ⟨126, false, (102703/250000)⟩, ⟨679, true, (125831/1000000)⟩, ⟨567, true, (18417/100000)⟩, ⟨367, true, (115903/1000000)⟩, ⟨357, true, (22537/62500)⟩, ⟨347, true, (54797/125000)⟩, ⟨236, true, (10513/100000)⟩, ⟨13, true, (194593/500000)⟩, ⟨146, true, (372683/1000000)⟩, ⟨123, true, (191217/1000000)⟩, ⟨379, true, (211569/1000000)⟩, ⟨279, true, (140949/1000000)⟩, ⟨69, true, (139659/500000)⟩, ⟨57, true, (5299/31250)⟩, ⟨269, true, (146393/1000000)⟩, ⟨136, true, (15869/100000)⟩, ⟨456, true, (6733/62500)⟩, ⟨457, true, (14607/125000)⟩, ⟨12, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 23, 24, 28, 39, 41, 42, 43, 45, 46, 49, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 59, [27, 4, 52], ⟨15, true, (402749/1000000)⟩⟩, ⟨.polynomial 60, [7, 64, 50], ⟨18, true, (13493/25000)⟩⟩, ⟨.polynomial 0, [6, 64, 50], ⟨19, true, (326181/1000000)⟩⟩, ⟨.polynomial 62, [63, 10, 25], ⟨124, true, (742617/1000000)⟩⟩, ⟨.polynomial 62, [46, 64, 11], ⟨146, false, (506561/1000000)⟩⟩, ⟨.polynomial 100, [47, 8, 58], ⟨247, false, (76843/125000)⟩⟩, ⟨.polynomial 63, [66, 34, 18], ⟨249, true, (438933/1000000)⟩⟩, ⟨.polynomial 64, [10, 32, 55], ⟨129, true, (4027/10000)⟩⟩]
def state34 : List Endpoint := [⟨129, true, (4027/10000)⟩, ⟨249, true, (438933/1000000)⟩, ⟨247, false, (76843/125000)⟩, ⟨146, false, (506561/1000000)⟩, ⟨124, true, (742617/1000000)⟩, ⟨19, true, (326181/1000000)⟩, ⟨18, true, (13493/25000)⟩, ⟨15, true, (402749/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 101, [26, 10, 60], ⟨135, true, (9403/15625)⟩⟩, ⟨.polynomial 66, [11, 33, 57], ⟨139, true, (452769/1000000)⟩⟩, ⟨.polynomial 67, [27, 20, 57], ⟨378, true, (21051/62500)⟩⟩, ⟨.polynomial 68, [6, 64, 61], ⟨467, false, (320561/1000000)⟩⟩, ⟨.polynomial 70, [64, 28, 62], ⟨156, true, (37017/100000)⟩⟩, ⟨.polynomial 72, [63, 61, 28], ⟨169, true, (311831/1000000)⟩⟩, ⟨.polynomial 5, [15, 6, 81, 7, 56], ⟨29, true, (49389/250000)⟩⟩, ⟨.polynomial 6, [38, 72, 76, 73, 51], ⟨234, true, (119311/1000000)⟩⟩]
def state35 : List Endpoint := [⟨234, true, (119311/1000000)⟩, ⟨29, true, (49389/250000)⟩, ⟨169, true, (311831/1000000)⟩, ⟨156, true, (37017/100000)⟩, ⟨467, false, (320561/1000000)⟩, ⟨378, true, (21051/62500)⟩, ⟨139, true, (452769/1000000)⟩, ⟨135, true, (9403/15625)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 75, [39, 72, 36, 6, 29], ⟨239, true, (99213/500000)⟩⟩, ⟨.polynomial 77, [82, 68, 16, 71, 50], ⟨59, true, (87593/500000)⟩⟩, ⟨.polynomial 9, [77, 69, 9, 72, 51], ⟨359, true, (220433/1000000)⟩⟩, ⟨.polynomial 78, [49, 70, 73, 6, 52], ⟨569, true, (145243/1000000)⟩⟩, ⟨.polynomial 102, [20, 70, 26, 73, 15], ⟨17, true, (75283/500000)⟩⟩, ⟨.polynomial 10, [17, 72, 13, 76, 62], ⟨149, true, (7077/50000)⟩⟩, ⟨.polynomial 80, [18, 72, 29, 75, 17], ⟨127, true, (9359/50000)⟩⟩, ⟨.polynomial 109, [43, 45, 83, 52, 37], ⟨346, true, (4103/31250)⟩⟩]
def state36 : List Endpoint := [⟨346, true, (4103/31250)⟩, ⟨127, true, (9359/50000)⟩, ⟨149, true, (7077/50000)⟩, ⟨17, true, (75283/500000)⟩, ⟨569, true, (145243/1000000)⟩, ⟨359, true, (220433/1000000)⟩, ⟨59, true, (87593/500000)⟩, ⟨239, true, (99213/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 110, [44, 10, 31, 80, 37], ⟨269, true, (44413/250000)⟩⟩, ⟨.polynomial 111, [85, 11, 0, 47, 39], ⟨469, true, (57939/250000)⟩⟩, ⟨.polynomial 112, [2, 76, 43, 48, 14], ⟨136, true, (172839/1000000)⟩⟩, ⟨.polynomial 113, [37, 13, 83, 76, 40], ⟨689, true, (147299/1000000)⟩⟩, ⟨.polynomial 114, [47, 78, 45, 81, 16], ⟨137, true, (32161/200000)⟩⟩, ⟨.polynomial 15, [14, 7, 26, 22, 69], ⟨49, true, (148661/500000)⟩⟩, ⟨.polynomial 17, [26, 92, 8, 35, 23, 9, 70], ⟨47, true, (269601/1000000)⟩⟩, ⟨.polynomial 18, [53, 93, 81, 1, 84, 57, 74], ⟨467, true, (40741/200000)⟩⟩]
def state37 : List Endpoint := [⟨467, true, (40741/200000)⟩, ⟨47, true, (269601/1000000)⟩, ⟨49, true, (148661/500000)⟩, ⟨137, true, (32161/200000)⟩, ⟨689, true, (147299/1000000)⟩, ⟨136, true, (172839/1000000)⟩, ⟨469, true, (57939/250000)⟩, ⟨269, true, (44413/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 84, [53, 92, 5, 33, 38, 16, 74], ⟨36, true, (77123/500000)⟩⟩, ⟨.polynomial 104, [83, 17, 50, 29, 4, 93, 27], ⟨136, true, (45597/250000)⟩⟩, ⟨.polynomial 23, [99, 0, 64, 55, 98, 25, 73], ⟨56, true, (5913/40000)⟩⟩, ⟨.polynomial 86, [55, 13, 91, 31, 18, 57, 74], ⟨269, true, (90071/500000)⟩⟩, ⟨.polynomial 87, [87, 55, 26, 67, 17, 89, 73], ⟨479, true, (65133/500000)⟩⟩, ⟨.polynomial 88, [46, 43, 99, 24, 19, 87, 48], ⟨57, true, (11417/62500)⟩⟩, ⟨.polynomial 29, [104, 24, 37, 94, 59, 18, 75], ⟨69, true, (59539/200000)⟩⟩, ⟨.polynomial 31, [40, 87, 35, 101, 106, 2, 85], ⟨279, true, (29679/200000)⟩⟩]
def state38 : List Endpoint := [⟨279, true, (29679/200000)⟩, ⟨69, true, (59539/200000)⟩, ⟨57, true, (11417/62500)⟩, ⟨479, true, (65133/500000)⟩, ⟨269, true, (90071/500000)⟩, ⟨56, true, (5913/40000)⟩, ⟨136, true, (45597/250000)⟩, ⟨36, true, (77123/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨279, true, (29679/200000)⟩, ⟨69, true, (59539/200000)⟩, ⟨57, true, (11417/62500)⟩, ⟨269, true, (90071/500000)⟩, ⟨56, true, (5913/40000)⟩, ⟨136, true, (45597/250000)⟩, ⟨36, true, (77123/500000)⟩, ⟨467, true, (40741/200000)⟩, ⟨47, true, (269601/1000000)⟩, ⟨137, true, (32161/200000)⟩, ⟨689, true, (147299/1000000)⟩, ⟨469, true, (57939/250000)⟩, ⟨346, true, (4103/31250)⟩, ⟨127, true, (9359/50000)⟩, ⟨17, true, (75283/500000)⟩, ⟨569, true, (145243/1000000)⟩, ⟨359, true, (220433/1000000)⟩, ⟨156, true, (37017/100000)⟩, ⟨378, true, (21051/62500)⟩, ⟨135, true, (9403/15625)⟩, ⟨146, false, (506561/1000000)⟩, ⟨124, true, (742617/1000000)⟩, ⟨18, true, (13493/25000)⟩, ⟨14, true, (466397/1000000)⟩, ⟨24, true, (328623/1000000)⟩, ⟨27, true, (141487/1000000)⟩, ⟨16, true, (8843/25000)⟩, ⟨126, true, (138467/500000)⟩, ⟨26, true, (142623/1000000)⟩, ⟨579, true, (105701/1000000)⟩, ⟨357, true, (22537/62500)⟩, ⟨13, true, (194593/500000)⟩, ⟨457, true, (14607/125000)⟩, ⟨12, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 17, 19, 20, 21, 27, 29, 31, 35, 36, 38, 40, 41, 45, 46, 47, 48, 49, 58, 61, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 32, [64, 46, 19, 60, 31, 29, 44], ⟨379, true, (222569/1000000)⟩⟩, ⟨.polynomial 105, [18, 61, 27, 30, 5, 47, 45], ⟨679, true, (129641/1000000)⟩⟩, ⟨.polynomial 92, [68, 35, 33], ⟨123, true, (116593/500000)⟩⟩, ⟨.polynomial 115, [36, 26, 44], ⟨24, false, (329549/500000)⟩⟩, ⟨.polynomial 106, [10, 66, 16], ⟨34, true, (189271/500000)⟩⟩, ⟨.polynomial 34, [13, 19, 56], ⟨14, true, (513167/1000000)⟩⟩, ⟨.polynomial 35, [8, 20, 56], ⟨15, true, (213119/500000)⟩⟩, ⟨.polynomial 94, [21, 67, 53], ⟨19, true, (168283/500000)⟩⟩]
def state39 : List Endpoint := [⟨19, true, (168283/500000)⟩, ⟨15, true, (213119/500000)⟩, ⟨14, true, (513167/1000000)⟩, ⟨34, true, (189271/500000)⟩, ⟨24, false, (329549/500000)⟩, ⟨123, true, (116593/500000)⟩, ⟨679, true, (129641/1000000)⟩, ⟨379, true, (222569/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 38, [49, 21, 59], ⟨247, false, (119263/200000)⟩⟩, ⟨.polynomial 39, [67, 12, 20], ⟨249, true, (252449/500000)⟩⟩, ⟨.polynomial 40, [23, 10, 56], ⟨129, true, (17143/40000)⟩⟩, ⟨.polynomial 41, [50, 20, 62], ⟨347, false, (62269/100000)⟩⟩, ⟨.polynomial 42, [24, 66, 23], ⟨349, true, (114013/250000)⟩⟩, ⟨.polynomial 107, [43, 22, 63], ⟨135, true, (614397/1000000)⟩⟩, ⟨.polynomial 45, [65, 21, 62], ⟨146, true, (77941/200000)⟩⟩, ⟨.polynomial 45, [35, 22, 63], ⟨147, false, (3279/15625)⟩⟩]
def state40 : List Endpoint := [⟨147, false, (3279/15625)⟩, ⟨146, true, (77941/200000)⟩, ⟨135, true, (614397/1000000)⟩, ⟨349, true, (114013/250000)⟩, ⟨347, false, (62269/100000)⟩, ⟨129, true, (17143/40000)⟩, ⟨249, true, (252449/500000)⟩, ⟨247, false, (119263/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 96, [64, 62, 14], ⟨169, true, (315641/1000000)⟩⟩, ⟨.polynomial 108, [0, 37], ⟨149, true, (9959/62500)⟩⟩, ⟨.polynomial 53, [11], ⟨13, true, (213119/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [62, 66, 80, 45, 85, 16, 78], ⟨236, true, (55157/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [62, 66, 80, 34, 48, 47, 23], ⟨267, true, (184477/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [63, 67, 81, 35, 16, 77, 8], ⟨347, true, (473159/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [64, 68, 82, 36, 86, 8, 38], ⟨357, true, (372549/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [65, 69, 83, 37, 29, 28, 77], ⟨367, true, (62661/500000)⟩⟩]
def state41 : List Endpoint := [⟨367, true, (62661/500000)⟩, ⟨357, true, (372549/1000000)⟩, ⟨347, true, (473159/1000000)⟩, ⟨267, true, (184477/1000000)⟩, ⟨236, true, (55157/500000)⟩, ⟨13, true, (213119/500000)⟩, ⟨149, true, (9959/62500)⟩, ⟨169, true, (315641/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [66, 70, 84, 38, 86, 9, 35], ⟨467, true, (20487/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [67, 71, 85, 39, 29, 42, 40], ⟨567, true, (194061/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [68, 72, 86, 40, 27, 9], ⟨679, true, (131609/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,1, false⟩, [68, 12, 54, 85, 60, 72], ⟨16, false, (449011/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [69, 13, 55, 86, 69], ⟨126, false, (39379/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,1, false⟩, [70, 14, 56, 87, 26, 68], ⟨136, false, (290111/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [71, 15, 57, 88, 20, 12], ⟨469, true, (241393/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,4, false⟩, [22, 6, 10, 89, 27, 39], ⟨46, false, (310361/1000000)⟩⟩]
def state42 : List Endpoint := [⟨46, false, (310361/1000000)⟩, ⟨469, true, (241393/1000000)⟩, ⟨136, false, (290111/1000000)⟩, ⟨126, false, (39379/100000)⟩, ⟨16, false, (449011/1000000)⟩, ⟨679, true, (131609/1000000)⟩, ⟨567, true, (194061/1000000)⟩, ⟨467, true, (20487/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [23, 7, 11, 90, 91, 87, 50], ⟨368, true, (5241/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [24, 8, 12, 91, 74, 17], ⟨146, false, (501373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [73, 85, 43, 12, 50, 86, 83], ⟨579, true, (106521/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [23, 10, 11, 47, 101, 59, 60], ⟨26, true, (37661/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,4, true⟩, [24, 11, 12, 48, 24], ⟨346, false, (146249/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [75, 6, 91, 49, 34, 58, 26], ⟨126, true, (321641/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [73, 48, 92, 5, 19, 60, 30], ⟨16, true, (38309/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [5, 87, 14, 90, 63, 104, 3], ⟨27, true, (73699/500000)⟩⟩]
def state43 : List Endpoint := [⟨27, true, (73699/500000)⟩, ⟨16, true, (38309/100000)⟩, ⟨126, true, (321641/1000000)⟩, ⟨346, false, (146249/500000)⟩, ⟨26, true, (37661/250000)⟩, ⟨579, true, (106521/1000000)⟩, ⟨146, false, (501373/1000000)⟩, ⟨368, true, (5241/40000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨27, true, (73699/500000)⟩, ⟨16, true, (38309/100000)⟩, ⟨126, true, (321641/1000000)⟩, ⟨346, false, (146249/500000)⟩, ⟨26, true, (37661/250000)⟩, ⟨579, true, (106521/1000000)⟩, ⟨146, false, (501373/1000000)⟩, ⟨46, false, (310361/1000000)⟩, ⟨469, true, (241393/1000000)⟩, ⟨136, false, (290111/1000000)⟩, ⟨126, false, (39379/100000)⟩, ⟨16, false, (449011/1000000)⟩, ⟨679, true, (131609/1000000)⟩, ⟨567, true, (194061/1000000)⟩, ⟨467, true, (20487/100000)⟩, ⟨367, true, (62661/500000)⟩, ⟨357, true, (372549/1000000)⟩, ⟨347, true, (473159/1000000)⟩, ⟨236, true, (55157/500000)⟩, ⟨13, true, (213119/500000)⟩, ⟨149, true, (9959/62500)⟩, ⟨146, true, (77941/200000)⟩, ⟨349, true, (114013/250000)⟩, ⟨14, true, (513167/1000000)⟩, ⟨34, true, (189271/500000)⟩, ⟨123, true, (116593/500000)⟩, ⟨379, true, (222569/1000000)⟩, ⟨269, true, (90071/500000)⟩, ⟨56, true, (5913/40000)⟩, ⟨136, true, (45597/250000)⟩, ⟨47, true, (269601/1000000)⟩, ⟨346, true, (4103/31250)⟩, ⟨457, true, (14607/125000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 27, 34, 35, 37, 39, 43, 44, 45, 48, 52, 72, 74, 76, 77, 79, 80, 81, 82, 84, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,5, true⟩, [6, 42, 14, 45, 56, 40, 28], ⟨57, false, (44439/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [7, 43, 15, 46, 24, 2], ⟨17, true, (166247/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,6, true⟩, [8, 44, 16, 47, 9, 13], ⟨67, false, (170003/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [9, 45, 17, 48, 55, 13], ⟨267, false, (230451/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [10, 46, 18, 49, 40, 7], ⟨347, false, (605587/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [11, 47, 19, 50, 55, 34], ⟨137, true, (162561/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,6, true⟩, [12, 48, 20, 51, 37, 15], ⟨367, false, (39533/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,9, true⟩, [13, 49, 21, 52, 29, 41, 55], ⟨379, false, (332179/1000000)⟩⟩]
def state44 : List Endpoint := [⟨379, false, (332179/1000000)⟩, ⟨367, false, (39533/250000)⟩, ⟨137, true, (162561/1000000)⟩, ⟨347, false, (605587/1000000)⟩, ⟨267, false, (230451/1000000)⟩, ⟨67, false, (170003/500000)⟩, ⟨17, true, (166247/1000000)⟩, ⟨57, false, (44439/125000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 58, [12, 63, 60], ⟨24, true, (84161/250000)⟩⟩, ⟨.polynomial 99, [39, 7, 54], ⟨14, true, (33053/62500)⟩⟩, ⟨.polynomial 62, [62, 12, 31], ⟨124, true, (402173/500000)⟩⟩, ⟨.polynomial 62, [49, 63, 13], ⟨146, false, (230927/500000)⟩⟩, ⟨.polynomial 63, [64, 39, 20], ⟨249, true, (102907/200000)⟩⟩, ⟨.polynomial 1, [30, 7, 58], ⟨134, true, (9109/12500)⟩⟩, ⟨.polynomial 116, [45, 62, 22], ⟨349, true, (465689/1000000)⟩⟩, ⟨.polynomial 101, [31, 9, 59], ⟨135, true, (62811/100000)⟩⟩]
def state45 : List Endpoint := [⟨135, true, (62811/100000)⟩, ⟨349, true, (465689/1000000)⟩, ⟨134, true, (9109/12500)⟩, ⟨249, true, (102907/200000)⟩, ⟨146, false, (230927/500000)⟩, ⟨124, true, (402173/500000)⟩, ⟨14, true, (33053/62500)⟩, ⟨24, true, (84161/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 66, [10, 42, 57], ⟨139, true, (47813/100000)⟩⟩, ⟨.polynomial 68, [62, 31, 59], ⟨146, true, (39087/100000)⟩⟩, ⟨.polynomial 68, [6, 63, 60], ⟨467, false, (137927/500000)⟩⟩, ⟨.polynomial 72, [61, 60, 31], ⟨169, true, (317609/1000000)⟩⟩, ⟨.polynomial 117, [44, 3, 39, 5, 56], ⟨39, true, (432959/1000000)⟩⟩, ⟨.polynomial 6, [46, 70, 74, 7, 56], ⟨234, true, (8103/62500)⟩⟩, ⟨.polynomial 118, [8, 37, 53, 16, 17], ⟨136, true, (2907/15625)⟩⟩, ⟨.polynomial 9, [74, 66, 7, 69, 56], ⟨359, true, (14277/62500)⟩⟩]
def state46 : List Endpoint := [⟨359, true, (14277/62500)⟩, ⟨136, true, (2907/15625)⟩, ⟨234, true, (8103/62500)⟩, ⟨39, true, (432959/1000000)⟩, ⟨169, true, (317609/1000000)⟩, ⟨467, false, (137927/500000)⟩, ⟨146, true, (39087/100000)⟩, ⟨139, true, (47813/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨359, true, (14277/62500)⟩, ⟨136, true, (2907/15625)⟩, ⟨234, true, (8103/62500)⟩, ⟨39, true, (432959/1000000)⟩, ⟨169, true, (317609/1000000)⟩, ⟨467, false, (137927/500000)⟩, ⟨146, true, (39087/100000)⟩, ⟨135, true, (62811/100000)⟩, ⟨249, true, (102907/200000)⟩, ⟨146, false, (230927/500000)⟩, ⟨124, true, (402173/500000)⟩, ⟨14, true, (33053/62500)⟩, ⟨24, true, (84161/250000)⟩, ⟨379, false, (332179/1000000)⟩, ⟨367, false, (39533/250000)⟩, ⟨267, false, (230451/1000000)⟩, ⟨67, false, (170003/500000)⟩, ⟨57, false, (44439/125000)⟩, ⟨27, true, (73699/500000)⟩, ⟨16, true, (38309/100000)⟩, ⟨126, true, (321641/1000000)⟩, ⟨26, true, (37661/250000)⟩, ⟨579, true, (106521/1000000)⟩, ⟨136, false, (290111/1000000)⟩, ⟨126, false, (39379/100000)⟩, ⟨16, false, (449011/1000000)⟩, ⟨567, true, (194061/1000000)⟩, ⟨367, true, (62661/500000)⟩, ⟨347, true, (473159/1000000)⟩, ⟨236, true, (55157/500000)⟩, ⟨13, true, (213119/500000)⟩, ⟨149, true, (9959/62500)⟩, ⟨457, true, (14607/125000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 24, 25, 26, 28, 29, 33, 34, 35, 37, 39, 41, 42, 43, 44, 56, 58, 61, 62, 63, 66, 67, 69, 70, 71, 72, 76, 78] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 102, [11, 37, 19, 39, 9], ⟨17, true, (183629/1000000)⟩⟩, ⟨.polynomial 119, [40, 5, 32, 38, 10], ⟨179, true, (2401/25000)⟩⟩, ⟨.polynomial 120, [23, 3, 21, 31, 26], ⟨36, true, (178489/1000000)⟩⟩, ⟨.polynomial 121, [0, 40, 22, 30, 19], ⟨136, true, (190023/1000000)⟩⟩, ⟨.polynomial 122, [1, 8, 23, 46, 27], ⟨69, true, (79553/250000)⟩⟩, ⟨.polynomial 109, [34, 11, 48, 1, 29], ⟨346, true, (154373/1000000)⟩⟩, ⟨.polynomial 110, [35, 10, 26, 48, 29], ⟨269, true, (223877/1000000)⟩⟩, ⟨.polynomial 112, [1, 44, 34, 13, 12], ⟨136, true, (114809/500000)⟩⟩]
def state47 : List Endpoint := [⟨136, true, (114809/500000)⟩, ⟨269, true, (223877/1000000)⟩, ⟨346, true, (154373/1000000)⟩, ⟨69, true, (79553/250000)⟩, ⟨136, true, (190023/1000000)⟩, ⟨36, true, (178489/1000000)⟩, ⟨179, true, (2401/25000)⟩, ⟨17, true, (183629/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 114, [36, 45, 35, 47, 13], ⟨137, true, (25221/125000)⟩⟩, ⟨.polynomial 123, [41, 46, 48, 35, 14], ⟨157, true, (5241/50000)⟩⟩, ⟨.polynomial 124, [13, 32, 54, 10, 23], ⟨59, true, (25349/125000)⟩⟩, ⟨.polynomial 17, [21, 55, 42, 29, 19, 10, 45], ⟨47, true, (334921/1000000)⟩⟩, ⟨.polynomial 125, [53, 56, 50, 0, 52, 11, 29], ⟨149, true, (83979/500000)⟩⟩, ⟨.polynomial 18, [18, 49, 19, 57, 52, 8, 50], ⟨49, false, (144119/250000)⟩⟩, ⟨.polynomial 84, [44, 57, 6, 26, 33, 16, 49], ⟨36, true, (95041/500000)⟩⟩, ⟨.polynomial 126, [14, 8, 13, 36, 59, 35, 30], ⟨19, true, (370971/1000000)⟩⟩]
def state48 : List Endpoint := [⟨19, true, (370971/1000000)⟩, ⟨36, true, (95041/500000)⟩, ⟨49, false, (144119/250000)⟩, ⟨149, true, (83979/500000)⟩, ⟨47, true, (334921/1000000)⟩, ⟨59, true, (25349/125000)⟩, ⟨157, true, (5241/50000)⟩, ⟨137, true, (25221/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨19, true, (370971/1000000)⟩, ⟨36, true, (95041/500000)⟩, ⟨49, false, (144119/250000)⟩, ⟨149, true, (83979/500000)⟩, ⟨47, true, (334921/1000000)⟩, ⟨59, true, (25349/125000)⟩, ⟨157, true, (5241/50000)⟩, ⟨137, true, (25221/125000)⟩, ⟨269, true, (223877/1000000)⟩, ⟨346, true, (154373/1000000)⟩, ⟨179, true, (2401/25000)⟩, ⟨17, true, (183629/1000000)⟩, ⟨135, true, (62811/100000)⟩, ⟨14, true, (33053/62500)⟩, ⟨367, false, (39533/250000)⟩, ⟨126, true, (321641/1000000)⟩, ⟨26, true, (37661/250000)⟩, ⟨579, true, (106521/1000000)⟩, ⟨126, false, (39379/100000)⟩, ⟨16, false, (449011/1000000)⟩, ⟨13, true, (213119/500000)⟩, ⟨139, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 14, 15, 23, 27, 30, 36, 37, 38, 40, 41, 46, 49, 52, 55, 58, 59, 60] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 126, [11, 8, 10, 16, 26, 15, 22], ⟨267, true, (197253/1000000)⟩⟩, ⟨.polynomial 127, [24, 9, 11, 26, 4, 0, 19], ⟨479, true, (31937/200000)⟩⟩, ⟨.polynomial 24, [19, 22, 28, 14, 7, 9, 23], ⟨57, true, (1311/6250)⟩⟩, ⟨.polynomial 128, [16, 27, 6, 4, 3, 12, 5], ⟨136, true, (120019/500000)⟩⟩, ⟨.polynomial 129, [6, 18, 8, 28, 30, 13, 2], ⟨36, false, (285907/1000000)⟩⟩, ⟨.polynomial 130, [0, 24, 1], ⟨13, false, (3093/6250)⟩⟩, ⟨.polynomial 35, [3, 17, 12], ⟨15, true, (498209/1000000)⟩⟩, ⟨.polynomial 53, [0], ⟨13, true, (498209/1000000)⟩⟩]
def state49 : List Endpoint := [⟨13, true, (498209/1000000)⟩, ⟨15, true, (498209/1000000)⟩, ⟨13, false, (3093/6250)⟩, ⟨36, false, (285907/1000000)⟩, ⟨136, true, (120019/500000)⟩, ⟨57, true, (1311/6250)⟩, ⟨479, true, (31937/200000)⟩, ⟨267, true, (197253/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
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
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  exact false_of_endpoints (index := areaIndex (0,3,1))
    (l := 0) (u := 2) (low := (498209/1000000)) (high := (3093/6250))
    hstate49 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRppmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmmp
