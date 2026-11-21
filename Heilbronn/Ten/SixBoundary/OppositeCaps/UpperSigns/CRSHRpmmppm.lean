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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRpmmpp

/-! The scalar contradiction of the CR/SH route Rpmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmppm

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

def facts : List SFact := [Bracket.fact (9,2,6) true, Bracket.fact (8,1,6) true, Bracket.fact (3,9,6) false, Bracket.fact (5,6,8) true, Bracket.fact (7,8,1) false, Bracket.fact (4,6,9) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (4,7,9) false, Bracket.fact (3,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (0,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, base_holds p hc⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-7796199909/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-45387969767/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-8990153739/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((67118174823/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-25918589127/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-50285871933/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-47317167889/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-138616581/4000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-5763732111/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((30349/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1430241233/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb19 := (Bracket.fact (4,6,9) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (2,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb11
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 3, .central true, .hull 2, false, false⟩, ⟨6, .hull 4, .central true, .hull 2, false, false⟩, ⟨6, .hull 6, .central true, .hull 2, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩]) ht11 (by rfl)
  let tb21 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,8,1) false) :: tb19
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht19 (by rfl)
  have hf21 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb22 := (Bracket.fact (3,9,6) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb23 := (Bracket.fact (8,1,6) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    change 0 < sarea (W 9) (W 2) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 2 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,2,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,2,6) false) :: tb23
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,2,6) false hp,ht23⟩
    have hl := p.domain.triangle_checked (t := (2,1,9)) (sg := false) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 1 9 false
          [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((1536345570783/2750000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb24 := (Bracket.fact (9,2,6) true) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  exact ht24

def seeds : List Endpoint := [⟨169, false, (165203709273/343750000000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨145, false, (21660853103/40000000000)⟩, ⟨389, false, (20609044893/31250000000)⟩, ⟨139, false, (1848850639837/2750000000000)⟩, ⟨138, false, (131650773651/200000000000)⟩, ⟨358, false, (92737/200000)⟩, ⟨135, false, (829143/1000000)⟩, ⟨349, false, (185026548691/250000000000)⟩, ⟨345, false, (92737/200000)⟩, ⟨129, false, (1536345570783/2750000000000)⟩, ⟨19, false, (4660891767/11000000000)⟩, ⟨18, false, (147231/200000)⟩, ⟨15, false, (122075553033/200000000000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨47, false, (68280210777/100000000000)⟩, ⟨14, false, (147231/200000)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (74293508937/125000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (155175839647/500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨135, true, (107263/200000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (18339146897/40000000000)⟩, ⟨345, true, (170857/1000000)⟩, ⟨124, true, (5321545777/10000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (94007277129/250000000000)⟩, ⟨39, true, (276670355109/1000000000000)⟩, ⟨37, true, (45387969767/250000000000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (165203709273/343750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((165203709273/343750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (1083670897/2200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((1083670897/2200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (21660853103/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((21660853103/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (20609044893/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((20609044893/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (1848850639837/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((1848850639837/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (131650773651/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((131650773651/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (92737/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((92737/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (829143/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((829143/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (185026548691/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((185026548691/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (92737/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((92737/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (1536345570783/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((1536345570783/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (4660891767/11000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((4660891767/11000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (147231/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((147231/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (122075553033/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((122075553033/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (83121609691/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((83121609691/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,7) true (68280210777/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 4 7 true
              [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8])] ((68280210777/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (147231/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((147231/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,5) true (74293508937/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((74293508937/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (155175839647/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-155175839647/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (107263/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-107263/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (18339146897/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-18339146897/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (170857/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-170857/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (5321545777/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-5321545777/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (94007277129/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-94007277129/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (276670355109/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-276670355109/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (45387969767/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-45387969767/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (107263/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-107263/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (11573794201/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-11573794201/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,9) 7
def clause : Clause := [[(1,[19]), (-1,[17]), (-1,[179]), (-1,[79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (-1,[35, 46]), (1,[36, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,3,1,6⟩
def clause : Clause := [[(-1,[34, 146]), (1,[14, 346]), (-1,[46, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,4,7,9⟩
def clause : Clause := [[(-1,[45, 579]), (-1,[57, 459]), (1,[59, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,4,1,9⟩
def clause : Clause := [[(-1,[47, 179]), (1,[17, 479]), (-1,[79, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,3,1,6⟩
def clause : Clause := [[(-1,[39, 169]), (-1,[19, 369]), (1,[69, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,1,6,7⟩
def clause : Clause := [[(1,[19, 679]), (-1,[69, 179]), (-1,[79, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,3,4,5,7⟩
def clause : Clause := [[(-1,[349, 579]), (1,[359, 479]), (-1,[379, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(1,[136, 49]), (-1,[169, 34]), (-1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 3 6 7 8
def clause : Clause := [[(-1,[367, 48]), (-1,[678, 34]), (-1,[378, 46]), (1,[368, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 5 1 6 8
def clause : Clause := [[(-1,[156, 48]), (-1,[168, 45]), (1,[568, 14]), (-1,[158, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 9 5 1 6 7
def clause : Clause := [[(-1,[156, 79]), (-1,[167, 59]), (1,[567, 19]), (-1,[157, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 5 0 1 7 9
def clause : Clause := [[(-1,[17, 459]), (-1,[179, 45]), (-1,[79, 145]), (1,[19, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(1,[57, 149]), (-1,[579, 14]), (-1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 9 3 1 6 8
def clause : Clause := [[(-1,[136, 489]), (-1,[168, 349]), (-1,[368, 149]), (1,[138, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [[(-1,[345, 168]), (-1,[458, 136]), (1,[358, 146]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 9 0 4 5 1
def clause : Clause := [[(-1,[45, 179]), (-1,[145, 79]), (1,[15, 479]), (-1,[14, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,1,7,9)
def clause : Clause := [[(-1,[17]), (-1,[79]), (1,[19]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (8,3,2,0,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (1,0,2,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (1,6,8,4,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (9,4,8,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨0,3,4,1,6⟩
def clause : Clause := [[(-1,[34, 16]), (-1,[13, 46]), (1,[36, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,0,4,7,9⟩
def clause : Clause := [[(-1,[14, 179]), (1,[17, 149]), (-1,[19, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨9,0,4,5,7⟩
def clause : Clause := [[(-1,[49, 579]), (1,[59, 479]), (-1,[79, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 9 4 5 1 7
def clause : Clause := [[(-1,[145, 79]), (-1,[157, 49]), (-1,[147, 59]), (1,[457, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 3 5 0 1 7 9
def clause : Clause := [[(-1,[17, 359]), (-1,[179, 35]), (-1,[79, 135]), (1,[19, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 6 0 1 7 9
def clause : Clause := [[(-1,[17, 369]), (-1,[179, 36]), (-1,[79, 136]), (1,[19, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [[(-1,[46, 378]), (-1,[468, 37]), (1,[68, 347]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 4 9 0 1 6 8
def clause : Clause := [[(-1,[16, 489]), (-1,[168, 49]), (-1,[68, 149]), (1,[18, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 1 8 0 3 4 6
def clause : Clause := [[(-1,[34, 168]), (1,[346, 18]), (-1,[46, 138]), (-1,[36, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (1,[134, 67]), (-1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 6 9 0 3 4 1
def clause : Clause := [[(-1,[34, 169]), (1,[134, 69]), (-1,[14, 369]), (-1,[13, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(1,[47]), (-1,[79]), (-1,[49]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.supportPent (1,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨0,4,1,6,8⟩
def clause : Clause := [[(1,[14, 68]), (-1,[46, 18]), (-1,[48, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨4,0,3,6,8⟩
def clause : Clause := [[(-1,[34, 468]), (-1,[46, 348]), (1,[48, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,6,8,4,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,4,8,6,1) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.1
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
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
    support_pent_clause p.domain hs (1,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C73.terms (by
      have h := p.upper_area.2
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 48, 20], ⟨17, false, (118859/500000)⟩⟩, ⟨.polynomial 1, [3, 34, 29], ⟨457, false, (177761/500000)⟩⟩, ⟨.polynomial 2, [3, 35, 22], ⟨479, false, (153289/500000)⟩⟩, ⟨.polynomial 3, [66, 57, 65, 63, 21], ⟨13, true, (5103/40000)⟩⟩, ⟨.polynomial 4, [65, 57, 64, 60, 21], ⟨36, true, (27821/250000)⟩⟩, ⟨.polynomial 5, [66, 41, 62, 49, 14], ⟨48, true, (33363/250000)⟩⟩, ⟨.polynomial 6, [67, 40, 62, 51, 22], ⟨346, true, (47237/500000)⟩⟩, ⟨.polynomial 7, [52, 43, 51, 44, 16], ⟨148, true, (73957/500000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (73957/500000)⟩, ⟨346, true, (47237/500000)⟩, ⟨48, true, (33363/250000)⟩, ⟨36, true, (27821/250000)⟩, ⟨13, true, (5103/40000)⟩, ⟨479, false, (153289/500000)⟩, ⟨457, false, (177761/500000)⟩, ⟨17, false, (118859/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 32, 60, 43, 6], ⟨59, true, (30673/250000)⟩⟩, ⟨.polynomial 9, [71, 41, 59, 56, 19], ⟨14, true, (312201/1000000)⟩⟩, ⟨.polynomial 10, [55, 38, 52, 43, 12], ⟨137, true, (42711/250000)⟩⟩, ⟨.polynomial 11, [70, 31, 59, 0, 10], ⟨379, true, (17233/125000)⟩⟩, ⟨.polynomial 12, [67, 32, 60, 45, 9], ⟨17, true, (22569/200000)⟩⟩, ⟨.polynomial 13, [71, 34, 63, 52, 17], ⟨69, true, (2397/15625)⟩⟩, ⟨.polynomial 14, [0, 34, 62, 35, 25], ⟨679, true, (94907/1000000)⟩⟩, ⟨.polynomial 15, [58, 39, 3, 50, 12], ⟨359, true, (25291/200000)⟩⟩]
def state1 : List Endpoint := [⟨359, true, (25291/200000)⟩, ⟨679, true, (94907/1000000)⟩, ⟨69, true, (2397/15625)⟩, ⟨17, true, (22569/200000)⟩, ⟨379, true, (17233/125000)⟩, ⟨137, true, (42711/250000)⟩, ⟨14, true, (312201/1000000)⟩, ⟨59, true, (30673/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [37, 77, 55, 6, 57, 72, 30], ⟨136, true, (32653/200000)⟩⟩, ⟨.polynomial 17, [57, 11, 36, 78, 55, 73, 32], ⟨368, true, (95587/1000000)⟩⟩, ⟨.polynomial 18, [47, 12, 40, 75, 45, 74, 34], ⟨568, true, (137289/1000000)⟩⟩, ⟨.polynomial 19, [48, 67, 42, 10, 47, 5, 30], ⟨567, true, (30459/250000)⟩⟩, ⟨.polynomial 20, [42, 78, 69, 61, 71, 59, 23], ⟨16, true, (117703/1000000)⟩⟩, ⟨.polynomial 21, [8, 56, 41, 78, 69, 58, 32], ⟨457, true, (168537/1000000)⟩⟩, ⟨.polynomial 22, [46, 12, 70, 59, 13, 55, 23], ⟨57, true, (2106/15625)⟩⟩, ⟨.polynomial 23, [6, 53, 45, 66, 5, 55, 28], ⟨469, true, (51499/500000)⟩⟩]
def state2 : List Endpoint := [⟨469, true, (51499/500000)⟩, ⟨57, true, (2106/15625)⟩, ⟨457, true, (168537/1000000)⟩, ⟨16, true, (117703/1000000)⟩, ⟨567, true, (30459/250000)⟩, ⟨568, true, (137289/1000000)⟩, ⟨368, true, (95587/1000000)⟩, ⟨136, true, (32653/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [70, 46, 60, 7, 68, 53, 30], ⟨146, true, (30743/250000)⟩⟩, ⟨.polynomial 25, [85, 46, 79, 64, 21, 50, 32], ⟨69, true, (56517/250000)⟩⟩, ⟨.polynomial 26, [86, 46, 68, 74, 22, 50, 39], ⟨379, true, (45717/250000)⟩⟩, ⟨.polynomial 27, [84, 47, 64, 75, 17, 51, 40], ⟨479, true, (147371/1000000)⟩⟩, ⟨.polynomial 28, [84, 7, 3], ⟨14, true, (13347/40000)⟩⟩, ⟨.polynomial 29, [85, 3, 5], ⟨49, true, (211033/500000)⟩⟩, ⟨.polynomial 30, [7, 17, 58], ⟨15, true, (340629/1000000)⟩⟩, ⟨.polynomial 31, [18, 79, 51], ⟨19, true, (59769/200000)⟩⟩]
def state3 : List Endpoint := [⟨19, true, (59769/200000)⟩, ⟨15, true, (340629/1000000)⟩, ⟨49, true, (211033/500000)⟩, ⟨14, true, (13347/40000)⟩, ⟨479, true, (147371/1000000)⟩, ⟨379, true, (45717/250000)⟩, ⟨69, true, (56517/250000)⟩, ⟨146, true, (30743/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨19, true, (59769/200000)⟩, ⟨15, true, (340629/1000000)⟩, ⟨49, true, (211033/500000)⟩, ⟨14, true, (13347/40000)⟩, ⟨479, true, (147371/1000000)⟩, ⟨379, true, (45717/250000)⟩, ⟨69, true, (56517/250000)⟩, ⟨469, true, (51499/500000)⟩, ⟨457, true, (168537/1000000)⟩, ⟨567, true, (30459/250000)⟩, ⟨568, true, (137289/1000000)⟩, ⟨368, true, (95587/1000000)⟩, ⟨136, true, (32653/200000)⟩, ⟨359, true, (25291/200000)⟩, ⟨679, true, (94907/1000000)⟩, ⟨17, true, (22569/200000)⟩, ⟨137, true, (42711/250000)⟩, ⟨59, true, (30673/250000)⟩, ⟨148, true, (73957/500000)⟩, ⟨346, true, (47237/500000)⟩, ⟨48, true, (33363/250000)⟩, ⟨36, true, (27821/250000)⟩, ⟨479, false, (153289/500000)⟩, ⟨17, false, (118859/500000)⟩, ⟨169, false, (165203709273/343750000000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨145, false, (21660853103/40000000000)⟩, ⟨138, false, (131650773651/200000000000)⟩, ⟨349, false, (185026548691/250000000000)⟩, ⟨345, false, (92737/200000)⟩, ⟨19, false, (4660891767/11000000000)⟩, ⟨18, false, (147231/200000)⟩, ⟨15, false, (122075553033/200000000000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨14, false, (147231/200000)⟩, ⟨45, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (107263/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (18339146897/40000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (94007277129/250000000000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 37, 40, 41, 43, 44, 45, 46, 48, 49, 52, 54, 55, 56, 58, 60, 62, 63, 65, 67, 68, 71, 74, 76, 77, 80, 85, 88, 89, 92, 93] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [19, 47, 7], ⟨349, true, (36309/125000)⟩⟩, ⟨.polynomial 33, [13, 12, 38], ⟨138, true, (87963/250000)⟩⟩, ⟨.polynomial 34, [18, 7, 38], ⟨139, true, (55839/125000)⟩⟩, ⟨.polynomial 35, [11, 47, 44], ⟨145, true, (354537/1000000)⟩⟩, ⟨.polynomial 36, [48, 8, 40], ⟨149, true, (333371/1000000)⟩⟩, ⟨.polynomial 37, [46, 14, 43], ⟨156, true, (76959/250000)⟩⟩, ⟨.polynomial 38, [44, 42, 20], ⟨169, true, (280907/1000000)⟩⟩, ⟨.polynomial 39, [5, 38], ⟨38, true, (98657/1000000)⟩⟩]
def state4 : List Endpoint := [⟨38, true, (98657/1000000)⟩, ⟨169, true, (280907/1000000)⟩, ⟨156, true, (76959/250000)⟩, ⟨149, true, (333371/1000000)⟩, ⟨145, true, (354537/1000000)⟩, ⟨139, true, (55839/125000)⟩, ⟨138, true, (87963/250000)⟩, ⟨349, true, (36309/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [8, 32], ⟨16, true, (158451/1000000)⟩⟩, ⟨.polynomial 41, [2, 34], ⟨146, true, (145649/1000000)⟩⟩, ⟨.polynomial 42, [5, 34], ⟨469, true, (176757/1000000)⟩⟩, ⟨.polynomial 43, [12], ⟨13, true, (340629/1000000)⟩⟩, ⟨.polynomial 44, [8], ⟨134, false, (645463/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,4, false⟩, [47, 3, 4, 66, 69, 63], ⟨346, true, (115167/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,8, false⟩, [48, 4, 5, 67, 6, 63, 12], ⟨368, true, (6341/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 5,9, false⟩, [49, 5, 6, 68, 32, 60, 55], ⟨569, true, (49437/500000)⟩⟩]
def state5 : List Endpoint := [⟨569, true, (49437/500000)⟩, ⟨368, true, (6341/50000)⟩, ⟨346, true, (115167/1000000)⟩, ⟨134, false, (645463/1000000)⟩, ⟨13, true, (340629/1000000)⟩, ⟨469, true, (176757/1000000)⟩, ⟨146, true, (145649/1000000)⟩, ⟨16, true, (158451/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [50, 6, 7, 69, 46, 41], ⟨169, false, (208363/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [47, 53, 68, 32, 73, 67, 16], ⟨347, true, (326767/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [48, 54, 69, 33, 73, 66, 31], ⟨357, true, (306371/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [49, 55, 70, 34, 40, 31, 66], ⟨367, true, (22487/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [50, 56, 71, 35, 74, 16, 65], ⟨457, true, (53131/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [51, 57, 72, 36, 41, 39, 63], ⟨478, true, (113931/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,9, false⟩, [52, 58, 73, 37, 24, 17], ⟨479, true, (165807/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [53, 59, 74, 38, 75, 17, 7], ⟨567, true, (141717/1000000)⟩⟩]
def state6 : List Endpoint := [⟨567, true, (141717/1000000)⟩, ⟨479, true, (165807/1000000)⟩, ⟨478, true, (113931/1000000)⟩, ⟨457, true, (53131/250000)⟩, ⟨367, true, (22487/200000)⟩, ⟨357, true, (306371/1000000)⟩, ⟨347, true, (326767/1000000)⟩, ⟨169, false, (208363/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [54, 60, 75, 39, 30, 17], ⟨679, true, (111273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [53, 14, 72, 11, 13, 28, 25], ⟨16, true, (783/2500)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,7, false⟩, [53, 63, 11, 38, 8, 70, 4], ⟨467, true, (65609/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [53, 68, 71, 6, 83, 82, 15], ⟨37, true, (70377/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [54, 69, 72, 7, 63, 62], ⟨47, false, (601803/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [55, 70, 73, 8, 58, 16], ⟨347, false, (251697/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [56, 71, 74, 9, 73, 40, 67], ⟨678, true, (50303/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, true⟩, [56, 67, 8, 75, 81, 28], ⟨137, true, (85451/500000)⟩⟩]
def state7 : List Endpoint := [⟨137, true, (85451/500000)⟩, ⟨678, true, (50303/500000)⟩, ⟨347, false, (251697/500000)⟩, ⟨47, false, (601803/1000000)⟩, ⟨37, true, (70377/200000)⟩, ⟨467, true, (65609/500000)⟩, ⟨16, true, (783/2500)⟩, ⟨679, true, (111273/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨137, true, (85451/500000)⟩, ⟨678, true, (50303/500000)⟩, ⟨347, false, (251697/500000)⟩, ⟨47, false, (601803/1000000)⟩, ⟨37, true, (70377/200000)⟩, ⟨467, true, (65609/500000)⟩, ⟨16, true, (783/2500)⟩, ⟨679, true, (111273/1000000)⟩, ⟨567, true, (141717/1000000)⟩, ⟨479, true, (165807/1000000)⟩, ⟨457, true, (53131/250000)⟩, ⟨367, true, (22487/200000)⟩, ⟨357, true, (306371/1000000)⟩, ⟨169, false, (208363/500000)⟩, ⟨368, true, (6341/50000)⟩, ⟨346, true, (115167/1000000)⟩, ⟨134, false, (645463/1000000)⟩, ⟨13, true, (340629/1000000)⟩, ⟨469, true, (176757/1000000)⟩, ⟨146, true, (145649/1000000)⟩, ⟨19, true, (59769/200000)⟩, ⟨379, true, (45717/250000)⟩, ⟨69, true, (56517/250000)⟩, ⟨136, true, (32653/200000)⟩, ⟨148, true, (73957/500000)⟩, ⟨479, false, (153289/500000)⟩, ⟨17, false, (118859/500000)⟩, ⟨149, false, (1083670897/2200000000)⟩, ⟨145, false, (21660853103/40000000000)⟩, ⟨345, false, (92737/200000)⟩, ⟨19, false, (4660891767/11000000000)⟩, ⟨18, false, (147231/200000)⟩, ⟨15, false, (122075553033/200000000000)⟩, ⟨49, false, (83121609691/100000000000)⟩, ⟨14, false, (147231/200000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (18339146897/40000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (94007277129/250000000000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 32, 37, 38, 44, 50, 54, 55, 57, 58, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 73, 75, 76, 77, 78, 79, 81, 82, 83, 85, 86, 87, 88] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 0,1, true⟩, [13, 7, 35, 37, 6, 20], ⟨17, true, (34147/250000)⟩⟩, ⟨.polynomial 45, [49, 7, 20], ⟨14, true, (551849/1000000)⟩⟩, ⟨.polynomial 46, [50, 24, 20], ⟨49, true, (19833/40000)⟩⟩, ⟨.polynomial 0, [2, 50, 38], ⟨19, true, (80647/250000)⟩⟩, ⟨.polynomial 47, [19, 48, 22], ⟨349, true, (96231/250000)⟩⟩, ⟨.polynomial 48, [17, 5, 44], ⟨135, true, (570273/1000000)⟩⟩, ⟨.polynomial 49, [29, 20, 42], ⟨138, true, (76617/200000)⟩⟩, ⟨.polynomial 50, [7, 28, 42], ⟨139, true, (44677/100000)⟩⟩]
def state8 : List Endpoint := [⟨139, true, (44677/100000)⟩, ⟨138, true, (76617/200000)⟩, ⟨135, true, (570273/1000000)⟩, ⟨349, true, (96231/250000)⟩, ⟨19, true, (80647/250000)⟩, ⟨49, true, (19833/40000)⟩, ⟨14, true, (551849/1000000)⟩, ⟨17, true, (34147/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 51, [19, 22, 9], ⟨378, true, (339861/1000000)⟩⟩, ⟨.polynomial 1, [19, 50, 48], ⟨145, true, (99631/250000)⟩⟩, ⟨.polynomial 2, [51, 19, 45], ⟨149, true, (351807/1000000)⟩⟩, ⟨.polynomial 52, [50, 19, 48], ⟨156, true, (327717/1000000)⟩⟩, ⟨.polynomial 53, [49, 47, 19], ⟨169, true, (297273/1000000)⟩⟩, ⟨.polynomial 54, [64, 19, 30, 61, 47], ⟨36, true, (33227/200000)⟩⟩, ⟨.polynomial 55, [65, 38, 12, 59, 30], ⟨48, true, (145817/1000000)⟩⟩, ⟨.polynomial 7, [61, 58, 60, 5, 44], ⟨148, true, (85943/500000)⟩⟩]
def state9 : List Endpoint := [⟨148, true, (85943/500000)⟩, ⟨48, true, (145817/1000000)⟩, ⟨36, true, (33227/200000)⟩, ⟨169, true, (297273/1000000)⟩, ⟨156, true, (327717/1000000)⟩, ⟨149, true, (351807/1000000)⟩, ⟨145, true, (99631/250000)⟩, ⟨378, true, (339861/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 56, [61, 58, 11, 59, 45], ⟨489, true, (19171/200000)⟩⟩, ⟨.polynomial 57, [15, 52, 13, 58, 44], ⟨17, true, (20637/125000)⟩⟩, ⟨.polynomial 10, [64, 57, 12, 59, 46], ⟨137, true, (44169/250000)⟩⟩, ⟨.polynomial 11, [23, 54, 66, 0, 45], ⟨379, true, (206783/1000000)⟩⟩, ⟨.polynomial 58, [17, 58, 67, 62, 45], ⟨59, true, (178619/1000000)⟩⟩, ⟨.polynomial 15, [16, 59, 1, 63, 46], ⟨359, true, (179493/1000000)⟩⟩, ⟨.polynomial 16, [9, 73, 66, 20, 14, 70, 55], ⟨136, true, (215209/1000000)⟩⟩, ⟨.polynomial 59, [13, 70, 62, 20, 64, 2, 53], ⟨457, true, (235501/1000000)⟩⟩]
def state10 : List Endpoint := [⟨457, true, (235501/1000000)⟩, ⟨136, true, (215209/1000000)⟩, ⟨359, true, (179493/1000000)⟩, ⟨59, true, (178619/1000000)⟩, ⟨379, true, (206783/1000000)⟩, ⟨137, true, (44169/250000)⟩, ⟨17, true, (20637/125000)⟩, ⟨489, true, (19171/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 19, [12, 71, 61, 3, 63, 46, 54], ⟨567, true, (10047/62500)⟩⟩, ⟨.polynomial 60, [7, 3, 60, 75, 72, 19, 55], ⟨357, true, (312817/1000000)⟩⟩, ⟨.polynomial 61, [8, 70, 61, 12, 73, 3, 56], ⟨367, true, (23987/200000)⟩⟩, ⟨.polynomial 62, [75, 18, 67, 31, 12, 0, 29], ⟨68, true, (81269/500000)⟩⟩, ⟨.polynomial 22, [66, 26, 75, 18, 7, 69, 55], ⟨57, true, (53289/250000)⟩⟩, ⟨.polynomial 63, [35, 12, 65, 26, 1, 18, 60], ⟨469, true, (181097/1000000)⟩⟩, ⟨.polynomial 64, [81, 66, 78, 23, 16, 14, 61], ⟨346, true, (6187/50000)⟩⟩, ⟨.polynomial 65, [82, 68, 29, 4, 48, 36, 47], ⟨67, true, (213477/1000000)⟩⟩]
def state11 : List Endpoint := [⟨67, true, (213477/1000000)⟩, ⟨346, true, (6187/50000)⟩, ⟨469, true, (181097/1000000)⟩, ⟨57, true, (53289/250000)⟩, ⟨68, true, (81269/500000)⟩, ⟨367, true, (23987/200000)⟩, ⟨357, true, (312817/1000000)⟩, ⟨567, true, (10047/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨67, true, (213477/1000000)⟩, ⟨346, true, (6187/50000)⟩, ⟨469, true, (181097/1000000)⟩, ⟨57, true, (53289/250000)⟩, ⟨68, true, (81269/500000)⟩, ⟨357, true, (312817/1000000)⟩, ⟨567, true, (10047/62500)⟩, ⟨457, true, (235501/1000000)⟩, ⟨136, true, (215209/1000000)⟩, ⟨137, true, (44169/250000)⟩, ⟨17, true, (20637/125000)⟩, ⟨148, true, (85943/500000)⟩, ⟨48, true, (145817/1000000)⟩, ⟨169, true, (297273/1000000)⟩, ⟨145, true, (99631/250000)⟩, ⟨135, true, (570273/1000000)⟩, ⟨14, true, (551849/1000000)⟩, ⟨347, false, (251697/500000)⟩, ⟨47, false, (601803/1000000)⟩, ⟨467, true, (65609/500000)⟩, ⟨16, true, (783/2500)⟩, ⟨169, false, (208363/500000)⟩, ⟨134, false, (645463/1000000)⟩, ⟨13, true, (340629/1000000)⟩, ⟨146, true, (145649/1000000)⟩, ⟨479, false, (153289/500000)⟩, ⟨145, false, (21660853103/40000000000)⟩, ⟨19, false, (4660891767/11000000000)⟩, ⟨18, false, (147231/200000)⟩, ⟨15, false, (122075553033/200000000000)⟩, ⟨14, false, (147231/200000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (94007277129/250000000000)⟩, ⟨35, true, (107263/200000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 6, 7, 8, 9, 13, 14, 16, 17, 19, 22, 26, 30, 34, 35, 37, 38, 45, 48, 49, 51, 57, 60, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [45, 13, 16, 39, 23, 2, 22], ⟨69, true, (308341/1000000)⟩⟩, ⟨.polynomial 26, [45, 32, 16, 42, 24, 35, 30], ⟨379, true, (27563/125000)⟩⟩, ⟨.polynomial 27, [45, 33, 16, 43, 18, 36, 31], ⟨479, true, (12631/62500)⟩⟩, ⟨.polynomial 67, [45, 3, 22], ⟨47, true, (87539/200000)⟩⟩, ⟨.polynomial 68, [22, 45, 29], ⟨49, false, (815381/1000000)⟩⟩, ⟨.polynomial 30, [8, 15, 40], ⟨15, true, (117813/250000)⟩⟩, ⟨.polynomial 31, [16, 47, 37], ⟨19, true, (43887/125000)⟩⟩, ⟨.polynomial 69, [8, 15, 31], ⟨134, true, (242299/500000)⟩⟩]
def state12 : List Endpoint := [⟨134, true, (242299/500000)⟩, ⟨19, true, (43887/125000)⟩, ⟨15, true, (117813/250000)⟩, ⟨49, false, (815381/1000000)⟩, ⟨47, true, (87539/200000)⟩, ⟨479, true, (12631/62500)⟩, ⟨379, true, (27563/125000)⟩, ⟨69, true, (308341/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 32, [9, 47, 10], ⟨349, true, (397837/1000000)⟩⟩, ⟨.polynomial 70, [26, 7, 34], ⟨349, false, (147367/250000)⟩⟩, ⟨.polynomial 71, [15, 19, 45], ⟨135, true, (582493/1000000)⟩⟩, ⟨.polynomial 35, [18, 48, 46], ⟨145, true, (421501/1000000)⟩⟩, ⟨.polynomial 36, [49, 9, 43], ⟨149, true, (6064/15625)⟩⟩, ⟨.polynomial 37, [48, 19, 46], ⟨156, true, (5418/15625)⟩⟩, ⟨.polynomial 72, [0, 40], ⟨146, true, (102/625)⟩⟩, ⟨.polynomial 42, [2, 36], ⟨469, true, (115001/500000)⟩⟩]
def state13 : List Endpoint := [⟨469, true, (115001/500000)⟩, ⟨146, true, (102/625)⟩, ⟨156, true, (5418/15625)⟩, ⟨149, true, (6064/15625)⟩, ⟨145, true, (421501/1000000)⟩, ⟨135, true, (582493/1000000)⟩, ⟨349, false, (147367/250000)⟩, ⟨349, true, (397837/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 43, [10], ⟨13, true, (117813/250000)⟩⟩, ⟨.polynomial 44, [5], ⟨134, false, (578499/1000000)⟩⟩, ⟨.polynomial 44, [10], ⟨145, false, (257701/500000)⟩⟩, ⟨.polynomial 73, [8], ⟨345, false, (417507/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,3, false⟩, [50, 5, 40, 62, 65, 3], ⟨36, true, (182637/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [16, 5, 20, 63, 66, 12], ⟨346, true, (63497/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [51, 57, 32, 25, 34, 60, 33], ⟨478, true, (25719/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [51, 55, 27, 43, 19, 60, 0], ⟨467, true, (15169/100000)⟩⟩]
def state14 : List Endpoint := [⟨467, true, (15169/100000)⟩, ⟨478, true, (25719/200000)⟩, ⟨346, true, (63497/500000)⟩, ⟨36, true, (182637/1000000)⟩, ⟨345, false, (417507/1000000)⟩, ⟨145, false, (257701/500000)⟩, ⟨134, false, (578499/1000000)⟩, ⟨13, true, (117813/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨467, true, (15169/100000)⟩, ⟨346, true, (63497/500000)⟩, ⟨36, true, (182637/1000000)⟩, ⟨345, false, (417507/1000000)⟩, ⟨145, false, (257701/500000)⟩, ⟨134, false, (578499/1000000)⟩, ⟨13, true, (117813/250000)⟩, ⟨469, true, (115001/500000)⟩, ⟨349, false, (147367/250000)⟩, ⟨19, true, (43887/125000)⟩, ⟨68, true, (81269/500000)⟩, ⟨457, true, (235501/1000000)⟩, ⟨136, true, (215209/1000000)⟩, ⟨17, true, (20637/125000)⟩, ⟨14, true, (551849/1000000)⟩, ⟨19, false, (4660891767/11000000000)⟩, ⟨18, false, (147231/200000)⟩, ⟨14, false, (147231/200000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (11573794201/40000000000)⟩]
theorem retainChecked15 : references state14 [0, 2, 3, 4, 5, 6, 7, 8, 14, 17, 28, 31, 32, 34, 40, 51, 52, 54, 55, 56, 59, 60, 61, 63, 64, 65, 66, 69] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [15, 18, 25, 13, 2, 12, 23], ⟨367, true, (139497/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [9, 8, 24, 2, 7, 15, 10], ⟨16, true, (429651/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [6, 22, 24, 13, 5, 7], ⟨347, false, (89013/200000)⟩⟩, ⟨.polynomial 74, [1, 13, 22], ⟨18, true, (685189/1000000)⟩⟩, ⟨.polynomial 74, [20, 2, 23], ⟨68, false, (3336/15625)⟩⟩, ⟨.polynomial 75, [2, 4, 5], ⟨346, false, (76939/500000)⟩⟩, ⟨.polynomial 76, [23, 1, 32, 2, 4], ⟨48, false, (217501/1000000)⟩⟩, ⟨.polynomial 77, [34, 28, 33, 31, 1], ⟨48, true, (231079/1000000)⟩⟩]
def state15 : List Endpoint := [⟨48, true, (231079/1000000)⟩, ⟨48, false, (217501/1000000)⟩, ⟨346, false, (76939/500000)⟩, ⟨68, false, (3336/15625)⟩, ⟨18, true, (685189/1000000)⟩, ⟨347, false, (89013/200000)⟩, ⟨16, true, (429651/1000000)⟩, ⟨367, true, (139497/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAQS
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
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  exact false_of_endpoints (index := areaIndex (0,4,8))
    (l := 0) (u := 1) (low := (231079/1000000)) (high := (217501/1000000))
    hstate15 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9))) : False := by
  have hbox := BoundsRpmmpp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rpmmppm
