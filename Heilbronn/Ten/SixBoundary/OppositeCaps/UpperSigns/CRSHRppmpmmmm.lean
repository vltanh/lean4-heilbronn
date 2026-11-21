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

/-! The scalar contradiction of the CR/SH route Rppmpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmmm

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (5,6,8) true, Bracket.fact (6,9,2) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (6,0,3) true, Bracket.fact (3,7,9) false, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) false, Bracket.fact (2,4,6) false] ++ base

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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (5,6,2) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (2,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 3, .central true, .hull 2, false, false⟩, ⟨6, .hull 4, .central true, .hull 2, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht9 (by rfl)
  let tb20 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,0) false) :: tb17
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht17 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb21 := (Bracket.fact (3,9,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb22 := (Bracket.fact (8,1,7) false) :: tb21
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
  exact ht23

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (232313/500000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (232313/500000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (1723689/2510000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨125, true, (21586590322219/62750000000000)⟩, ⟨249, true, (721601591/3150050000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267687/500000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cap_seed hs (2,1,8) false (164602196/196878125) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((164602196/196878125))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (21586590322219/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-21586590322219/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (721601591/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-721601591/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (267687/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-267687/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5492872547/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5492872547/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (5492872547/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5492872547/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,9) 7
def clause : Clause := [[(1,[19]), (-1,[17]), (-1,[179]), (-1,[79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (1,[17, 578]), (-1,[78, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(1,[17, 789]), (-1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,3,1,6⟩
def clause : Clause := [[(-1,[39, 169]), (-1,[19, 369]), (1,[69, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 3 4 6
def clause : Clause := [[(1,[234, 56]), (-1,[346, 25]), (-1,[246, 35]), (-1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 7 3 4 1 9
def clause : Clause := [[(-1,[134, 79]), (-1,[149, 37]), (1,[139, 47]), (-1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(-1,[135, 79]), (-1,[159, 37]), (1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 9 4 1 6 7
def clause : Clause := [[(-1,[146, 79]), (-1,[167, 49]), (1,[467, 19]), (-1,[147, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 9 4 1 7 8
def clause : Clause := [[(-1,[147, 89]), (-1,[178, 49]), (1,[478, 19]), (-1,[148, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 9 5 1 6 7
def clause : Clause := [[(-1,[156, 79]), (-1,[167, 59]), (1,[567, 19]), (-1,[157, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (-1,[124, 79]), (1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.supportPent (0,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (2,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := earSupportTerms (0,4,5,9,1) true (16384/15625)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,0,7,8,9⟩
def clause : Clause := [[(1,[17, 189]), (-1,[18, 179]), (-1,[19, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(-1,[168, 349]), (1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 1 0 4 7 9
def clause : Clause := [[(1,[47, 139]), (-1,[479, 13]), (-1,[79, 134]), (-1,[49, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 1 0 5 7 9
def clause : Clause := [[(1,[57, 139]), (-1,[579, 13]), (-1,[79, 135]), (-1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(-1,[128, 369]), (-1,[189, 236]), (1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 5 6 0 1 7 9
def clause : Clause := [[(-1,[17, 569]), (-1,[179, 56]), (-1,[79, 156]), (1,[19, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 5 8 0 1 7 9
def clause : Clause := [[(-1,[17, 589]), (-1,[179, 58]), (-1,[79, 158]), (1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 1 7 3 4 6 9
def clause : Clause := [[(-1,[346, 179]), (1,[469, 137]), (-1,[369, 147]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 1 8 0 2 4 6
def clause : Clause := [[(-1,[24, 168]), (-1,[246, 18]), (1,[46, 128]), (-1,[26, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [[(1,[15, 679]), (-1,[156, 79]), (-1,[16, 579]), (-1,[56, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(1,[15, 789]), (-1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,1,7,9)
def clause : Clause := [[(-1,[17]), (-1,[79]), (1,[19]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.supportPent (6,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨1,0,4,7,8⟩
def clause : Clause := [[(-1,[14, 178]), (1,[17, 148]), (-1,[18, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 6 2 3 1 8
def clause : Clause := [[(-1,[123, 68]), (-1,[138, 26]), (1,[128, 36]), (-1,[238, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 1 8 0 5 7 9
def clause : Clause := [[(1,[57, 189]), (-1,[579, 18]), (-1,[79, 158]), (-1,[59, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨8,0,4,1,6⟩
def clause : Clause := [[(-1,[48, 168]), (1,[18, 468]), (-1,[68, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 7 9 0 2 5 1
def clause : Clause := [[(-1,[25, 179]), (-1,[125, 79]), (1,[15, 279]), (-1,[12, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨4,3,1,6,9⟩
def clause : Clause := [[(1,[134, 469]), (-1,[346, 149]), (-1,[349, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C48.terms (by simpa [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C50.terms (by
      have h := p.upper_area.1
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 4 5 9 1 true (52/125) (38/125) (38/125) (16384/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,4,5) true (52/125) (10941370051/63001000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 72, 28], ⟨17, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [93, 81, 90, 85, 25], ⟨13, true, (109763/1000000)⟩⟩, ⟨.polynomial 2, [86, 77, 0, 80, 22], ⟨39, true, (241787/1000000)⟩⟩, ⟨.polynomial 3, [95, 61, 1, 73, 26], ⟨123, true, (57583/500000)⟩⟩, ⟨.polynomial 4, [62, 53, 61, 56, 12], ⟨136, true, (137/1250)⟩⟩, ⟨.polynomial 5, [64, 42, 59, 50, 8], ⟨359, true, (65941/500000)⟩⟩, ⟨.polynomial 6, [95, 64, 88, 2, 21], ⟨13, true, (22059/200000)⟩⟩, ⟨.polynomial 7, [73, 36, 69, 50, 9], ⟨127, true, (100581/1000000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (100581/1000000)⟩, ⟨13, true, (22059/200000)⟩, ⟨359, true, (65941/500000)⟩, ⟨136, true, (137/1250)⟩, ⟨123, true, (57583/500000)⟩, ⟨39, true, (241787/1000000)⟩, ⟨13, true, (109763/1000000)⟩, ⟨17, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 45, 60, 56, 15], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 9, [67, 38, 62, 52, 11], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 10, [89, 39, 83, 48, 9], ⟨578, true, (69917/500000)⟩⟩, ⟨.polynomial 11, [84, 39, 83, 40, 10], ⟨789, true, (69917/500000)⟩⟩, ⟨.polynomial 12, [9, 3, 87, 67, 17], ⟨49, true, (19049/125000)⟩⟩, ⟨.polynomial 13, [10, 43, 88, 62, 18], ⟨69, true, (13537/100000)⟩⟩, ⟨.polynomial 14, [78, 51, 75, 59, 15], ⟨259, true, (101697/1000000)⟩⟩, ⟨.polynomial 15, [72, 105, 80, 99, 84, 98, 32], ⟨56, true, (124483/1000000)⟩⟩]
def state1 : List Endpoint := [⟨56, true, (124483/1000000)⟩, ⟨259, true, (101697/1000000)⟩, ⟨69, true, (13537/100000)⟩, ⟨49, true, (19049/125000)⟩, ⟨789, true, (69917/500000)⟩, ⟨578, true, (69917/500000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [86, 93, 74, 103, 12, 97, 31], ⟨37, true, (115459/1000000)⟩⟩, ⟨.polynomial 17, [75, 89, 8, 0, 72, 94, 22], ⟨47, true, (150043/1000000)⟩⟩, ⟨.polynomial 18, [72, 90, 55, 1, 12, 95, 23], ⟨57, true, (13187/125000)⟩⟩, ⟨.polynomial 19, [85, 93, 63, 105, 84, 95, 40], ⟨126, true, (422/3125)⟩⟩, ⟨.polynomial 20, [64, 92, 52, 7, 63, 6, 38], ⟨467, true, (24323/200000)⟩⟩, ⟨.polynomial 21, [64, 92, 50, 8, 63, 93, 39], ⟨478, true, (30487/200000)⟩⟩, ⟨.polynomial 22, [61, 94, 54, 100, 60, 8, 40], ⟨567, true, (108871/1000000)⟩⟩, ⟨.polynomial 23, [54, 114, 97, 89, 99, 88, 37], ⟨16, true, (5573/40000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (5573/40000)⟩, ⟨567, true, (108871/1000000)⟩, ⟨478, true, (30487/200000)⟩, ⟨467, true, (24323/200000)⟩, ⟨126, true, (422/3125)⟩, ⟨57, true, (13187/125000)⟩, ⟨47, true, (150043/1000000)⟩, ⟨37, true, (115459/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [116, 71, 108, 89, 114, 81, 40], ⟨46, true, (19829/200000)⟩⟩, ⟨.polynomial 25, [82, 52, 74, 67, 80, 56, 31], ⟨469, true, (112813/1000000)⟩⟩, ⟨.polynomial 26, [110, 58, 106, 77, 19, 3, 33], ⟨67, true, (25027/250000)⟩⟩, ⟨.polynomial 27, [111, 57, 107, 76, 20, 62, 34], ⟨69, true, (105861/500000)⟩⟩, ⟨.polynomial 28, [98, 58, 94, 77, 24, 2, 37], ⟨269, true, (80219/500000)⟩⟩, ⟨.polynomial 29, [120, 57, 95, 101, 118, 69, 51], ⟨279, true, (19829/200000)⟩⟩, ⟨.polynomial 30, [114, 58, 84, 102, 23, 64, 50], ⟨379, true, (83211/500000)⟩⟩, ⟨.polynomial 31, [90, 59, 79, 0, 89, 65, 38], ⟨479, true, (110191/1000000)⟩⟩]
def state3 : List Endpoint := [⟨479, true, (110191/1000000)⟩, ⟨379, true, (83211/500000)⟩, ⟨279, true, (19829/200000)⟩, ⟨269, true, (80219/500000)⟩, ⟨69, true, (105861/500000)⟩, ⟨67, true, (25027/250000)⟩, ⟨469, true, (112813/1000000)⟩, ⟨46, true, (19829/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨479, true, (110191/1000000)⟩, ⟨379, true, (83211/500000)⟩, ⟨279, true, (19829/200000)⟩, ⟨269, true, (80219/500000)⟩, ⟨69, true, (105861/500000)⟩, ⟨67, true, (25027/250000)⟩, ⟨469, true, (112813/1000000)⟩, ⟨46, true, (19829/200000)⟩, ⟨16, true, (5573/40000)⟩, ⟨478, true, (30487/200000)⟩, ⟨467, true, (24323/200000)⟩, ⟨126, true, (422/3125)⟩, ⟨57, true, (13187/125000)⟩, ⟨47, true, (150043/1000000)⟩, ⟨56, true, (124483/1000000)⟩, ⟨259, true, (101697/1000000)⟩, ⟨789, true, (69917/500000)⟩, ⟨578, true, (69917/500000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (100581/1000000)⟩, ⟨359, true, (65941/500000)⟩, ⟨136, true, (137/1250)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (1723689/2510000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (21586590322219/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267687/500000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 20, 21, 22, 23, 24, 26, 27, 32, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 49, 50, 51, 52, 53, 54, 57, 58, 60, 61, 63, 64, 65, 68, 69, 70, 73, 75, 77, 78, 80, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 99, 100, 102, 104, 106, 107, 109, 115, 116, 117, 120, 121, 122, 123, 124] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [13, 73, 52], ⟨14, true, (336043/1000000)⟩⟩, ⟨.polynomial 33, [8, 72, 52], ⟨48, true, (57029/200000)⟩⟩, ⟨.polynomial 34, [14, 75, 52], ⟨15, true, (36437/125000)⟩⟩, ⟨.polynomial 35, [17, 74, 51], ⟨58, true, (310483/1000000)⟩⟩, ⟨.polynomial 36, [75, 8, 45], ⟨89, true, (198861/500000)⟩⟩, ⟨.polynomial 37, [25, 7, 48], ⟨129, true, (146363/500000)⟩⟩, ⟨.polynomial 38, [36, 24, 58], ⟨347, false, (331661/500000)⟩⟩, ⟨.polynomial 39, [67, 63, 13], ⟨349, true, (298813/1000000)⟩⟩]
def state4 : List Endpoint := [⟨349, true, (298813/1000000)⟩, ⟨347, false, (331661/500000)⟩, ⟨129, true, (146363/500000)⟩, ⟨89, true, (198861/500000)⟩, ⟨58, true, (310483/1000000)⟩, ⟨15, true, (36437/125000)⟩, ⟨48, true, (57029/200000)⟩, ⟨14, true, (336043/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [30, 65, 53], ⟨138, true, (739/2500)⟩⟩, ⟨.polynomial 41, [61, 19, 55], ⟨146, true, (61523/200000)⟩⟩, ⟨.polynomial 42, [62, 19, 54], ⟨148, true, (67687/200000)⟩⟩, ⟨.polynomial 43, [61, 28, 55], ⟨158, true, (162917/500000)⟩⟩, ⟨.polynomial 44, [56, 55, 28], ⟨189, true, (162917/500000)⟩⟩, ⟨.polynomial 45, [12, 49], ⟨49, true, (96837/500000)⟩⟩, ⟨.polynomial 46, [80, 47], ⟨249, true, (4683/20000)⟩⟩, ⟨.polynomial 47, [4, 38], ⟨489, true, (22033/200000)⟩⟩]
def state5 : List Endpoint := [⟨489, true, (22033/200000)⟩, ⟨249, true, (4683/20000)⟩, ⟨49, true, (96837/500000)⟩, ⟨189, true, (162917/500000)⟩, ⟨158, true, (162917/500000)⟩, ⟨148, true, (67687/200000)⟩, ⟨146, true, (61523/200000)⟩, ⟨138, true, (739/2500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [85], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 49, [14], ⟨13, true, (36437/125000)⟩⟩, ⟨.polynomial 50, [79], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 51, [], ⟨348, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [60, 72, 93, 33, 59, 57], ⟨78, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [60, 72, 92, 28, 102, 90, 89], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [61, 73, 93, 29, 62, 46], ⟨146, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [60, 68, 94, 31, 9, 42, 7], ⟨469, true, (60411/500000)⟩⟩]
def state6 : List Endpoint := [⟨469, true, (60411/500000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (36437/125000)⟩, ⟨123, true, (279/1000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 1,9, false⟩, [61, 69, 95, 32, 60, 47], ⟨169, false, (573089/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [61, 68, 95, 98, 104, 89, 40], ⟨257, true, (169287/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [62, 69, 96, 99, 103, 37, 29], ⟨267, true, (116491/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [63, 70, 97, 100, 103, 88, 19], ⟨347, true, (39331/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [64, 71, 98, 101, 103, 86, 49], ⟨357, true, (76261/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [65, 72, 99, 102, 11, 55], ⟨137, false, (82833/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [66, 73, 100, 103, 104, 85, 83], ⟨457, true, (14607/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [67, 74, 101, 104, 38, 21, 7], ⟨467, true, (148529/1000000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (148529/1000000)⟩, ⟨457, true, (14607/125000)⟩, ⟨137, false, (82833/250000)⟩, ⟨357, true, (76261/250000)⟩, ⟨347, true, (39331/100000)⟩, ⟨267, true, (116491/1000000)⟩, ⟨257, true, (169287/1000000)⟩, ⟨169, false, (573089/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [68, 75, 102, 105, 30, 21, 16], ⟨478, true, (98347/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [69, 76, 103, 106, 29, 21, 80], ⟨578, true, (47407/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [70, 77, 104, 107, 29, 21], ⟨789, true, (7763/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [14, 77, 106, 40, 109, 4, 89], ⟨456, true, (6733/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [71, 96, 101, 14, 115, 111, 110], ⟨56, true, (224737/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [72, 97, 102, 15, 11, 8, 6], ⟨567, true, (150761/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 7,9, true⟩, [73, 98, 103, 16, 40, 39, 38], ⟨679, true, (55283/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [72, 82, 41, 59, 17, 61, 95], ⟨367, true, (99571/1000000)⟩⟩]
def state8 : List Endpoint := [⟨367, true, (99571/1000000)⟩, ⟨679, true, (55283/500000)⟩, ⟨567, true, (150761/1000000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨456, true, (6733/62500)⟩, ⟨789, true, (7763/50000)⟩, ⟨578, true, (47407/250000)⟩, ⟨478, true, (98347/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨367, true, (99571/1000000)⟩, ⟨679, true, (55283/500000)⟩, ⟨567, true, (150761/1000000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨456, true, (6733/62500)⟩, ⟨789, true, (7763/50000)⟩, ⟨578, true, (47407/250000)⟩, ⟨478, true, (98347/500000)⟩, ⟨467, true, (148529/1000000)⟩, ⟨457, true, (14607/125000)⟩, ⟨137, false, (82833/250000)⟩, ⟨347, true, (39331/100000)⟩, ⟨267, true, (116491/1000000)⟩, ⟨257, true, (169287/1000000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (36437/125000)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (22033/200000)⟩, ⟨249, true, (4683/20000)⟩, ⟨138, true, (739/2500)⟩, ⟨349, true, (298813/1000000)⟩, ⟨347, false, (331661/500000)⟩, ⟨129, true, (146363/500000)⟩, ⟨89, true, (198861/500000)⟩, ⟨15, true, (36437/125000)⟩, ⟨14, true, (336043/1000000)⟩, ⟨479, true, (110191/1000000)⟩, ⟨379, true, (83211/500000)⟩, ⟨279, true, (19829/200000)⟩, ⟨69, true, (105861/500000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨359, true, (65941/500000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26007627453/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (1723689/2510000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267687/500000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 31, 32, 33, 34, 35, 37, 39, 40, 41, 42, 44, 58, 59, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 110, 111, 112, 114, 115, 116, 118, 119, 120, 121] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [46, 54, 74, 12, 22, 30, 21], ⟨469, true, (126959/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [45, 64, 35, 12, 89, 88, 86], ⟨27, true, (26039/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,8, true⟩, [46, 65, 36, 13, 19, 43], ⟨378, false, (139081/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [47, 66, 37, 14, 39, 67, 63], ⟨579, true, (777/8000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [29, 12, 4, 75, 92, 91, 2], ⟨26, true, (106779/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [30, 13, 5, 76, 77, 39], ⟨136, true, (1891/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [49, 5, 73, 77, 25, 35, 87], ⟨16, true, (143673/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [50, 6, 74, 78, 27, 83, 33], ⟨126, true, (19339/62500)⟩⟩]
def state9 : List Endpoint := [⟨126, true, (19339/62500)⟩, ⟨16, true, (143673/500000)⟩, ⟨136, true, (1891/15625)⟩, ⟨26, true, (106779/1000000)⟩, ⟨579, true, (777/8000)⟩, ⟨378, false, (139081/250000)⟩, ⟨27, true, (26039/250000)⟩, ⟨469, true, (126959/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [5, 62, 76, 8, 32, 38, 29], ⟨469, true, (28341/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [24, 67, 17, 72, 96, 94, 4], ⟨27, true, (13301/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [25, 68, 18, 73, 86, 2], ⟨127, true, (119041/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [49, 67, 18, 74, 55, 81], ⟨347, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [50, 68, 19, 75, 84, 35], ⟨137, true, (122223/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,8, true⟩, [51, 69, 20, 76, 30, 54], ⟨378, false, (550313/1000000)⟩⟩, ⟨.polynomial 52, [43, 63], ⟨49, true, (98573/500000)⟩⟩, ⟨.polynomial 53, [18, 95, 74], ⟨58, true, (410737/1000000)⟩⟩]
def state10 : List Endpoint := [⟨58, true, (410737/1000000)⟩, ⟨49, true, (98573/500000)⟩, ⟨378, false, (550313/1000000)⟩, ⟨137, true, (122223/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨127, true, (119041/1000000)⟩, ⟨27, true, (13301/125000)⟩, ⟨469, true, (28341/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [9, 96, 73], ⟨18, true, (236673/500000)⟩⟩, ⟨.polynomial 55, [33, 92, 88], ⟨234, true, (75493/250000)⟩⟩, ⟨.polynomial 56, [31, 7, 79], ⟨125, true, (23833/62500)⟩⟩, ⟨.polynomial 57, [11, 93, 76], ⟨128, true, (7741/15625)⟩⟩, ⟨.polynomial 58, [9, 52, 75], ⟨129, true, (155593/500000)⟩⟩, ⟨.polynomial 59, [92, 88, 12], ⟨349, true, (65541/200000)⟩⟩, ⟨.polynomial 60, [16, 90, 79], ⟨138, true, (19189/62500)⟩⟩, ⟨.polynomial 61, [10, 54, 78], ⟨139, true, (76329/200000)⟩⟩]
def state11 : List Endpoint := [⟨139, true, (76329/200000)⟩, ⟨138, true, (19189/62500)⟩, ⟨349, true, (65541/200000)⟩, ⟨129, true, (155593/500000)⟩, ⟨128, true, (7741/15625)⟩, ⟨125, true, (23833/62500)⟩, ⟨234, true, (75493/250000)⟩, ⟨18, true, (236673/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [87, 32, 82], ⟨146, true, (334529/1000000)⟩⟩, ⟨.polynomial 63, [88, 32, 81], ⟨148, true, (191347/500000)⟩⟩, ⟨.polynomial 64, [87, 28, 84], ⟨156, true, (336761/1000000)⟩⟩, ⟨.polynomial 65, [88, 33, 83], ⟨158, true, (93907/250000)⟩⟩, ⟨.polynomial 66, [86, 83, 29], ⟨169, true, (148283/500000)⟩⟩, ⟨.polynomial 67, [85, 84, 34], ⟨189, true, (17063/50000)⟩⟩, ⟨.polynomial 68, [95, 65, 94, 4, 48], ⟨489, true, (37659/250000)⟩⟩, ⟨.polynomial 69, [113, 91, 59, 95, 49], ⟨59, true, (141373/1000000)⟩⟩]
def state12 : List Endpoint := [⟨59, true, (141373/1000000)⟩, ⟨489, true, (37659/250000)⟩, ⟨189, true, (17063/50000)⟩, ⟨169, true, (148283/500000)⟩, ⟨158, true, (93907/250000)⟩, ⟨156, true, (336761/1000000)⟩, ⟨148, true, (191347/500000)⟩, ⟨146, true, (334529/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨59, true, (141373/1000000)⟩, ⟨489, true, (37659/250000)⟩, ⟨189, true, (17063/50000)⟩, ⟨169, true, (148283/500000)⟩, ⟨158, true, (93907/250000)⟩, ⟨156, true, (336761/1000000)⟩, ⟨148, true, (191347/500000)⟩, ⟨146, true, (334529/1000000)⟩, ⟨139, true, (76329/200000)⟩, ⟨138, true, (19189/62500)⟩, ⟨349, true, (65541/200000)⟩, ⟨129, true, (155593/500000)⟩, ⟨128, true, (7741/15625)⟩, ⟨125, true, (23833/62500)⟩, ⟨234, true, (75493/250000)⟩, ⟨18, true, (236673/500000)⟩, ⟨58, true, (410737/1000000)⟩, ⟨49, true, (98573/500000)⟩, ⟨378, false, (550313/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨27, true, (13301/125000)⟩, ⟨16, true, (143673/500000)⟩, ⟨26, true, (106779/1000000)⟩, ⟨579, true, (777/8000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨456, true, (6733/62500)⟩, ⟨457, true, (14607/125000)⟩, ⟨137, false, (82833/250000)⟩, ⟨347, true, (39331/100000)⟩, ⟨257, true, (169287/1000000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (36437/125000)⟩, ⟨89, true, (198861/500000)⟩, ⟨15, true, (36437/125000)⟩, ⟨479, true, (110191/1000000)⟩, ⟨69, true, (105861/500000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267687/500000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 25, 27, 28, 35, 36, 41, 42, 43, 45, 46, 48, 49, 50, 51, 59, 60, 62, 65, 69, 70, 71, 72, 74, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [75, 58, 13, 62, 33], ⟨259, true, (6589/40000)⟩⟩, ⟨.polynomial 5, [72, 59, 68, 63, 34], ⟨359, true, (200247/1000000)⟩⟩, ⟨.polynomial 71, [27, 60, 64, 7, 35], ⟨569, true, (135089/1000000)⟩⟩, ⟨.polynomial 72, [66, 61, 65, 7, 36], ⟨589, true, (71213/500000)⟩⟩, ⟨.polynomial 73, [19, 58, 83, 59, 43], ⟨17, true, (101403/1000000)⟩⟩, ⟨.polynomial 7, [79, 60, 17, 66, 45], ⟨127, true, (127311/1000000)⟩⟩, ⟨.polynomial 8, [76, 64, 14, 70, 49], ⟨149, true, (127413/1000000)⟩⟩, ⟨.polynomial 9, [77, 62, 16, 68, 47], ⟨137, true, (61817/500000)⟩⟩]
def state13 : List Endpoint := [⟨137, true, (61817/500000)⟩, ⟨149, true, (127413/1000000)⟩, ⟨127, true, (127311/1000000)⟩, ⟨17, true, (101403/1000000)⟩, ⟨589, true, (71213/500000)⟩, ⟨569, true, (135089/1000000)⟩, ⟨359, true, (200247/1000000)⟩, ⟨259, true, (6589/40000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [24, 64, 86, 12, 57], ⟨568, true, (48561/500000)⟩⟩, ⟨.polynomial 20, [16, 86, 66, 26, 70, 47, 57], ⟨467, true, (159517/1000000)⟩⟩, ⟨.polynomial 21, [71, 45, 65, 27, 16, 87, 58], ⟨478, true, (52441/250000)⟩⟩, ⟨.polynomial 75, [67, 21, 13, 80, 14, 79, 55], ⟨689, true, (102447/1000000)⟩⟩, ⟨.polynomial 76, [92, 20, 74, 46, 12, 82, 55], ⟨49, true, (109243/500000)⟩⟩, ⟨.polynomial 77, [50, 47, 90, 83, 0, 5, 55], ⟨47, true, (89619/500000)⟩⟩, ⟨.polynomial 78, [37, 48, 91, 81, 14, 6, 56], ⟨57, true, (138521/1000000)⟩⟩, ⟨.polynomial 79, [27, 80, 17, 46, 26, 81, 60], ⟨136, true, (65369/500000)⟩⟩]
def state14 : List Endpoint := [⟨136, true, (65369/500000)⟩, ⟨57, true, (138521/1000000)⟩, ⟨47, true, (89619/500000)⟩, ⟨49, true, (109243/500000)⟩, ⟨689, true, (102447/1000000)⟩, ⟨478, true, (52441/250000)⟩, ⟨467, true, (159517/1000000)⟩, ⟨568, true, (48561/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [74, 44, 24, 42, 14, 77, 59], ⟨479, true, (5693/50000)⟩⟩, ⟨.polynomial 81, [12, 14, 71, 41, 94, 22, 65], ⟨567, true, (38023/250000)⟩⟩, ⟨.polynomial 82, [13, 14, 72, 34, 95, 22, 66], ⟨578, true, (10103/50000)⟩⟩, ⟨.polynomial 83, [88, 73, 84, 80, 29, 76, 46], ⟨469, true, (144189/1000000)⟩⟩, ⟨.polynomial 84, [105, 76, 93, 35, 42, 26, 67], ⟨46, true, (60463/500000)⟩⟩, ⟨.polynomial 27, [102, 24, 57, 86, 55, 18, 64], ⟨69, true, (128501/500000)⟩⟩, ⟨.polynomial 29, [107, 76, 96, 99, 105, 5, 74], ⟨279, true, (50861/500000)⟩⟩, ⟨.polynomial 30, [104, 77, 90, 100, 57, 46, 73], ⟨379, true, (193777/1000000)⟩⟩]
def state15 : List Endpoint := [⟨379, true, (193777/1000000)⟩, ⟨279, true, (50861/500000)⟩, ⟨69, true, (128501/500000)⟩, ⟨46, true, (60463/500000)⟩, ⟨469, true, (144189/1000000)⟩, ⟨578, true, (10103/50000)⟩, ⟨567, true, (38023/250000)⟩, ⟨479, true, (5693/50000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [29, 101, 45, 47, 48, 78, 74], ⟨679, true, (121407/1000000)⟩⟩, ⟨.polynomial 86, [29, 102, 40, 48, 41, 79, 75], ⟨789, true, (90233/500000)⟩⟩, ⟨.polynomial 31, [97, 80, 90, 2, 96, 49, 69], ⟨479, true, (1833/15625)⟩⟩, ⟨.polynomial 32, [13, 22, 88], ⟨14, true, (373641/1000000)⟩⟩, ⟨.polynomial 33, [7, 106, 88], ⟨48, true, (153463/500000)⟩⟩, ⟨.polynomial 34, [14, 24, 88], ⟨15, true, (83231/250000)⟩⟩, ⟨.polynomial 35, [54, 108, 21], ⟨58, true, (414859/1000000)⟩⟩, ⟨.polynomial 87, [26, 108, 85], ⟨19, true, (287403/1000000)⟩⟩]
def state16 : List Endpoint := [⟨19, true, (287403/1000000)⟩, ⟨58, true, (414859/1000000)⟩, ⟨15, true, (83231/250000)⟩, ⟨48, true, (153463/500000)⟩, ⟨14, true, (373641/1000000)⟩, ⟨479, true, (1833/15625)⟩, ⟨789, true, (90233/500000)⟩, ⟨679, true, (121407/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 88, [61, 26, 91], ⟨125, true, (194799/500000)⟩⟩, ⟨.polynomial 37, [27, 10, 87], ⟨129, true, (322033/1000000)⟩⟩, ⟨.polynomial 89, [78, 103, 18], ⟨146, false, (652757/1000000)⟩⟩, ⟨.polynomial 39, [104, 100, 15], ⟨349, true, (330189/1000000)⟩⟩, ⟨.polynomial 40, [20, 102, 92], ⟨138, true, (158369/500000)⟩⟩, ⟨.polynomial 41, [98, 27, 94], ⟨146, true, (345517/1000000)⟩⟩, ⟨.polynomial 42, [99, 27, 93], ⟨148, true, (98941/250000)⟩⟩, ⟨.polynomial 90, [98, 21, 96], ⟨156, true, (84523/250000)⟩⟩]
def state17 : List Endpoint := [⟨156, true, (84523/250000)⟩, ⟨148, true, (98941/250000)⟩, ⟨146, true, (345517/1000000)⟩, ⟨138, true, (158369/500000)⟩, ⟨349, true, (330189/1000000)⟩, ⟨146, false, (652757/1000000)⟩, ⟨129, true, (322033/1000000)⟩, ⟨125, true, (194799/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨156, true, (84523/250000)⟩, ⟨148, true, (98941/250000)⟩, ⟨146, true, (345517/1000000)⟩, ⟨138, true, (158369/500000)⟩, ⟨349, true, (330189/1000000)⟩, ⟨146, false, (652757/1000000)⟩, ⟨129, true, (322033/1000000)⟩, ⟨125, true, (194799/500000)⟩, ⟨19, true, (287403/1000000)⟩, ⟨58, true, (414859/1000000)⟩, ⟨15, true, (83231/250000)⟩, ⟨48, true, (153463/500000)⟩, ⟨14, true, (373641/1000000)⟩, ⟨479, true, (1833/15625)⟩, ⟨789, true, (90233/500000)⟩, ⟨679, true, (121407/1000000)⟩, ⟨379, true, (193777/1000000)⟩, ⟨279, true, (50861/500000)⟩, ⟨69, true, (128501/500000)⟩, ⟨46, true, (60463/500000)⟩, ⟨578, true, (10103/50000)⟩, ⟨136, true, (65369/500000)⟩, ⟨57, true, (138521/1000000)⟩, ⟨47, true, (89619/500000)⟩, ⟨689, true, (102447/1000000)⟩, ⟨137, true, (61817/500000)⟩, ⟨149, true, (127413/1000000)⟩, ⟨127, true, (127311/1000000)⟩, ⟨17, true, (101403/1000000)⟩, ⟨589, true, (71213/500000)⟩, ⟨569, true, (135089/1000000)⟩, ⟨359, true, (200247/1000000)⟩, ⟨259, true, (6589/40000)⟩, ⟨489, true, (37659/250000)⟩, ⟨128, true, (7741/15625)⟩, ⟨234, true, (75493/250000)⟩, ⟨18, true, (236673/500000)⟩, ⟨378, false, (550313/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨27, true, (13301/125000)⟩, ⟨16, true, (143673/500000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨456, true, (6733/62500)⟩, ⟨457, true, (14607/125000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (267687/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267687/500000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 26, 28, 32, 33, 34, 35, 36, 37, 38, 39, 41, 52, 54, 55, 58, 59, 60, 61, 64, 65, 66, 70, 72, 73, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 43, [67, 20, 63], ⟨158, true, (19403/50000)⟩⟩, ⟨.polynomial 91, [66, 63, 16], ⟨169, true, (307407/1000000)⟩⟩, ⟨.polynomial 44, [65, 64, 16], ⟨189, true, (183233/500000)⟩⟩, ⟨.polynomial 92, [5, 47], ⟨469, true, (37989/250000)⟩⟩, ⟨.polynomial 48, [39], ⟨123, true, (75493/250000)⟩⟩, ⟨.polynomial 49, [15], ⟨13, true, (83231/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [65, 74, 92, 25, 99, 41, 90], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [64, 71, 93, 47, 16, 6], ⟨568, true, (49583/500000)⟩⟩]
def state18 : List Endpoint := [⟨568, true, (49583/500000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨13, true, (83231/250000)⟩, ⟨123, true, (75493/250000)⟩, ⟨469, true, (37989/250000)⟩, ⟨189, true, (183233/500000)⟩, ⟨169, true, (307407/1000000)⟩, ⟨158, true, (19403/50000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [64, 70, 93, 36, 99, 15, 40], ⟨257, true, (26881/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [65, 71, 94, 37, 98, 87, 13], ⟨347, true, (20561/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [66, 72, 95, 38, 98, 85, 41], ⟨357, true, (344069/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [67, 73, 96, 39, 30, 13, 7], ⟨467, true, (88189/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [68, 74, 97, 40, 23, 13, 45], ⟨478, true, (236771/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [69, 75, 98, 41, 54, 13, 43], ⟨567, true, (39577/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [70, 76, 99, 42, 23, 13, 43], ⟨578, true, (31699/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [69, 77, 32, 42, 8, 36, 88], ⟨367, true, (103839/1000000)⟩⟩]
def state19 : List Endpoint := [⟨367, true, (103839/1000000)⟩, ⟨578, true, (31699/125000)⟩, ⟨567, true, (39577/200000)⟩, ⟨478, true, (236771/1000000)⟩, ⟨467, true, (88189/500000)⟩, ⟨357, true, (344069/1000000)⟩, ⟨347, true, (20561/50000)⟩, ⟨257, true, (26881/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [68, 85, 41, 6, 47, 86, 82], ⟨579, true, (104379/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [55, 5, 1, 94, 110, 109, 56], ⟨26, true, (6747/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [55, 79, 92, 2, 22, 31, 51], ⟨469, true, (6383/40000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [68, 43, 92, 93, 13, 55, 27], ⟨16, true, (319223/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [69, 44, 93, 94, 15, 54, 26], ⟨126, true, (330749/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [26, 86, 9, 90, 113, 111, 3], ⟨27, true, (106723/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [70, 85, 9, 91, 34, 58], ⟨17, true, (104609/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [71, 86, 10, 92, 101, 26], ⟨137, true, (62417/500000)⟩⟩]
def state20 : List Endpoint := [⟨137, true, (62417/500000)⟩, ⟨17, true, (104609/1000000)⟩, ⟨27, true, (106723/1000000)⟩, ⟨126, true, (330749/1000000)⟩, ⟨16, true, (319223/1000000)⟩, ⟨469, true, (6383/40000)⟩, ⟨26, true, (6747/62500)⟩, ⟨579, true, (104379/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨137, true, (62417/500000)⟩, ⟨17, true, (104609/1000000)⟩, ⟨27, true, (106723/1000000)⟩, ⟨126, true, (330749/1000000)⟩, ⟨16, true, (319223/1000000)⟩, ⟨469, true, (6383/40000)⟩, ⟨26, true, (6747/62500)⟩, ⟨579, true, (104379/1000000)⟩, ⟨578, true, (31699/125000)⟩, ⟨567, true, (39577/200000)⟩, ⟨478, true, (236771/1000000)⟩, ⟨467, true, (88189/500000)⟩, ⟨357, true, (344069/1000000)⟩, ⟨347, true, (20561/50000)⟩, ⟨257, true, (26881/125000)⟩, ⟨568, true, (49583/500000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨13, true, (83231/250000)⟩, ⟨123, true, (75493/250000)⟩, ⟨189, true, (183233/500000)⟩, ⟨169, true, (307407/1000000)⟩, ⟨138, true, (158369/500000)⟩, ⟨129, true, (322033/1000000)⟩, ⟨14, true, (373641/1000000)⟩, ⟨479, true, (1833/15625)⟩, ⟨379, true, (193777/1000000)⟩, ⟨69, true, (128501/500000)⟩, ⟨57, true, (138521/1000000)⟩, ⟨47, true, (89619/500000)⟩, ⟨149, true, (127413/1000000)⟩, ⟨127, true, (127311/1000000)⟩, ⟨378, false, (550313/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨456, true, (6733/62500)⟩, ⟨457, true, (14607/125000)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267687/500000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 27, 30, 36, 37, 40, 42, 46, 47, 50, 51, 61, 62, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 52, [23, 46], ⟨49, true, (54801/250000)⟩⟩, ⟨.polynomial 93, [29, 2, 60], ⟨14, true, (376847/1000000)⟩⟩, ⟨.polynomial 94, [29, 3, 59], ⟨15, true, (33613/100000)⟩⟩, ⟨.polynomial 53, [36, 78, 18], ⟨58, true, (416903/1000000)⟩⟩, ⟨.polynomial 54, [8, 79, 58], ⟨18, true, (505223/1000000)⟩⟩, ⟨.polynomial 55, [21, 75, 71], ⟨234, true, (304809/1000000)⟩⟩, ⟨.polynomial 56, [20, 36, 63], ⟨125, true, (435359/1000000)⟩⟩, ⟨.polynomial 57, [10, 76, 61], ⟨128, true, (516749/1000000)⟩⟩]
def state21 : List Endpoint := [⟨128, true, (516749/1000000)⟩, ⟨125, true, (435359/1000000)⟩, ⟨234, true, (304809/1000000)⟩, ⟨18, true, (505223/1000000)⟩, ⟨58, true, (416903/1000000)⟩, ⟨15, true, (33613/100000)⟩, ⟨14, true, (376847/1000000)⟩, ⟨49, true, (54801/250000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 59, [74, 71, 13], ⟨349, true, (13823/40000)⟩⟩, ⟨.polynomial 95, [21, 9, 66], ⟨135, true, (561903/1000000)⟩⟩, ⟨.polynomial 61, [10, 35, 62], ⟨139, true, (411611/1000000)⟩⟩, ⟨.polynomial 62, [70, 22, 66], ⟨146, true, (181189/500000)⟩⟩, ⟨.polynomial 63, [71, 22, 65], ⟨148, true, (422771/1000000)⟩⟩, ⟨.polynomial 64, [70, 22, 68], ⟨156, true, (76777/200000)⟩⟩, ⟨.polynomial 65, [71, 22, 67], ⟨158, true, (54949/125000)⟩⟩, ⟨.polynomial 68, [76, 44, 75, 2, 52], ⟨489, true, (41803/250000)⟩⟩]
def state22 : List Endpoint := [⟨489, true, (41803/250000)⟩, ⟨158, true, (54949/125000)⟩, ⟨156, true, (76777/200000)⟩, ⟨148, true, (422771/1000000)⟩, ⟨146, true, (181189/500000)⟩, ⟨139, true, (411611/1000000)⟩, ⟨135, true, (561903/1000000)⟩, ⟨349, true, (13823/40000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 69, [92, 72, 13, 76, 53], ⟨59, true, (154939/1000000)⟩⟩, ⟨.polynomial 70, [89, 73, 10, 77, 54], ⟨259, true, (90573/500000)⟩⟩, ⟨.polynomial 5, [86, 74, 8, 78, 55], ⟨359, true, (20831/100000)⟩⟩, ⟨.polynomial 71, [53, 75, 79, 5, 56], ⟨569, true, (149411/1000000)⟩⟩, ⟨.polynomial 72, [81, 76, 80, 5, 57], ⟨589, true, (80933/500000)⟩⟩, ⟨.polynomial 96, [19, 74, 16, 80, 60], ⟨17, true, (54471/500000)⟩⟩, ⟨.polynomial 7, [93, 75, 14, 81, 61], ⟨127, true, (25989/200000)⟩⟩, ⟨.polynomial 8, [90, 79, 12, 85, 65], ⟨149, true, (32909/250000)⟩⟩]
def state23 : List Endpoint := [⟨149, true, (32909/250000)⟩, ⟨127, true, (25989/200000)⟩, ⟨17, true, (54471/500000)⟩, ⟨589, true, (80933/500000)⟩, ⟨569, true, (149411/1000000)⟩, ⟨359, true, (20831/100000)⟩, ⟨259, true, (90573/500000)⟩, ⟨59, true, (154939/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 74, [20, 78, 99, 9, 71], ⟨568, true, (105783/1000000)⟩⟩, ⟨.polynomial 97, [43, 100, 46, 31, 98, 29, 70], ⟨36, true, (27499/250000)⟩⟩, ⟨.polynomial 20, [14, 100, 81, 25, 85, 52, 72], ⟨467, true, (89971/500000)⟩⟩, ⟨.polynomial 75, [81, 18, 46, 93, 47, 92, 70], ⟨689, true, (13521/125000)⟩⟩, ⟨.polynomial 76, [104, 17, 88, 45, 11, 95, 70], ⟨49, true, (239561/1000000)⟩⟩, ⟨.polynomial 77, [53, 46, 103, 96, 0, 29, 70], ⟨47, true, (193483/1000000)⟩⟩, ⟨.polynomial 79, [22, 93, 49, 46, 52, 94, 74], ⟨136, true, (138673/1000000)⟩⟩, ⟨.polynomial 80, [87, 44, 20, 66, 12, 90, 73], ⟨479, true, (120611/1000000)⟩⟩]
def state24 : List Endpoint := [⟨479, true, (120611/1000000)⟩, ⟨136, true, (138673/1000000)⟩, ⟨47, true, (193483/1000000)⟩, ⟨49, true, (239561/1000000)⟩, ⟨689, true, (13521/125000)⟩, ⟨467, true, (89971/500000)⟩, ⟨36, true, (27499/250000)⟩, ⟨568, true, (105783/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 98, [109, 8, 29, 23, 49, 92, 74], ⟨49, true, (49651/200000)⟩⟩, ⟨.polynomial 84, [114, 87, 103, 28, 39, 20, 78], ⟨46, true, (130183/1000000)⟩⟩, ⟨.polynomial 99, [41, 29, 108, 19, 17, 87, 72], ⟨57, true, (156559/1000000)⟩⟩, ⟨.polynomial 27, [112, 55, 32, 98, 52, 15, 77], ⟨69, true, (35023/125000)⟩⟩, ⟨.polynomial 29, [117, 88, 107, 110, 115, 4, 86], ⟨279, true, (20511/200000)⟩⟩, ⟨.polynomial 30, [114, 89, 27, 111, 54, 44, 85], ⟨379, true, (207271/1000000)⟩⟩, ⟨.polynomial 85, [24, 112, 42, 45, 71, 90, 86], ⟨679, true, (136247/1000000)⟩⟩, ⟨.polynomial 86, [24, 113, 34, 46, 35, 91, 87], ⟨789, true, (12537/62500)⟩⟩]
def state25 : List Endpoint := [⟨789, true, (12537/62500)⟩, ⟨679, true, (136247/1000000)⟩, ⟨379, true, (207271/1000000)⟩, ⟨279, true, (20511/200000)⟩, ⟨69, true, (35023/125000)⟩, ⟨57, true, (156559/1000000)⟩, ⟨46, true, (130183/1000000)⟩, ⟨49, true, (49651/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨789, true, (12537/62500)⟩, ⟨679, true, (136247/1000000)⟩, ⟨379, true, (207271/1000000)⟩, ⟨279, true, (20511/200000)⟩, ⟨69, true, (35023/125000)⟩, ⟨57, true, (156559/1000000)⟩, ⟨46, true, (130183/1000000)⟩, ⟨49, true, (49651/200000)⟩, ⟨136, true, (138673/1000000)⟩, ⟨47, true, (193483/1000000)⟩, ⟨689, true, (13521/125000)⟩, ⟨467, true, (89971/500000)⟩, ⟨36, true, (27499/250000)⟩, ⟨568, true, (105783/1000000)⟩, ⟨149, true, (32909/250000)⟩, ⟨127, true, (25989/200000)⟩, ⟨17, true, (54471/500000)⟩, ⟨589, true, (80933/500000)⟩, ⟨569, true, (149411/1000000)⟩, ⟨359, true, (20831/100000)⟩, ⟨259, true, (90573/500000)⟩, ⟨489, true, (41803/250000)⟩, ⟨158, true, (54949/125000)⟩, ⟨156, true, (76777/200000)⟩, ⟨148, true, (422771/1000000)⟩, ⟨135, true, (561903/1000000)⟩, ⟨349, true, (13823/40000)⟩, ⟨128, true, (516749/1000000)⟩, ⟨234, true, (304809/1000000)⟩, ⟨18, true, (505223/1000000)⟩, ⟨137, true, (62417/500000)⟩, ⟨27, true, (106723/1000000)⟩, ⟨16, true, (319223/1000000)⟩, ⟨579, true, (104379/1000000)⟩, ⟨257, true, (26881/125000)⟩, ⟨378, false, (550313/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨456, true, (6733/62500)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267687/500000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 30, 31, 32, 34, 35, 40, 42, 44, 47, 54, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 31, [70, 54, 64, 2, 69, 33, 45], ⟨479, true, (124957/1000000)⟩⟩, ⟨.polynomial 32, [10, 17, 62], ⟨14, true, (15817/40000)⟩⟩, ⟨.polynomial 33, [8, 79, 62], ⟨48, true, (316183/1000000)⟩⟩, ⟨.polynomial 34, [8, 19, 62], ⟨15, true, (358501/1000000)⟩⟩, ⟨.polynomial 35, [41, 81, 17], ⟨58, true, (2647/6250)⟩⟩, ⟨.polynomial 87, [21, 81, 59], ⟨19, true, (147471/500000)⟩⟩, ⟨.polynomial 88, [40, 21, 65], ⟨125, true, (437993/1000000)⟩⟩, ⟨.polynomial 37, [22, 10, 61], ⟨129, true, (651/2000)⟩⟩]
def state26 : List Endpoint := [⟨129, true, (651/2000)⟩, ⟨125, true, (437993/1000000)⟩, ⟨19, true, (147471/500000)⟩, ⟨58, true, (2647/6250)⟩, ⟨15, true, (358501/1000000)⟩, ⟨48, true, (316183/1000000)⟩, ⟨14, true, (15817/40000)⟩, ⟨479, true, (124957/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 89, [54, 76, 16], ⟨146, false, (322411/500000)⟩⟩, ⟨.polynomial 40, [17, 75, 65], ⟨138, true, (324673/1000000)⟩⟩, ⟨.polynomial 41, [71, 21, 67], ⟨146, true, (182971/500000)⟩⟩, ⟨.polynomial 91, [68, 65, 12], ⟨169, true, (322247/1000000)⟩⟩, ⟨.polynomial 44, [67, 66, 12], ⟨189, true, (12081/31250)⟩⟩, ⟨.polynomial 48, [41], ⟨123, true, (304809/1000000)⟩⟩, ⟨.polynomial 49, [10], ⟨13, true, (358501/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [67, 75, 92, 21, 99, 43, 90], ⟨236, true, (2979/25000)⟩⟩]
def state27 : List Endpoint := [⟨236, true, (2979/25000)⟩, ⟨13, true, (358501/1000000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨189, true, (12081/31250)⟩, ⟨169, true, (322247/1000000)⟩, ⟨146, true, (182971/500000)⟩, ⟨138, true, (324673/1000000)⟩, ⟨146, false, (322411/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,9, false⟩, [66, 72, 93, 48, 23, 30, 37], ⟨469, true, (161121/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [67, 73, 94, 49, 12, 39], ⟨568, true, (106601/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [67, 72, 94, 34, 100, 11, 38], ⟨257, true, (232643/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [68, 73, 95, 35, 99, 88, 45], ⟨347, true, (419503/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [69, 74, 96, 36, 99, 45, 39], ⟨357, true, (88591/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [70, 75, 97, 37, 33, 29, 86], ⟨367, true, (106447/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [71, 76, 98, 38, 28, 11, 5], ⟨467, true, (47137/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [72, 77, 99, 39, 20, 47, 44], ⟨478, true, (50803/200000)⟩⟩]
def state28 : List Endpoint := [⟨478, true, (50803/200000)⟩, ⟨467, true, (47137/250000)⟩, ⟨367, true, (106447/1000000)⟩, ⟨357, true, (88591/250000)⟩, ⟨347, true, (419503/1000000)⟩, ⟨257, true, (232643/1000000)⟩, ⟨568, true, (106601/1000000)⟩, ⟨469, true, (161121/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [73, 78, 100, 40, 61, 47, 42], ⟨567, true, (215887/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [74, 79, 101, 41, 20, 47, 42], ⟨578, true, (55521/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [72, 87, 56, 6, 45, 88, 84], ⟨579, true, (52617/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [63, 4, 5, 95, 111, 110, 58], ⟨26, true, (4333/40000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [63, 81, 94, 6, 54, 27, 49], ⟨469, true, (170413/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [72, 39, 94, 95, 14, 58, 23], ⟨16, true, (5207/15625)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [73, 40, 95, 96, 16, 57, 22], ⟨126, true, (336163/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [22, 88, 8, 92, 114, 112, 3], ⟨27, true, (53473/500000)⟩⟩]
def state29 : List Endpoint := [⟨27, true, (53473/500000)⟩, ⟨126, true, (336163/1000000)⟩, ⟨16, true, (5207/15625)⟩, ⟨469, true, (170413/1000000)⟩, ⟨26, true, (4333/40000)⟩, ⟨579, true, (52617/500000)⟩, ⟨578, true, (55521/200000)⟩, ⟨567, true, (215887/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨27, true, (53473/500000)⟩, ⟨126, true, (336163/1000000)⟩, ⟨16, true, (5207/15625)⟩, ⟨469, true, (170413/1000000)⟩, ⟨26, true, (4333/40000)⟩, ⟨579, true, (52617/500000)⟩, ⟨578, true, (55521/200000)⟩, ⟨567, true, (215887/1000000)⟩, ⟨478, true, (50803/200000)⟩, ⟨467, true, (47137/250000)⟩, ⟨357, true, (88591/250000)⟩, ⟨257, true, (232643/1000000)⟩, ⟨568, true, (106601/1000000)⟩, ⟨236, true, (2979/25000)⟩, ⟨13, true, (358501/1000000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨189, true, (12081/31250)⟩, ⟨169, true, (322247/1000000)⟩, ⟨138, true, (324673/1000000)⟩, ⟨129, true, (651/2000)⟩, ⟨48, true, (316183/1000000)⟩, ⟨14, true, (15817/40000)⟩, ⟨479, true, (124957/1000000)⟩, ⟨379, true, (207271/1000000)⟩, ⟨69, true, (35023/125000)⟩, ⟨57, true, (156559/1000000)⟩, ⟨49, true, (49651/200000)⟩, ⟨47, true, (193483/1000000)⟩, ⟨149, true, (32909/250000)⟩, ⟨127, true, (25989/200000)⟩, ⟨18, true, (505223/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨456, true, (6733/62500)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267687/500000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 18, 19, 20, 22, 24, 29, 30, 31, 34, 36, 37, 39, 41, 46, 47, 61, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [37, 50, 8, 55, 21, 30], ⟨17, true, (111237/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [38, 51, 9, 56, 64, 19], ⟨137, true, (62907/500000)⟩⟩, ⟨.polynomial 93, [29, 1, 57], ⟨14, true, (9943/25000)⟩⟩, ⟨.polynomial 94, [28, 2, 57], ⟨15, true, (90199/250000)⟩⟩, ⟨.polynomial 53, [36, 75, 16], ⟨58, true, (212169/500000)⟩⟩, ⟨.polynomial 54, [7, 76, 56], ⟨18, true, (32453/62500)⟩⟩, ⟨.polynomial 55, [19, 72, 68], ⟨234, true, (7629/25000)⟩⟩, ⟨.polynomial 56, [18, 36, 61], ⟨125, true, (113897/250000)⟩⟩]
def state30 : List Endpoint := [⟨125, true, (113897/250000)⟩, ⟨234, true, (7629/25000)⟩, ⟨18, true, (32453/62500)⟩, ⟨58, true, (212169/500000)⟩, ⟨15, true, (90199/250000)⟩, ⟨14, true, (9943/25000)⟩, ⟨137, true, (62907/500000)⟩, ⟨17, true, (111237/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 57, [9, 73, 59], ⟨128, true, (522163/1000000)⟩⟩, ⟨.polynomial 59, [71, 68, 12], ⟨349, true, (356413/1000000)⟩⟩, ⟨.polynomial 95, [20, 8, 64], ⟨135, true, (286589/500000)⟩⟩, ⟨.polynomial 61, [9, 34, 60], ⟨139, true, (85217/200000)⟩⟩, ⟨.polynomial 62, [67, 21, 64], ⟨146, true, (93637/250000)⟩⟩, ⟨.polynomial 63, [68, 21, 63], ⟨148, true, (88003/200000)⟩⟩, ⟨.polynomial 64, [68, 21, 66], ⟨156, true, (401887/1000000)⟩⟩, ⟨.polynomial 65, [69, 21, 65], ⟨158, true, (92721/200000)⟩⟩]
def state31 : List Endpoint := [⟨158, true, (92721/200000)⟩, ⟨156, true, (401887/1000000)⟩, ⟨148, true, (88003/200000)⟩, ⟨146, true, (93637/250000)⟩, ⟨139, true, (85217/200000)⟩, ⟨135, true, (286589/500000)⟩, ⟨349, true, (356413/1000000)⟩, ⟨128, true, (522163/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 68, [73, 44, 72, 2, 51], ⟨489, true, (173737/1000000)⟩⟩, ⟨.polynomial 69, [89, 70, 13, 73, 52], ⟨59, true, (32487/200000)⟩⟩, ⟨.polynomial 70, [86, 71, 10, 74, 53], ⟨259, true, (93647/500000)⟩⟩, ⟨.polynomial 5, [83, 72, 8, 75, 54], ⟨359, true, (211737/1000000)⟩⟩, ⟨.polynomial 71, [53, 73, 76, 5, 55], ⟨569, true, (77441/500000)⟩⟩, ⟨.polynomial 72, [78, 74, 77, 5, 56], ⟨589, true, (42291/250000)⟩⟩, ⟨.polynomial 96, [19, 72, 16, 77, 59], ⟨17, true, (28313/250000)⟩⟩, ⟨.polynomial 7, [90, 73, 14, 78, 60], ⟨127, true, (65307/500000)⟩⟩]
def state32 : List Endpoint := [⟨127, true, (65307/500000)⟩, ⟨17, true, (28313/250000)⟩, ⟨589, true, (42291/250000)⟩, ⟨569, true, (77441/500000)⟩, ⟨359, true, (211737/1000000)⟩, ⟨259, true, (93647/500000)⟩, ⟨59, true, (32487/200000)⟩, ⟨489, true, (173737/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 8, [87, 77, 12, 82, 64], ⟨149, true, (5347/40000)⟩⟩, ⟨.polynomial 100, [45, 76, 96, 11, 70], ⟨468, true, (23349/250000)⟩⟩, ⟨.polynomial 74, [21, 77, 97, 10, 71], ⟨568, true, (27417/250000)⟩⟩, ⟨.polynomial 97, [42, 98, 45, 31, 96, 29, 70], ⟨36, true, (113041/1000000)⟩⟩, ⟨.polynomial 20, [15, 98, 80, 54, 83, 52, 72], ⟨467, true, (96881/500000)⟩⟩, ⟨.polynomial 75, [80, 19, 45, 91, 46, 90, 70], ⟨689, true, (28257/250000)⟩⟩, ⟨.polynomial 76, [102, 18, 86, 44, 12, 93, 70], ⟨49, true, (125539/500000)⟩⟩, ⟨.polynomial 77, [53, 45, 101, 94, 0, 29, 70], ⟨47, true, (204243/1000000)⟩⟩]
def state33 : List Endpoint := [⟨47, true, (204243/1000000)⟩, ⟨49, true, (125539/500000)⟩, ⟨689, true, (28257/250000)⟩, ⟨467, true, (96881/500000)⟩, ⟨36, true, (113041/1000000)⟩, ⟨568, true, (27417/250000)⟩, ⟨468, true, (23349/250000)⟩, ⟨149, true, (5347/40000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 79, [23, 91, 48, 45, 51, 92, 74], ⟨136, true, (71249/500000)⟩⟩, ⟨.polynomial 98, [106, 8, 29, 23, 47, 89, 73], ⟨49, true, (266401/1000000)⟩⟩, ⟨.polynomial 84, [111, 85, 100, 28, 38, 20, 77], ⟨46, true, (67083/500000)⟩⟩, ⟨.polynomial 99, [40, 29, 105, 19, 17, 85, 71], ⟨57, true, (163571/1000000)⟩⟩, ⟨.polynomial 27, [109, 53, 32, 95, 50, 15, 76], ⟨69, true, (9327/31250)⟩⟩, ⟨.polynomial 101, [113, 86, 29, 107, 112, 42, 83], ⟨279, true, (103597/1000000)⟩⟩, ⟨.polynomial 30, [111, 87, 27, 108, 52, 43, 84], ⟨379, true, (213369/1000000)⟩⟩, ⟨.polynomial 85, [24, 109, 41, 44, 71, 88, 85], ⟨679, true, (70717/500000)⟩⟩]
def state34 : List Endpoint := [⟨679, true, (70717/500000)⟩, ⟨379, true, (213369/1000000)⟩, ⟨279, true, (103597/1000000)⟩, ⟨69, true, (9327/31250)⟩, ⟨57, true, (163571/1000000)⟩, ⟨46, true, (67083/500000)⟩, ⟨49, true, (266401/1000000)⟩, ⟨136, true, (71249/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨679, true, (70717/500000)⟩, ⟨379, true, (213369/1000000)⟩, ⟨279, true, (103597/1000000)⟩, ⟨69, true, (9327/31250)⟩, ⟨57, true, (163571/1000000)⟩, ⟨46, true, (67083/500000)⟩, ⟨49, true, (266401/1000000)⟩, ⟨136, true, (71249/500000)⟩, ⟨47, true, (204243/1000000)⟩, ⟨689, true, (28257/250000)⟩, ⟨467, true, (96881/500000)⟩, ⟨36, true, (113041/1000000)⟩, ⟨568, true, (27417/250000)⟩, ⟨468, true, (23349/250000)⟩, ⟨149, true, (5347/40000)⟩, ⟨127, true, (65307/500000)⟩, ⟨17, true, (28313/250000)⟩, ⟨589, true, (42291/250000)⟩, ⟨569, true, (77441/500000)⟩, ⟨359, true, (211737/1000000)⟩, ⟨259, true, (93647/500000)⟩, ⟨489, true, (173737/1000000)⟩, ⟨158, true, (92721/200000)⟩, ⟨156, true, (401887/1000000)⟩, ⟨148, true, (88003/200000)⟩, ⟨135, true, (286589/500000)⟩, ⟨349, true, (356413/1000000)⟩, ⟨128, true, (522163/1000000)⟩, ⟨234, true, (7629/25000)⟩, ⟨18, true, (32453/62500)⟩, ⟨58, true, (212169/500000)⟩, ⟨137, true, (62907/500000)⟩, ⟨27, true, (53473/500000)⟩, ⟨16, true, (5207/15625)⟩, ⟨469, true, (170413/1000000)⟩, ⟨579, true, (52617/500000)⟩, ⟨257, true, (232643/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨456, true, (6733/62500)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267687/500000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 29, 30, 31, 33, 34, 35, 38, 40, 42, 43, 45, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 86, [22, 76, 29, 35, 30, 55, 52], ⟨789, true, (103957/500000)⟩⟩, ⟨.polynomial 31, [71, 56, 65, 2, 70, 36, 47], ⟨479, true, (126493/1000000)⟩⟩, ⟨.polynomial 32, [10, 18, 63], ⟨14, true, (82099/200000)⟩⟩, ⟨.polynomial 33, [8, 80, 16], ⟨48, true, (160281/500000)⟩⟩, ⟨.polynomial 34, [8, 20, 64], ⟨15, true, (369823/1000000)⟩⟩, ⟨.polynomial 35, [43, 82, 17], ⟨58, true, (85481/200000)⟩⟩, ⟨.polynomial 87, [22, 82, 61], ⟨19, true, (74813/250000)⟩⟩, ⟨.polynomial 88, [43, 22, 67], ⟨125, true, (456257/1000000)⟩⟩]
def state35 : List Endpoint := [⟨125, true, (456257/1000000)⟩, ⟨19, true, (74813/250000)⟩, ⟨58, true, (85481/200000)⟩, ⟨15, true, (369823/1000000)⟩, ⟨48, true, (160281/500000)⟩, ⟨14, true, (82099/200000)⟩, ⟨479, true, (126493/1000000)⟩, ⟨789, true, (103957/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 37, [23, 10, 63], ⟨129, true, (327211/1000000)⟩⟩, ⟨.polynomial 89, [56, 77, 16], ⟨146, false, (640997/1000000)⟩⟩, ⟨.polynomial 102, [57, 50, 34], ⟨138, false, (17137/25000)⟩⟩, ⟨.polynomial 40, [18, 77, 68], ⟨138, true, (164249/500000)⟩⟩, ⟨.polynomial 41, [73, 22, 70], ⟨146, true, (189881/500000)⟩⟩, ⟨.polynomial 91, [71, 68, 13], ⟨169, true, (163717/500000)⟩⟩, ⟨.polynomial 44, [70, 69, 13], ⟨189, true, (196957/500000)⟩⟩, ⟨.polynomial 48, [43], ⟨123, true, (7629/25000)⟩⟩]
def state36 : List Endpoint := [⟨123, true, (7629/25000)⟩, ⟨189, true, (196957/500000)⟩, ⟨169, true, (163717/500000)⟩, ⟨146, true, (189881/500000)⟩, ⟨138, true, (164249/500000)⟩, ⟨138, false, (17137/25000)⟩, ⟨146, false, (640997/1000000)⟩, ⟨129, true, (327211/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 49, [11], ⟨13, true, (369823/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [70, 30, 94, 22, 101, 45, 92], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,8, true⟩, [69, 75, 95, 51, 14, 42], ⟨468, true, (93937/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [70, 76, 96, 52, 13, 41], ⟨568, true, (55023/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [70, 75, 96, 36, 102, 12, 40], ⟨257, true, (59559/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [71, 76, 97, 37, 101, 90, 47], ⟨347, true, (422351/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [72, 77, 98, 38, 101, 47, 41], ⟨357, true, (17937/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [73, 78, 99, 39, 34, 30, 88], ⟨367, true, (107921/1000000)⟩⟩]
def state37 : List Endpoint := [⟨367, true, (107921/1000000)⟩, ⟨357, true, (17937/50000)⟩, ⟨347, true, (422351/1000000)⟩, ⟨257, true, (59559/250000)⟩, ⟨568, true, (55023/500000)⟩, ⟨468, true, (93937/1000000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨13, true, (369823/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [74, 79, 100, 40, 29, 11, 58], ⟨467, true, (196337/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [75, 80, 101, 41, 21, 49, 46], ⟨478, true, (13119/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [76, 81, 102, 42, 64, 49, 44], ⟨567, true, (222873/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [77, 82, 103, 43, 21, 49, 44], ⟨578, true, (143879/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,8, true⟩, [75, 89, 59, 6, 68, 17], ⟨378, false, (110019/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [76, 90, 60, 7, 48, 91, 88], ⟨579, true, (52799/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [67, 5, 6, 98, 114, 113, 62], ⟨26, true, (108541/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [2, 85, 97, 7, 57, 29, 52], ⟨469, true, (21829/125000)⟩⟩]
def state38 : List Endpoint := [⟨469, true, (21829/125000)⟩, ⟨26, true, (108541/1000000)⟩, ⟨579, true, (52799/500000)⟩, ⟨378, false, (110019/200000)⟩, ⟨578, true, (143879/500000)⟩, ⟨567, true, (222873/1000000)⟩, ⟨478, true, (13119/50000)⟩, ⟨467, true, (196337/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨469, true, (21829/125000)⟩, ⟨26, true, (108541/1000000)⟩, ⟨579, true, (52799/500000)⟩, ⟨578, true, (143879/500000)⟩, ⟨567, true, (222873/1000000)⟩, ⟨478, true, (13119/50000)⟩, ⟨467, true, (196337/1000000)⟩, ⟨357, true, (17937/50000)⟩, ⟨257, true, (59559/250000)⟩, ⟨568, true, (55023/500000)⟩, ⟨468, true, (93937/1000000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨13, true, (369823/1000000)⟩, ⟨123, true, (7629/25000)⟩, ⟨189, true, (196957/500000)⟩, ⟨169, true, (163717/500000)⟩, ⟨138, true, (164249/500000)⟩, ⟨146, false, (640997/1000000)⟩, ⟨129, true, (327211/1000000)⟩, ⟨19, true, (74813/250000)⟩, ⟨14, true, (82099/200000)⟩, ⟨479, true, (126493/1000000)⟩, ⟨379, true, (213369/1000000)⟩, ⟨69, true, (9327/31250)⟩, ⟨57, true, (163571/1000000)⟩, ⟨46, true, (67083/500000)⟩, ⟨49, true, (266401/1000000)⟩, ⟨47, true, (204243/1000000)⟩, ⟨689, true, (28257/250000)⟩, ⟨149, true, (5347/40000)⟩, ⟨127, true, (65307/500000)⟩, ⟨128, true, (522163/1000000)⟩, ⟨18, true, (32453/62500)⟩, ⟨347, false, (1297/2000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨456, true, (6733/62500)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267687/500000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 25, 29, 30, 33, 35, 36, 37, 38, 40, 41, 46, 47, 59, 61, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [40, 28, 61, 62, 12, 32, 19], ⟨16, true, (340463/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [41, 29, 62, 63, 14, 32, 19], ⟨126, true, (16869/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [19, 56, 8, 59, 81, 79, 3], ⟨27, true, (107061/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [42, 55, 8, 60, 23, 35], ⟨17, true, (11483/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [43, 56, 9, 61, 69, 20], ⟨137, true, (63143/500000)⟩⟩, ⟨.polynomial 93, [32, 1, 62], ⟨14, true, (412073/1000000)⟩⟩, ⟨.polynomial 103, [31, 79, 16], ⟨48, true, (321103/1000000)⟩⟩, ⟨.polynomial 94, [31, 3, 63], ⟨15, true, (371401/1000000)⟩⟩]
def state39 : List Endpoint := [⟨15, true, (371401/1000000)⟩, ⟨48, true, (321103/1000000)⟩, ⟨14, true, (412073/1000000)⟩, ⟨137, true, (63143/500000)⟩, ⟨17, true, (11483/100000)⟩, ⟨27, true, (107061/1000000)⟩, ⟨126, true, (16869/50000)⟩, ⟨16, true, (340463/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 53, [42, 81, 17], ⟨58, true, (427783/1000000)⟩⟩, ⟨.polynomial 54, [8, 82, 62], ⟨18, true, (526463/1000000)⟩⟩, ⟨.polynomial 55, [21, 78, 74], ⟨234, true, (305203/1000000)⟩⟩, ⟨.polynomial 56, [19, 41, 67], ⟨125, true, (9237/20000)⟩⟩, ⟨.polynomial 57, [10, 79, 65], ⟨128, true, (26169/50000)⟩⟩, ⟨.polynomial 59, [77, 74, 13], ⟨349, true, (45079/125000)⟩⟩, ⟨.polynomial 95, [21, 9, 70], ⟨135, true, (289013/500000)⟩⟩, ⟨.polynomial 61, [10, 37, 66], ⟨139, true, (86531/200000)⟩⟩]
def state40 : List Endpoint := [⟨139, true, (86531/200000)⟩, ⟨135, true, (289013/500000)⟩, ⟨349, true, (45079/125000)⟩, ⟨128, true, (26169/50000)⟩, ⟨125, true, (9237/20000)⟩, ⟨234, true, (305203/1000000)⟩, ⟨18, true, (526463/1000000)⟩, ⟨58, true, (427783/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 62, [73, 22, 70], ⟨146, true, (382337/1000000)⟩⟩, ⟨.polynomial 63, [74, 22, 69], ⟨148, true, (22419/50000)⟩⟩, ⟨.polynomial 64, [74, 22, 72], ⟨156, true, (408873/1000000)⟩⟩, ⟨.polynomial 65, [75, 22, 71], ⟨158, true, (236879/500000)⟩⟩, ⟨.polynomial 68, [79, 49, 78, 2, 57], ⟨489, true, (176899/1000000)⟩⟩, ⟨.polynomial 69, [95, 76, 13, 79, 58], ⟨59, true, (82829/500000)⟩⟩, ⟨.polynomial 70, [92, 77, 10, 80, 59], ⟨259, true, (189197/1000000)⟩⟩, ⟨.polynomial 5, [89, 78, 8, 81, 60], ⟨359, true, (21321/100000)⟩⟩]
def state41 : List Endpoint := [⟨359, true, (21321/100000)⟩, ⟨259, true, (189197/1000000)⟩, ⟨59, true, (82829/500000)⟩, ⟨489, true, (176899/1000000)⟩, ⟨158, true, (236879/500000)⟩, ⟨156, true, (408873/1000000)⟩, ⟨148, true, (22419/50000)⟩, ⟨146, true, (382337/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 71, [59, 79, 82, 5, 61], ⟨569, true, (78503/500000)⟩⟩, ⟨.polynomial 72, [84, 80, 83, 5, 62], ⟨589, true, (172249/1000000)⟩⟩, ⟨.polynomial 96, [20, 78, 16, 83, 65], ⟨17, true, (28979/250000)⟩⟩, ⟨.polynomial 7, [96, 79, 14, 84, 66], ⟨127, true, (32691/250000)⟩⟩, ⟨.polynomial 8, [93, 83, 12, 88, 70], ⟨149, true, (134601/1000000)⟩⟩, ⟨.polynomial 100, [22, 82, 102, 11, 76], ⟨468, true, (95037/1000000)⟩⟩, ⟨.polynomial 74, [21, 83, 103, 10, 77], ⟨568, true, (111347/1000000)⟩⟩, ⟨.polynomial 97, [44, 104, 47, 32, 102, 30, 76], ⟨36, true, (114463/1000000)⟩⟩]
def state42 : List Endpoint := [⟨36, true, (114463/1000000)⟩, ⟨568, true, (111347/1000000)⟩, ⟨468, true, (95037/1000000)⟩, ⟨149, true, (134601/1000000)⟩, ⟨127, true, (32691/250000)⟩, ⟨17, true, (28979/250000)⟩, ⟨589, true, (172249/1000000)⟩, ⟨569, true, (78503/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 20, [15, 104, 86, 58, 89, 55, 78], ⟨467, true, (203249/1000000)⟩⟩, ⟨.polynomial 75, [86, 19, 47, 97, 48, 96, 76], ⟨689, true, (57401/500000)⟩⟩, ⟨.polynomial 77, [55, 46, 106, 99, 60, 29, 75], ⟨47, true, (210093/1000000)⟩⟩, ⟨.polynomial 79, [22, 96, 49, 46, 53, 97, 79], ⟨136, true, (143823/1000000)⟩⟩, ⟨.polynomial 98, [111, 7, 28, 22, 48, 94, 78], ⟨49, true, (68567/250000)⟩⟩, ⟨.polynomial 84, [116, 90, 105, 27, 38, 19, 82], ⟨46, true, (17021/125000)⟩⟩, ⟨.polynomial 99, [40, 28, 110, 18, 16, 90, 76], ⟨57, true, (5211/31250)⟩⟩, ⟨.polynomial 27, [114, 54, 31, 100, 51, 14, 81], ⟨69, true, (152827/500000)⟩⟩]
def state43 : List Endpoint := [⟨69, true, (152827/500000)⟩, ⟨57, true, (5211/31250)⟩, ⟨46, true, (17021/125000)⟩, ⟨49, true, (68567/250000)⟩, ⟨136, true, (143823/1000000)⟩, ⟨47, true, (210093/1000000)⟩, ⟨689, true, (57401/500000)⟩, ⟨467, true, (203249/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨69, true, (152827/500000)⟩, ⟨57, true, (5211/31250)⟩, ⟨46, true, (17021/125000)⟩, ⟨49, true, (68567/250000)⟩, ⟨136, true, (143823/1000000)⟩, ⟨47, true, (210093/1000000)⟩, ⟨689, true, (57401/500000)⟩, ⟨467, true, (203249/1000000)⟩, ⟨36, true, (114463/1000000)⟩, ⟨568, true, (111347/1000000)⟩, ⟨468, true, (95037/1000000)⟩, ⟨149, true, (134601/1000000)⟩, ⟨127, true, (32691/250000)⟩, ⟨17, true, (28979/250000)⟩, ⟨589, true, (172249/1000000)⟩, ⟨569, true, (78503/500000)⟩, ⟨359, true, (21321/100000)⟩, ⟨259, true, (189197/1000000)⟩, ⟨489, true, (176899/1000000)⟩, ⟨158, true, (236879/500000)⟩, ⟨156, true, (408873/1000000)⟩, ⟨148, true, (22419/50000)⟩, ⟨135, true, (289013/500000)⟩, ⟨349, true, (45079/125000)⟩, ⟨128, true, (26169/50000)⟩, ⟨125, true, (9237/20000)⟩, ⟨234, true, (305203/1000000)⟩, ⟨18, true, (526463/1000000)⟩, ⟨58, true, (427783/1000000)⟩, ⟨137, true, (63143/500000)⟩, ⟨27, true, (107061/1000000)⟩, ⟨16, true, (340463/1000000)⟩, ⟨579, true, (52799/500000)⟩, ⟨257, true, (59559/250000)⟩, ⟨13, true, (369823/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨456, true, (6733/62500)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267687/500000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨34, true, (21586590322219/62750000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 35, 37, 39, 42, 48, 52, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 101, [80, 53, 25, 74, 79, 32, 50], ⟨279, true, (104531/1000000)⟩⟩, ⟨.polynomial 30, [78, 54, 23, 75, 35, 33, 51], ⟨379, true, (108031/500000)⟩⟩, ⟨.polynomial 85, [22, 76, 33, 34, 38, 55, 52], ⟨679, true, (35939/250000)⟩⟩, ⟨.polynomial 86, [22, 77, 30, 35, 31, 56, 53], ⟨789, true, (211271/1000000)⟩⟩, ⟨.polynomial 31, [72, 57, 66, 2, 71, 36, 48], ⟨479, true, (127161/1000000)⟩⟩, ⟨.polynomial 32, [10, 18, 64], ⟨14, true, (419009/1000000)⟩⟩, ⟨.polynomial 33, [8, 81, 16], ⟨48, true, (64841/200000)⟩⟩, ⟨.polynomial 34, [8, 20, 65], ⟨15, true, (93917/250000)⟩⟩]
def state44 : List Endpoint := [⟨15, true, (93917/250000)⟩, ⟨48, true, (64841/200000)⟩, ⟨14, true, (419009/1000000)⟩, ⟨479, true, (127161/1000000)⟩, ⟨789, true, (211271/1000000)⟩, ⟨679, true, (35939/250000)⟩, ⟨379, true, (108031/500000)⟩, ⟨279, true, (104531/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 35, [44, 83, 17], ⟨58, true, (107271/250000)⟩⟩, ⟨.polynomial 87, [22, 83, 62], ⟨19, true, (75479/250000)⟩⟩, ⟨.polynomial 88, [43, 22, 68], ⟨125, true, (231/500)⟩⟩, ⟨.polynomial 37, [23, 10, 64], ⟨129, true, (65659/200000)⟩⟩, ⟨.polynomial 89, [57, 78, 16], ⟨146, false, (79959/125000)⟩⟩, ⟨.polynomial 102, [58, 51, 34], ⟨138, false, (135423/200000)⟩⟩, ⟨.polynomial 40, [18, 78, 69], ⟨138, true, (329823/1000000)⟩⟩, ⟨.polynomial 41, [74, 22, 71], ⟨146, true, (389249/1000000)⟩⟩]
def state45 : List Endpoint := [⟨146, true, (389249/1000000)⟩, ⟨138, true, (329823/1000000)⟩, ⟨138, false, (135423/200000)⟩, ⟨146, false, (79959/125000)⟩, ⟨129, true, (65659/200000)⟩, ⟨125, true, (231/500)⟩, ⟨19, true, (75479/250000)⟩, ⟨58, true, (107271/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 91, [72, 69, 13], ⟨169, true, (82439/250000)⟩⟩, ⟨.polynomial 44, [71, 70, 13], ⟨189, true, (397271/1000000)⟩⟩, ⟨.polynomial 48, [44], ⟨123, true, (305203/1000000)⟩⟩, ⟨.polynomial 49, [11], ⟨13, true, (93917/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [71, 30, 95, 22, 102, 46, 93], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,8, true⟩, [70, 76, 96, 52, 14, 42], ⟨468, true, (4771/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [71, 77, 97, 53, 13, 41], ⟨568, true, (27877/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [71, 76, 97, 36, 103, 12, 40], ⟨257, true, (240057/1000000)⟩⟩]
def state46 : List Endpoint := [⟨257, true, (240057/1000000)⟩, ⟨568, true, (27877/250000)⟩, ⟨468, true, (4771/50000)⟩, ⟨236, true, (14901/125000)⟩, ⟨13, true, (93917/250000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨189, true, (397271/1000000)⟩, ⟨169, true, (82439/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [72, 77, 98, 37, 102, 91, 47], ⟨347, true, (84711/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [73, 78, 99, 38, 102, 47, 41], ⟨357, true, (360621/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [74, 79, 100, 39, 34, 30, 89], ⟨367, true, (108511/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [75, 80, 101, 40, 20, 48, 45], ⟨478, true, (133381/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [76, 81, 102, 41, 64, 48, 43], ⟨567, true, (45117/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [77, 82, 103, 42, 20, 48, 43], ⟨578, true, (146029/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,8, true⟩, [75, 89, 59, 5, 68, 16], ⟨378, false, (543587/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [76, 90, 60, 6, 47, 91, 88], ⟨579, true, (52877/500000)⟩⟩]
def state47 : List Endpoint := [⟨579, true, (52877/500000)⟩, ⟨378, false, (543587/1000000)⟩, ⟨578, true, (146029/500000)⟩, ⟨567, true, (45117/200000)⟩, ⟨478, true, (133381/500000)⟩, ⟨367, true, (108511/1000000)⟩, ⟨357, true, (360621/1000000)⟩, ⟨347, true, (84711/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [67, 39, 5, 98, 114, 113, 62], ⟨26, true, (13579/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [2, 85, 97, 6, 56, 28, 51], ⟨469, true, (177033/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [76, 40, 97, 98, 14, 61, 24], ⟨16, true, (344451/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [77, 41, 98, 99, 16, 59, 23], ⟨126, true, (337721/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [23, 92, 43, 95, 117, 115, 3], ⟨27, true, (107103/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [78, 91, 9, 96, 31, 64], ⟨17, true, (116773/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [79, 92, 10, 97, 105, 23], ⟨137, true, (2529/20000)⟩⟩, ⟨.polynomial 93, [44, 1, 98], ⟨14, true, (209933/500000)⟩⟩]
def state48 : List Endpoint := [⟨14, true, (209933/500000)⟩, ⟨137, true, (2529/20000)⟩, ⟨17, true, (116773/1000000)⟩, ⟨27, true, (107103/1000000)⟩, ⟨126, true, (337721/1000000)⟩, ⟨16, true, (344451/1000000)⟩, ⟨469, true, (177033/1000000)⟩, ⟨26, true, (13579/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨14, true, (209933/500000)⟩, ⟨137, true, (2529/20000)⟩, ⟨17, true, (116773/1000000)⟩, ⟨27, true, (107103/1000000)⟩, ⟨126, true, (337721/1000000)⟩, ⟨16, true, (344451/1000000)⟩, ⟨469, true, (177033/1000000)⟩, ⟨26, true, (13579/125000)⟩, ⟨579, true, (52877/500000)⟩, ⟨578, true, (146029/500000)⟩, ⟨567, true, (45117/200000)⟩, ⟨478, true, (133381/500000)⟩, ⟨357, true, (360621/1000000)⟩, ⟨257, true, (240057/1000000)⟩, ⟨568, true, (27877/250000)⟩, ⟨468, true, (4771/50000)⟩, ⟨236, true, (14901/125000)⟩, ⟨13, true, (93917/250000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨189, true, (397271/1000000)⟩, ⟨169, true, (82439/250000)⟩, ⟨146, true, (389249/1000000)⟩, ⟨138, true, (329823/1000000)⟩, ⟨129, true, (65659/200000)⟩, ⟨479, true, (127161/1000000)⟩, ⟨379, true, (108031/500000)⟩, ⟨69, true, (152827/500000)⟩, ⟨57, true, (5211/31250)⟩, ⟨46, true, (17021/125000)⟩, ⟨49, true, (68567/250000)⟩, ⟨149, true, (134601/1000000)⟩, ⟨127, true, (32691/250000)⟩, ⟨347, false, (1297/2000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨456, true, (6733/62500)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267687/500000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 35, 38, 40, 41, 42, 43, 51, 52, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 103, [28, 72, 15], ⟨48, true, (81147/250000)⟩⟩, ⟨.polynomial 94, [28, 3, 56], ⟨15, true, (15061/40000)⟩⟩, ⟨.polynomial 53, [35, 74, 16], ⟨58, true, (85849/200000)⟩⟩, ⟨.polynomial 54, [8, 75, 55], ⟨18, true, (530451/1000000)⟩⟩, ⟨.polynomial 55, [20, 71, 67], ⟨234, true, (38151/125000)⟩⟩, ⟨.polynomial 56, [18, 36, 60], ⟨125, true, (463821/1000000)⟩⟩, ⟨.polynomial 57, [10, 72, 58], ⟨128, true, (523721/1000000)⟩⟩, ⟨.polynomial 59, [70, 67, 13], ⟨349, true, (363033/1000000)⟩⟩]
def state49 : List Endpoint := [⟨349, true, (363033/1000000)⟩, ⟨128, true, (523721/1000000)⟩, ⟨125, true, (463821/1000000)⟩, ⟨234, true, (38151/125000)⟩, ⟨18, true, (530451/1000000)⟩, ⟨58, true, (85849/200000)⟩, ⟨15, true, (15061/40000)⟩, ⟨48, true, (81147/250000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 95, [20, 9, 63], ⟨135, true, (580071/1000000)⟩⟩, ⟨.polynomial 61, [10, 34, 59], ⟨139, true, (54439/125000)⟩⟩, ⟨.polynomial 63, [66, 21, 61], ⟨148, true, (226381/500000)⟩⟩, ⟨.polynomial 64, [66, 21, 64], ⟨156, true, (82317/200000)⟩⟩, ⟨.polynomial 65, [67, 21, 63], ⟨158, true, (239029/500000)⟩⟩, ⟨.polynomial 68, [71, 43, 70, 2, 49], ⟨489, true, (11157/62500)⟩⟩, ⟨.polynomial 69, [87, 68, 12, 71, 50], ⟨59, true, (10451/62500)⟩⟩, ⟨.polynomial 70, [84, 69, 9, 72, 51], ⟨259, true, (47449/250000)⟩⟩]
def state50 : List Endpoint := [⟨259, true, (47449/250000)⟩, ⟨59, true, (10451/62500)⟩, ⟨489, true, (11157/62500)⟩, ⟨158, true, (239029/500000)⟩, ⟨156, true, (82317/200000)⟩, ⟨148, true, (226381/500000)⟩, ⟨139, true, (54439/125000)⟩, ⟨135, true, (580071/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 5, [81, 70, 7, 73, 52], ⟨359, true, (26729/125000)⟩⟩, ⟨.polynomial 71, [51, 71, 74, 5, 53], ⟨569, true, (15783/100000)⟩⟩, ⟨.polynomial 72, [76, 72, 75, 5, 54], ⟨589, true, (43389/250000)⟩⟩, ⟨.polynomial 96, [19, 70, 15, 75, 57], ⟨17, true, (117371/1000000)⟩⟩, ⟨.polynomial 7, [88, 71, 13, 76, 58], ⟨127, true, (65403/500000)⟩⟩, ⟨.polynomial 8, [85, 75, 11, 80, 62], ⟨149, true, (33751/250000)⟩⟩, ⟨.polynomial 100, [21, 74, 94, 11, 68], ⟨468, true, (12001/125000)⟩⟩, ⟨.polynomial 74, [20, 75, 95, 10, 69], ⟨568, true, (112059/1000000)⟩⟩]
def state51 : List Endpoint := [⟨568, true, (112059/1000000)⟩, ⟨468, true, (12001/125000)⟩, ⟨149, true, (33751/250000)⟩, ⟨127, true, (65403/500000)⟩, ⟨17, true, (117371/1000000)⟩, ⟨589, true, (43389/250000)⟩, ⟨569, true, (15783/100000)⟩, ⟨359, true, (26729/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 97, [42, 96, 46, 31, 94, 29, 68], ⟨36, true, (115119/1000000)⟩⟩, ⟨.polynomial 20, [46, 96, 78, 54, 81, 51, 70], ⟨467, true, (51991/250000)⟩⟩, ⟨.polynomial 75, [78, 18, 45, 89, 46, 88, 68], ⟨689, true, (5783/50000)⟩⟩, ⟨.polynomial 77, [51, 44, 98, 91, 56, 28, 67], ⟨47, true, (106517/500000)⟩⟩, ⟨.polynomial 79, [21, 88, 47, 44, 51, 89, 71], ⟨136, true, (144433/1000000)⟩⟩, ⟨.polynomial 98, [103, 7, 27, 21, 46, 86, 70], ⟨49, true, (139137/500000)⟩⟩, ⟨.polynomial 84, [107, 82, 97, 26, 37, 19, 74], ⟨46, true, (13723/100000)⟩⟩, ⟨.polynomial 99, [39, 27, 102, 18, 16, 82, 68], ⟨57, true, (10517/62500)⟩⟩]
def state52 : List Endpoint := [⟨57, true, (10517/62500)⟩, ⟨46, true, (13723/100000)⟩, ⟨49, true, (139137/500000)⟩, ⟨136, true, (144433/1000000)⟩, ⟨47, true, (106517/500000)⟩, ⟨689, true, (5783/50000)⟩, ⟨467, true, (51991/250000)⟩, ⟨36, true, (115119/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 27, [106, 52, 30, 92, 49, 14, 73], ⟨69, true, (38627/125000)⟩⟩, ⟨.polynomial 101, [109, 83, 27, 104, 108, 41, 80], ⟨279, true, (10483/100000)⟩⟩, ⟨.polynomial 30, [108, 84, 25, 105, 51, 42, 81], ⟨379, true, (108687/500000)⟩⟩, ⟨.polynomial 85, [23, 106, 40, 43, 68, 85, 82], ⟨679, true, (72429/500000)⟩⟩, ⟨.polynomial 86, [23, 107, 32, 44, 33, 86, 83], ⟨789, true, (106423/500000)⟩⟩, ⟨.polynomial 31, [102, 87, 96, 2, 101, 45, 78], ⟨479, true, (127469/1000000)⟩⟩, ⟨.polynomial 104, [13, 7, 101], ⟨34, true, (345349/1000000)⟩⟩, ⟨.polynomial 32, [11, 19, 95], ⟨14, true, (84681/200000)⟩⟩]
def state53 : List Endpoint := [⟨14, true, (84681/200000)⟩, ⟨34, true, (345349/1000000)⟩, ⟨479, true, (127469/1000000)⟩, ⟨789, true, (106423/500000)⟩, ⟨679, true, (72429/500000)⟩, ⟨379, true, (108687/500000)⟩, ⟨279, true, (10483/100000)⟩, ⟨69, true, (38627/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨14, true, (84681/200000)⟩, ⟨34, true, (345349/1000000)⟩, ⟨479, true, (127469/1000000)⟩, ⟨789, true, (106423/500000)⟩, ⟨679, true, (72429/500000)⟩, ⟨379, true, (108687/500000)⟩, ⟨279, true, (10483/100000)⟩, ⟨69, true, (38627/125000)⟩, ⟨57, true, (10517/62500)⟩, ⟨46, true, (13723/100000)⟩, ⟨49, true, (139137/500000)⟩, ⟨136, true, (144433/1000000)⟩, ⟨47, true, (106517/500000)⟩, ⟨689, true, (5783/50000)⟩, ⟨467, true, (51991/250000)⟩, ⟨36, true, (115119/1000000)⟩, ⟨568, true, (112059/1000000)⟩, ⟨468, true, (12001/125000)⟩, ⟨149, true, (33751/250000)⟩, ⟨127, true, (65403/500000)⟩, ⟨17, true, (117371/1000000)⟩, ⟨589, true, (43389/250000)⟩, ⟨569, true, (15783/100000)⟩, ⟨359, true, (26729/125000)⟩, ⟨259, true, (47449/250000)⟩, ⟨489, true, (11157/62500)⟩, ⟨158, true, (239029/500000)⟩, ⟨156, true, (82317/200000)⟩, ⟨148, true, (226381/500000)⟩, ⟨135, true, (580071/1000000)⟩, ⟨349, true, (363033/1000000)⟩, ⟨128, true, (523721/1000000)⟩, ⟨234, true, (38151/125000)⟩, ⟨18, true, (530451/1000000)⟩, ⟨137, true, (2529/20000)⟩, ⟨27, true, (107103/1000000)⟩, ⟨16, true, (344451/1000000)⟩, ⟨257, true, (240057/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨456, true, (6733/62500)⟩, ⟨348, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267687/500000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 35, 36, 41, 43, 45, 53, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 33, [9, 78, 17], ⟨48, true, (163119/500000)⟩⟩, ⟨.polynomial 34, [9, 21, 62], ⟨15, true, (378643/1000000)⟩⟩, ⟨.polynomial 35, [41, 80, 18], ⟨58, true, (107449/250000)⟩⟩, ⟨.polynomial 87, [23, 80, 59], ⟨19, true, (303371/1000000)⟩⟩, ⟨.polynomial 88, [41, 23, 65], ⟨125, true, (463863/1000000)⟩⟩, ⟨.polynomial 37, [24, 11, 61], ⟨129, true, (82159/250000)⟩⟩, ⟨.polynomial 89, [54, 75, 17], ⟨146, false, (319531/500000)⟩⟩, ⟨.polynomial 102, [55, 48, 35], ⟨138, false, (672733/1000000)⟩⟩]
def state54 : List Endpoint := [⟨138, false, (672733/1000000)⟩, ⟨146, false, (319531/500000)⟩, ⟨129, true, (82159/250000)⟩, ⟨125, true, (463863/1000000)⟩, ⟨19, true, (303371/1000000)⟩, ⟨58, true, (107449/250000)⟩, ⟨15, true, (378643/1000000)⟩, ⟨48, true, (163119/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 40, [19, 75, 66], ⟨138, true, (330433/1000000)⟩⟩, ⟨.polynomial 41, [71, 23, 68], ⟨146, true, (98491/250000)⟩⟩, ⟨.polynomial 91, [69, 66, 14], ⟨169, true, (165429/500000)⟩⟩, ⟨.polynomial 44, [68, 67, 14], ⟨189, true, (199423/500000)⟩⟩, ⟨.polynomial 48, [44], ⟨123, true, (38151/125000)⟩⟩, ⟨.polynomial 49, [11], ⟨13, true, (378643/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [68, 31, 92, 23, 98, 46, 90], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,8, true⟩, [67, 73, 93, 51, 14, 43], ⟨468, true, (24053/250000)⟩⟩]
def state55 : List Endpoint := [⟨468, true, (24053/250000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨13, true, (378643/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨189, true, (199423/500000)⟩, ⟨169, true, (165429/500000)⟩, ⟨146, true, (98491/250000)⟩, ⟨138, true, (330433/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [68, 74, 94, 52, 13, 42], ⟨568, true, (112127/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [68, 73, 94, 37, 99, 12, 41], ⟨257, true, (60167/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [69, 74, 95, 38, 19, 88, 48], ⟨347, true, (424951/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [70, 75, 96, 39, 99, 48, 42], ⟨357, true, (72283/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [71, 76, 97, 40, 35, 31, 86], ⟨367, true, (54391/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [72, 77, 98, 41, 20, 49, 46], ⟨478, true, (269059/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [73, 78, 99, 42, 61, 49, 44], ⟨567, true, (226637/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [74, 79, 100, 43, 20, 49, 44], ⟨578, true, (293879/1000000)⟩⟩]
def state56 : List Endpoint := [⟨578, true, (293879/1000000)⟩, ⟨567, true, (226637/1000000)⟩, ⟨478, true, (269059/1000000)⟩, ⟨367, true, (54391/500000)⟩, ⟨357, true, (72283/200000)⟩, ⟨347, true, (424951/1000000)⟩, ⟨257, true, (60167/250000)⟩, ⟨568, true, (112127/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,8, true⟩, [72, 86, 58, 5, 65, 16], ⟨378, false, (270111/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [73, 87, 59, 6, 48, 88, 85], ⟨579, true, (5291/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [64, 40, 5, 95, 110, 109, 61], ⟨26, true, (1698/15625)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [2, 82, 94, 6, 57, 29, 52], ⟨469, true, (178299/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [73, 41, 94, 95, 14, 61, 24], ⟨16, true, (173297/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [74, 42, 95, 96, 16, 60, 23], ⟨126, true, (337817/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [23, 89, 44, 92, 113, 111, 3], ⟨27, true, (53561/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [75, 88, 9, 93, 31, 64], ⟨17, true, (7363/62500)⟩⟩]
def state57 : List Endpoint := [⟨17, true, (7363/62500)⟩, ⟨27, true, (53561/500000)⟩, ⟨126, true, (337817/1000000)⟩, ⟨16, true, (173297/500000)⟩, ⟨469, true, (178299/1000000)⟩, ⟨26, true, (1698/15625)⟩, ⟨579, true, (5291/50000)⟩, ⟨378, false, (270111/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨17, true, (7363/62500)⟩, ⟨27, true, (53561/500000)⟩, ⟨126, true, (337817/1000000)⟩, ⟨16, true, (173297/500000)⟩, ⟨469, true, (178299/1000000)⟩, ⟨26, true, (1698/15625)⟩, ⟨579, true, (5291/50000)⟩, ⟨578, true, (293879/1000000)⟩, ⟨567, true, (226637/1000000)⟩, ⟨478, true, (269059/1000000)⟩, ⟨357, true, (72283/200000)⟩, ⟨257, true, (60167/250000)⟩, ⟨568, true, (112127/1000000)⟩, ⟨468, true, (24053/250000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨13, true, (378643/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨189, true, (199423/500000)⟩, ⟨169, true, (165429/500000)⟩, ⟨146, true, (98491/250000)⟩, ⟨138, true, (330433/1000000)⟩, ⟨129, true, (82159/250000)⟩, ⟨479, true, (127469/1000000)⟩, ⟨379, true, (108687/500000)⟩, ⟨69, true, (38627/125000)⟩, ⟨57, true, (10517/62500)⟩, ⟨46, true, (13723/100000)⟩, ⟨49, true, (139137/500000)⟩, ⟨47, true, (106517/500000)⟩, ⟨149, true, (33751/250000)⟩, ⟨127, true, (65403/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨456, true, (6733/62500)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267687/500000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 34, 37, 39, 40, 41, 42, 44, 50, 51, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [36, 48, 9, 53, 61, 20], ⟨137, true, (5061/40000)⟩⟩, ⟨.polynomial 93, [29, 1, 54], ⟨14, true, (211921/500000)⟩⟩, ⟨.polynomial 103, [28, 71, 15], ⟨48, true, (163221/500000)⟩⟩, ⟨.polynomial 94, [28, 3, 55], ⟨15, true, (9477/25000)⟩⟩, ⟨.polynomial 53, [36, 73, 16], ⟨58, true, (53733/125000)⟩⟩, ⟨.polynomial 54, [8, 74, 54], ⟨18, true, (266297/500000)⟩⟩, ⟨.polynomial 55, [20, 70, 66], ⟨234, true, (305209/1000000)⟩⟩, ⟨.polynomial 56, [18, 37, 59], ⟨125, true, (232237/500000)⟩⟩]
def state58 : List Endpoint := [⟨125, true, (232237/500000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨18, true, (266297/500000)⟩, ⟨58, true, (53733/125000)⟩, ⟨15, true, (9477/25000)⟩, ⟨48, true, (163221/500000)⟩, ⟨14, true, (211921/500000)⟩, ⟨137, true, (5061/40000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 57, [10, 71, 57], ⟨128, true, (523817/1000000)⟩⟩, ⟨.polynomial 59, [69, 66, 13], ⟨349, true, (364299/1000000)⟩⟩, ⟨.polynomial 95, [20, 9, 62], ⟨135, true, (29047/50000)⟩⟩, ⟨.polynomial 61, [10, 34, 58], ⟨139, true, (436899/1000000)⟩⟩, ⟨.polynomial 63, [65, 21, 60], ⟨148, true, (455059/1000000)⟩⟩, ⟨.polynomial 64, [65, 21, 63], ⟨156, true, (412637/1000000)⟩⟩, ⟨.polynomial 65, [66, 21, 62], ⟨158, true, (479879/1000000)⟩⟩, ⟨.polynomial 68, [70, 44, 69, 2, 49], ⟨489, true, (44833/250000)⟩⟩]
def state59 : List Endpoint := [⟨489, true, (44833/250000)⟩, ⟨158, true, (479879/1000000)⟩, ⟨156, true, (412637/1000000)⟩, ⟨148, true, (455059/1000000)⟩, ⟨139, true, (436899/1000000)⟩, ⟨135, true, (29047/50000)⟩, ⟨349, true, (364299/1000000)⟩, ⟨128, true, (523817/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 69, [86, 67, 12, 70, 50], ⟨59, true, (20999/125000)⟩⟩, ⟨.polynomial 70, [83, 68, 9, 71, 51], ⟨259, true, (94997/500000)⟩⟩, ⟨.polynomial 5, [80, 69, 7, 72, 52], ⟨359, true, (13381/62500)⟩⟩, ⟨.polynomial 71, [52, 70, 73, 5, 53], ⟨569, true, (3163/20000)⟩⟩, ⟨.polynomial 72, [75, 71, 74, 5, 54], ⟨589, true, (17411/100000)⟩⟩, ⟨.polynomial 96, [19, 69, 15, 74, 57], ⟨17, true, (118127/1000000)⟩⟩, ⟨.polynomial 7, [87, 70, 13, 75, 58], ⟨127, true, (65409/500000)⟩⟩, ⟨.polynomial 8, [84, 74, 11, 79, 62], ⟨149, true, (135199/1000000)⟩⟩]
def state60 : List Endpoint := [⟨149, true, (135199/1000000)⟩, ⟨127, true, (65409/500000)⟩, ⟨17, true, (118127/1000000)⟩, ⟨589, true, (17411/100000)⟩, ⟨569, true, (3163/20000)⟩, ⟨359, true, (13381/62500)⟩, ⟨259, true, (94997/500000)⟩, ⟨59, true, (20999/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 100, [21, 73, 93, 11, 68], ⟨468, true, (96521/1000000)⟩⟩, ⟨.polynomial 74, [20, 74, 94, 10, 69], ⟨568, true, (2809/25000)⟩⟩, ⟨.polynomial 97, [42, 95, 46, 31, 93, 29, 68], ⟨36, true, (115453/1000000)⟩⟩, ⟨.polynomial 20, [46, 95, 77, 54, 80, 51, 70], ⟨467, true, (52639/250000)⟩⟩, ⟨.polynomial 75, [77, 18, 45, 88, 46, 87, 68], ⟨689, true, (58039/500000)⟩⟩, ⟨.polynomial 77, [51, 44, 97, 90, 56, 28, 67], ⟨47, true, (42903/200000)⟩⟩, ⟨.polynomial 79, [21, 87, 47, 44, 51, 88, 71], ⟨136, true, (72347/500000)⟩⟩, ⟨.polynomial 98, [102, 7, 27, 21, 46, 85, 70], ⟨49, true, (140157/500000)⟩⟩]
def state61 : List Endpoint := [⟨49, true, (140157/500000)⟩, ⟨136, true, (72347/500000)⟩, ⟨47, true, (42903/200000)⟩, ⟨689, true, (58039/500000)⟩, ⟨467, true, (52639/250000)⟩, ⟨36, true, (115453/1000000)⟩, ⟨568, true, (2809/25000)⟩, ⟨468, true, (96521/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 84, [106, 81, 96, 26, 37, 19, 74], ⟨46, true, (137789/1000000)⟩⟩, ⟨.polynomial 99, [39, 27, 101, 18, 16, 81, 68], ⟨57, true, (169001/1000000)⟩⟩, ⟨.polynomial 27, [105, 52, 30, 91, 49, 14, 73], ⟨69, true, (155317/500000)⟩⟩, ⟨.polynomial 101, [108, 82, 27, 103, 107, 41, 80], ⟨279, true, (26233/250000)⟩⟩, ⟨.polynomial 30, [107, 83, 25, 104, 51, 42, 81], ⟨379, true, (218011/1000000)⟩⟩, ⟨.polynomial 85, [23, 105, 40, 43, 69, 84, 82], ⟨679, true, (18173/125000)⟩⟩, ⟨.polynomial 86, [23, 106, 32, 44, 33, 85, 83], ⟨789, true, (213587/1000000)⟩⟩, ⟨.polynomial 31, [101, 86, 95, 2, 100, 45, 78], ⟨479, true, (127611/1000000)⟩⟩]
def state62 : List Endpoint := [⟨479, true, (127611/1000000)⟩, ⟨789, true, (213587/1000000)⟩, ⟨679, true, (18173/125000)⟩, ⟨379, true, (218011/1000000)⟩, ⟨279, true, (26233/250000)⟩, ⟨69, true, (155317/500000)⟩, ⟨57, true, (169001/1000000)⟩, ⟨46, true, (137789/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨479, true, (127611/1000000)⟩, ⟨789, true, (213587/1000000)⟩, ⟨679, true, (18173/125000)⟩, ⟨379, true, (218011/1000000)⟩, ⟨279, true, (26233/250000)⟩, ⟨69, true, (155317/500000)⟩, ⟨57, true, (169001/1000000)⟩, ⟨46, true, (137789/1000000)⟩, ⟨49, true, (140157/500000)⟩, ⟨136, true, (72347/500000)⟩, ⟨47, true, (42903/200000)⟩, ⟨689, true, (58039/500000)⟩, ⟨467, true, (52639/250000)⟩, ⟨36, true, (115453/1000000)⟩, ⟨568, true, (2809/25000)⟩, ⟨468, true, (96521/1000000)⟩, ⟨149, true, (135199/1000000)⟩, ⟨127, true, (65409/500000)⟩, ⟨17, true, (118127/1000000)⟩, ⟨589, true, (17411/100000)⟩, ⟨569, true, (3163/20000)⟩, ⟨359, true, (13381/62500)⟩, ⟨259, true, (94997/500000)⟩, ⟨489, true, (44833/250000)⟩, ⟨158, true, (479879/1000000)⟩, ⟨156, true, (412637/1000000)⟩, ⟨148, true, (455059/1000000)⟩, ⟨135, true, (29047/50000)⟩, ⟨349, true, (364299/1000000)⟩, ⟨128, true, (523817/1000000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨18, true, (266297/500000)⟩, ⟨137, true, (5061/40000)⟩, ⟨27, true, (53561/500000)⟩, ⟨16, true, (173297/500000)⟩, ⟨257, true, (60167/250000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨456, true, (6733/62500)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267687/500000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 39, 41, 43, 51, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 104, [13, 7, 66], ⟨34, true, (173121/500000)⟩⟩, ⟨.polynomial 32, [11, 19, 60], ⟨14, true, (212821/500000)⟩⟩, ⟨.polynomial 33, [9, 77, 17], ⟨48, true, (32731/100000)⟩⟩, ⟨.polynomial 34, [9, 21, 61], ⟨15, true, (11879/31250)⟩⟩, ⟨.polynomial 35, [42, 79, 18], ⟨58, true, (430097/1000000)⟩⟩, ⟨.polynomial 87, [23, 79, 58], ⟨19, true, (304127/1000000)⟩⟩, ⟨.polynomial 88, [41, 23, 64], ⟨125, true, (232243/500000)⟩⟩, ⟨.polynomial 37, [24, 11, 60], ⟨129, true, (263/800)⟩⟩]
def state63 : List Endpoint := [⟨129, true, (263/800)⟩, ⟨125, true, (232243/500000)⟩, ⟨19, true, (304127/1000000)⟩, ⟨58, true, (430097/1000000)⟩, ⟨15, true, (11879/31250)⟩, ⟨48, true, (32731/100000)⟩, ⟨14, true, (212821/500000)⟩, ⟨34, true, (173121/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 89, [54, 74, 17], ⟨146, false, (638801/1000000)⟩⟩, ⟨.polynomial 40, [18, 73, 64], ⟨138, true, (165347/500000)⟩⟩, ⟨.polynomial 41, [69, 22, 66], ⟨146, true, (99139/250000)⟩⟩, ⟨.polynomial 91, [67, 64, 13], ⟨169, true, (41423/125000)⟩⟩, ⟨.polynomial 44, [66, 65, 13], ⟨189, true, (399587/1000000)⟩⟩, ⟨.polynomial 48, [43], ⟨123, true, (305209/1000000)⟩⟩, ⟨.polynomial 49, [10], ⟨13, true, (11879/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,8, true⟩, [65, 70, 90, 49, 12, 41], ⟨468, true, (24157/250000)⟩⟩]
def state64 : List Endpoint := [⟨468, true, (24157/250000)⟩, ⟨13, true, (11879/31250)⟩, ⟨123, true, (305209/1000000)⟩, ⟨189, true, (399587/1000000)⟩, ⟨169, true, (41423/125000)⟩, ⟨146, true, (99139/250000)⟩, ⟨138, true, (165347/500000)⟩, ⟨146, false, (638801/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [66, 71, 91, 50, 11, 40], ⟨568, true, (112389/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [66, 70, 91, 35, 96, 10, 39], ⟨257, true, (240883/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [67, 71, 92, 36, 17, 85, 46], ⟨347, true, (85157/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [68, 72, 93, 37, 96, 46, 40], ⟨357, true, (45219/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [69, 73, 94, 38, 33, 29, 83], ⟨367, true, (10891/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [70, 74, 95, 39, 18, 47, 44], ⟨478, true, (1081/4000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [71, 75, 96, 40, 60, 47, 42], ⟨567, true, (45409/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [72, 76, 97, 41, 18, 47, 42], ⟨578, true, (294651/1000000)⟩⟩]
def state65 : List Endpoint := [⟨578, true, (294651/1000000)⟩, ⟨567, true, (45409/200000)⟩, ⟨478, true, (1081/4000)⟩, ⟨367, true, (10891/100000)⟩, ⟨357, true, (45219/125000)⟩, ⟨347, true, (85157/200000)⟩, ⟨257, true, (240883/1000000)⟩, ⟨568, true, (112389/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [70, 13, 33, 90, 52, 40], ⟨469, true, (89583/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [71, 84, 57, 6, 46, 85, 82], ⟨579, true, (13231/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [63, 38, 5, 92, 107, 106, 59], ⟨26, true, (108691/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [70, 38, 90, 91, 12, 58, 21], ⟨16, true, (69541/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [71, 39, 91, 92, 14, 57, 20], ⟨126, true, (168923/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [20, 85, 41, 88, 109, 107, 2], ⟨27, true, (107131/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [72, 84, 8, 89, 28, 61], ⟨17, true, (118349/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [73, 85, 9, 90, 98, 21], ⟨137, true, (126557/1000000)⟩⟩]
def state66 : List Endpoint := [⟨137, true, (126557/1000000)⟩, ⟨17, true, (118349/1000000)⟩, ⟨27, true, (107131/1000000)⟩, ⟨126, true, (168923/500000)⟩, ⟨16, true, (69541/200000)⟩, ⟨26, true, (108691/1000000)⟩, ⟨579, true, (13231/125000)⟩, ⟨469, true, (89583/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨137, true, (126557/1000000)⟩, ⟨17, true, (118349/1000000)⟩, ⟨27, true, (107131/1000000)⟩, ⟨126, true, (168923/500000)⟩, ⟨16, true, (69541/200000)⟩, ⟨26, true, (108691/1000000)⟩, ⟨579, true, (13231/125000)⟩, ⟨469, true, (89583/500000)⟩, ⟨578, true, (294651/1000000)⟩, ⟨567, true, (45409/200000)⟩, ⟨478, true, (1081/4000)⟩, ⟨357, true, (45219/125000)⟩, ⟨257, true, (240883/1000000)⟩, ⟨568, true, (112389/1000000)⟩, ⟨468, true, (24157/250000)⟩, ⟨13, true, (11879/31250)⟩, ⟨123, true, (305209/1000000)⟩, ⟨189, true, (399587/1000000)⟩, ⟨169, true, (41423/125000)⟩, ⟨146, true, (99139/250000)⟩, ⟨138, true, (165347/500000)⟩, ⟨129, true, (263/800)⟩, ⟨479, true, (127611/1000000)⟩, ⟨379, true, (218011/1000000)⟩, ⟨69, true, (155317/500000)⟩, ⟨57, true, (169001/1000000)⟩, ⟨46, true, (137789/1000000)⟩, ⟨49, true, (140157/500000)⟩, ⟨47, true, (42903/200000)⟩, ⟨149, true, (135199/1000000)⟩, ⟨127, true, (65409/500000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨456, true, (6733/62500)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267687/500000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 32, 35, 37, 38, 39, 40, 42, 48, 49, 62, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 93, [28, 1, 55], ⟨14, true, (53233/125000)⟩⟩, ⟨.polynomial 103, [27, 72, 15], ⟨48, true, (327417/1000000)⟩⟩, ⟨.polynomial 94, [27, 3, 56], ⟨15, true, (7607/20000)⟩⟩, ⟨.polynomial 53, [37, 74, 16], ⟨58, true, (215063/500000)⟩⟩, ⟨.polynomial 54, [8, 75, 55], ⟨18, true, (106741/200000)⟩⟩, ⟨.polynomial 56, [17, 35, 59], ⟨125, true, (464701/1000000)⟩⟩, ⟨.polynomial 57, [9, 71, 57], ⟨128, true, (261923/500000)⟩⟩, ⟨.polynomial 59, [69, 66, 14], ⟨349, true, (182583/500000)⟩⟩]
def state67 : List Endpoint := [⟨349, true, (182583/500000)⟩, ⟨128, true, (261923/500000)⟩, ⟨125, true, (464701/1000000)⟩, ⟨18, true, (106741/200000)⟩, ⟨58, true, (215063/500000)⟩, ⟨15, true, (7607/20000)⟩, ⟨48, true, (327417/1000000)⟩, ⟨14, true, (53233/125000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 95, [19, 8, 62], ⟨135, true, (581309/1000000)⟩⟩, ⟨.polynomial 61, [9, 32, 58], ⟨139, true, (6837/15625)⟩⟩, ⟨.polynomial 63, [65, 20, 60], ⟨148, true, (73/160)⟩⟩, ⟨.polynomial 64, [65, 20, 63], ⟨156, true, (82609/200000)⟩⟩, ⟨.polynomial 65, [66, 20, 62], ⟨158, true, (480651/1000000)⟩⟩, ⟨.polynomial 105, [75, 42, 5, 32, 55], ⟨469, true, (89779/500000)⟩⟩, ⟨.polynomial 68, [71, 43, 70, 3, 50], ⟨489, true, (89877/500000)⟩⟩, ⟨.polynomial 69, [87, 68, 12, 71, 51], ⟨59, true, (84189/500000)⟩⟩]
def state68 : List Endpoint := [⟨59, true, (84189/500000)⟩, ⟨489, true, (89877/500000)⟩, ⟨469, true, (89779/500000)⟩, ⟨158, true, (480651/1000000)⟩, ⟨156, true, (82609/200000)⟩, ⟨148, true, (73/160)⟩, ⟨139, true, (6837/15625)⟩, ⟨135, true, (581309/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 70, [84, 69, 10, 72, 52], ⟨259, true, (190063/1000000)⟩⟩, ⟨.polynomial 5, [81, 70, 8, 73, 53], ⟨359, true, (3347/15625)⟩⟩, ⟨.polynomial 71, [53, 71, 74, 6, 54], ⟨569, true, (79137/500000)⟩⟩, ⟨.polynomial 72, [76, 72, 75, 6, 55], ⟨589, true, (21793/125000)⟩⟩, ⟨.polynomial 96, [19, 70, 15, 75, 58], ⟨17, true, (59257/500000)⟩⟩, ⟨.polynomial 7, [88, 71, 14, 76, 59], ⟨127, true, (65411/500000)⟩⟩, ⟨.polynomial 8, [85, 75, 12, 80, 63], ⟨149, true, (135293/1000000)⟩⟩, ⟨.polynomial 100, [21, 74, 94, 12, 69], ⟨468, true, (96789/1000000)⟩⟩]
def state69 : List Endpoint := [⟨468, true, (96789/1000000)⟩, ⟨149, true, (135293/1000000)⟩, ⟨127, true, (65411/500000)⟩, ⟨17, true, (59257/500000)⟩, ⟨589, true, (21793/125000)⟩, ⟨569, true, (79137/500000)⟩, ⟨359, true, (3347/15625)⟩, ⟨259, true, (190063/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 74, [20, 75, 95, 11, 70], ⟨568, true, (14061/125000)⟩⟩, ⟨.polynomial 97, [41, 96, 45, 30, 94, 29, 69], ⟨36, true, (57809/500000)⟩⟩, ⟨.polynomial 20, [45, 96, 78, 53, 81, 50, 71], ⟨467, true, (211897/1000000)⟩⟩, ⟨.polynomial 75, [78, 19, 44, 89, 45, 88, 69], ⟨689, true, (23261/200000)⟩⟩, ⟨.polynomial 77, [50, 43, 98, 91, 55, 28, 68], ⟨47, true, (43051/200000)⟩⟩, ⟨.polynomial 79, [22, 88, 46, 61, 50, 89, 72], ⟨136, true, (14481/100000)⟩⟩, ⟨.polynomial 98, [103, 7, 27, 22, 45, 86, 71], ⟨49, true, (281433/1000000)⟩⟩, ⟨.polynomial 84, [107, 82, 97, 26, 36, 20, 75], ⟨46, true, (138077/1000000)⟩⟩]
def state70 : List Endpoint := [⟨46, true, (138077/1000000)⟩, ⟨49, true, (281433/1000000)⟩, ⟨136, true, (14481/100000)⟩, ⟨47, true, (43051/200000)⟩, ⟨689, true, (23261/200000)⟩, ⟨467, true, (211897/1000000)⟩, ⟨36, true, (57809/500000)⟩, ⟨568, true, (14061/125000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 99, [38, 27, 102, 19, 16, 82, 69], ⟨57, true, (169349/1000000)⟩⟩, ⟨.polynomial 27, [106, 51, 30, 92, 48, 14, 74], ⟨69, true, (77853/250000)⟩⟩, ⟨.polynomial 101, [109, 83, 28, 104, 108, 40, 81], ⟨279, true, (13121/125000)⟩⟩, ⟨.polynomial 30, [108, 84, 26, 105, 50, 41, 82], ⟨379, true, (218317/1000000)⟩⟩, ⟨.polynomial 85, [24, 106, 40, 42, 70, 85, 83], ⟨679, true, (29127/200000)⟩⟩, ⟨.polynomial 86, [24, 107, 32, 43, 33, 86, 84], ⟨789, true, (213933/1000000)⟩⟩, ⟨.polynomial 31, [102, 87, 96, 2, 101, 44, 79], ⟨479, true, (31919/250000)⟩⟩, ⟨.polynomial 104, [13, 7, 101], ⟨34, true, (69339/200000)⟩⟩]
def state71 : List Endpoint := [⟨34, true, (69339/200000)⟩, ⟨479, true, (31919/250000)⟩, ⟨789, true, (213933/1000000)⟩, ⟨679, true, (29127/200000)⟩, ⟨379, true, (218317/1000000)⟩, ⟨279, true, (13121/125000)⟩, ⟨69, true, (77853/250000)⟩, ⟨57, true, (169349/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨34, true, (69339/200000)⟩, ⟨479, true, (31919/250000)⟩, ⟨789, true, (213933/1000000)⟩, ⟨679, true, (29127/200000)⟩, ⟨379, true, (218317/1000000)⟩, ⟨279, true, (13121/125000)⟩, ⟨69, true, (77853/250000)⟩, ⟨57, true, (169349/1000000)⟩, ⟨46, true, (138077/1000000)⟩, ⟨49, true, (281433/1000000)⟩, ⟨136, true, (14481/100000)⟩, ⟨47, true, (43051/200000)⟩, ⟨689, true, (23261/200000)⟩, ⟨467, true, (211897/1000000)⟩, ⟨36, true, (57809/500000)⟩, ⟨568, true, (14061/125000)⟩, ⟨468, true, (96789/1000000)⟩, ⟨149, true, (135293/1000000)⟩, ⟨127, true, (65411/500000)⟩, ⟨17, true, (59257/500000)⟩, ⟨589, true, (21793/125000)⟩, ⟨569, true, (79137/500000)⟩, ⟨359, true, (3347/15625)⟩, ⟨259, true, (190063/1000000)⟩, ⟨489, true, (89877/500000)⟩, ⟨469, true, (89779/500000)⟩, ⟨158, true, (480651/1000000)⟩, ⟨156, true, (82609/200000)⟩, ⟨148, true, (73/160)⟩, ⟨135, true, (581309/1000000)⟩, ⟨128, true, (261923/500000)⟩, ⟨18, true, (106741/200000)⟩, ⟨137, true, (126557/1000000)⟩, ⟨27, true, (107131/1000000)⟩, ⟨16, true, (69541/200000)⟩, ⟨257, true, (240883/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨456, true, (6733/62500)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267687/500000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 33, 35, 40, 42, 44, 52, 56, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 32, [11, 19, 61], ⟨14, true, (426769/1000000)⟩⟩, ⟨.polynomial 33, [9, 78, 17], ⟨48, true, (163933/500000)⟩⟩, ⟨.polynomial 34, [9, 21, 62], ⟨15, true, (380863/1000000)⟩⟩, ⟨.polynomial 35, [43, 80, 18], ⟨58, true, (17209/40000)⟩⟩, ⟨.polynomial 87, [23, 80, 59], ⟨19, true, (152257/500000)⟩⟩, ⟨.polynomial 88, [40, 23, 65], ⟨125, true, (92941/200000)⟩⟩, ⟨.polynomial 37, [24, 11, 61], ⟨129, true, (32879/100000)⟩⟩, ⟨.polynomial 89, [55, 75, 17], ⟨146, false, (127737/200000)⟩⟩]
def state72 : List Endpoint := [⟨146, false, (127737/200000)⟩, ⟨129, true, (32879/100000)⟩, ⟨125, true, (92941/200000)⟩, ⟨19, true, (152257/500000)⟩, ⟨58, true, (17209/40000)⟩, ⟨15, true, (380863/1000000)⟩, ⟨48, true, (163933/500000)⟩, ⟨14, true, (426769/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 39, [76, 73, 33], ⟨349, true, (182779/500000)⟩⟩, ⟨.polynomial 40, [19, 75, 66], ⟨138, true, (33081/100000)⟩⟩, ⟨.polynomial 41, [71, 23, 68], ⟨146, true, (397897/1000000)⟩⟩, ⟨.polynomial 91, [69, 66, 14], ⟨169, true, (66327/200000)⟩⟩, ⟨.polynomial 44, [68, 67, 14], ⟨189, true, (399933/1000000)⟩⟩, ⟨.polynomial 49, [10], ⟨13, true, (380863/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,8, true⟩, [66, 71, 91, 48, 12, 42], ⟨468, true, (24211/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [67, 72, 92, 49, 11, 41], ⟨568, true, (9/80)⟩⟩]
def state73 : List Endpoint := [⟨568, true, (9/80)⟩, ⟨468, true, (24211/250000)⟩, ⟨13, true, (380863/1000000)⟩, ⟨189, true, (399933/1000000)⟩, ⟨169, true, (66327/200000)⟩, ⟨146, true, (397897/1000000)⟩, ⟨138, true, (33081/100000)⟩, ⟨349, true, (182779/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [67, 71, 92, 35, 97, 10, 39], ⟨257, true, (240963/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [68, 72, 93, 36, 17, 86, 8], ⟨347, true, (426377/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [69, 73, 94, 37, 97, 47, 40], ⟨357, true, (72379/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [70, 74, 95, 38, 33, 29, 84], ⟨367, true, (10897/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [71, 75, 96, 39, 18, 48, 44], ⟨478, true, (135433/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [72, 76, 97, 40, 61, 48, 42], ⟨567, true, (56801/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [73, 77, 98, 41, 18, 48, 42], ⟨578, true, (294977/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [71, 12, 33, 91, 14, 40], ⟨469, true, (36061/200000)⟩⟩]
def state74 : List Endpoint := [⟨469, true, (36061/200000)⟩, ⟨578, true, (294977/1000000)⟩, ⟨567, true, (56801/250000)⟩, ⟨478, true, (135433/500000)⟩, ⟨367, true, (10897/100000)⟩, ⟨357, true, (72379/200000)⟩, ⟨347, true, (426377/1000000)⟩, ⟨257, true, (240963/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [72, 85, 56, 6, 46, 86, 83], ⟨579, true, (5293/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [64, 38, 5, 93, 108, 107, 58], ⟨26, true, (1087/10000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [71, 38, 91, 92, 12, 57, 21], ⟨16, true, (174137/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [72, 39, 92, 93, 63, 57, 20], ⟨126, true, (67571/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [20, 86, 41, 89, 110, 108, 2], ⟨27, true, (21427/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [73, 85, 8, 90, 28, 60], ⟨17, true, (59313/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [74, 86, 9, 91, 99, 20], ⟨137, true, (31643/250000)⟩⟩, ⟨.polynomial 93, [42, 1, 92], ⟨14, true, (426881/1000000)⟩⟩]
def state75 : List Endpoint := [⟨14, true, (426881/1000000)⟩, ⟨137, true, (31643/250000)⟩, ⟨17, true, (59313/500000)⟩, ⟨27, true, (21427/200000)⟩, ⟨126, true, (67571/200000)⟩, ⟨16, true, (174137/500000)⟩, ⟨26, true, (1087/10000)⟩, ⟨579, true, (5293/50000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨14, true, (426881/1000000)⟩, ⟨137, true, (31643/250000)⟩, ⟨17, true, (59313/500000)⟩, ⟨27, true, (21427/200000)⟩, ⟨126, true, (67571/200000)⟩, ⟨16, true, (174137/500000)⟩, ⟨26, true, (1087/10000)⟩, ⟨579, true, (5293/50000)⟩, ⟨469, true, (36061/200000)⟩, ⟨578, true, (294977/1000000)⟩, ⟨567, true, (56801/250000)⟩, ⟨478, true, (135433/500000)⟩, ⟨357, true, (72379/200000)⟩, ⟨257, true, (240963/1000000)⟩, ⟨568, true, (9/80)⟩, ⟨468, true, (24211/250000)⟩, ⟨13, true, (380863/1000000)⟩, ⟨189, true, (399933/1000000)⟩, ⟨169, true, (66327/200000)⟩, ⟨146, true, (397897/1000000)⟩, ⟨138, true, (33081/100000)⟩, ⟨129, true, (32879/100000)⟩, ⟨479, true, (31919/250000)⟩, ⟨379, true, (218317/1000000)⟩, ⟨69, true, (77853/250000)⟩, ⟨57, true, (169349/1000000)⟩, ⟨46, true, (138077/1000000)⟩, ⟨49, true, (281433/1000000)⟩, ⟨149, true, (135293/1000000)⟩, ⟨127, true, (65411/500000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨456, true, (6733/62500)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267687/500000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 25, 33, 36, 38, 39, 40, 41, 49, 50, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 103, [26, 71, 15], ⟨48, true, (327921/1000000)⟩⟩, ⟨.polynomial 94, [26, 3, 55], ⟨15, true, (15239/40000)⟩⟩, ⟨.polynomial 53, [36, 73, 16], ⟨58, true, (430237/1000000)⟩⟩, ⟨.polynomial 54, [8, 74, 54], ⟨18, true, (267137/500000)⟩⟩, ⟨.polynomial 56, [17, 33, 58], ⟨125, true, (92957/200000)⟩⟩, ⟨.polynomial 57, [9, 70, 56], ⟨128, true, (104771/200000)⟩⟩, ⟨.polynomial 59, [68, 65, 14], ⟨349, true, (73261/200000)⟩⟩, ⟨.polynomial 95, [19, 8, 61], ⟨135, true, (581467/1000000)⟩⟩]
def state76 : List Endpoint := [⟨135, true, (581467/1000000)⟩, ⟨349, true, (73261/200000)⟩, ⟨128, true, (104771/200000)⟩, ⟨125, true, (92957/200000)⟩, ⟨18, true, (267137/500000)⟩, ⟨58, true, (430237/1000000)⟩, ⟨15, true, (15239/40000)⟩, ⟨48, true, (327921/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 61, [9, 31, 57], ⟨139, true, (437889/1000000)⟩⟩, ⟨.polynomial 63, [64, 20, 59], ⟨148, true, (228433/500000)⟩⟩, ⟨.polynomial 64, [64, 20, 62], ⟨156, true, (103301/250000)⟩⟩, ⟨.polynomial 65, [65, 20, 61], ⟨158, true, (480977/1000000)⟩⟩, ⟨.polynomial 105, [74, 40, 5, 31, 54], ⟨469, true, (45161/250000)⟩⟩, ⟨.polynomial 68, [70, 41, 69, 3, 49], ⟨489, true, (179969/1000000)⟩⟩, ⟨.polynomial 69, [86, 67, 12, 70, 50], ⟨59, true, (21071/125000)⟩⟩, ⟨.polynomial 70, [83, 68, 10, 71, 51], ⟨259, true, (190089/1000000)⟩⟩]
def state77 : List Endpoint := [⟨259, true, (190089/1000000)⟩, ⟨59, true, (21071/125000)⟩, ⟨489, true, (179969/1000000)⟩, ⟨469, true, (45161/250000)⟩, ⟨158, true, (480977/1000000)⟩, ⟨156, true, (103301/250000)⟩, ⟨148, true, (228433/500000)⟩, ⟨139, true, (437889/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 5, [80, 69, 8, 72, 52], ⟨359, true, (13391/62500)⟩⟩, ⟨.polynomial 71, [52, 70, 73, 6, 53], ⟨569, true, (79161/500000)⟩⟩, ⟨.polynomial 72, [75, 71, 74, 6, 54], ⟨589, true, (174443/1000000)⟩⟩, ⟨.polynomial 96, [19, 69, 15, 74, 57], ⟨17, true, (11871/100000)⟩⟩, ⟨.polynomial 7, [87, 70, 14, 75, 58], ⟨127, true, (130823/1000000)⟩⟩, ⟨.polynomial 8, [84, 74, 12, 79, 62], ⟨149, true, (135339/1000000)⟩⟩, ⟨.polynomial 100, [21, 73, 93, 12, 68], ⟨468, true, (96927/1000000)⟩⟩, ⟨.polynomial 74, [20, 74, 94, 11, 69], ⟨568, true, (56271/500000)⟩⟩]
def state78 : List Endpoint := [⟨568, true, (56271/500000)⟩, ⟨468, true, (96927/1000000)⟩, ⟨149, true, (135339/1000000)⟩, ⟨127, true, (130823/1000000)⟩, ⟨17, true, (11871/100000)⟩, ⟨589, true, (174443/1000000)⟩, ⟨569, true, (79161/500000)⟩, ⟨359, true, (13391/62500)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 97, [54, 95, 44, 30, 93, 29, 68], ⟨36, true, (1157/10000)⟩⟩, ⟨.polynomial 20, [44, 95, 77, 52, 80, 49, 70], ⟨467, true, (13287/62500)⟩⟩, ⟨.polynomial 75, [77, 19, 43, 88, 44, 87, 68], ⟨689, true, (116489/1000000)⟩⟩, ⟨.polynomial 77, [49, 43, 97, 90, 54, 28, 67], ⟨47, true, (107819/500000)⟩⟩, ⟨.polynomial 79, [22, 87, 45, 60, 49, 88, 71], ⟨136, true, (144863/1000000)⟩⟩, ⟨.polynomial 98, [102, 7, 27, 22, 45, 85, 70], ⟨49, true, (56459/200000)⟩⟩, ⟨.polynomial 84, [106, 81, 96, 26, 36, 20, 74], ⟨46, true, (69113/500000)⟩⟩, ⟨.polynomial 99, [38, 27, 101, 19, 16, 81, 68], ⟨57, true, (33903/200000)⟩⟩]
def state79 : List Endpoint := [⟨57, true, (33903/200000)⟩, ⟨46, true, (69113/500000)⟩, ⟨49, true, (56459/200000)⟩, ⟨136, true, (144863/1000000)⟩, ⟨47, true, (107819/500000)⟩, ⟨689, true, (116489/1000000)⟩, ⟨467, true, (13287/62500)⟩, ⟨36, true, (1157/10000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 27, [105, 50, 30, 91, 48, 14, 73], ⟨69, true, (62357/200000)⟩⟩, ⟨.polynomial 101, [108, 82, 28, 103, 107, 40, 80], ⟨279, true, (104981/1000000)⟩⟩, ⟨.polynomial 30, [107, 83, 26, 104, 50, 41, 81], ⟨379, true, (6827/31250)⟩⟩, ⟨.polynomial 85, [24, 105, 40, 42, 69, 84, 82], ⟨679, true, (29151/200000)⟩⟩, ⟨.polynomial 86, [24, 106, 32, 43, 33, 85, 83], ⟨789, true, (13381/62500)⟩⟩, ⟨.polynomial 31, [101, 86, 95, 2, 100, 44, 78], ⟨479, true, (127707/1000000)⟩⟩, ⟨.polynomial 104, [13, 7, 100], ⟨34, true, (173463/500000)⟩⟩, ⟨.polynomial 32, [11, 19, 94], ⟨14, true, (106837/250000)⟩⟩]
def state80 : List Endpoint := [⟨14, true, (106837/250000)⟩, ⟨34, true, (173463/500000)⟩, ⟨479, true, (127707/1000000)⟩, ⟨789, true, (13381/62500)⟩, ⟨679, true, (29151/200000)⟩, ⟨379, true, (6827/31250)⟩, ⟨279, true, (104981/1000000)⟩, ⟨69, true, (62357/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨14, true, (106837/250000)⟩, ⟨34, true, (173463/500000)⟩, ⟨479, true, (127707/1000000)⟩, ⟨789, true, (13381/62500)⟩, ⟨679, true, (29151/200000)⟩, ⟨279, true, (104981/1000000)⟩, ⟨69, true, (62357/200000)⟩, ⟨57, true, (33903/200000)⟩, ⟨46, true, (69113/500000)⟩, ⟨49, true, (56459/200000)⟩, ⟨136, true, (144863/1000000)⟩, ⟨47, true, (107819/500000)⟩, ⟨689, true, (116489/1000000)⟩, ⟨467, true, (13287/62500)⟩, ⟨36, true, (1157/10000)⟩, ⟨568, true, (56271/500000)⟩, ⟨468, true, (96927/1000000)⟩, ⟨149, true, (135339/1000000)⟩, ⟨127, true, (130823/1000000)⟩, ⟨17, true, (11871/100000)⟩, ⟨589, true, (174443/1000000)⟩, ⟨569, true, (79161/500000)⟩, ⟨359, true, (13391/62500)⟩, ⟨259, true, (190089/1000000)⟩, ⟨489, true, (179969/1000000)⟩, ⟨469, true, (45161/250000)⟩, ⟨158, true, (480977/1000000)⟩, ⟨156, true, (103301/250000)⟩, ⟨148, true, (228433/500000)⟩, ⟨135, true, (581467/1000000)⟩, ⟨128, true, (104771/200000)⟩, ⟨18, true, (267137/500000)⟩, ⟨137, true, (31643/250000)⟩, ⟨27, true, (21427/200000)⟩, ⟨16, true, (174137/500000)⟩, ⟨257, true, (240963/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5492872547/31500500000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 32, 34, 36, 41, 43, 45, 53, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 33, [8, 73, 16], ⟨48, true, (328153/1000000)⟩⟩, ⟨.polynomial 34, [8, 20, 59], ⟨15, true, (15249/40000)⟩⟩, ⟨.polynomial 35, [42, 75, 17], ⟨58, true, (430279/1000000)⟩⟩, ⟨.polynomial 87, [22, 75, 56], ⟨19, true, (30471/100000)⟩⟩, ⟨.polynomial 88, [39, 22, 62], ⟨125, true, (232393/500000)⟩⟩, ⟨.polynomial 37, [23, 10, 58], ⟨129, true, (82201/250000)⟩⟩, ⟨.polynomial 39, [71, 68, 31], ⟨349, true, (91661/250000)⟩⟩, ⟨.polynomial 40, [17, 70, 62], ⟨138, true, (330863/1000000)⟩⟩]
def state81 : List Endpoint := [⟨138, true, (330863/1000000)⟩, ⟨349, true, (91661/250000)⟩, ⟨129, true, (82201/250000)⟩, ⟨125, true, (232393/500000)⟩, ⟨19, true, (30471/100000)⟩, ⟨58, true, (430279/1000000)⟩, ⟨15, true, (15249/40000)⟩, ⟨48, true, (328153/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 41, [67, 21, 64], ⟨146, true, (6228/15625)⟩⟩, ⟨.polynomial 91, [65, 62, 13], ⟨169, true, (66351/200000)⟩⟩, ⟨.polynomial 44, [64, 63, 13], ⟨189, true, (12503/31250)⟩⟩, ⟨.polynomial 49, [9], ⟨13, true, (15249/40000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,8, true⟩, [62, 67, 85, 46, 11, 40], ⟨468, true, (24239/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [63, 68, 86, 47, 10, 39], ⟨568, true, (112547/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [63, 67, 86, 33, 91, 9, 37], ⟨257, true, (120497/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [64, 68, 87, 34, 16, 81, 8], ⟨347, true, (426801/1000000)⟩⟩]
def state82 : List Endpoint := [⟨347, true, (426801/1000000)⟩, ⟨257, true, (120497/500000)⟩, ⟨568, true, (112547/1000000)⟩, ⟨468, true, (24239/250000)⟩, ⟨13, true, (15249/40000)⟩, ⟨189, true, (12503/31250)⟩, ⟨169, true, (66351/200000)⟩, ⟨146, true, (6228/15625)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [65, 69, 88, 35, 91, 45, 38], ⟨357, true, (361957/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [66, 70, 89, 36, 31, 27, 79], ⟨367, true, (108999/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [67, 71, 90, 37, 17, 46, 42], ⟨478, true, (135591/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [68, 72, 91, 38, 59, 46, 40], ⟨567, true, (45453/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [69, 73, 92, 39, 17, 46, 40], ⟨578, true, (59023/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [67, 12, 31, 86, 14, 38], ⟨469, true, (90547/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [68, 81, 54, 6, 44, 82, 79], ⟨579, true, (21173/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [62, 36, 5, 88, 102, 101, 56], ⟨26, true, (3397/31250)⟩⟩]
def state83 : List Endpoint := [⟨26, true, (3397/31250)⟩, ⟨579, true, (21173/200000)⟩, ⟨469, true, (90547/500000)⟩, ⟨578, true, (59023/200000)⟩, ⟨567, true, (45453/200000)⟩, ⟨478, true, (135591/500000)⟩, ⟨367, true, (108999/1000000)⟩, ⟨357, true, (361957/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨26, true, (3397/31250)⟩, ⟨579, true, (21173/200000)⟩, ⟨469, true, (90547/500000)⟩, ⟨578, true, (59023/200000)⟩, ⟨567, true, (45453/200000)⟩, ⟨478, true, (135591/500000)⟩, ⟨367, true, (108999/1000000)⟩, ⟨357, true, (361957/1000000)⟩, ⟨257, true, (120497/500000)⟩, ⟨568, true, (112547/1000000)⟩, ⟨468, true, (24239/250000)⟩, ⟨13, true, (15249/40000)⟩, ⟨189, true, (12503/31250)⟩, ⟨169, true, (66351/200000)⟩, ⟨146, true, (6228/15625)⟩, ⟨138, true, (330863/1000000)⟩, ⟨129, true, (82201/250000)⟩, ⟨19, true, (30471/100000)⟩, ⟨14, true, (106837/250000)⟩, ⟨479, true, (127707/1000000)⟩, ⟨69, true, (62357/200000)⟩, ⟨57, true, (33903/200000)⟩, ⟨46, true, (69113/500000)⟩, ⟨49, true, (56459/200000)⟩, ⟨47, true, (107819/500000)⟩, ⟨689, true, (116489/1000000)⟩, ⟨149, true, (135339/1000000)⟩, ⟨127, true, (130823/1000000)⟩, ⟨128, true, (104771/200000)⟩, ⟨18, true, (267137/500000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨56, true, (224737/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 24, 26, 30, 31, 32, 33, 35, 36, 41, 42, 54, 55, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [37, 25, 55, 56, 11, 29, 17], ⟨16, true, (43571/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [38, 26, 56, 57, 31, 29, 17], ⟨126, true, (168929/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [38, 49, 7, 54, 20, 31], ⟨17, true, (118767/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [39, 50, 8, 55, 62, 18], ⟨137, true, (63289/500000)⟩⟩, ⟨.polynomial 93, [28, 1, 56], ⟨14, true, (85481/200000)⟩⟩, ⟨.polynomial 103, [27, 71, 15], ⟨48, true, (164091/500000)⟩⟩, ⟨.polynomial 94, [27, 3, 57], ⟨15, true, (190641/500000)⟩⟩, ⟨.polynomial 53, [40, 73, 16], ⟨58, true, (107571/250000)⟩⟩]
def state84 : List Endpoint := [⟨58, true, (107571/250000)⟩, ⟨15, true, (190641/500000)⟩, ⟨48, true, (164091/500000)⟩, ⟨14, true, (85481/200000)⟩, ⟨137, true, (63289/500000)⟩, ⟨17, true, (118767/1000000)⟩, ⟨126, true, (168929/500000)⟩, ⟨16, true, (43571/125000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 54, [7, 74, 56], ⟨18, true, (66821/125000)⟩⟩, ⟨.polynomial 56, [17, 36, 60], ⟨125, true, (464817/1000000)⟩⟩, ⟨.polynomial 57, [8, 71, 58], ⟨128, true, (261929/500000)⟩⟩, ⟨.polynomial 59, [69, 66, 13], ⟨349, true, (183547/500000)⟩⟩, ⟨.polynomial 95, [19, 8, 63], ⟨135, true, (116307/200000)⟩⟩, ⟨.polynomial 106, [19, 69, 58], ⟨378, true, (294999/1000000)⟩⟩, ⟨.polynomial 63, [66, 19, 61], ⟨148, true, (228591/500000)⟩⟩, ⟨.polynomial 64, [66, 19, 64], ⟨156, true, (82653/200000)⟩⟩]
def state85 : List Endpoint := [⟨156, true, (82653/200000)⟩, ⟨148, true, (228591/500000)⟩, ⟨378, true, (294999/1000000)⟩, ⟨135, true, (116307/200000)⟩, ⟨349, true, (183547/500000)⟩, ⟨128, true, (261929/500000)⟩, ⟨125, true, (464817/1000000)⟩, ⟨18, true, (66821/125000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 65, [67, 19, 63], ⟨158, true, (96223/200000)⟩⟩, ⟨.polynomial 105, [75, 43, 5, 31, 56], ⟨469, true, (90649/500000)⟩⟩, ⟨.polynomial 68, [72, 44, 71, 3, 52], ⟨489, true, (180079/1000000)⟩⟩, ⟨.polynomial 69, [86, 69, 12, 72, 53], ⟨59, true, (168661/1000000)⟩⟩, ⟨.polynomial 70, [83, 70, 10, 73, 54], ⟨259, true, (190099/1000000)⟩⟩, ⟨.polynomial 5, [81, 71, 8, 74, 55], ⟨359, true, (214277/1000000)⟩⟩, ⟨.polynomial 96, [17, 69, 13, 74, 58], ⟨17, true, (118811/1000000)⟩⟩, ⟨.polynomial 100, [17, 71, 89, 8, 66], ⟨468, true, (48499/500000)⟩⟩]
def state86 : List Endpoint := [⟨468, true, (48499/500000)⟩, ⟨17, true, (118811/1000000)⟩, ⟨359, true, (214277/1000000)⟩, ⟨259, true, (190099/1000000)⟩, ⟨59, true, (168661/1000000)⟩, ⟨489, true, (180079/1000000)⟩, ⟨469, true, (90649/500000)⟩, ⟨158, true, (96223/200000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨468, true, (48499/500000)⟩, ⟨17, true, (118811/1000000)⟩, ⟨359, true, (214277/1000000)⟩, ⟨259, true, (190099/1000000)⟩, ⟨59, true, (168661/1000000)⟩, ⟨489, true, (180079/1000000)⟩, ⟨469, true, (90649/500000)⟩, ⟨158, true, (96223/200000)⟩, ⟨156, true, (82653/200000)⟩, ⟨148, true, (228591/500000)⟩, ⟨378, true, (294999/1000000)⟩, ⟨135, true, (116307/200000)⟩, ⟨349, true, (183547/500000)⟩, ⟨128, true, (261929/500000)⟩, ⟨18, true, (66821/125000)⟩, ⟨58, true, (107571/250000)⟩, ⟨137, true, (63289/500000)⟩, ⟨16, true, (43571/125000)⟩, ⟨26, true, (3397/31250)⟩, ⟨579, true, (21173/200000)⟩, ⟨13, true, (15249/40000)⟩, ⟨189, true, (12503/31250)⟩, ⟨169, true, (66351/200000)⟩, ⟨146, true, (6228/15625)⟩, ⟨138, true, (330863/1000000)⟩, ⟨129, true, (82201/250000)⟩, ⟨479, true, (127707/1000000)⟩, ⟨69, true, (62357/200000)⟩, ⟨49, true, (56459/200000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (164602196/196878125)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨35, true, (267687/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5492872547/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 20, 23, 24, 25, 35, 36, 37, 38, 39, 40, 43, 44, 47, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 86, 88, 89, 90, 92, 93, 94, 95] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 97, [29, 59, 24, 18, 57, 17, 39], ⟨36, true, (115741/1000000)⟩⟩, ⟨.polynomial 20, [24, 59, 47, 29, 50, 28, 41], ⟨467, true, (106503/500000)⟩⟩, ⟨.polynomial 75, [47, 14, 23, 56, 24, 55, 39], ⟨689, true, (116603/1000000)⟩⟩, ⟨.polynomial 77, [29, 23, 61, 58, 31, 19, 39], ⟨47, true, (215883/1000000)⟩⟩, ⟨.polynomial 79, [17, 55, 25, 35, 29, 56, 42], ⟨136, true, (144887/1000000)⟩⟩, ⟨.polynomial 84, [67, 50, 61, 19, 23, 14, 44], ⟨46, true, (69151/500000)⟩⟩, ⟨.polynomial 99, [25, 20, 64, 13, 10, 50, 39], ⟨57, true, (33919/200000)⟩⟩, ⟨.polynomial 30, [67, 50, 18, 65, 27, 26, 48], ⟨379, true, (43707/200000)⟩⟩]
def state87 : List Endpoint := [⟨379, true, (43707/200000)⟩, ⟨57, true, (33919/200000)⟩, ⟨46, true, (69151/500000)⟩, ⟨136, true, (144887/1000000)⟩, ⟨47, true, (215883/1000000)⟩, ⟨689, true, (116603/1000000)⟩, ⟨467, true, (106503/500000)⟩, ⟨36, true, (115741/1000000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 86, [15, 66, 22, 27, 23, 51, 49], ⟨789, true, (214173/1000000)⟩⟩, ⟨.polynomial 104, [8, 3, 63], ⟨34, true, (347043/1000000)⟩⟩, ⟨.polynomial 32, [6, 11, 59], ⟨14, true, (213847/500000)⟩⟩, ⟨.polynomial 33, [5, 70, 11], ⟨48, true, (3283/10000)⟩⟩, ⟨.polynomial 34, [5, 13, 60], ⟨15, true, (190703/500000)⟩⟩, ⟨.polynomial 87, [14, 71, 56], ⟨19, true, (304811/1000000)⟩⟩, ⟨.polynomial 39, [68, 65, 20], ⟨349, true, (183649/500000)⟩⟩, ⟨.polynomial 40, [10, 67, 60], ⟨138, true, (330887/1000000)⟩⟩]
def state88 : List Endpoint := [⟨138, true, (330887/1000000)⟩, ⟨349, true, (183649/500000)⟩, ⟨19, true, (304811/1000000)⟩, ⟨15, true, (190703/500000)⟩, ⟨48, true, (3283/10000)⟩, ⟨14, true, (213847/500000)⟩, ⟨34, true, (347043/1000000)⟩, ⟨789, true, (214173/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨138, true, (330887/1000000)⟩, ⟨349, true, (183649/500000)⟩, ⟨19, true, (304811/1000000)⟩, ⟨15, true, (190703/500000)⟩, ⟨48, true, (3283/10000)⟩, ⟨14, true, (213847/500000)⟩, ⟨34, true, (347043/1000000)⟩, ⟨789, true, (214173/1000000)⟩, ⟨379, true, (43707/200000)⟩, ⟨57, true, (33919/200000)⟩, ⟨689, true, (116603/1000000)⟩, ⟨467, true, (106503/500000)⟩, ⟨17, true, (118811/1000000)⟩, ⟨359, true, (214277/1000000)⟩, ⟨259, true, (190099/1000000)⟩, ⟨489, true, (180079/1000000)⟩, ⟨156, true, (82653/200000)⟩, ⟨148, true, (228591/500000)⟩, ⟨378, true, (294999/1000000)⟩, ⟨18, true, (66821/125000)⟩, ⟨137, true, (63289/500000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 17, 18, 19, 21, 24, 25, 26, 30, 32, 46, 47, 48, 50, 51, 53, 56, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 77, 79] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 107, [20, 8, 29], ⟨139, true, (438113/1000000)⟩⟩, ⟨.polynomial 108, [38, 37, 11], ⟨389, true, (302603/1000000)⟩⟩, ⟨.polynomial 41, [36, 13, 34], ⟨146, true, (199503/500000)⟩⟩, ⟨.polynomial 44, [33, 32, 10], ⟨189, true, (400173/1000000)⟩⟩, ⟨.polynomial 49, [7], ⟨13, true, (190703/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [32, 34, 47, 17, 11, 45, 6], ⟨347, true, (85409/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [33, 35, 48, 18, 10, 23, 21], ⟨478, true, (16959/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [33, 41, 27, 1, 20, 42, 40], ⟨579, true, (26467/250000)⟩⟩]
def state89 : List Endpoint := [⟨579, true, (26467/250000)⟩, ⟨478, true, (16959/62500)⟩, ⟨347, true, (85409/200000)⟩, ⟨13, true, (190703/500000)⟩, ⟨189, true, (400173/1000000)⟩, ⟨146, true, (199503/500000)⟩, ⟨389, true, (302603/1000000)⟩, ⟨139, true, (438113/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [33, 18, 44, 45, 3, 27, 10], ⟨16, true, (174361/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [33, 39, 2, 43, 14, 28], ⟨17, true, (59423/500000)⟩⟩]
def state90 : List Endpoint := [⟨17, true, (59423/500000)⟩, ⟨16, true, (174361/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-190703/500000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-3283/10000),[])]
def factor2 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-66821/125000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-304811/1000000),[])]
def factor4 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-305209/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-190099/1000000),[])]
def factor6 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-302603/1000000),[])]
def factor7 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor8 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-438113/1000000),[])]
def factor9 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-228591/500000),[])]
def factor10 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-400173/1000000),[])]
def factor11 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-119209/1000000),[])]
def factor14 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-174361/500000),[])]
def factor15 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-82653/200000),[])]
def factor17 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-26467/250000),[])]
def factor18 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-59423/500000),[])]
def factor19 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-85409/200000),[])]
def factor20 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-199503/500000),[])]
def factor21 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-33919/200000),[])]
def factor23 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5]),(-1,[3])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation34
def factor34 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation35
def factor35 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]
def factor36 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation45
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation45
def factor45 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
def factor46 : Polynomial := [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5]), ((-330887/1000000),[])]
def factor47 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]
def factor48 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-294999/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state90, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (190703/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((190703/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (3283/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((3283/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (66821/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((66821/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (304811/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((304811/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (190099/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((190099/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (302603/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((302603/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (438113/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((438113/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (228591/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((228591/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (400173/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((400173/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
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
  · have he := hb (⟨236, true, (119209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((119209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (174361/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((174361/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (82653/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((82653/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (26467/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((26467/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (59423/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((59423/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (85409/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((85409/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (199503/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((199503/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (33919/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((33919/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation35.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation35.rel.index facts true).getD [] = (CoordinateRelation35.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.rel.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation45.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation45.rel.index facts true).getD [] = (CoordinateRelation45.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation45.rel.terms) hs (by decide +kernel) hr
    unfold factor45
    norm_num [CoordinateRelation45.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨138, true, (330887/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,8) false hs (by decide) (by decide +kernel)
    change (((330887/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,8)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (294999/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((294999/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((16381/125000),(232689/1000000)), ((73089/500000),(390507/1000000)), ((11431/15625),(795593/1000000)), ((148463/200000),(767257/1000000)), ((189307/250000),(427667/500000)), ((363457/500000),(368277/500000)), ((185601/250000),(783749/1000000)), ((7047/25000),(346973/1000000)), ((198399/1000000),(249117/1000000)), ((16129/25000),(652113/1000000)), ((94837/100000),1), ((202167/1000000),(12403/40000)), ((30921/62500),(31657/55000)), ((480823/500000),1)]

def box0 : Box := [((31/251),(341927/1000000)), ((31/251),(528279/1000000)), ((267687/500000),(220/251)), ((267687/500000),(220/251)), ((5949/10000),(220/251)), ((658073/1000000),(220/251)), ((418431/1000000),(852577/1000000)), ((31/251),(282819/500000)), ((31/251),(110777/200000)), ((434769/1000000),(156699/200000)), ((713431/1000000),1), ((31/251),(109639/200000)), ((404801/1000000),(31657/55000)), ((713431/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(88269/200000)⟩, ⟨0,5,true,(111731/200000)⟩, ⟨1,11,false,(109639/200000)⟩, ⟨2,0,false,(341927/1000000)⟩, ⟨2,5,true,(658073/1000000)⟩, ⟨3,12,true,(404801/1000000)⟩, ⟨4,1,false,(528279/1000000)⟩, ⟨5,4,true,(5949/10000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(341927/1000000)), ((31/251),(528279/1000000)), ((267687/500000),(220/251)), ((569729/1000000),(220/251)), ((169197/250000),(220/251)), ((658073/1000000),(401419/500000)), ((418431/1000000),(852577/1000000)), ((31/251),(282819/500000)), ((31/251),(110777/200000)), ((434769/1000000),(156699/200000)), ((766397/1000000),1), ((31/251),(419313/1000000)), ((404801/1000000),(31657/55000)), ((375279/500000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(766397/1000000)⟩, ⟨7,3,true,(535621/1000000)⟩, ⟨8,13,true,(181443/250000)⟩, ⟨9,11,false,(419313/1000000)⟩, ⟨10,13,true,(375279/500000)⟩, ⟨11,3,true,(569729/1000000)⟩, ⟨12,4,true,(169197/250000)⟩, ⟨12,5,false,(401419/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(341927/1000000)), ((31/251),(528279/1000000)), ((267687/500000),(220/251)), ((569729/1000000),(220/251)), ((169197/250000),(220/251)), ((658073/1000000),(401419/500000)), ((51333/100000),(425047/500000)), ((79157/500000),(130641/250000)), ((34989/200000),(249279/500000)), ((434769/1000000),(387779/500000)), ((766397/1000000),1), ((31/251),(419313/1000000)), ((404801/1000000),(31657/55000)), ((922093/1000000),1)]
def cutGroup2 : List Cut := [⟨12,13,true,(922093/1000000)⟩, ⟨13,7,true,(79157/500000)⟩, ⟨14,6,true,(51333/100000)⟩, ⟨15,6,false,(425047/500000)⟩, ⟨16,7,false,(130641/250000)⟩, ⟨17,9,false,(387779/500000)⟩, ⟨18,8,true,(34989/200000)⟩, ⟨19,8,false,(249279/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(341927/1000000)), ((31/251),(528279/1000000)), ((267687/500000),(220/251)), ((569729/1000000),(220/251)), ((169197/250000),(220/251)), ((658073/1000000),(401419/500000)), ((141867/250000),(425047/500000)), ((43301/200000),(466447/1000000)), ((34989/200000),(332611/1000000)), ((527807/1000000),(2333/3125)), ((766397/1000000),1), ((31/251),(419313/1000000)), ((404801/1000000),(31657/55000)), ((922093/1000000),1)]
def cutGroup3 : List Cut := [⟨20,7,false,(466447/1000000)⟩, ⟨21,9,false,(2333/3125)⟩, ⟨22,8,false,(214781/500000)⟩, ⟨22,9,true,(491943/1000000)⟩, ⟨23,7,true,(43301/200000)⟩, ⟨24,8,false,(332611/1000000)⟩, ⟨24,9,true,(527807/1000000)⟩, ⟨25,6,true,(141867/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(341927/1000000)), ((13807/100000),(528279/1000000)), ((169197/250000),(863101/1000000)), ((569729/1000000),(797077/1000000)), ((169197/250000),(863101/1000000)), ((658073/1000000),(797077/1000000)), ((141867/250000),(425047/500000)), ((43301/200000),(466447/1000000)), ((34989/200000),(332611/1000000)), ((547421/1000000),(2333/3125)), ((766397/1000000),1), ((31/251),(419313/1000000)), ((404801/1000000),(31657/55000)), ((922093/1000000),1)]
def cutGroup4 : List Cut := [⟨26,9,true,(547421/1000000)⟩, ⟨27,3,false,(401419/500000)⟩, ⟨28,2,true,(169197/250000)⟩, ⟨29,2,false,(863101/1000000)⟩, ⟨30,4,false,(863101/1000000)⟩, ⟨31,3,false,(797077/1000000)⟩, ⟨32,5,false,(797077/1000000)⟩, ⟨33,1,true,(13807/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12827/100000),(262509/1000000)), ((139053/1000000),(10387/25000)), ((169197/250000),(863101/1000000)), ((569729/1000000),(797077/1000000)), ((169197/250000),(863101/1000000)), ((331419/500000),(797077/1000000)), ((141867/250000),(425047/500000)), ((43301/200000),(466447/1000000)), ((34989/200000),(332611/1000000)), ((547421/1000000),(2333/3125)), ((159857/200000),1), ((31/251),(419313/1000000)), ((455753/1000000),(31657/55000)), ((922093/1000000),1)]
def cutGroup5 : List Cut := [⟨34,1,false,(10387/25000)⟩, ⟨35,10,true,(768163/1000000)⟩, ⟨36,0,true,(12827/100000)⟩, ⟨37,1,true,(139053/1000000)⟩, ⟨2,0,false,(262509/1000000)⟩, ⟨2,5,true,(331419/500000)⟩, ⟨2,10,true,(159857/200000)⟩, ⟨3,12,true,(455753/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((12827/100000),(262509/1000000)), ((139053/1000000),(10387/25000)), ((169197/250000),(860911/1000000)), ((644773/1000000),(797077/1000000)), ((11431/15625),(863101/1000000)), ((331419/500000),(385847/500000)), ((141867/250000),(425047/500000)), ((43301/200000),(466447/1000000)), ((34989/200000),(332611/1000000)), ((547421/1000000),(2333/3125)), ((221677/250000),1), ((32111/250000),(67979/200000)), ((455753/1000000),(31657/55000)), ((922093/1000000),1)]
def cutGroup6 : List Cut := [⟨38,11,true,(32111/250000)⟩, ⟨39,2,false,(860911/1000000)⟩, ⟨39,10,true,(845547/1000000)⟩, ⟨6,10,true,(221677/250000)⟩, ⟨7,3,true,(644773/1000000)⟩, ⟨9,11,false,(67979/200000)⟩, ⟨12,4,true,(11431/15625)⟩, ⟨12,5,false,(385847/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((12827/100000),(262509/1000000)), ((139053/1000000),(10387/25000)), ((169197/250000),(860911/1000000)), ((644773/1000000),(797077/1000000)), ((11431/15625),(863101/1000000)), ((331419/500000),(385847/500000)), ((141867/250000),(82563/100000)), ((43301/200000),(78729/200000)), ((46177/250000),(332611/1000000)), ((565113/1000000),(687137/1000000)), ((221677/250000),1), ((32111/250000),(67979/200000)), ((455753/1000000),(31657/55000)), ((59289/62500),1)]
def cutGroup7 : List Cut := [⟨12,13,true,(59289/62500)⟩, ⟨15,6,false,(82563/100000)⟩, ⟨17,9,false,(148021/200000)⟩, ⟨18,8,true,(46177/250000)⟩, ⟨40,7,false,(459921/1000000)⟩, ⟨41,9,true,(565113/1000000)⟩, ⟨20,7,false,(78729/200000)⟩, ⟨21,9,false,(687137/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((12827/100000),(262509/1000000)), ((139053/1000000),(10387/25000)), ((11431/15625),(860911/1000000)), ((644773/1000000),(385847/500000)), ((11431/15625),(860911/1000000)), ((331419/500000),(385847/500000)), ((341389/500000),(82563/100000)), ((27671/125000),(5998/15625)), ((46177/250000),(278751/1000000)), ((149931/250000),(687137/1000000)), ((221677/250000),1), ((32111/250000),(67979/200000)), ((455753/1000000),(31657/55000)), ((59289/62500),1)]
def cutGroup8 : List Cut := [⟨23,7,true,(27671/125000)⟩, ⟨24,8,false,(278751/1000000)⟩, ⟨25,6,true,(341389/500000)⟩, ⟨26,9,true,(149931/250000)⟩, ⟨42,7,false,(5998/15625)⟩, ⟨27,3,false,(385847/500000)⟩, ⟨28,2,true,(11431/15625)⟩, ⟨28,4,false,(860911/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((64417/500000),(262509/1000000)), ((145671/1000000),(390507/1000000)), ((11431/15625),(427667/500000)), ((644773/1000000),(767257/1000000)), ((11431/15625),(427667/500000)), ((331419/500000),(767257/1000000)), ((341389/500000),(82563/100000)), ((27671/125000),(5998/15625)), ((46177/250000),(278751/1000000)), ((149931/250000),(687137/1000000)), ((221677/250000),1), ((64417/500000),(67979/200000)), ((455753/1000000),(31657/55000)), ((59289/62500),1)]
def cutGroup9 : List Cut := [⟨43,0,true,(64417/500000)⟩, ⟨44,11,true,(64417/500000)⟩, ⟨29,2,false,(427667/500000)⟩, ⟨30,4,false,(427667/500000)⟩, ⟨31,3,false,(767257/1000000)⟩, ⟨32,5,false,(767257/1000000)⟩, ⟨33,1,true,(145671/1000000)⟩, ⟨34,1,false,(390507/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((16381/125000),(232689/1000000)), ((73089/500000),(390507/1000000)), ((11431/15625),(213113/250000)), ((644773/1000000),(767257/1000000)), ((11431/15625),(427667/500000)), ((41601/62500),(767257/1000000)), ((341389/500000),(82563/100000)), ((27671/125000),(5998/15625)), ((46177/250000),(278751/1000000)), ((149931/250000),(687137/1000000)), ((900707/1000000),1), ((27391/200000),(67979/200000)), ((95821/200000),(31657/55000)), ((59289/62500),1)]
def cutGroup10 : List Cut := [⟨45,11,true,(27391/200000)⟩, ⟨36,0,true,(16381/125000)⟩, ⟨37,1,true,(73089/500000)⟩, ⟨2,0,false,(232689/1000000)⟩, ⟨2,5,true,(41601/62500)⟩, ⟨3,12,true,(95821/200000)⟩, ⟨39,2,false,(213113/250000)⟩, ⟨39,10,true,(900707/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((16381/125000),(232689/1000000)), ((73089/500000),(390507/1000000)), ((11431/15625),(404899/500000)), ((333561/500000),(767257/1000000)), ((189307/250000),(427667/500000)), ((41601/62500),(752811/1000000)), ((341389/500000),(82563/100000)), ((27671/125000),(5998/15625)), ((46177/250000),(278751/1000000)), ((149931/250000),(687137/1000000)), ((94837/100000),1), ((5337/31250),(12403/40000)), ((95821/200000),(31657/55000)), ((480823/500000),1)]
def cutGroup11 : List Cut := [⟨6,2,false,(404899/500000)⟩, ⟨6,10,true,(94837/100000)⟩, ⟨46,11,true,(5337/31250)⟩, ⟨7,3,true,(333561/500000)⟩, ⟨9,11,false,(12403/40000)⟩, ⟨12,4,true,(189307/250000)⟩, ⟨12,5,false,(752811/1000000)⟩, ⟨12,13,true,(480823/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((16381/125000),(232689/1000000)), ((73089/500000),(390507/1000000)), ((11431/15625),(404899/500000)), ((333561/500000),(767257/1000000)), ((189307/250000),(427667/500000)), ((41601/62500),(368277/500000)), ((341389/500000),(783749/1000000)), ((7047/25000),(346973/1000000)), ((198399/1000000),(278751/1000000)), ((149931/250000),(687137/1000000)), ((94837/100000),1), ((202167/1000000),(12403/40000)), ((95821/200000),(31657/55000)), ((480823/500000),1)]
def cutGroup12 : List Cut := [⟨47,6,false,(790357/1000000)⟩, ⟨47,7,true,(7047/25000)⟩, ⟨15,6,false,(783749/1000000)⟩, ⟨48,11,true,(202167/1000000)⟩, ⟨18,8,true,(191143/1000000)⟩, ⟨40,7,false,(346973/1000000)⟩, ⟨41,5,false,(368277/500000)⟩, ⟨41,8,true,(198399/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨41,9,true,(16129/25000)⟩, ⟨21,3,true,(148463/200000)⟩, ⟨21,5,true,(363457/500000)⟩, ⟨21,9,false,(652113/1000000)⟩, ⟨24,8,false,(249117/1000000)⟩, ⟨24,12,true,(30921/62500)⟩, ⟨25,2,false,(795593/1000000)⟩, ⟨25,6,true,(185601/250000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state90, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state90, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor26.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor26 (by simp [coordinateFactors])) (by decide +kernel)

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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  exact coordinate_false p hbox hs hstate90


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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRppmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmmm
