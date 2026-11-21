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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmmmppmpmp

/-! The scalar contradiction of the CR/SH route Rppmmmppmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmppmpmpp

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

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,8,0) false, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmppmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((28765718971/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-112279966243/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((7604421883/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-57287159127/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((30444556929/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((13176360419/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-117317703/8000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((71296178231/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2926937141/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((2515411/8000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb17 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb10
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht10 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (3,9,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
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
  exact ht20

def seeds : List Endpoint := [⟨158, false, (164833424283/200000000000)⟩, ⟨389, false, (17071024271/25000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (373257/500000)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨135, false, (876149/1000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨289, false, (174073/200000)⟩, ⟨128, false, (10401121543/12500000000)⟩, ⟨258, false, (819439720959/1000000000000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨239, false, (373257/500000)⟩, ⟨235, false, (373257/500000)⟩, ⟨234, false, (326757016197/500000000000)⟩, ⟨89, false, (172238262971/200000000000)⟩, ⟨58, false, (174254769853/200000000000)⟩, ⟨49, false, (3170517311/4000000000)⟩, ⟨45, false, (6371502351/10000000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨29, false, (106019050647/200000000000)⟩, ⟨28, false, (28494874469/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124579/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (123851/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (269207/500000)⟩, ⟨245, true, (174512420719/1000000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (357794399311/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (7256363917/20000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppmpmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (164833424283/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((164833424283/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (17071024271/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((17071024271/25000000000))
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
    cap_seed hs (3,5,9) true (373257/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((373257/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (461658659943/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((461658659943/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (876149/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((876149/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (875421/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((875421/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (174073/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((174073/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (10401121543/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((10401121543/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (819439720959/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((819439720959/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (174073/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((174073/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (875421/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((875421/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (373257/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((373257/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (373257/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((373257/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (326757016197/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((326757016197/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (172238262971/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((172238262971/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (174254769853/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((174254769853/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (3170517311/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((3170517311/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (6371502351/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((6371502351/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (139101404257/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((139101404257/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (876149/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((876149/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (209527907339/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((209527907339/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (106019050647/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((106019050647/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (28494874469/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((28494874469/50000000000))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (124579/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-124579/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (123851/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-123851/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (269207/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-269207/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (174512420719/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-174512420719/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (357794399311/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-357794399311/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (7256363917/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-7256363917/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,6,9⟩
def clause : Clause := [[(-1,[35, 369]), (1,[36, 359]), (-1,[39, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(1,[28, 689]), (-1,[68, 289]), (-1,[89, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 7 2 4 8 9
def clause : Clause := [[(-1,[248, 79]), (-1,[489, 27]), (-1,[289, 47]), (1,[249, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(-1,[356, 78]), (1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(-1,[356, 89]), (1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(-1,[17, 358]), (-1,[178, 35]), (1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(-1,[147, 358]), (-1,[178, 345]), (1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 6 0 4 5 7
def clause : Clause := [[(-1,[45, 367]), (1,[457, 36]), (-1,[57, 346]), (-1,[47, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 6 0 5 7 8
def clause : Clause := [[(-1,[57, 368]), (1,[578, 36]), (-1,[78, 356]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(1,[26, 389]), (-1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (-1,[235, 47]), (1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (2,0,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := earSupportTerms (8,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (1,[36, 357]), (-1,[37, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (-1,[356, 137]), (1,[357, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.supportPent (5,4,8,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (-1,[167, 35]), (-1,[367, 15]), (1,[137, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 7 2 4 5 8
def clause : Clause := [[(1,[245, 78]), (-1,[458, 27]), (-1,[258, 47]), (-1,[248, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨3,2,5,6,7⟩
def clause : Clause := [[(-1,[235, 367]), (1,[236, 357]), (-1,[237, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(1,[35, 457]), (-1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(1,[37, 157]), (-1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(1,[346, 156]), (-1,[356, 146]), (-1,[136, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,3,4,5)
def clause : Clause := [[(-1,[34]), (-1,[45]), (1,[35]), (1,[345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(1,[56]), (-1,[68]), (-1,[58]), (1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.supportPent (4,5,9,1,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C111

namespace C112
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,0,3,4,8⟩
def clause : Clause := [[(-1,[36, 468]), (1,[46, 368]), (-1,[68, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,0,4,1,8⟩
def clause : Clause := [[(1,[46, 168]), (-1,[16, 468]), (-1,[68, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(-1,[356, 167]), (1,[136, 567]), (-1,[367, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,0,4,5,6⟩
def clause : Clause := [[(-1,[47, 567]), (-1,[57, 467]), (1,[67, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(1,[345, 17]), (1,[145, 37]), (-1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [[(-1,[45, 567]), (1,[56, 457]), (-1,[57, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨6,3,4,5,7⟩
def clause : Clause := [[(1,[346, 567]), (-1,[356, 467]), (-1,[367, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨7,0,3,1,6⟩
def clause : Clause := [[(-1,[37, 167]), (-1,[17, 367]), (1,[67, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(1,[347, 157]), (-1,[357, 147]), (-1,[137, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(-1,[45]), (1,[57]), (1,[47]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.supportPent (0,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C128

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.1
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have h := p.upper_area.2
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,6,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 75, 45], ⟨36, false, (185203/500000)⟩⟩, ⟨.polynomial 1, [2, 46, 45], ⟨689, false, (496841/1000000)⟩⟩, ⟨.polynomial 2, [96, 83, 94, 90, 27], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [95, 85, 93, 87, 29], ⟨18, true, (125347/1000000)⟩⟩, ⟨.polynomial 4, [93, 84, 92, 87, 23], ⟨37, true, (30851/200000)⟩⟩, ⟨.polynomial 5, [97, 69, 95, 71, 14], ⟨24, true, (211713/1000000)⟩⟩, ⟨.polynomial 6, [98, 64, 96, 68, 15], ⟨29, true, (108749/1000000)⟩⟩, ⟨.polynomial 7, [101, 63, 4, 78, 29], ⟨123, true, (112319/1000000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (112319/1000000)⟩, ⟨29, true, (108749/1000000)⟩, ⟨24, true, (211713/1000000)⟩, ⟨37, true, (30851/200000)⟩, ⟨18, true, (125347/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨689, false, (496841/1000000)⟩, ⟨36, false, (185203/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [96, 61, 95, 65, 30], ⟨358, true, (118237/1000000)⟩⟩, ⟨.polynomial 9, [97, 53, 95, 60, 13], ⟨36, true, (24243/200000)⟩⟩, ⟨.polynomial 10, [62, 54, 61, 57, 14], ⟨136, true, (24243/200000)⟩⟩, ⟨.polynomial 11, [5, 47, 95, 75, 23], ⟨48, true, (19549/125000)⟩⟩, ⟨.polynomial 12, [104, 68, 96, 4, 24], ⟨13, true, (109523/1000000)⟩⟩, ⟨.polynomial 13, [0, 47, 89, 65, 15], ⟨15, true, (1083/10000)⟩⟩, ⟨.polynomial 14, [70, 48, 61, 54, 20], ⟨149, true, (14167/125000)⟩⟩, ⟨.polynomial 15, [90, 75, 89, 76, 13], ⟨26, true, (104447/1000000)⟩⟩]
def state1 : List Endpoint := [⟨26, true, (104447/1000000)⟩, ⟨149, true, (14167/125000)⟩, ⟨15, true, (1083/10000)⟩, ⟨13, true, (109523/1000000)⟩, ⟨48, true, (19549/125000)⟩, ⟨136, true, (24243/200000)⟩, ⟨36, true, (24243/200000)⟩, ⟨358, true, (118237/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [91, 74, 88, 77, 40], ⟨689, true, (158781/1000000)⟩⟩, ⟨.polynomial 17, [81, 49, 75, 56, 27], ⟨489, true, (110427/1000000)⟩⟩, ⟨.polynomial 18, [77, 59, 76, 60, 31], ⟨789, true, (24243/200000)⟩⟩, ⟨.polynomial 19, [48, 107, 62, 5, 67, 99, 36], ⟨137, true, (69269/500000)⟩⟩, ⟨.polynomial 20, [76, 95, 56, 10, 73, 98, 23], ⟨46, true, (77543/500000)⟩⟩, ⟨.polynomial 21, [85, 94, 3, 112, 79, 104, 32], ⟨78, true, (57883/500000)⟩⟩, ⟨.polynomial 22, [73, 0, 68, 101, 72, 97, 42], ⟨567, true, (62893/500000)⟩⟩, ⟨.polynomial 23, [74, 95, 67, 102, 72, 98, 43], ⟨569, true, (153069/1000000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (153069/1000000)⟩, ⟨567, true, (62893/500000)⟩, ⟨78, true, (57883/500000)⟩, ⟨46, true, (77543/500000)⟩, ⟨137, true, (69269/500000)⟩, ⟨789, true, (24243/200000)⟩, ⟨489, true, (110427/1000000)⟩, ⟨689, true, (158781/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [81, 8, 109, 93, 112, 89, 46], ⟨256, true, (61701/500000)⟩⟩, ⟨.polynomial 25, [102, 16, 54, 113, 21, 75, 31], ⟨78, true, (126131/1000000)⟩⟩, ⟨.polynomial 26, [63, 17, 55, 83, 62, 76, 32], ⟨478, true, (114541/1000000)⟩⟩, ⟨.polynomial 27, [112, 73, 107, 82, 110, 78, 26], ⟨457, true, (467/4000)⟩⟩, ⟨.polynomial 28, [108, 73, 2, 79, 107, 74, 27], ⟨578, true, (36213/250000)⟩⟩, ⟨.polynomial 29, [90, 115, 104, 97, 119, 73, 30], ⟨26, true, (22799/200000)⟩⟩, ⟨.polynomial 30, [124, 2, 100, 113, 123, 84, 51], ⟨247, true, (130851/1000000)⟩⟩, ⟨.polynomial 31, [119, 62, 17, 77, 18, 8, 37], ⟨67, true, (20177/200000)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (20177/200000)⟩, ⟨247, true, (130851/1000000)⟩, ⟨26, true, (22799/200000)⟩, ⟨578, true, (36213/250000)⟩, ⟨457, true, (467/4000)⟩, ⟨478, true, (114541/1000000)⟩, ⟨78, true, (126131/1000000)⟩, ⟨256, true, (61701/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨67, true, (20177/200000)⟩, ⟨247, true, (130851/1000000)⟩, ⟨26, true, (22799/200000)⟩, ⟨578, true, (36213/250000)⟩, ⟨457, true, (467/4000)⟩, ⟨478, true, (114541/1000000)⟩, ⟨256, true, (61701/500000)⟩, ⟨569, true, (153069/1000000)⟩, ⟨567, true, (62893/500000)⟩, ⟨46, true, (77543/500000)⟩, ⟨137, true, (69269/500000)⟩, ⟨789, true, (24243/200000)⟩, ⟨689, true, (158781/1000000)⟩, ⟨149, true, (14167/125000)⟩, ⟨15, true, (1083/10000)⟩, ⟨13, true, (109523/1000000)⟩, ⟨48, true, (19549/125000)⟩, ⟨136, true, (24243/200000)⟩, ⟨36, true, (24243/200000)⟩, ⟨29, true, (108749/1000000)⟩, ⟨37, true, (30851/200000)⟩, ⟨158, false, (164833424283/200000000000)⟩, ⟨389, false, (17071024271/25000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (373257/500000)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨135, false, (876149/1000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨289, false, (174073/200000)⟩, ⟨128, false, (10401121543/12500000000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨235, false, (373257/500000)⟩, ⟨234, false, (326757016197/500000000000)⟩, ⟨89, false, (172238262971/200000000000)⟩, ⟨58, false, (174254769853/200000000000)⟩, ⟨49, false, (3170517311/4000000000)⟩, ⟨45, false, (6371502351/10000000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨29, false, (106019050647/200000000000)⟩, ⟨28, false, (28494874469/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124579/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (123851/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (269207/500000)⟩, ⟨245, true, (174512420719/1000000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (7256363917/20000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 25, 27, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 65, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96, 97, 98, 99, 101, 103, 105, 107, 108, 109, 112, 115, 116, 117, 120, 121, 124, 125, 126] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [75, 80, 85, 71, 89, 52, 45], ⟨168, true, (122707/1000000)⟩⟩, ⟨.polynomial 33, [69, 81, 87, 61, 88, 53, 42], ⟨568, true, (12171/100000)⟩⟩, ⟨.polynomial 34, [90, 50, 87, 60, 17, 7, 30], ⟨78, true, (4431/31250)⟩⟩, ⟨.polynomial 35, [71, 50, 59, 60, 70, 53, 30], ⟨479, true, (20007/200000)⟩⟩, ⟨.polynomial 36, [6, 84, 75], ⟨28, true, (59999/200000)⟩⟩, ⟨.polynomial 37, [23, 14, 71], ⟨34, true, (369301/1000000)⟩⟩, ⟨.polynomial 38, [46, 24, 68], ⟨56, false, (330967/500000)⟩⟩, ⟨.polynomial 39, [91, 90, 11], ⟨45, true, (1211/4000)⟩⟩]
def state4 : List Endpoint := [⟨45, true, (1211/4000)⟩, ⟨56, false, (330967/500000)⟩, ⟨34, true, (369301/1000000)⟩, ⟨28, true, (59999/200000)⟩, ⟨479, true, (20007/200000)⟩, ⟨78, true, (4431/31250)⟩, ⟨568, true, (12171/100000)⟩, ⟨168, true, (122707/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [91, 8, 16], ⟨56, true, (319671/1000000)⟩⟩, ⟨.polynomial 41, [92, 6, 12], ⟨58, true, (94911/250000)⟩⟩, ⟨.polynomial 42, [7, 89, 21], ⟨89, true, (356007/1000000)⟩⟩, ⟨.polynomial 43, [88, 17, 73], ⟨235, true, (154701/500000)⟩⟩, ⟨.polynomial 44, [83, 41, 24], ⟨269, false, (77323/125000)⟩⟩, ⟨.polynomial 45, [83, 42, 24], ⟨278, false, (13123/20000)⟩⟩, ⟨.polynomial 46, [76, 75, 22], ⟨357, true, (155893/500000)⟩⟩, ⟨.polynomial 47, [77, 74, 22], ⟨359, true, (339069/1000000)⟩⟩]
def state5 : List Endpoint := [⟨359, true, (339069/1000000)⟩, ⟨357, true, (155893/500000)⟩, ⟨278, false, (13123/20000)⟩, ⟨269, false, (77323/125000)⟩, ⟨235, true, (154701/500000)⟩, ⟨89, true, (356007/1000000)⟩, ⟨58, true, (94911/250000)⟩, ⟨56, true, (319671/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [69, 21, 64], ⟨148, true, (300541/1000000)⟩⟩, ⟨.polynomial 49, [66, 4], ⟨129, true, (22059/200000)⟩⟩, ⟨.polynomial 50, [13, 4], ⟨27, true, (53789/500000)⟩⟩, ⟨.polynomial 51, [3, 41], ⟨589, true, (14093/125000)⟩⟩, ⟨.polynomial 52, [98], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 53, [88], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 54, [85], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [67, 95, 106, 4, 39, 96, 78], ⟨478, true, (126613/1000000)⟩⟩]
def state6 : List Endpoint := [⟨478, true, (126613/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨589, true, (14093/125000)⟩, ⟨27, true, (53789/500000)⟩, ⟨129, true, (22059/200000)⟩, ⟨148, true, (300541/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [67, 95, 104, 26, 115, 63], ⟨36, false, (359633/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,9, false⟩, [68, 96, 105, 27, 67, 60], ⟨69, false, (333313/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [69, 97, 106, 28, 45, 55], ⟨269, false, (284277/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [70, 98, 107, 29, 19, 103, 82], ⟨456, true, (14053/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [71, 99, 108, 30, 17, 97], ⟨689, true, (171347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 91, 20, 47, 45, 93, 84], ⟨468, true, (6233/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [70, 15, 113, 50, 69, 56], ⟨378, false, (96133/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [71, 16, 114, 51, 23, 99], ⟨457, true, (60441/500000)⟩⟩]
def state7 : List Endpoint := [⟨457, true, (60441/500000)⟩, ⟨378, false, (96133/200000)⟩, ⟨468, true, (6233/62500)⟩, ⟨689, true, (171347/1000000)⟩, ⟨456, true, (14053/100000)⟩, ⟨269, false, (284277/500000)⟩, ⟨69, false, (333313/500000)⟩, ⟨36, false, (359633/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [72, 17, 115, 52, 46, 95], ⟨157, true, (22441/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [72, 93, 113, 51, 118, 100, 16], ⟨146, true, (353057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [73, 94, 114, 52, 118, 99, 10], ⟨467, true, (131411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [74, 95, 115, 53, 117, 45, 83], ⟨167, true, (100611/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,3, false⟩, [74, 4, 119, 120, 30, 123], ⟨37, true, (77601/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, true⟩, [75, 5, 120, 121, 78, 14], ⟨347, false, (638111/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,5, true⟩, [76, 6, 121, 122, 78, 106], ⟨357, false, (301151/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [76, 35, 118, 123, 119, 9, 10], ⟨678, true, (102981/1000000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (102981/1000000)⟩, ⟨357, false, (301151/500000)⟩, ⟨347, false, (638111/1000000)⟩, ⟨37, true, (77601/500000)⟩, ⟨167, true, (100611/1000000)⟩, ⟨467, true, (131411/1000000)⟩, ⟨146, true, (353057/1000000)⟩, ⟨157, true, (22441/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨678, true, (102981/1000000)⟩, ⟨357, false, (301151/500000)⟩, ⟨347, false, (638111/1000000)⟩, ⟨37, true, (77601/500000)⟩, ⟨167, true, (100611/1000000)⟩, ⟨467, true, (131411/1000000)⟩, ⟨146, true, (353057/1000000)⟩, ⟨157, true, (22441/200000)⟩, ⟨378, false, (96133/200000)⟩, ⟨456, true, (14053/100000)⟩, ⟨269, false, (284277/500000)⟩, ⟨69, false, (333313/500000)⟩, ⟨36, false, (359633/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨589, true, (14093/125000)⟩, ⟨129, true, (22059/200000)⟩, ⟨148, true, (300541/1000000)⟩, ⟨359, true, (339069/1000000)⟩, ⟨357, true, (155893/500000)⟩, ⟨235, true, (154701/500000)⟩, ⟨58, true, (94911/250000)⟩, ⟨45, true, (1211/4000)⟩, ⟨56, false, (330967/500000)⟩, ⟨28, true, (59999/200000)⟩, ⟨479, true, (20007/200000)⟩, ⟨568, true, (12171/100000)⟩, ⟨168, true, (122707/1000000)⟩, ⟨67, true, (20177/200000)⟩, ⟨247, true, (130851/1000000)⟩, ⟨256, true, (61701/500000)⟩, ⟨567, true, (62893/500000)⟩, ⟨46, true, (77543/500000)⟩, ⟨137, true, (69269/500000)⟩, ⟨149, true, (14167/125000)⟩, ⟨15, true, (1083/10000)⟩, ⟨13, true, (109523/1000000)⟩, ⟨136, true, (24243/200000)⟩, ⟨158, false, (164833424283/200000000000)⟩, ⟨389, false, (17071024271/25000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (373257/500000)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨135, false, (876149/1000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨289, false, (174073/200000)⟩, ⟨128, false, (10401121543/12500000000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨235, false, (373257/500000)⟩, ⟨234, false, (326757016197/500000000000)⟩, ⟨58, false, (174254769853/200000000000)⟩, ⟨49, false, (3170517311/4000000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨28, false, (28494874469/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124579/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (123851/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (269207/500000)⟩, ⟨245, true, (174512420719/1000000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 28, 30, 32, 33, 35, 36, 38, 39, 40, 41, 46, 48, 49, 50, 53, 54, 55, 57, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 79, 80, 81, 83, 86, 88, 89, 91, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 127, 129, 130, 131] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [24, 32, 29, 91, 90, 62, 61], ⟨179, true, (29783/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [12, 60, 89, 30, 24, 10, 65], ⟨457, true, (32223/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [13, 61, 90, 31, 24, 29, 18], ⟨578, true, (151229/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 78, 86, 89, 99, 97, 26], ⟨56, true, (341437/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [56, 79, 87, 90, 85, 24, 2], ⟨567, true, (64621/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [56, 76, 36, 91, 87, 78, 70], ⟨468, true, (116171/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [55, 32, 85, 36, 101, 99, 96], ⟨17, true, (56437/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [53, 13, 45, 82, 26, 71, 69], ⟨569, true, (192239/1000000)⟩⟩]
def state9 : List Endpoint := [⟨569, true, (192239/1000000)⟩, ⟨17, true, (56437/500000)⟩, ⟨468, true, (116171/1000000)⟩, ⟨567, true, (64621/500000)⟩, ⟨56, true, (341437/1000000)⟩, ⟨578, true, (151229/1000000)⟩, ⟨457, true, (32223/250000)⟩, ⟨179, true, (29783/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [54, 71, 42, 82, 21, 22], ⟨457, false, (10303/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [11, 14, 79, 84, 46, 102, 2], ⟨16, true, (134711/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [55, 17, 44, 30, 107, 106, 105], ⟨27, true, (12241/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [56, 18, 45, 31, 84, 76, 29], ⟨478, true, (33371/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,3, false⟩, [13, 7, 82, 83, 106, 15], ⟨36, true, (131123/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [14, 8, 83, 84, 85, 47], ⟨136, true, (2571/20000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,5, true⟩, [15, 9, 84, 85, 27, 5], ⟨456, false, (10051/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [58, 7, 83, 86, 61, 81, 50], ⟨146, false, (39229/62500)⟩⟩]
def state10 : List Endpoint := [⟨146, false, (39229/62500)⟩, ⟨456, false, (10051/40000)⟩, ⟨136, true, (2571/20000)⟩, ⟨36, true, (131123/1000000)⟩, ⟨478, true, (33371/200000)⟩, ⟨27, true, (12241/100000)⟩, ⟨16, true, (134711/1000000)⟩, ⟨457, false, (10303/40000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [59, 8, 84, 87, 61, 78], ⟨156, false, (80783/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [25, 17, 86, 87, 114, 6, 42], ⟨26, true, (6937/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [2, 22, 23, 81, 32, 3], ⟨457, false, (124421/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [2, 23, 14, 26, 113, 56, 6], ⟨37, true, (40853/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [3, 24, 15, 27, 41, 35, 106], ⟨237, true, (81943/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [60, 81, 18, 28, 117, 116, 46], ⟨27, true, (142169/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [61, 82, 19, 29, 18, 12, 111], ⟨67, true, (128687/1000000)⟩⟩, ⟨.polynomial 55, [101, 81], ⟨89, true, (387521/1000000)⟩⟩]
def state11 : List Endpoint := [⟨89, true, (387521/1000000)⟩, ⟨67, true, (128687/1000000)⟩, ⟨27, true, (142169/1000000)⟩, ⟨237, true, (81943/500000)⟩, ⟨37, true, (40853/200000)⟩, ⟨457, false, (124421/500000)⟩, ⟨26, true, (6937/50000)⟩, ⟨156, false, (80783/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨89, true, (387521/1000000)⟩, ⟨67, true, (128687/1000000)⟩, ⟨27, true, (142169/1000000)⟩, ⟨237, true, (81943/500000)⟩, ⟨37, true, (40853/200000)⟩, ⟨457, false, (124421/500000)⟩, ⟨26, true, (6937/50000)⟩, ⟨456, false, (10051/40000)⟩, ⟨136, true, (2571/20000)⟩, ⟨36, true, (131123/1000000)⟩, ⟨478, true, (33371/200000)⟩, ⟨16, true, (134711/1000000)⟩, ⟨569, true, (192239/1000000)⟩, ⟨17, true, (56437/500000)⟩, ⟨468, true, (116171/1000000)⟩, ⟨567, true, (64621/500000)⟩, ⟨457, true, (32223/250000)⟩, ⟨179, true, (29783/250000)⟩, ⟨678, true, (102981/1000000)⟩, ⟨167, true, (100611/1000000)⟩, ⟨467, true, (131411/1000000)⟩, ⟨456, true, (14053/100000)⟩, ⟨269, false, (284277/500000)⟩, ⟨36, false, (359633/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨129, true, (22059/200000)⟩, ⟨235, true, (154701/500000)⟩, ⟨168, true, (122707/1000000)⟩, ⟨46, true, (77543/500000)⟩, ⟨137, true, (69269/500000)⟩, ⟨15, true, (1083/10000)⟩, ⟨158, false, (164833424283/200000000000)⟩, ⟨389, false, (17071024271/25000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨135, false, (876149/1000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨289, false, (174073/200000)⟩, ⟨128, false, (10401121543/12500000000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨234, false, (326757016197/500000000000)⟩, ⟨58, false, (174254769853/200000000000)⟩, ⟨49, false, (3170517311/4000000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨28, false, (28494874469/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124579/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (123851/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (269207/500000)⟩, ⟨245, true, (174512420719/1000000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 14, 16, 17, 18, 19, 22, 23, 24, 28, 29, 33, 34, 36, 37, 38, 39, 41, 45, 52, 57, 58, 60, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 121] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 56, [2, 80, 71], ⟨25, true, (328169/1000000)⟩⟩, ⟨.polynomial 57, [7, 79, 71], ⟨28, true, (16237/50000)⟩⟩, ⟨.polynomial 58, [11, 32, 67], ⟨34, true, (379209/1000000)⟩⟩, ⟨.polynomial 59, [51, 7, 83], ⟨357, false, (144721/250000)⟩⟩, ⟨.polynomial 60, [8, 81, 62], ⟨39, true, (78053/200000)⟩⟩, ⟨.polynomial 61, [86, 85, 21], ⟨45, true, (78723/250000)⟩⟩, ⟨.polynomial 62, [87, 19, 60], ⟨14, true, (149437/500000)⟩⟩, ⟨.polynomial 63, [10, 76, 65], ⟨239, true, (174943/500000)⟩⟩]
def state12 : List Endpoint := [⟨239, true, (174943/500000)⟩, ⟨14, true, (149437/500000)⟩, ⟨45, true, (78723/250000)⟩, ⟨39, true, (78053/200000)⟩, ⟨357, false, (144721/250000)⟩, ⟨34, true, (379209/1000000)⟩, ⟨28, true, (16237/50000)⟩, ⟨25, true, (328169/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [73, 69, 28], ⟨347, true, (317411/1000000)⟩⟩, ⟨.polynomial 65, [71, 70, 24], ⟨357, true, (157621/500000)⟩⟩, ⟨.polynomial 66, [72, 69, 22], ⟨359, true, (378239/1000000)⟩⟩, ⟨.polynomial 67, [19, 71, 40], ⟨138, true, (344257/1000000)⟩⟩, ⟨.polynomial 68, [43, 70, 29], ⟨139, true, (35067/100000)⟩⟩, ⟨.polynomial 69, [74, 73, 31], ⟨378, true, (288981/1000000)⟩⟩, ⟨.polynomial 70, [68, 24, 66], ⟨148, true, (70571/200000)⟩⟩, ⟨.polynomial 71, [34, 32, 66], ⟨169, true, (312743/1000000)⟩⟩]
def state13 : List Endpoint := [⟨169, true, (312743/1000000)⟩, ⟨148, true, (70571/200000)⟩, ⟨378, true, (288981/1000000)⟩, ⟨139, true, (35067/100000)⟩, ⟨138, true, (344257/1000000)⟩, ⟨359, true, (378239/1000000)⟩, ⟨357, true, (157621/500000)⟩, ⟨347, true, (317411/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 6, [99, 84, 14, 43, 57], ⟨29, true, (120611/1000000)⟩⟩, ⟨.polynomial 72, [99, 78, 21, 79, 13], ⟨36, true, (144309/1000000)⟩⟩, ⟨.polynomial 73, [81, 79, 80, 49, 14], ⟨136, true, (107/800)⟩⟩, ⟨.polynomial 74, [51, 9, 99, 82, 67], ⟨157, true, (14079/125000)⟩⟩, ⟨.polynomial 12, [103, 86, 13, 46, 63], ⟨13, true, (168979/1000000)⟩⟩, ⟨.polynomial 13, [0, 74, 100, 84, 56], ⟨15, true, (58157/500000)⟩⟩, ⟨.polynomial 75, [103, 12, 102, 13, 27], ⟨37, true, (118221/500000)⟩⟩, ⟨.polynomial 16, [101, 91, 23, 93, 73], ⟨689, true, (17649/100000)⟩⟩]
def state14 : List Endpoint := [⟨689, true, (17649/100000)⟩, ⟨37, true, (118221/500000)⟩, ⟨15, true, (58157/500000)⟩, ⟨13, true, (168979/1000000)⟩, ⟨157, true, (14079/125000)⟩, ⟨136, true, (107/800)⟩, ⟨36, true, (144309/1000000)⟩, ⟨29, true, (120611/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 76, [93, 0, 92, 75, 46], ⟨789, true, (35597/250000)⟩⟩, ⟨.polynomial 77, [10, 107, 13, 19, 89, 3, 64], ⟨58, true, (103979/250000)⟩⟩, ⟨.polynomial 19, [78, 108, 12, 4, 14, 106, 71], ⟨137, true, (74701/500000)⟩⟩, ⟨.polynomial 20, [93, 105, 12, 9, 91, 38, 63], ⟨46, true, (185493/1000000)⟩⟩, ⟨.polynomial 78, [13, 5, 16, 109, 92, 41, 67], ⟨78, true, (28773/200000)⟩⟩, ⟨.polynomial 79, [82, 6, 16, 109, 18, 42, 67], ⟨79, true, (13881/125000)⟩⟩, ⟨.polynomial 22, [92, 1, 91, 4, 20, 108, 77], ⟨567, true, (29251/200000)⟩⟩, ⟨.polynomial 23, [93, 31, 90, 5, 20, 109, 78], ⟨569, true, (19751/100000)⟩⟩]
def state15 : List Endpoint := [⟨569, true, (19751/100000)⟩, ⟨567, true, (29251/200000)⟩, ⟨79, true, (13881/125000)⟩, ⟨78, true, (28773/200000)⟩, ⟨46, true, (185493/1000000)⟩, ⟨137, true, (74701/500000)⟩, ⟨58, true, (103979/250000)⟩, ⟨789, true, (35597/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 80, [106, 13, 53, 58, 104, 95, 71], ⟨256, true, (18147/125000)⟩⟩, ⟨.polynomial 27, [27, 94, 113, 98, 114, 95, 56], ⟨457, true, (129529/1000000)⟩⟩, ⟨.polynomial 27, [28, 95, 114, 99, 115, 96, 39], ⟨36, true, (93599/500000)⟩⟩, ⟨.polynomial 29, [105, 30, 113, 27, 33, 94, 69], ⟨26, true, (145033/1000000)⟩⟩, ⟨.polynomial 30, [120, 2, 64, 117, 35, 27, 84], ⟨247, true, (165479/1000000)⟩⟩, ⟨.polynomial 81, [90, 28, 24, 3, 26, 91, 75], ⟨479, true, (125683/1000000)⟩⟩, ⟨.polynomial 82, [23, 28, 26, 4, 102, 18, 77], ⟨578, true, (94983/500000)⟩⟩, ⟨.polynomial 83, [115, 58, 112, 100, 65, 59, 78], ⟨267, true, (16393/125000)⟩⟩]
def state16 : List Endpoint := [⟨267, true, (16393/125000)⟩, ⟨578, true, (94983/500000)⟩, ⟨479, true, (125683/1000000)⟩, ⟨247, true, (165479/1000000)⟩, ⟨26, true, (145033/1000000)⟩, ⟨36, true, (93599/500000)⟩, ⟨457, true, (129529/1000000)⟩, ⟨256, true, (18147/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨267, true, (16393/125000)⟩, ⟨578, true, (94983/500000)⟩, ⟨479, true, (125683/1000000)⟩, ⟨247, true, (165479/1000000)⟩, ⟨26, true, (145033/1000000)⟩, ⟨36, true, (93599/500000)⟩, ⟨457, true, (129529/1000000)⟩, ⟨256, true, (18147/125000)⟩, ⟨569, true, (19751/100000)⟩, ⟨567, true, (29251/200000)⟩, ⟨79, true, (13881/125000)⟩, ⟨46, true, (185493/1000000)⟩, ⟨137, true, (74701/500000)⟩, ⟨789, true, (35597/250000)⟩, ⟨37, true, (118221/500000)⟩, ⟨15, true, (58157/500000)⟩, ⟨13, true, (168979/1000000)⟩, ⟨157, true, (14079/125000)⟩, ⟨136, true, (107/800)⟩, ⟨29, true, (120611/1000000)⟩, ⟨169, true, (312743/1000000)⟩, ⟨148, true, (70571/200000)⟩, ⟨378, true, (288981/1000000)⟩, ⟨347, true, (317411/1000000)⟩, ⟨14, true, (149437/500000)⟩, ⟨45, true, (78723/250000)⟩, ⟨34, true, (379209/1000000)⟩, ⟨25, true, (328169/1000000)⟩, ⟨67, true, (128687/1000000)⟩, ⟨27, true, (142169/1000000)⟩, ⟨457, false, (124421/500000)⟩, ⟨456, false, (10051/40000)⟩, ⟨478, true, (33371/200000)⟩, ⟨17, true, (56437/500000)⟩, ⟨468, true, (116171/1000000)⟩, ⟨167, true, (100611/1000000)⟩, ⟨269, false, (284277/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨158, false, (164833424283/200000000000)⟩, ⟨389, false, (17071024271/25000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨135, false, (876149/1000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨289, false, (174073/200000)⟩, ⟨128, false, (10401121543/12500000000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨234, false, (326757016197/500000000000)⟩, ⟨58, false, (174254769853/200000000000)⟩, ⟨49, false, (3170517311/4000000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨28, false, (28494874469/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124579/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (123851/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (269207/500000)⟩, ⟨245, true, (174512420719/1000000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 31, 33, 34, 37, 39, 41, 42, 45, 47, 50, 53, 54, 59, 62, 64, 65, 66, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 33, [74, 84, 25, 67, 88, 34, 56], ⟨568, true, (1811/12500)⟩⟩, ⟨.polynomial 84, [74, 85, 25, 68, 17, 35, 57], ⟨168, true, (26719/200000)⟩⟩, ⟨.polynomial 34, [28, 61, 26, 24, 18, 34, 48], ⟨78, true, (10697/62500)⟩⟩, ⟨.polynomial 36, [7, 87, 80], ⟨28, true, (331033/1000000)⟩⟩, ⟨.polynomial 37, [9, 15, 76], ⟨34, true, (465691/1000000)⟩⟩, ⟨.polynomial 38, [60, 10, 74], ⟨56, false, (595951/1000000)⟩⟩, ⟨.polynomial 85, [61, 20, 92], ⟨357, false, (546707/1000000)⟩⟩, ⟨.polynomial 86, [12, 91, 74], ⟨38, true, (186599/500000)⟩⟩]
def state17 : List Endpoint := [⟨38, true, (186599/500000)⟩, ⟨357, false, (546707/1000000)⟩, ⟨56, false, (595951/1000000)⟩, ⟨34, true, (465691/1000000)⟩, ⟨28, true, (331033/1000000)⟩, ⟨78, true, (10697/62500)⟩, ⟨168, true, (26719/200000)⟩, ⟨568, true, (1811/12500)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 39, [95, 94, 14], ⟨45, true, (315529/1000000)⟩⟩, ⟨.polynomial 41, [95, 6, 10], ⟨58, true, (227059/500000)⟩⟩, ⟨.polynomial 42, [7, 20, 23], ⟨89, true, (106147/250000)⟩⟩, ⟨.polynomial 43, [93, 18, 80], ⟨235, true, (41397/125000)⟩⟩, ⟨.polynomial 87, [19, 89, 11], ⟨258, true, (23941/62500)⟩⟩, ⟨.polynomial 46, [82, 81, 22], ⟨357, true, (66451/200000)⟩⟩, ⟨.polynomial 47, [83, 80, 22], ⟨359, true, (38351/100000)⟩⟩, ⟨.polynomial 88, [32, 24, 50], ⟨156, true, (179749/500000)⟩⟩]
def state18 : List Endpoint := [⟨156, true, (179749/500000)⟩, ⟨359, true, (38351/100000)⟩, ⟨357, true, (66451/200000)⟩, ⟨258, true, (23941/62500)⟩, ⟨235, true, (41397/125000)⟩, ⟨89, true, (106147/250000)⟩, ⟨58, true, (227059/500000)⟩, ⟨45, true, (315529/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 49, [36, 52], ⟨129, true, (138929/1000000)⟩⟩, ⟨.polynomial 89, [48, 11], ⟨45, false, (150483/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [75, 95, 102, 22, 37, 65], ⟨269, false, (283309/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [76, 96, 103, 23, 10, 100, 82], ⟨456, true, (28523/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [77, 97, 104, 24, 9, 95], ⟨689, true, (182539/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [76, 7, 107, 35, 76], ⟨37, false, (225447/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [77, 8, 108, 36, 14, 74], ⟨78, false, (102193/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [78, 9, 109, 37, 79, 60], ⟨347, false, (605551/1000000)⟩⟩]
def state19 : List Endpoint := [⟨347, false, (605551/1000000)⟩, ⟨78, false, (102193/250000)⟩, ⟨37, false, (225447/500000)⟩, ⟨689, true, (182539/1000000)⟩, ⟨456, true, (28523/200000)⟩, ⟨269, false, (283309/500000)⟩, ⟨45, false, (150483/250000)⟩, ⟨129, true, (138929/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [79, 10, 110, 38, 78, 68], ⟨378, false, (471777/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [80, 11, 111, 39, 16, 99], ⟨457, true, (132801/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [81, 12, 112, 40, 41, 96], ⟨157, true, (58887/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [81, 94, 111, 32, 51, 100, 48], ⟨146, true, (191539/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [82, 95, 112, 33, 115, 51, 60], ⟨467, true, (38839/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [83, 96, 113, 34, 62, 41, 88], ⟨167, true, (105749/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [83, 32, 40, 117, 114, 64, 9], ⟨678, true, (106751/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [25, 40, 59, 117, 116, 91, 51], ⟨179, true, (127291/1000000)⟩⟩]
def state20 : List Endpoint := [⟨179, true, (127291/1000000)⟩, ⟨678, true, (106751/1000000)⟩, ⟨167, true, (105749/1000000)⟩, ⟨467, true, (38839/250000)⟩, ⟨146, true, (191539/500000)⟩, ⟨157, true, (58887/500000)⟩, ⟨457, true, (132801/1000000)⟩, ⟨378, false, (471777/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [83, 104, 111, 114, 59, 120, 23], ⟨56, true, (371187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [82, 35, 109, 36, 122, 57, 118], ⟨17, true, (114997/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [15, 92, 110, 34, 109, 13], ⟨789, true, (143867/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [81, 7, 53, 107, 20, 97, 95], ⟨569, true, (1761/8000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [12, 7, 104, 108, 52, 60, 2], ⟨16, true, (31417/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [82, 21, 55, 106, 108, 100, 58], ⟨468, true, (60291/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,1, true⟩, [83, 11, 50, 24, 84, 102], ⟨147, false, (372921/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [84, 12, 51, 25, 110, 102, 60], ⟨478, true, (95771/500000)⟩⟩]
def state21 : List Endpoint := [⟨478, true, (95771/500000)⟩, ⟨147, false, (372921/1000000)⟩, ⟨468, true, (60291/500000)⟩, ⟨16, true, (31417/200000)⟩, ⟨569, true, (1761/8000)⟩, ⟨789, true, (143867/1000000)⟩, ⟨17, true, (114997/1000000)⟩, ⟨56, true, (371187/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨478, true, (95771/500000)⟩, ⟨147, false, (372921/1000000)⟩, ⟨468, true, (60291/500000)⟩, ⟨16, true, (31417/200000)⟩, ⟨569, true, (1761/8000)⟩, ⟨789, true, (143867/1000000)⟩, ⟨17, true, (114997/1000000)⟩, ⟨56, true, (371187/1000000)⟩, ⟨179, true, (127291/1000000)⟩, ⟨678, true, (106751/1000000)⟩, ⟨167, true, (105749/1000000)⟩, ⟨467, true, (38839/250000)⟩, ⟨157, true, (58887/500000)⟩, ⟨457, true, (132801/1000000)⟩, ⟨378, false, (471777/1000000)⟩, ⟨78, false, (102193/250000)⟩, ⟨37, false, (225447/500000)⟩, ⟨456, true, (28523/200000)⟩, ⟨269, false, (283309/500000)⟩, ⟨45, false, (150483/250000)⟩, ⟨129, true, (138929/1000000)⟩, ⟨357, true, (66451/200000)⟩, ⟨258, true, (23941/62500)⟩, ⟨235, true, (41397/125000)⟩, ⟨58, true, (227059/500000)⟩, ⟨357, false, (546707/1000000)⟩, ⟨56, false, (595951/1000000)⟩, ⟨34, true, (465691/1000000)⟩, ⟨28, true, (331033/1000000)⟩, ⟨78, true, (10697/62500)⟩, ⟨168, true, (26719/200000)⟩, ⟨578, true, (94983/500000)⟩, ⟨36, true, (93599/500000)⟩, ⟨567, true, (29251/200000)⟩, ⟨79, true, (13881/125000)⟩, ⟨137, true, (74701/500000)⟩, ⟨13, true, (168979/1000000)⟩, ⟨25, true, (328169/1000000)⟩, ⟨27, true, (142169/1000000)⟩, ⟨457, false, (124421/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨158, false, (164833424283/200000000000)⟩, ⟨389, false, (17071024271/25000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨135, false, (876149/1000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨289, false, (174073/200000)⟩, ⟨128, false, (10401121543/12500000000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨58, false, (174254769853/200000000000)⟩, ⟨49, false, (3170517311/4000000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨28, false, (28494874469/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124579/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (123851/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (269207/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 20, 21, 22, 23, 26, 27, 28, 30, 33, 34, 35, 36, 37, 38, 41, 45, 49, 50, 52, 56, 67, 69, 70, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [48, 12, 35, 21, 48], ⟨157, false, (98623/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [26, 34, 71, 72, 73, 36], ⟨136, true, (14347/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,5, true⟩, [27, 35, 72, 73, 42, 41], ⟨456, false, (3816/15625)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,1, true⟩, [28, 36, 73, 74, 52, 69, 4], ⟨146, false, (77479/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [29, 37, 74, 75, 52, 3], ⟨156, false, (322587/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [19, 14, 74, 75, 96, 43, 33], ⟨26, true, (29923/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [2, 16, 17, 69, 47, 3], ⟨457, false, (9781/40000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [2, 17, 40, 19, 96, 43, 39], ⟨37, true, (258359/1000000)⟩⟩]
def state22 : List Endpoint := [⟨37, true, (258359/1000000)⟩, ⟨457, false, (9781/40000)⟩, ⟨26, true, (29923/200000)⟩, ⟨156, false, (322587/500000)⟩, ⟨146, false, (77479/125000)⟩, ⟨456, false, (3816/15625)⟩, ⟨136, true, (14347/100000)⟩, ⟨157, false, (98623/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [3, 18, 41, 20, 31, 50, 91], ⟨237, true, (174203/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [52, 70, 40, 21, 46, 99, 37], ⟨27, true, (153551/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [53, 71, 41, 22, 17, 13, 95], ⟨67, true, (69581/500000)⟩⟩, ⟨.polynomial 56, [1, 98, 91], ⟨25, true, (339551/1000000)⟩⟩, ⟨.polynomial 57, [6, 97, 91], ⟨28, true, (67123/200000)⟩⟩, ⟨.polynomial 59, [70, 5, 100], ⟨357, false, (52479/100000)⟩⟩, ⟨.polynomial 60, [6, 48, 81], ⟨39, true, (462407/1000000)⟩⟩, ⟨.polynomial 61, [103, 102, 28], ⟨45, true, (318801/1000000)⟩⟩]
def state23 : List Endpoint := [⟨45, true, (318801/1000000)⟩, ⟨39, true, (462407/1000000)⟩, ⟨357, false, (52479/100000)⟩, ⟨28, true, (67123/200000)⟩, ⟨25, true, (339551/1000000)⟩, ⟨67, true, (69581/500000)⟩, ⟨27, true, (153551/1000000)⟩, ⟨237, true, (174203/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 62, [104, 22, 79], ⟨14, true, (300997/1000000)⟩⟩, ⟨.polynomial 90, [46, 51, 22], ⟨89, true, (426067/1000000)⟩⟩, ⟨.polynomial 63, [9, 96, 85], ⟨239, true, (360203/1000000)⟩⟩, ⟨.polynomial 91, [100, 98, 21], ⟨248, true, (153291/500000)⟩⟩, ⟨.polynomial 64, [94, 90, 31], ⟨347, true, (85339/250000)⟩⟩, ⟨.polynomial 66, [92, 89, 25], ⟨359, true, (3249/8000)⟩⟩, ⟨.polynomial 67, [20, 91, 52], ⟨138, true, (74013/200000)⟩⟩, ⟨.polynomial 68, [58, 90, 31], ⟨139, true, (369693/1000000)⟩⟩]
def state24 : List Endpoint := [⟨139, true, (369693/1000000)⟩, ⟨138, true, (74013/200000)⟩, ⟨359, true, (3249/8000)⟩, ⟨347, true, (85339/250000)⟩, ⟨248, true, (153291/500000)⟩, ⟨239, true, (360203/1000000)⟩, ⟨89, true, (426067/1000000)⟩, ⟨14, true, (300997/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 69, [94, 93, 33], ⟨378, true, (292751/1000000)⟩⟩, ⟨.polynomial 70, [88, 25, 86], ⟨148, true, (188771/500000)⟩⟩, ⟨.polynomial 71, [36, 34, 86], ⟨169, true, (8151/25000)⟩⟩, ⟨.polynomial 6, [117, 104, 14, 47, 78], ⟨29, true, (133601/1000000)⟩⟩, ⟨.polynomial 92, [104, 26, 103, 99, 76], ⟨346, true, (46973/500000)⟩⟩, ⟨.polynomial 73, [101, 99, 100, 64, 15], ⟨136, true, (74731/500000)⟩⟩, ⟨.polynomial 12, [120, 105, 13, 72, 83], ⟨13, true, (33931/200000)⟩⟩, ⟨.polynomial 13, [0, 93, 117, 103, 76], ⟨15, true, (23281/200000)⟩⟩]
def state25 : List Endpoint := [⟨15, true, (23281/200000)⟩, ⟨13, true, (33931/200000)⟩, ⟨136, true, (74731/500000)⟩, ⟨346, true, (46973/500000)⟩, ⟨29, true, (133601/1000000)⟩, ⟨169, true, (8151/25000)⟩, ⟨148, true, (188771/500000)⟩, ⟨378, true, (292751/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 75, [120, 53, 119, 11, 48], ⟨457, true, (17367/125000)⟩⟩, ⟨.polynomial 16, [118, 110, 15, 112, 92], ⟨689, true, (9139/50000)⟩⟩, ⟨.polynomial 76, [112, 0, 111, 94, 52], ⟨789, true, (143907/1000000)⟩⟩, ⟨.polynomial 93, [5, 122, 45, 124, 105, 3, 61], ⟨137, true, (41159/250000)⟩⟩, ⟨.polynomial 20, [111, 121, 10, 68, 109, 39, 82], ⟨46, true, (217139/1000000)⟩⟩, ⟨.polynomial 94, [102, 27, 59, 125, 17, 124, 52], ⟨245, true, (95917/500000)⟩⟩, ⟨.polynomial 79, [100, 30, 14, 125, 16, 44, 86], ⟨79, true, (11997/100000)⟩⟩, ⟨.polynomial 22, [110, 68, 109, 63, 60, 124, 95], ⟨567, true, (40011/250000)⟩⟩]
def state26 : List Endpoint := [⟨567, true, (40011/250000)⟩, ⟨79, true, (11997/100000)⟩, ⟨245, true, (95917/500000)⟩, ⟨46, true, (217139/1000000)⟩, ⟨137, true, (41159/250000)⟩, ⟨789, true, (143907/1000000)⟩, ⟨689, true, (9139/50000)⟩, ⟨457, true, (17367/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨567, true, (40011/250000)⟩, ⟨79, true, (11997/100000)⟩, ⟨245, true, (95917/500000)⟩, ⟨46, true, (217139/1000000)⟩, ⟨137, true, (41159/250000)⟩, ⟨789, true, (143907/1000000)⟩, ⟨457, true, (17367/125000)⟩, ⟨13, true, (33931/200000)⟩, ⟨136, true, (74731/500000)⟩, ⟨346, true, (46973/500000)⟩, ⟨29, true, (133601/1000000)⟩, ⟨169, true, (8151/25000)⟩, ⟨148, true, (188771/500000)⟩, ⟨378, true, (292751/1000000)⟩, ⟨139, true, (369693/1000000)⟩, ⟨138, true, (74013/200000)⟩, ⟨359, true, (3249/8000)⟩, ⟨347, true, (85339/250000)⟩, ⟨239, true, (360203/1000000)⟩, ⟨14, true, (300997/1000000)⟩, ⟨45, true, (318801/1000000)⟩, ⟨39, true, (462407/1000000)⟩, ⟨357, false, (52479/100000)⟩, ⟨28, true, (67123/200000)⟩, ⟨25, true, (339551/1000000)⟩, ⟨67, true, (69581/500000)⟩, ⟨37, true, (258359/1000000)⟩, ⟨457, false, (9781/40000)⟩, ⟨478, true, (95771/500000)⟩, ⟨468, true, (60291/500000)⟩, ⟨17, true, (114997/1000000)⟩, ⟨167, true, (105749/1000000)⟩, ⟨467, true, (38839/250000)⟩, ⟨157, true, (58887/500000)⟩, ⟨456, true, (28523/200000)⟩, ⟨45, false, (150483/250000)⟩, ⟨357, true, (66451/200000)⟩, ⟨235, true, (41397/125000)⟩, ⟨34, true, (465691/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨158, false, (164833424283/200000000000)⟩, ⟨389, false, (17071024271/25000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨135, false, (876149/1000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨289, false, (174073/200000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨58, false, (174254769853/200000000000)⟩, ⟨49, false, (3170517311/4000000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨28, false, (28494874469/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124579/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (123851/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (269207/500000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 32, 33, 40, 42, 46, 50, 51, 52, 57, 59, 61, 63, 67, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 80, [2, 8, 34, 41, 77, 69, 47], ⟨256, true, (15193/100000)⟩⟩, ⟨.polynomial 27, [21, 68, 84, 10, 85, 69, 28], ⟨36, true, (3847/20000)⟩⟩, ⟨.polynomial 29, [77, 23, 83, 20, 25, 67, 45], ⟨26, true, (31549/200000)⟩⟩, ⟨.polynomial 30, [90, 9, 40, 87, 27, 20, 57], ⟨247, true, (11387/62500)⟩⟩, ⟨.polynomial 81, [63, 21, 18, 10, 20, 64, 50], ⟨479, true, (68983/500000)⟩⟩, ⟨.polynomial 82, [17, 41, 20, 11, 75, 38, 52], ⟨578, true, (42907/200000)⟩⟩, ⟨.polynomial 83, [86, 37, 84, 73, 47, 38, 53], ⟨267, true, (140413/1000000)⟩⟩, ⟨.polynomial 33, [79, 88, 27, 73, 92, 36, 62], ⟨568, true, (74483/500000)⟩⟩]
def state27 : List Endpoint := [⟨568, true, (74483/500000)⟩, ⟨267, true, (140413/1000000)⟩, ⟨578, true, (42907/200000)⟩, ⟨479, true, (68983/500000)⟩, ⟨247, true, (11387/62500)⟩, ⟨26, true, (31549/200000)⟩, ⟨36, true, (3847/20000)⟩, ⟨256, true, (15193/100000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 84, [79, 89, 27, 74, 15, 37, 63], ⟨168, true, (134817/1000000)⟩⟩, ⟨.polynomial 34, [47, 67, 28, 22, 16, 37, 56], ⟨78, true, (187249/1000000)⟩⟩, ⟨.polynomial 36, [7, 91, 85], ⟨28, true, (68749/200000)⟩⟩, ⟨.polynomial 38, [65, 9, 79], ⟨56, false, (590799/1000000)⟩⟩, ⟨.polynomial 86, [10, 93, 78], ⟨38, true, (7567/20000)⟩⟩, ⟨.polynomial 39, [97, 96, 19], ⟨45, true, (40617/125000)⟩⟩, ⟨.polynomial 40, [97, 39, 14], ⟨56, true, (196103/500000)⟩⟩, ⟨.polynomial 41, [98, 5, 9], ⟨58, true, (7731/15625)⟩⟩]
def state28 : List Endpoint := [⟨58, true, (7731/15625)⟩, ⟨56, true, (196103/500000)⟩, ⟨45, true, (40617/125000)⟩, ⟨38, true, (7567/20000)⟩, ⟨56, false, (590799/1000000)⟩, ⟨28, true, (68749/200000)⟩, ⟨78, true, (187249/1000000)⟩, ⟨168, true, (134817/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 42, [6, 17, 21], ⟨89, true, (225563/500000)⟩⟩, ⟨.polynomial 95, [96, 94, 26], ⟨234, true, (139973/500000)⟩⟩, ⟨.polynomial 43, [97, 17, 86], ⟨235, true, (33793/100000)⟩⟩, ⟨.polynomial 87, [18, 94, 11], ⟨258, true, (49237/125000)⟩⟩, ⟨.polynomial 96, [29, 87, 52], ⟨347, true, (171151/500000)⟩⟩, ⟨.polynomial 46, [89, 88, 21], ⟨357, true, (86511/250000)⟩⟩, ⟨.polynomial 88, [55, 22, 53], ⟨156, true, (383567/1000000)⟩⟩, ⟨.polynomial 97, [42, 58], ⟨15, true, (12389/100000)⟩⟩]
def state29 : List Endpoint := [⟨15, true, (12389/100000)⟩, ⟨156, true, (383567/1000000)⟩, ⟨357, true, (86511/250000)⟩, ⟨347, true, (171151/500000)⟩, ⟨258, true, (49237/125000)⟩, ⟨235, true, (33793/100000)⟩, ⟨234, true, (139973/500000)⟩, ⟨89, true, (225563/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 98, [37, 46], ⟨358, true, (35643/250000)⟩⟩, ⟨.polynomial 52, [7], ⟨123, true, (139973/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [82, 101, 107, 23, 36, 74], ⟨269, false, (564499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [83, 102, 108, 24, 13, 29, 89], ⟨456, true, (146977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [84, 103, 109, 25, 11, 101], ⟨689, true, (186869/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [83, 7, 112, 55, 83], ⟨37, false, (87421/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [84, 8, 113, 56, 17, 81], ⟨78, false, (394513/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [85, 9, 114, 57, 86, 70], ⟨347, false, (7403/12500)⟩⟩]
def state30 : List Endpoint := [⟨347, false, (7403/12500)⟩, ⟨78, false, (394513/1000000)⟩, ⟨37, false, (87421/200000)⟩, ⟨689, true, (186869/1000000)⟩, ⟨456, true, (146977/1000000)⟩, ⟨269, false, (564499/1000000)⟩, ⟨123, true, (139973/500000)⟩, ⟨358, true, (35643/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [86, 10, 115, 58, 18, 104], ⟨457, true, (141483/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [87, 11, 116, 59, 9, 102], ⟨157, true, (122597/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [87, 100, 115, 32, 53, 105, 46], ⟨146, true, (196573/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [88, 101, 116, 33, 119, 14, 63], ⟨467, true, (33747/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [89, 102, 117, 34, 66, 40, 94], ⟨167, true, (2173/20000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [89, 32, 38, 121, 118, 66, 8], ⟨678, true, (27047/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [26, 38, 63, 121, 120, 97, 49], ⟨179, true, (129683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [88, 34, 113, 35, 125, 58, 121], ⟨17, true, (14403/125000)⟩⟩]
def state31 : List Endpoint := [⟨17, true, (14403/125000)⟩, ⟨179, true, (129683/1000000)⟩, ⟨678, true, (27047/250000)⟩, ⟨167, true, (2173/20000)⟩, ⟨467, true, (33747/200000)⟩, ⟨146, true, (196573/500000)⟩, ⟨157, true, (122597/1000000)⟩, ⟨457, true, (141483/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨17, true, (14403/125000)⟩, ⟨179, true, (129683/1000000)⟩, ⟨678, true, (27047/250000)⟩, ⟨167, true, (2173/20000)⟩, ⟨467, true, (33747/200000)⟩, ⟨146, true, (196573/500000)⟩, ⟨157, true, (122597/1000000)⟩, ⟨457, true, (141483/1000000)⟩, ⟨347, false, (7403/12500)⟩, ⟨78, false, (394513/1000000)⟩, ⟨37, false, (87421/200000)⟩, ⟨689, true, (186869/1000000)⟩, ⟨456, true, (146977/1000000)⟩, ⟨269, false, (564499/1000000)⟩, ⟨123, true, (139973/500000)⟩, ⟨358, true, (35643/250000)⟩, ⟨15, true, (12389/100000)⟩, ⟨156, true, (383567/1000000)⟩, ⟨357, true, (86511/250000)⟩, ⟨258, true, (49237/125000)⟩, ⟨235, true, (33793/100000)⟩, ⟨58, true, (7731/15625)⟩, ⟨56, true, (196103/500000)⟩, ⟨56, false, (590799/1000000)⟩, ⟨28, true, (68749/200000)⟩, ⟨78, true, (187249/1000000)⟩, ⟨168, true, (134817/1000000)⟩, ⟨267, true, (140413/1000000)⟩, ⟨578, true, (42907/200000)⟩, ⟨36, true, (3847/20000)⟩, ⟨567, true, (40011/250000)⟩, ⟨79, true, (11997/100000)⟩, ⟨46, true, (217139/1000000)⟩, ⟨137, true, (41159/250000)⟩, ⟨13, true, (33931/200000)⟩, ⟨136, true, (74731/500000)⟩, ⟨346, true, (46973/500000)⟩, ⟨148, true, (188771/500000)⟩, ⟨359, true, (3249/8000)⟩, ⟨14, true, (300997/1000000)⟩, ⟨357, false, (52479/100000)⟩, ⟨25, true, (339551/1000000)⟩, ⟨457, false, (9781/40000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (164833424283/200000000000)⟩, ⟨389, false, (17071024271/25000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨135, false, (876149/1000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨58, false, (174254769853/200000000000)⟩, ⟨49, false, (3170517311/4000000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨28, false, (28494874469/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124579/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (123851/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 25, 28, 29, 30, 31, 33, 34, 38, 40, 41, 43, 44, 47, 48, 49, 52, 56, 59, 62, 64, 67, 79, 80, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 121, 122, 123, 124, 125, 126, 127] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [13, 59, 76, 27, 75, 11], ⟨789, true, (145121/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [51, 6, 36, 37, 39, 64, 62], ⟨569, true, (116811/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [10, 6, 71, 38, 36, 41, 2], ⟨16, true, (4997/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [52, 20, 38, 73, 77, 76], ⟨346, true, (94793/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [53, 21, 39, 74, 76, 68, 41], ⟨468, true, (123203/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [54, 11, 38, 23, 77, 69, 42], ⟨478, true, (102691/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [55, 12, 39, 24, 55], ⟨157, false, (365469/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [47, 37, 76, 77, 78, 40], ⟨136, true, (76081/500000)⟩⟩]
def state32 : List Endpoint := [⟨136, true, (76081/500000)⟩, ⟨157, false, (365469/1000000)⟩, ⟨478, true, (102691/500000)⟩, ⟨468, true, (123203/1000000)⟩, ⟨346, true, (94793/1000000)⟩, ⟨16, true, (4997/31250)⟩, ⟨569, true, (116811/500000)⟩, ⟨789, true, (145121/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,5, true⟩, [48, 38, 77, 78, 51, 50], ⟨456, false, (240879/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [49, 39, 78, 79, 58, 2], ⟨156, false, (39399/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [0, 13, 40, 16, 95, 44, 39], ⟨37, true, (132221/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [1, 14, 41, 17, 31, 25, 91], ⟨237, true, (182677/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, true⟩, [2, 15, 42, 18, 56, 3], ⟨457, false, (48119/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [58, 73, 41, 19, 54, 99, 37], ⟨27, true, (3953/25000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [59, 74, 42, 20, 36, 11, 95], ⟨67, true, (72089/500000)⟩⟩, ⟨.polynomial 56, [1, 98, 93], ⟨25, true, (8603/25000)⟩⟩]
def state33 : List Endpoint := [⟨25, true, (8603/25000)⟩, ⟨67, true, (72089/500000)⟩, ⟨27, true, (3953/25000)⟩, ⟨457, false, (48119/200000)⟩, ⟨237, true, (182677/1000000)⟩, ⟨37, true, (132221/500000)⟩, ⟨156, false, (39399/62500)⟩, ⟨456, false, (240879/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 58, [45, 48, 12], ⟨34, true, (252141/500000)⟩⟩, ⟨.polynomial 59, [6, 100, 35], ⟨35, true, (351743/500000)⟩⟩, ⟨.polynomial 59, [74, 7, 101], ⟨357, false, (518707/1000000)⟩⟩, ⟨.polynomial 60, [8, 50, 85], ⟨39, true, (119353/250000)⟩⟩, ⟨.polynomial 61, [104, 103, 27], ⟨45, true, (327483/1000000)⟩⟩, ⟨.polynomial 62, [105, 21, 83], ⟨14, true, (37653/125000)⟩⟩, ⟨.polynomial 90, [47, 53, 21], ⟨89, true, (22617/50000)⟩⟩, ⟨.polynomial 63, [11, 99, 89], ⟨239, true, (368677/1000000)⟩⟩]
def state34 : List Endpoint := [⟨239, true, (368677/1000000)⟩, ⟨89, true, (22617/50000)⟩, ⟨14, true, (37653/125000)⟩, ⟨45, true, (327483/1000000)⟩, ⟨39, true, (119353/250000)⟩, ⟨357, false, (518707/1000000)⟩, ⟨35, true, (351743/500000)⟩, ⟨34, true, (252141/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 91, [103, 101, 19], ⟨248, true, (309203/1000000)⟩⟩, ⟨.polynomial 64, [21, 94, 29], ⟨347, true, (22283/62500)⟩⟩, ⟨.polynomial 66, [96, 93, 24], ⟨359, true, (209811/500000)⟩⟩, ⟨.polynomial 67, [19, 95, 53], ⟨138, true, (379979/1000000)⟩⟩, ⟨.polynomial 68, [61, 94, 29], ⟨139, true, (387319/1000000)⟩⟩, ⟨.polynomial 69, [98, 97, 31], ⟨378, true, (73547/250000)⟩⟩, ⟨.polynomial 70, [92, 24, 90], ⟨148, true, (195691/500000)⟩⟩, ⟨.polynomial 71, [34, 32, 90], ⟨169, true, (331333/1000000)⟩⟩]
def state35 : List Endpoint := [⟨169, true, (331333/1000000)⟩, ⟨148, true, (195691/500000)⟩, ⟨378, true, (73547/250000)⟩, ⟨139, true, (387319/1000000)⟩, ⟨138, true, (379979/1000000)⟩, ⟨359, true, (209811/500000)⟩, ⟨347, true, (22283/62500)⟩, ⟨248, true, (309203/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨169, true, (331333/1000000)⟩, ⟨148, true, (195691/500000)⟩, ⟨378, true, (73547/250000)⟩, ⟨139, true, (387319/1000000)⟩, ⟨138, true, (379979/1000000)⟩, ⟨359, true, (209811/500000)⟩, ⟨347, true, (22283/62500)⟩, ⟨248, true, (309203/1000000)⟩, ⟨239, true, (368677/1000000)⟩, ⟨89, true, (22617/50000)⟩, ⟨14, true, (37653/125000)⟩, ⟨45, true, (327483/1000000)⟩, ⟨39, true, (119353/250000)⟩, ⟨357, false, (518707/1000000)⟩, ⟨35, true, (351743/500000)⟩, ⟨34, true, (252141/500000)⟩, ⟨25, true, (8603/25000)⟩, ⟨67, true, (72089/500000)⟩, ⟨27, true, (3953/25000)⟩, ⟨457, false, (48119/200000)⟩, ⟨237, true, (182677/1000000)⟩, ⟨136, true, (76081/500000)⟩, ⟨478, true, (102691/500000)⟩, ⟨468, true, (123203/1000000)⟩, ⟨16, true, (4997/31250)⟩, ⟨17, true, (14403/125000)⟩, ⟨167, true, (2173/20000)⟩, ⟨467, true, (33747/200000)⟩, ⟨78, false, (394513/1000000)⟩, ⟨37, false, (87421/200000)⟩, ⟨456, true, (146977/1000000)⟩, ⟨269, false, (564499/1000000)⟩, ⟨123, true, (139973/500000)⟩, ⟨358, true, (35643/250000)⟩, ⟨15, true, (12389/100000)⟩, ⟨357, true, (86511/250000)⟩, ⟨258, true, (49237/125000)⟩, ⟨235, true, (33793/100000)⟩, ⟨58, true, (7731/15625)⟩, ⟨56, false, (590799/1000000)⟩, ⟨28, true, (68749/200000)⟩, ⟨78, true, (187249/1000000)⟩, ⟨36, true, (3847/20000)⟩, ⟨137, true, (41159/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (164833424283/200000000000)⟩, ⟨389, false, (17071024271/25000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨135, false, (876149/1000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨58, false, (174254769853/200000000000)⟩, ⟨49, false, (3170517311/4000000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨28, false, (28494874469/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124579/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (123851/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 26, 27, 29, 32, 35, 36, 41, 42, 44, 45, 46, 47, 48, 50, 51, 52, 53, 55, 56, 57, 61, 65, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 118, 119] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 99, [37, 70, 20, 71, 13], ⟨236, true, (4667/50000)⟩⟩, ⟨.polynomial 92, [76, 22, 75, 72, 51], ⟨346, true, (47587/500000)⟩⟩, ⟨.polynomial 73, [74, 72, 73, 45, 15], ⟨136, true, (76973/500000)⟩⟩, ⟨.polynomial 100, [60, 22, 86, 78, 38], ⟨45, false, (287939/500000)⟩⟩, ⟨.polynomial 101, [18, 69, 15, 37, 58], ⟨345, true, (64339/500000)⟩⟩, ⟨.polynomial 12, [90, 79, 15, 37, 58], ⟨13, true, (170053/1000000)⟩⟩, ⟨.polynomial 75, [90, 41, 89, 12, 25], ⟨37, true, (271573/1000000)⟩⟩, ⟨.polynomial 75, [91, 42, 90, 13, 36], ⟨457, true, (149481/1000000)⟩⟩]
def state36 : List Endpoint := [⟨457, true, (149481/1000000)⟩, ⟨37, true, (271573/1000000)⟩, ⟨13, true, (170053/1000000)⟩, ⟨345, true, (64339/500000)⟩, ⟨45, false, (287939/500000)⟩, ⟨136, true, (76973/500000)⟩, ⟨346, true, (47587/500000)⟩, ⟨236, true, (4667/50000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 102, [91, 51, 33, 43, 37], ⟨157, true, (15781/125000)⟩⟩, ⟨.polynomial 16, [90, 85, 18, 87, 68], ⟨689, true, (46767/250000)⟩⟩, ⟨.polynomial 76, [87, 0, 86, 70, 41], ⟨789, true, (72577/500000)⟩⟩, ⟨.polynomial 93, [8, 94, 37, 25, 81, 45, 50], ⟨137, true, (43277/250000)⟩⟩, ⟨.polynomial 20, [86, 93, 13, 54, 85, 36, 60], ⟨46, true, (56049/250000)⟩⟩, ⟨.polynomial 94, [78, 31, 49, 97, 20, 96, 41], ⟨245, true, (101509/500000)⟩⟩, ⟨.polynomial 79, [76, 7, 17, 97, 19, 39, 64], ⟨79, true, (31281/250000)⟩⟩, ⟨.polynomial 22, [86, 56, 85, 53, 50, 96, 71], ⟨567, true, (171837/1000000)⟩⟩]
def state37 : List Endpoint := [⟨567, true, (171837/1000000)⟩, ⟨79, true, (31281/250000)⟩, ⟨245, true, (101509/500000)⟩, ⟨46, true, (56049/250000)⟩, ⟨137, true, (43277/250000)⟩, ⟨789, true, (72577/500000)⟩, ⟨689, true, (46767/250000)⟩, ⟨157, true, (15781/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 80, [2, 13, 46, 48, 96, 88, 67], ⟨256, true, (156429/1000000)⟩⟩, ⟨.polynomial 27, [28, 87, 100, 15, 101, 88, 36], ⟨36, true, (99661/500000)⟩⟩, ⟨.polynomial 29, [96, 30, 99, 26, 58, 86, 65], ⟨26, true, (3241/20000)⟩⟩, ⟨.polynomial 30, [105, 11, 56, 103, 35, 25, 76], ⟨247, true, (23971/125000)⟩⟩, ⟨.polynomial 81, [82, 26, 23, 12, 25, 83, 70], ⟨479, true, (74233/500000)⟩⟩, ⟨.polynomial 82, [22, 56, 25, 13, 94, 12, 72], ⟨578, true, (233003/1000000)⟩⟩, ⟨.polynomial 33, [17, 103, 33, 91, 36, 45, 80], ⟨568, true, (15403/100000)⟩⟩, ⟨.polynomial 84, [97, 104, 33, 92, 17, 46, 81], ⟨168, true, (135431/1000000)⟩⟩]
def state38 : List Endpoint := [⟨168, true, (135431/1000000)⟩, ⟨568, true, (15403/100000)⟩, ⟨578, true, (233003/1000000)⟩, ⟨479, true, (74233/500000)⟩, ⟨247, true, (23971/125000)⟩, ⟨26, true, (3241/20000)⟩, ⟨36, true, (99661/500000)⟩, ⟨256, true, (156429/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨168, true, (135431/1000000)⟩, ⟨568, true, (15403/100000)⟩, ⟨578, true, (233003/1000000)⟩, ⟨479, true, (74233/500000)⟩, ⟨247, true, (23971/125000)⟩, ⟨26, true, (3241/20000)⟩, ⟨36, true, (99661/500000)⟩, ⟨256, true, (156429/1000000)⟩, ⟨567, true, (171837/1000000)⟩, ⟨79, true, (31281/250000)⟩, ⟨245, true, (101509/500000)⟩, ⟨46, true, (56049/250000)⟩, ⟨137, true, (43277/250000)⟩, ⟨789, true, (72577/500000)⟩, ⟨157, true, (15781/125000)⟩, ⟨457, true, (149481/1000000)⟩, ⟨37, true, (271573/1000000)⟩, ⟨13, true, (170053/1000000)⟩, ⟨345, true, (64339/500000)⟩, ⟨45, false, (287939/500000)⟩, ⟨136, true, (76973/500000)⟩, ⟨346, true, (47587/500000)⟩, ⟨236, true, (4667/50000)⟩, ⟨169, true, (331333/1000000)⟩, ⟨148, true, (195691/500000)⟩, ⟨378, true, (73547/250000)⟩, ⟨359, true, (209811/500000)⟩, ⟨14, true, (37653/125000)⟩, ⟨34, true, (252141/500000)⟩, ⟨25, true, (8603/25000)⟩, ⟨67, true, (72089/500000)⟩, ⟨457, false, (48119/200000)⟩, ⟨478, true, (102691/500000)⟩, ⟨468, true, (123203/1000000)⟩, ⟨17, true, (14403/125000)⟩, ⟨167, true, (2173/20000)⟩, ⟨467, true, (33747/200000)⟩, ⟨357, true, (86511/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (164833424283/200000000000)⟩, ⟨389, false, (17071024271/25000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨58, false, (174254769853/200000000000)⟩, ⟨49, false, (3170517311/4000000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨28, false, (28494874469/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124579/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 34, 39, 40, 41, 43, 46, 47, 49, 50, 51, 59, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 34, [28, 53, 27, 25, 17, 32, 44], ⟨78, true, (38939/200000)⟩⟩, ⟨.polynomial 36, [6, 73, 70], ⟨28, true, (6961/20000)⟩⟩, ⟨.polynomial 38, [52, 8, 65], ⟨56, false, (583827/1000000)⟩⟩, ⟨.polynomial 85, [19, 77, 40], ⟨35, true, (710617/1000000)⟩⟩, ⟨.polynomial 85, [54, 20, 78], ⟨357, false, (63947/125000)⟩⟩, ⟨.polynomial 86, [11, 77, 66], ⟨38, true, (192661/500000)⟩⟩, ⟨.polynomial 39, [81, 80, 21], ⟨45, true, (335481/1000000)⟩⟩, ⟨.polynomial 40, [81, 37, 15], ⟨56, true, (81803/200000)⟩⟩]
def state39 : List Endpoint := [⟨56, true, (81803/200000)⟩, ⟨45, true, (335481/1000000)⟩, ⟨38, true, (192661/500000)⟩, ⟨357, false, (63947/125000)⟩, ⟨35, true, (710617/1000000)⟩, ⟨56, false, (583827/1000000)⟩, ⟨28, true, (6961/20000)⟩, ⟨78, true, (38939/200000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 41, [82, 7, 10], ⟨58, true, (260349/500000)⟩⟩, ⟨.polynomial 42, [8, 18, 22], ⟨89, true, (464973/1000000)⟩⟩, ⟨.polynomial 95, [32, 81, 31], ⟨234, true, (140757/500000)⟩⟩, ⟨.polynomial 43, [33, 18, 74], ⟨235, true, (342769/1000000)⟩⟩, ⟨.polynomial 87, [19, 81, 13], ⟨258, true, (403459/1000000)⟩⟩, ⟨.polynomial 96, [34, 75, 49], ⟨347, true, (356909/1000000)⟩⟩, ⟨.polynomial 46, [77, 76, 22], ⟨357, true, (357837/1000000)⟩⟩, ⟨.polynomial 88, [29, 23, 50], ⟨156, true, (81347/200000)⟩⟩]
def state40 : List Endpoint := [⟨156, true, (81347/200000)⟩, ⟨357, true, (357837/1000000)⟩, ⟨347, true, (356909/1000000)⟩, ⟨258, true, (403459/1000000)⟩, ⟨235, true, (342769/1000000)⟩, ⟨234, true, (140757/500000)⟩, ⟨89, true, (464973/1000000)⟩, ⟨58, true, (260349/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 97, [43, 35], ⟨15, true, (26331/200000)⟩⟩, ⟨.polynomial 98, [42, 12], ⟨358, true, (2298/15625)⟩⟩, ⟨.polynomial 52, [7], ⟨123, true, (140757/500000)⟩⟩, ⟨.polynomial 54, [37], ⟨135, false, (435661/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [72, 89, 92, 25, 13, 30, 77], ⟨456, true, (150523/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [73, 90, 93, 26, 11, 88], ⟨689, true, (189129/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [72, 7, 96, 38, 72], ⟨37, false, (13291/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [73, 8, 97, 39, 17, 70], ⟨78, false, (76409/200000)⟩⟩]
def state41 : List Endpoint := [⟨78, false, (76409/200000)⟩, ⟨37, false, (13291/31250)⟩, ⟨689, true, (189129/1000000)⟩, ⟨456, true, (150523/1000000)⟩, ⟨135, false, (435661/500000)⟩, ⟨123, true, (140757/500000)⟩, ⟨358, true, (2298/15625)⟩, ⟨15, true, (26331/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [74, 9, 98, 40, 75, 62], ⟨347, false, (116843/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,5, false⟩, [75, 10, 99, 41, 18, 43], ⟨457, true, (6027/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [76, 11, 100, 42, 9, 90], ⟨157, true, (31859/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [76, 88, 99, 33, 54, 93, 51], ⟨146, true, (399171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [77, 89, 100, 34, 103, 14, 60], ⟨467, true, (177369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [78, 90, 101, 35, 63, 41, 82], ⟨167, true, (13763/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [78, 33, 39, 105, 102, 63, 8], ⟨678, true, (54523/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [28, 39, 61, 105, 104, 85, 54], ⟨179, true, (32741/250000)⟩⟩]
def state42 : List Endpoint := [⟨179, true, (32741/250000)⟩, ⟨678, true, (54523/500000)⟩, ⟨167, true, (13763/125000)⟩, ⟨467, true, (177369/1000000)⟩, ⟨146, true, (399171/1000000)⟩, ⟨157, true, (31859/250000)⟩, ⟨457, true, (6027/40000)⟩, ⟨347, false, (116843/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [77, 35, 100, 36, 108, 59, 105], ⟨17, true, (115249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [77, 5, 53, 54, 59, 89, 87], ⟨569, true, (241931/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [9, 5, 96, 55, 51, 61, 1], ⟨16, true, (40373/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [15, 19, 55, 98, 53, 101], ⟨346, true, (12101/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [16, 20, 56, 99, 101, 93, 60], ⟨468, true, (124847/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,3, false⟩, [17, 10, 49, 22, 25, 18], ⟨237, true, (183711/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [18, 11, 50, 23, 103, 95, 62], ⟨478, true, (10777/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [19, 12, 51, 24, 19], ⟨157, false, (340377/1000000)⟩⟩]
def state43 : List Endpoint := [⟨157, false, (340377/1000000)⟩, ⟨478, true, (10777/50000)⟩, ⟨237, true, (183711/1000000)⟩, ⟨468, true, (124847/1000000)⟩, ⟨346, true, (12101/125000)⟩, ⟨16, true, (40373/250000)⟩, ⟨569, true, (241931/1000000)⟩, ⟨17, true, (115249/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨157, false, (340377/1000000)⟩, ⟨478, true, (10777/50000)⟩, ⟨237, true, (183711/1000000)⟩, ⟨468, true, (124847/1000000)⟩, ⟨346, true, (12101/125000)⟩, ⟨16, true, (40373/250000)⟩, ⟨569, true, (241931/1000000)⟩, ⟨17, true, (115249/1000000)⟩, ⟨179, true, (32741/250000)⟩, ⟨678, true, (54523/500000)⟩, ⟨167, true, (13763/125000)⟩, ⟨467, true, (177369/1000000)⟩, ⟨146, true, (399171/1000000)⟩, ⟨157, true, (31859/250000)⟩, ⟨457, true, (6027/40000)⟩, ⟨78, false, (76409/200000)⟩, ⟨37, false, (13291/31250)⟩, ⟨456, true, (150523/1000000)⟩, ⟨135, false, (435661/500000)⟩, ⟨123, true, (140757/500000)⟩, ⟨358, true, (2298/15625)⟩, ⟨15, true, (26331/200000)⟩, ⟨357, true, (357837/1000000)⟩, ⟨258, true, (403459/1000000)⟩, ⟨235, true, (342769/1000000)⟩, ⟨58, true, (260349/500000)⟩, ⟨56, true, (81803/200000)⟩, ⟨45, true, (335481/1000000)⟩, ⟨357, false, (63947/125000)⟩, ⟨35, true, (710617/1000000)⟩, ⟨56, false, (583827/1000000)⟩, ⟨28, true, (6961/20000)⟩, ⟨78, true, (38939/200000)⟩, ⟨168, true, (135431/1000000)⟩, ⟨578, true, (233003/1000000)⟩, ⟨36, true, (99661/500000)⟩, ⟨256, true, (156429/1000000)⟩, ⟨567, true, (171837/1000000)⟩, ⟨79, true, (31281/250000)⟩, ⟨46, true, (56049/250000)⟩, ⟨137, true, (43277/250000)⟩, ⟨13, true, (170053/1000000)⟩, ⟨345, true, (64339/500000)⟩, ⟨25, true, (8603/25000)⟩, ⟨457, false, (48119/200000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (164833424283/200000000000)⟩, ⟨389, false, (17071024271/25000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨58, false, (174254769853/200000000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨28, false, (28494874469/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124579/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 25, 27, 28, 31, 32, 33, 35, 36, 37, 38, 39, 40, 42, 46, 47, 48, 49, 51, 52, 57, 58, 69, 71, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,4, false⟩, [28, 37, 67, 68, 57, 27, 79], ⟨46, false, (91099/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [29, 38, 68, 69, 25, 3], ⟨236, true, (95709/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [30, 39, 69, 70, 71, 42], ⟨136, true, (2463/15625)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,5, true⟩, [31, 40, 70, 71, 48, 47], ⟨456, false, (119241/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [32, 41, 71, 72, 22, 4], ⟨156, false, (616403/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [0, 15, 42, 18, 34, 46, 40], ⟨37, true, (272661/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [1, 16, 43, 19, 30, 25, 4], ⟨237, true, (191637/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, true⟩, [2, 17, 44, 20, 53, 3], ⟨457, false, (237383/1000000)⟩⟩]
def state44 : List Endpoint := [⟨457, false, (237383/1000000)⟩, ⟨237, true, (191637/1000000)⟩, ⟨37, true, (272661/1000000)⟩, ⟨156, false, (616403/1000000)⟩, ⟨456, false, (119241/500000)⟩, ⟨136, true, (2463/15625)⟩, ⟨236, true, (95709/1000000)⟩, ⟨46, false, (91099/200000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [55, 67, 42, 21, 51, 88, 39], ⟨27, true, (160773/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [56, 68, 43, 22, 35, 14, 85], ⟨67, true, (148023/1000000)⟩⟩, ⟨.polynomial 56, [1, 88, 84], ⟨25, true, (346773/1000000)⟩⟩, ⟨.polynomial 58, [46, 50, 15], ⟨34, true, (260163/500000)⟩⟩, ⟨.polynomial 59, [6, 90, 34], ⟨35, true, (361749/500000)⟩⟩, ⟨.polynomial 59, [69, 7, 91], ⟨357, false, (63811/125000)⟩⟩, ⟨.polynomial 60, [8, 52, 78], ⟨39, true, (98157/200000)⟩⟩, ⟨.polynomial 61, [94, 93, 29], ⟨45, true, (13467/40000)⟩⟩]
def state45 : List Endpoint := [⟨45, true, (13467/40000)⟩, ⟨39, true, (98157/200000)⟩, ⟨357, false, (63811/125000)⟩, ⟨35, true, (361749/500000)⟩, ⟨34, true, (260163/500000)⟩, ⟨25, true, (346773/1000000)⟩, ⟨67, true, (148023/1000000)⟩, ⟨27, true, (160773/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 62, [95, 23, 77], ⟨14, true, (301249/1000000)⟩⟩, ⟨.polynomial 103, [95, 7, 54], ⟨56, true, (20643/50000)⟩⟩, ⟨.polynomial 104, [16, 54, 86], ⟨235, true, (172569/500000)⟩⟩, ⟨.polynomial 63, [12, 91, 83], ⟨239, true, (377637/1000000)⟩⟩, ⟨.polynomial 91, [95, 93, 23], ⟨248, true, (310847/1000000)⟩⟩, ⟨.polynomial 64, [25, 88, 32], ⟨347, true, (367177/1000000)⟩⟩, ⟨.polynomial 66, [90, 87, 28], ⟨359, true, (427931/1000000)⟩⟩, ⟨.polynomial 67, [20, 89, 56], ⟨138, true, (386063/1000000)⟩⟩]
def state46 : List Endpoint := [⟨138, true, (386063/1000000)⟩, ⟨359, true, (427931/1000000)⟩, ⟨347, true, (367177/1000000)⟩, ⟨248, true, (310847/1000000)⟩, ⟨239, true, (377637/1000000)⟩, ⟨235, true, (172569/500000)⟩, ⟨56, true, (20643/50000)⟩, ⟨14, true, (301249/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 68, [64, 88, 32], ⟨139, true, (24817/62500)⟩⟩, ⟨.polynomial 69, [92, 91, 34], ⟨378, true, (147523/500000)⟩⟩, ⟨.polynomial 70, [87, 27, 85], ⟨148, true, (20077/50000)⟩⟩, ⟨.polynomial 99, [8, 94, 20, 95, 13], ⟨236, true, (24447/250000)⟩⟩, ⟨.polynomial 73, [97, 95, 96, 68, 14], ⟨136, true, (9873/62500)⟩⟩, ⟨.polynomial 100, [85, 21, 107, 71, 51], ⟨45, false, (27389/50000)⟩⟩, ⟨.polynomial 101, [17, 92, 14, 50, 84], ⟨345, true, (134057/1000000)⟩⟩, ⟨.polynomial 12, [111, 102, 14, 50, 84], ⟨13, true, (170601/1000000)⟩⟩]
def state47 : List Endpoint := [⟨13, true, (170601/1000000)⟩, ⟨345, true, (134057/1000000)⟩, ⟨45, false, (27389/50000)⟩, ⟨136, true, (9873/62500)⟩, ⟨236, true, (24447/250000)⟩, ⟨148, true, (20077/50000)⟩, ⟨378, true, (147523/500000)⟩, ⟨139, true, (24817/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 105, [100, 44, 3, 49, 27], ⟨346, true, (247/2500)⟩⟩, ⟨.polynomial 75, [112, 55, 111, 11, 25], ⟨37, true, (7101/25000)⟩⟩, ⟨.polynomial 75, [113, 56, 112, 12, 50], ⟨457, true, (158533/1000000)⟩⟩, ⟨.polynomial 102, [113, 75, 42, 57, 51], ⟨157, true, (134817/1000000)⟩⟩, ⟨.polynomial 93, [7, 114, 46, 23, 103, 57, 66], ⟨137, true, (182579/1000000)⟩⟩, ⟨.polynomial 106, [6, 113, 99, 72, 107, 19, 36], ⟨358, true, (76181/500000)⟩⟩, ⟨.polynomial 20, [109, 114, 11, 73, 108, 43, 87], ⟨46, true, (231299/1000000)⟩⟩, ⟨.polynomial 94, [101, 30, 62, 118, 18, 117, 54], ⟨245, true, (213017/1000000)⟩⟩]
def state48 : List Endpoint := [⟨245, true, (213017/1000000)⟩, ⟨46, true, (231299/1000000)⟩, ⟨358, true, (76181/500000)⟩, ⟨137, true, (182579/1000000)⟩, ⟨157, true, (134817/1000000)⟩, ⟨457, true, (158533/1000000)⟩, ⟨37, true, (7101/25000)⟩, ⟨346, true, (247/2500)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨245, true, (213017/1000000)⟩, ⟨46, true, (231299/1000000)⟩, ⟨358, true, (76181/500000)⟩, ⟨137, true, (182579/1000000)⟩, ⟨157, true, (134817/1000000)⟩, ⟨457, true, (158533/1000000)⟩, ⟨37, true, (7101/25000)⟩, ⟨346, true, (247/2500)⟩, ⟨13, true, (170601/1000000)⟩, ⟨345, true, (134057/1000000)⟩, ⟨45, false, (27389/50000)⟩, ⟨136, true, (9873/62500)⟩, ⟨236, true, (24447/250000)⟩, ⟨148, true, (20077/50000)⟩, ⟨378, true, (147523/500000)⟩, ⟨139, true, (24817/62500)⟩, ⟨138, true, (386063/1000000)⟩, ⟨359, true, (427931/1000000)⟩, ⟨347, true, (367177/1000000)⟩, ⟨239, true, (377637/1000000)⟩, ⟨235, true, (172569/500000)⟩, ⟨14, true, (301249/1000000)⟩, ⟨45, true, (13467/40000)⟩, ⟨39, true, (98157/200000)⟩, ⟨35, true, (361749/500000)⟩, ⟨34, true, (260163/500000)⟩, ⟨25, true, (346773/1000000)⟩, ⟨67, true, (148023/1000000)⟩, ⟨457, false, (237383/1000000)⟩, ⟨456, false, (119241/500000)⟩, ⟨478, true, (10777/50000)⟩, ⟨468, true, (124847/1000000)⟩, ⟨17, true, (115249/1000000)⟩, ⟨167, true, (13763/125000)⟩, ⟨467, true, (177369/1000000)⟩, ⟨456, true, (150523/1000000)⟩, ⟨135, false, (435661/500000)⟩, ⟨123, true, (140757/500000)⟩, ⟨357, true, (357837/1000000)⟩, ⟨58, true, (260349/500000)⟩, ⟨28, true, (6961/20000)⟩, ⟨78, true, (38939/200000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (164833424283/200000000000)⟩, ⟨389, false, (17071024271/25000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨58, false, (174254769853/200000000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨28, false, (28494874469/50000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124579/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 27, 28, 29, 30, 32, 36, 41, 43, 47, 50, 51, 57, 58, 59, 62, 65, 71, 72, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 22, [64, 41, 63, 39, 38, 71, 52], ⟨567, true, (22423/125000)⟩⟩, ⟨.polynomial 80, [1, 12, 36, 38, 71, 66, 49], ⟨256, true, (160569/1000000)⟩⟩, ⟨.polynomial 27, [24, 65, 75, 9, 76, 66, 30], ⟨36, true, (207041/1000000)⟩⟩, ⟨.polynomial 29, [72, 26, 74, 22, 43, 64, 48], ⟨26, true, (82839/500000)⟩⟩, ⟨.polynomial 30, [80, 9, 24, 78, 30, 22, 57], ⟨247, true, (49697/250000)⟩⟩, ⟨.polynomial 81, [62, 23, 20, 10, 22, 63, 41], ⟨479, true, (15711/100000)⟩⟩, ⟨.polynomial 82, [19, 44, 22, 11, 72, 10, 54], ⟨578, true, (248369/1000000)⟩⟩, ⟨.polynomial 33, [16, 78, 29, 69, 31, 38, 61], ⟨568, true, (20001/125000)⟩⟩]
def state49 : List Endpoint := [⟨568, true, (20001/125000)⟩, ⟨578, true, (248369/1000000)⟩, ⟨479, true, (15711/100000)⟩, ⟨247, true, (49697/250000)⟩, ⟨26, true, (82839/500000)⟩, ⟨36, true, (207041/1000000)⟩, ⟨256, true, (160569/1000000)⟩, ⟨567, true, (22423/125000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 84, [75, 79, 29, 70, 16, 39, 62], ⟨168, true, (135849/1000000)⟩⟩, ⟨.polynomial 34, [34, 65, 30, 23, 17, 39, 57], ⟨78, true, (198811/1000000)⟩⟩, ⟨.polynomial 36, [6, 81, 79], ⟨28, true, (175839/500000)⟩⟩, ⟨.polynomial 38, [64, 8, 75], ⟨56, false, (144027/250000)⟩⟩, ⟨.polynomial 85, [65, 18, 85], ⟨357, false, (499109/1000000)⟩⟩, ⟨.polynomial 86, [10, 84, 75], ⟨38, true, (393041/1000000)⟩⟩, ⟨.polynomial 39, [88, 87, 19], ⟨45, true, (344533/1000000)⟩⟩, ⟨.polynomial 40, [88, 42, 14], ⟨56, true, (420407/1000000)⟩⟩]
def state50 : List Endpoint := [⟨56, true, (420407/1000000)⟩, ⟨45, true, (344533/1000000)⟩, ⟨38, true, (393041/1000000)⟩, ⟨357, false, (499109/1000000)⟩, ⟨56, false, (144027/250000)⟩, ⟨28, true, (175839/500000)⟩, ⟨78, true, (198811/1000000)⟩, ⟨168, true, (135849/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 41, [89, 6, 9], ⟨58, true, (27009/50000)⟩⟩, ⟨.polynomial 95, [29, 87, 24], ⟨234, true, (72397/250000)⟩⟩, ⟨.polynomial 43, [30, 16, 82], ⟨235, true, (351357/1000000)⟩⟩, ⟨.polynomial 87, [17, 88, 11], ⟨258, true, (413577/1000000)⟩⟩, ⟨.polynomial 96, [27, 83, 54], ⟨347, true, (369169/1000000)⟩⟩, ⟨.polynomial 46, [85, 84, 20], ⟨357, true, (45673/125000)⟩⟩, ⟨.polynomial 88, [26, 21, 55], ⟨156, true, (84861/200000)⟩⟩, ⟨.polynomial 97, [44, 33], ⟨15, true, (6997/50000)⟩⟩]
def state51 : List Endpoint := [⟨15, true, (6997/50000)⟩, ⟨156, true, (84861/200000)⟩, ⟨357, true, (45673/125000)⟩, ⟨347, true, (369169/1000000)⟩, ⟨258, true, (413577/1000000)⟩, ⟨235, true, (351357/1000000)⟩, ⟨234, true, (72397/250000)⟩, ⟨58, true, (27009/50000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 89, [53, 12], ⟨45, false, (1706/3125)⟩⟩, ⟨.polynomial 52, [7], ⟨123, true, (72397/250000)⟩⟩, ⟨.polynomial 54, [35], ⟨135, false, (865943/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [82, 96, 98, 23, 12, 27, 86], ⟨456, true, (4801/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [81, 6, 101, 34, 81], ⟨37, false, (83553/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [82, 7, 102, 35, 15, 80], ⟨78, false, (373721/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [83, 8, 103, 36, 84, 72], ⟨347, false, (144161/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [83, 93, 102, 28, 52, 98, 44], ⟨146, true, (404213/1000000)⟩⟩]
def state52 : List Endpoint := [⟨146, true, (404213/1000000)⟩, ⟨347, false, (144161/250000)⟩, ⟨78, false, (373721/1000000)⟩, ⟨37, false, (83553/200000)⟩, ⟨456, true, (4801/31250)⟩, ⟨135, false, (865943/1000000)⟩, ⟨123, true, (72397/250000)⟩, ⟨45, false, (1706/3125)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨146, true, (404213/1000000)⟩, ⟨347, false, (144161/250000)⟩, ⟨78, false, (373721/1000000)⟩, ⟨37, false, (83553/200000)⟩, ⟨456, true, (4801/31250)⟩, ⟨135, false, (865943/1000000)⟩, ⟨123, true, (72397/250000)⟩, ⟨45, false, (1706/3125)⟩, ⟨15, true, (6997/50000)⟩, ⟨156, true, (84861/200000)⟩, ⟨357, true, (45673/125000)⟩, ⟨347, true, (369169/1000000)⟩, ⟨258, true, (413577/1000000)⟩, ⟨235, true, (351357/1000000)⟩, ⟨58, true, (27009/50000)⟩, ⟨56, true, (420407/1000000)⟩, ⟨45, true, (344533/1000000)⟩, ⟨357, false, (499109/1000000)⟩, ⟨56, false, (144027/250000)⟩, ⟨28, true, (175839/500000)⟩, ⟨78, true, (198811/1000000)⟩, ⟨168, true, (135849/1000000)⟩, ⟨568, true, (20001/125000)⟩, ⟨578, true, (248369/1000000)⟩, ⟨479, true, (15711/100000)⟩, ⟨247, true, (49697/250000)⟩, ⟨36, true, (207041/1000000)⟩, ⟨256, true, (160569/1000000)⟩, ⟨567, true, (22423/125000)⟩, ⟨46, true, (231299/1000000)⟩, ⟨358, true, (76181/500000)⟩, ⟨137, true, (182579/1000000)⟩, ⟨157, true, (134817/1000000)⟩, ⟨457, true, (158533/1000000)⟩, ⟨37, true, (7101/25000)⟩, ⟨346, true, (247/2500)⟩, ⟨13, true, (170601/1000000)⟩, ⟨345, true, (134057/1000000)⟩, ⟨136, true, (9873/62500)⟩, ⟨148, true, (20077/50000)⟩, ⟨14, true, (301249/1000000)⟩, ⟨25, true, (346773/1000000)⟩, ⟨457, false, (237383/1000000)⟩, ⟨478, true, (10777/50000)⟩, ⟨468, true, (124847/1000000)⟩, ⟨17, true, (115249/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (164833424283/200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨249, false, (174073/200000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨58, false, (174254769853/200000000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124579/1000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 45, 53, 58, 60, 62, 63, 64, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [55, 62, 71, 26, 74, 11, 43], ⟨467, true, (184757/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [56, 63, 72, 27, 46, 32, 59], ⟨167, true, (111691/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [9, 35, 75, 76, 73, 46, 24], ⟨678, true, (1373/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [55, 27, 71, 28, 78, 43, 75], ⟨17, true, (115251/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [5, 3, 67, 39, 40, 44, 0], ⟨16, true, (81491/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [10, 14, 43, 69, 42, 72], ⟨346, true, (24747/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [11, 15, 44, 70, 72, 66, 45], ⟨468, true, (15767/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,3, false⟩, [12, 39, 38, 17, 20, 13], ⟨237, true, (196273/1000000)⟩⟩]
def state53 : List Endpoint := [⟨237, true, (196273/1000000)⟩, ⟨468, true, (15767/125000)⟩, ⟨346, true, (24747/250000)⟩, ⟨16, true, (81491/500000)⟩, ⟨17, true, (115251/1000000)⟩, ⟨678, true, (1373/12500)⟩, ⟨167, true, (111691/1000000)⟩, ⟨467, true, (184757/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [13, 40, 39, 18, 74, 68, 47], ⟨478, true, (55797/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [14, 41, 40, 19, 14], ⟨157, false, (15899/50000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,4, false⟩, [27, 38, 73, 74, 67, 26, 84], ⟨46, false, (111063/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [28, 39, 74, 75, 24, 3], ⟨236, true, (102041/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [29, 40, 75, 76, 77, 43], ⟨136, true, (81667/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,5, true⟩, [30, 41, 76, 77, 59, 55], ⟨456, false, (236197/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [31, 42, 77, 78, 19, 4], ⟨156, false, (75311/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [0, 13, 43, 47, 28, 21, 3], ⟨237, true, (204099/1000000)⟩⟩]
def state54 : List Endpoint := [⟨237, true, (204099/1000000)⟩, ⟨156, false, (75311/125000)⟩, ⟨456, false, (236197/1000000)⟩, ⟨136, true, (81667/500000)⟩, ⟨236, true, (102041/1000000)⟩, ⟨46, false, (111063/250000)⟩, ⟨157, false, (15899/50000)⟩, ⟨478, true, (55797/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,5, true⟩, [1, 14, 44, 48, 63, 2], ⟨457, false, (116827/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [65, 75, 40, 49, 58, 92, 36], ⟨27, true, (3279/20000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [66, 76, 41, 50, 33, 13, 89], ⟨67, true, (75517/500000)⟩⟩, ⟨.polynomial 58, [45, 48, 13], ⟨34, true, (33583/62500)⟩⟩, ⟨.polynomial 59, [54, 93, 30], ⟨35, true, (92803/125000)⟩⟩, ⟨.polynomial 62, [95, 17, 80], ⟨14, true, (301251/1000000)⟩⟩, ⟨.polynomial 103, [95, 3, 50], ⟨56, true, (211709/500000)⟩⟩, ⟨.polynomial 104, [11, 50, 87], ⟨235, true, (35561/100000)⟩⟩]
def state55 : List Endpoint := [⟨235, true, (35561/100000)⟩, ⟨56, true, (211709/500000)⟩, ⟨14, true, (301251/1000000)⟩, ⟨35, true, (92803/125000)⟩, ⟨34, true, (33583/62500)⟩, ⟨67, true, (75517/500000)⟩, ⟨27, true, (3279/20000)⟩, ⟨457, false, (116827/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨235, true, (35561/100000)⟩, ⟨56, true, (211709/500000)⟩, ⟨14, true, (301251/1000000)⟩, ⟨35, true, (92803/125000)⟩, ⟨34, true, (33583/62500)⟩, ⟨67, true, (75517/500000)⟩, ⟨27, true, (3279/20000)⟩, ⟨457, false, (116827/500000)⟩, ⟨237, true, (204099/1000000)⟩, ⟨156, false, (75311/125000)⟩, ⟨136, true, (81667/500000)⟩, ⟨46, false, (111063/250000)⟩, ⟨478, true, (55797/250000)⟩, ⟨468, true, (15767/125000)⟩, ⟨346, true, (24747/250000)⟩, ⟨16, true, (81491/500000)⟩, ⟨17, true, (115251/1000000)⟩, ⟨678, true, (1373/12500)⟩, ⟨167, true, (111691/1000000)⟩, ⟨467, true, (184757/1000000)⟩, ⟨146, true, (404213/1000000)⟩, ⟨78, false, (373721/1000000)⟩, ⟨37, false, (83553/200000)⟩, ⟨456, true, (4801/31250)⟩, ⟨123, true, (72397/250000)⟩, ⟨15, true, (6997/50000)⟩, ⟨357, true, (45673/125000)⟩, ⟨258, true, (413577/1000000)⟩, ⟨58, true, (27009/50000)⟩, ⟨45, true, (344533/1000000)⟩, ⟨357, false, (499109/1000000)⟩, ⟨56, false, (144027/250000)⟩, ⟨78, true, (198811/1000000)⟩, ⟨168, true, (135849/1000000)⟩, ⟨36, true, (207041/1000000)⟩, ⟨358, true, (76181/500000)⟩, ⟨137, true, (182579/1000000)⟩, ⟨345, true, (134057/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (164833424283/200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨58, false, (174254769853/200000000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨34, false, (209527907339/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124579/1000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 32, 34, 36, 38, 40, 41, 42, 44, 45, 50, 54, 55, 61, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 97, 98, 99] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 91, [60, 59, 13], ⟨248, true, (39017/125000)⟩⟩, ⟨.polynomial 64, [15, 55, 20], ⟨347, true, (75349/200000)⟩⟩, ⟨.polynomial 67, [12, 55, 35], ⟨138, true, (392183/1000000)⟩⟩, ⟨.polynomial 69, [57, 56, 20], ⟨378, true, (1849/6250)⟩⟩, ⟨.polynomial 70, [54, 16, 53], ⟨148, true, (102297/250000)⟩⟩, ⟨.polynomial 99, [5, 59, 13, 60, 35], ⟨236, true, (104291/1000000)⟩⟩, ⟨.polynomial 100, [53, 13, 68, 43, 32], ⟨45, false, (105231/200000)⟩⟩, ⟨.polynomial 101, [10, 58, 36, 42, 52], ⟨345, true, (27899/200000)⟩⟩]
def state56 : List Endpoint := [⟨345, true, (27899/200000)⟩, ⟨45, false, (105231/200000)⟩, ⟨236, true, (104291/1000000)⟩, ⟨148, true, (102297/250000)⟩, ⟨378, true, (1849/6250)⟩, ⟨138, true, (392183/1000000)⟩, ⟨347, true, (75349/200000)⟩, ⟨248, true, (39017/125000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 12, [72, 66, 10, 32, 52], ⟨13, true, (8669/50000)⟩⟩, ⟨.polynomial 105, [64, 29, 19, 32, 18], ⟨346, true, (104043/1000000)⟩⟩, ⟨.polynomial 75, [73, 36, 72, 8, 17], ⟨37, true, (59077/200000)⟩⟩, ⟨.polynomial 75, [74, 37, 73, 9, 33], ⟨457, true, (165207/1000000)⟩⟩, ⟨.polynomial 102, [74, 48, 28, 38, 34], ⟨157, true, (35361/250000)⟩⟩, ⟨.polynomial 93, [23, 75, 31, 16, 67, 38, 44], ⟨137, true, (192891/1000000)⟩⟩, ⟨.polynomial 106, [6, 75, 65, 48, 71, 15, 25], ⟨358, true, (80591/500000)⟩⟩, ⟨.polynomial 20, [73, 76, 10, 49, 72, 30, 56], ⟨46, true, (119143/500000)⟩⟩]
def state57 : List Endpoint := [⟨46, true, (119143/500000)⟩, ⟨358, true, (80591/500000)⟩, ⟨137, true, (192891/1000000)⟩, ⟨157, true, (35361/250000)⟩, ⟨457, true, (165207/1000000)⟩, ⟨37, true, (59077/200000)⟩, ⟨346, true, (104043/1000000)⟩, ⟨13, true, (8669/50000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 94, [67, 22, 43, 79, 15, 78, 37], ⟨245, true, (221391/1000000)⟩⟩, ⟨.polynomial 22, [72, 49, 71, 45, 43, 78, 63], ⟨567, true, (184589/1000000)⟩⟩, ⟨.polynomial 80, [1, 28, 41, 42, 78, 74, 61], ⟨256, true, (82927/500000)⟩⟩, ⟨.polynomial 27, [48, 73, 81, 9, 82, 74, 26], ⟨36, true, (5389/25000)⟩⟩, ⟨.polynomial 82, [15, 46, 17, 8, 77, 7, 63], ⟨578, true, (10393/40000)⟩⟩, ⟨.polynomial 33, [13, 82, 50, 74, 24, 34, 69], ⟨568, true, (41361/250000)⟩⟩, ⟨.polynomial 84, [80, 83, 24, 75, 13, 35, 70], ⟨168, true, (13653/100000)⟩⟩, ⟨.polynomial 34, [27, 72, 25, 19, 14, 35, 66], ⟨78, true, (20309/100000)⟩⟩]
def state58 : List Endpoint := [⟨78, true, (20309/100000)⟩, ⟨168, true, (13653/100000)⟩, ⟨568, true, (41361/250000)⟩, ⟨578, true, (10393/40000)⟩, ⟨36, true, (5389/25000)⟩, ⟨256, true, (82927/500000)⟩, ⟨567, true, (184589/1000000)⟩, ⟨245, true, (221391/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨78, true, (20309/100000)⟩, ⟨168, true, (13653/100000)⟩, ⟨568, true, (41361/250000)⟩, ⟨578, true, (10393/40000)⟩, ⟨36, true, (5389/25000)⟩, ⟨256, true, (82927/500000)⟩, ⟨567, true, (184589/1000000)⟩, ⟨46, true, (119143/500000)⟩, ⟨358, true, (80591/500000)⟩, ⟨137, true, (192891/1000000)⟩, ⟨157, true, (35361/250000)⟩, ⟨457, true, (165207/1000000)⟩, ⟨37, true, (59077/200000)⟩, ⟨346, true, (104043/1000000)⟩, ⟨13, true, (8669/50000)⟩, ⟨345, true, (27899/200000)⟩, ⟨45, false, (105231/200000)⟩, ⟨236, true, (104291/1000000)⟩, ⟨148, true, (102297/250000)⟩, ⟨14, true, (301251/1000000)⟩, ⟨67, true, (75517/500000)⟩, ⟨457, false, (116827/500000)⟩, ⟨136, true, (81667/500000)⟩, ⟨478, true, (55797/250000)⟩, ⟨468, true, (15767/125000)⟩, ⟨17, true, (115251/1000000)⟩, ⟨167, true, (111691/1000000)⟩, ⟨467, true, (184757/1000000)⟩, ⟨357, true, (45673/125000)⟩, ⟨45, true, (344533/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (164833424283/200000000000)⟩, ⟨358, false, (461658659943/1000000000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨58, false, (174254769853/200000000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (124579/1000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 26, 29, 31, 34, 36, 37, 40, 42, 43, 50, 53, 62, 63, 64, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 107, [38, 29, 30], ⟨34, false, (52351/62500)⟩⟩, ⟨.polynomial 37, [5, 8, 14], ⟨34, true, (557889/1000000)⟩⟩, ⟨.polynomial 38, [40, 6, 47], ⟨56, false, (567589/1000000)⟩⟩, ⟨.polynomial 85, [41, 15, 53], ⟨357, false, (121941/250000)⟩⟩, ⟨.polynomial 39, [55, 54, 15], ⟨45, true, (351207/1000000)⟩⟩, ⟨.polynomial 40, [55, 25, 11], ⟨56, true, (428623/1000000)⟩⟩, ⟨.polynomial 41, [56, 6, 9], ⟨58, true, (111183/200000)⟩⟩, ⟨.polynomial 95, [24, 55, 20], ⟨234, true, (150667/500000)⟩⟩]
def state59 : List Endpoint := [⟨234, true, (150667/500000)⟩, ⟨58, true, (111183/200000)⟩, ⟨56, true, (428623/1000000)⟩, ⟨45, true, (351207/1000000)⟩, ⟨357, false, (121941/250000)⟩, ⟨56, false, (567589/1000000)⟩, ⟨34, true, (557889/1000000)⟩, ⟨34, false, (52351/62500)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 43, [25, 13, 53], ⟨235, true, (72629/200000)⟩⟩, ⟨.polynomial 96, [22, 53, 36], ⟨347, true, (1909/5000)⟩⟩, ⟨.polynomial 108, [38, 19, 20], ⟨135, true, (699719/1000000)⟩⟩, ⟨.polynomial 46, [56, 55, 17], ⟨357, true, (370589/1000000)⟩⟩, ⟨.polynomial 88, [22, 18, 38], ⟨156, true, (109431/250000)⟩⟩, ⟨.polynomial 97, [32, 29], ⟨15, true, (146309/1000000)⟩⟩, ⟨.polynomial 89, [9, 11], ⟨456, true, (156347/1000000)⟩⟩, ⟨.polynomial 52, [7], ⟨123, true, (150667/500000)⟩⟩]
def state60 : List Endpoint := [⟨123, true, (150667/500000)⟩, ⟨456, true, (156347/1000000)⟩, ⟨15, true, (146309/1000000)⟩, ⟨156, true, (109431/250000)⟩, ⟨357, true, (370589/1000000)⟩, ⟨135, true, (699719/1000000)⟩, ⟨347, true, (1909/5000)⟩, ⟨235, true, (72629/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 54, [31], ⟨135, false, (172101/200000)⟩⟩, ⟨.polynomial 54, [6], ⟨345, false, (300281/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [56, 6, 68, 30, 56], ⟨37, false, (5157/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [57, 7, 69, 31, 18, 1], ⟨347, false, (567549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, false⟩, [58, 8, 70, 32, 56, 53], ⟨578, false, (267027/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [58, 64, 70, 25, 40, 68, 39], ⟨146, true, (408713/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [59, 65, 71, 26, 73, 12, 45], ⟨467, true, (47927/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [60, 66, 72, 27, 48, 32, 62], ⟨167, true, (22683/200000)⟩⟩]
def state61 : List Endpoint := [⟨167, true, (22683/200000)⟩, ⟨467, true, (47927/250000)⟩, ⟨146, true, (408713/1000000)⟩, ⟨578, false, (267027/500000)⟩, ⟨347, false, (567549/1000000)⟩, ⟨37, false, (5157/12500)⟩, ⟨345, false, (300281/1000000)⟩, ⟨135, false, (172101/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [40, 35, 74, 75, 73, 48, 26], ⟨678, true, (111661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [5, 2, 69, 38, 39, 44, 50], ⟨16, true, (41341/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [9, 13, 48, 71, 72, 67, 44], ⟨468, true, (31793/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,3, false⟩, [10, 37, 36, 15, 18, 11], ⟨237, true, (26397/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,1, true⟩, [11, 38, 37, 16, 62, 70], ⟨147, false, (34281/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [12, 39, 38, 17, 75, 70, 47], ⟨478, true, (22917/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [13, 40, 39, 18, 13], ⟨157, false, (11881/40000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,4, false⟩, [27, 37, 75, 76, 30, 26, 82], ⟨46, false, (54189/125000)⟩⟩]
def state62 : List Endpoint := [⟨46, false, (54189/125000)⟩, ⟨157, false, (11881/40000)⟩, ⟨478, true, (22917/100000)⟩, ⟨147, false, (34281/125000)⟩, ⟨237, true, (26397/125000)⟩, ⟨468, true, (31793/250000)⟩, ⟨16, true, (41341/250000)⟩, ⟨678, true, (111661/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [28, 38, 76, 77, 23, 4], ⟨236, true, (109503/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [29, 39, 77, 78, 22, 42], ⟨136, true, (17019/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,5, true⟩, [30, 40, 78, 79, 16, 55], ⟨456, false, (9213/40000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,1, true⟩, [31, 41, 79, 80, 69, 77, 6], ⟨146, false, (142533/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [32, 42, 80, 81, 19, 5], ⟨156, false, (589/1000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,8, false⟩, [33, 43, 81, 82, 70, 16], ⟨568, false, (404831/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [1, 14, 44, 48, 29, 22, 5], ⟨237, true, (218461/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, true⟩, [2, 15, 45, 49, 70, 4], ⟨457, false, (114453/500000)⟩⟩]
def state63 : List Endpoint := [⟨457, false, (114453/500000)⟩, ⟨237, true, (218461/1000000)⟩, ⟨568, false, (404831/1000000)⟩, ⟨156, false, (589/1000)⟩, ⟨146, false, (142533/250000)⟩, ⟨456, false, (9213/40000)⟩, ⟨136, true, (17019/100000)⟩, ⟨236, true, (109503/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,1, true⟩, [3, 16, 46, 50, 82, 4], ⟨147, false, (128843/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [73, 80, 44, 51, 35, 15, 90], ⟨67, true, (30737/200000)⟩⟩, ⟨.polynomial 59, [54, 92, 30], ⟨35, true, (379487/500000)⟩⟩, ⟨.polynomial 103, [93, 1, 49], ⟨56, true, (215637/500000)⟩⟩, ⟨.polynomial 104, [11, 49, 89], ⟨235, true, (368357/1000000)⟩⟩, ⟨.polynomial 64, [58, 89, 22], ⟨347, true, (388751/1000000)⟩⟩, ⟨.polynomial 109, [34, 55, 56], ⟨135, true, (176231/250000)⟩⟩, ⟨.polynomial 67, [13, 90, 48], ⟨138, true, (9993/25000)⟩⟩]
def state64 : List Endpoint := [⟨138, true, (9993/25000)⟩, ⟨135, true, (176231/250000)⟩, ⟨347, true, (388751/1000000)⟩, ⟨235, true, (368357/1000000)⟩, ⟨56, true, (215637/500000)⟩, ⟨35, true, (379487/500000)⟩, ⟨67, true, (30737/200000)⟩, ⟨147, false, (128843/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨138, true, (9993/25000)⟩, ⟨135, true, (176231/250000)⟩, ⟨347, true, (388751/1000000)⟩, ⟨235, true, (368357/1000000)⟩, ⟨56, true, (215637/500000)⟩, ⟨35, true, (379487/500000)⟩, ⟨147, false, (128843/500000)⟩, ⟨457, false, (114453/500000)⟩, ⟨237, true, (218461/1000000)⟩, ⟨568, false, (404831/1000000)⟩, ⟨156, false, (589/1000)⟩, ⟨46, false, (54189/125000)⟩, ⟨478, true, (22917/100000)⟩, ⟨468, true, (31793/250000)⟩, ⟨678, true, (111661/1000000)⟩, ⟨167, true, (22683/200000)⟩, ⟨467, true, (47927/250000)⟩, ⟨146, true, (408713/1000000)⟩, ⟨37, false, (5157/12500)⟩, ⟨345, false, (300281/1000000)⟩, ⟨135, false, (172101/200000)⟩, ⟨123, true, (150667/500000)⟩, ⟨456, true, (156347/1000000)⟩, ⟨15, true, (146309/1000000)⟩, ⟨357, true, (370589/1000000)⟩, ⟨58, true, (111183/200000)⟩, ⟨45, true, (351207/1000000)⟩, ⟨357, false, (121941/250000)⟩, ⟨56, false, (567589/1000000)⟩, ⟨34, true, (557889/1000000)⟩, ⟨34, false, (52351/62500)⟩, ⟨78, true, (20309/100000)⟩, ⟨36, true, (5389/25000)⟩, ⟨358, true, (80591/500000)⟩, ⟨137, true, (192891/1000000)⟩, ⟨345, true, (27899/200000)⟩, ⟨14, true, (301251/1000000)⟩, ⟨17, true, (115251/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (164833424283/200000000000)⟩, ⟨134, false, (875421/1000000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨58, false, (174254769853/200000000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 16, 18, 21, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 36, 41, 43, 44, 45, 46, 47, 48, 52, 56, 57, 63, 67, 73, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 69, [49, 48, 14], ⟨378, true, (297661/1000000)⟩⟩, ⟨.polynomial 70, [47, 13, 46], ⟨148, true, (41517/100000)⟩⟩, ⟨.polynomial 99, [5, 51, 10, 52, 29], ⟨236, true, (55943/500000)⟩⟩, ⟨.polynomial 73, [4, 52, 53, 37, 30], ⟨136, true, (85591/500000)⟩⟩, ⟨.polynomial 100, [48, 11, 59, 39, 28], ⟨45, false, (20247/40000)⟩⟩, ⟨.polynomial 101, [10, 52, 31, 38, 47], ⟨345, true, (2281/15625)⟩⟩, ⟨.polynomial 12, [63, 58, 42, 27, 47], ⟨13, true, (88711/500000)⟩⟩, ⟨.polynomial 105, [57, 24, 3, 29, 17], ⟨346, true, (109973/1000000)⟩⟩]
def state65 : List Endpoint := [⟨346, true, (109973/1000000)⟩, ⟨13, true, (88711/500000)⟩, ⟨345, true, (2281/15625)⟩, ⟨45, false, (20247/40000)⟩, ⟨136, true, (85591/500000)⟩, ⟨236, true, (55943/500000)⟩, ⟨148, true, (41517/100000)⟩, ⟨378, true, (297661/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 75, [64, 32, 63, 10, 15], ⟨37, true, (38563/125000)⟩⟩, ⟨.polynomial 75, [65, 33, 64, 11, 27], ⟨457, true, (171171/1000000)⟩⟩, ⟨.polynomial 102, [65, 44, 47, 34, 28], ⟨157, true, (147007/1000000)⟩⟩, ⟨.polynomial 93, [7, 66, 26, 16, 60, 34, 39], ⟨137, true, (101839/500000)⟩⟩, ⟨.polynomial 106, [6, 66, 59, 44, 63, 16, 23], ⟨358, true, (1063/6250)⟩⟩, ⟨.polynomial 22, [63, 44, 62, 38, 37, 67, 56], ⟨567, true, (37761/200000)⟩⟩, ⟨.polynomial 27, [40, 63, 69, 6, 70, 64, 21], ⟨36, true, (3518/15625)⟩⟩, ⟨.polynomial 82, [13, 39, 15, 5, 66, 4, 55], ⟨578, true, (134763/500000)⟩⟩]
def state66 : List Endpoint := [⟨578, true, (134763/500000)⟩, ⟨36, true, (3518/15625)⟩, ⟨567, true, (37761/200000)⟩, ⟨358, true, (1063/6250)⟩, ⟨137, true, (101839/500000)⟩, ⟨157, true, (147007/1000000)⟩, ⟨457, true, (171171/1000000)⟩, ⟨37, true, (38563/125000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 31, [21, 31, 39, 65, 9, 2, 36], ⟨67, true, (77387/500000)⟩⟩, ⟨.polynomial 33, [11, 71, 43, 65, 22, 30, 47], ⟨568, true, (85217/500000)⟩⟩, ⟨.polynomial 34, [47, 63, 54, 17, 11, 30, 58], ⟨78, true, (13009/62500)⟩⟩, ⟨.polynomial 107, [63, 45, 38], ⟨34, false, (825223/1000000)⟩⟩, ⟨.polynomial 38, [64, 5, 70], ⟨56, false, (557997/1000000)⟩⟩, ⟨.polynomial 85, [12, 76, 45], ⟨35, true, (772093/1000000)⟩⟩, ⟨.polynomial 85, [66, 13, 77], ⟨357, false, (94929/200000)⟩⟩, ⟨.polynomial 86, [8, 77, 71], ⟨38, true, (25697/62500)⟩⟩]
def state67 : List Endpoint := [⟨38, true, (25697/62500)⟩, ⟨357, false, (94929/200000)⟩, ⟨35, true, (772093/1000000)⟩, ⟨56, false, (557997/1000000)⟩, ⟨34, false, (825223/1000000)⟩, ⟨78, true, (13009/62500)⟩, ⟨568, true, (85217/500000)⟩, ⟨67, true, (77387/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨38, true, (25697/62500)⟩, ⟨357, false, (94929/200000)⟩, ⟨35, true, (772093/1000000)⟩, ⟨56, false, (557997/1000000)⟩, ⟨34, false, (825223/1000000)⟩, ⟨78, true, (13009/62500)⟩, ⟨568, true, (85217/500000)⟩, ⟨67, true, (77387/500000)⟩, ⟨578, true, (134763/500000)⟩, ⟨36, true, (3518/15625)⟩, ⟨567, true, (37761/200000)⟩, ⟨358, true, (1063/6250)⟩, ⟨137, true, (101839/500000)⟩, ⟨157, true, (147007/1000000)⟩, ⟨457, true, (171171/1000000)⟩, ⟨37, true, (38563/125000)⟩, ⟨346, true, (109973/1000000)⟩, ⟨13, true, (88711/500000)⟩, ⟨345, true, (2281/15625)⟩, ⟨45, false, (20247/40000)⟩, ⟨136, true, (85591/500000)⟩, ⟨236, true, (55943/500000)⟩, ⟨148, true, (41517/100000)⟩, ⟨147, false, (128843/500000)⟩, ⟨568, false, (404831/1000000)⟩, ⟨478, true, (22917/100000)⟩, ⟨468, true, (31793/250000)⟩, ⟨167, true, (22683/200000)⟩, ⟨467, true, (47927/250000)⟩, ⟨357, true, (370589/1000000)⟩, ⟨14, true, (301251/1000000)⟩, ⟨17, true, (115251/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (164833424283/200000000000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 30, 33, 36, 37, 39, 40, 48, 60, 61, 62, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 39, [48, 47, 14], ⟨45, true, (357171/1000000)⟩⟩, ⟨.polynomial 40, [48, 8, 11], ⟨56, true, (436579/1000000)⟩⟩, ⟨.polynomial 110, [5, 48, 26], ⟨58, false, (217457/250000)⟩⟩, ⟨.polynomial 41, [50, 8, 11], ⟨58, true, (57067/100000)⟩⟩, ⟨.polynomial 95, [25, 49, 20], ⟨234, true, (314859/1000000)⟩⟩, ⟨.polynomial 96, [21, 46, 33], ⟨347, true, (394681/1000000)⟩⟩, ⟨.polynomial 108, [35, 18, 19], ⟨135, true, (360637/500000)⟩⟩, ⟨.polynomial 46, [49, 48, 17], ⟨357, true, (74961/200000)⟩⟩]
def state68 : List Endpoint := [⟨357, true, (74961/200000)⟩, ⟨135, true, (360637/500000)⟩, ⟨347, true, (394681/1000000)⟩, ⟨234, true, (314859/1000000)⟩, ⟨58, true, (57067/100000)⟩, ⟨58, false, (217457/250000)⟩, ⟨56, true, (436579/1000000)⟩, ⟨45, true, (357171/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 88, [21, 18, 35], ⟨156, true, (449227/1000000)⟩⟩, ⟨.polynomial 97, [39, 28], ⟨15, true, (152193/1000000)⟩⟩, ⟨.polynomial 89, [9, 13], ⟨456, true, (162351/1000000)⟩⟩, ⟨.polynomial 111, [25, 34], ⟨145, true, (64027/500000)⟩⟩, ⟨.polynomial 52, [7], ⟨123, true, (314859/1000000)⟩⟩, ⟨.polynomial 53, [1], ⟨134, false, (435973/500000)⟩⟩, ⟨.polynomial 54, [32], ⟨135, false, (13344/15625)⟩⟩, ⟨.polynomial 54, [8], ⟨345, false, (139363/500000)⟩⟩]
def state69 : List Endpoint := [⟨345, false, (139363/500000)⟩, ⟨135, false, (13344/15625)⟩, ⟨134, false, (435973/500000)⟩, ⟨123, true, (314859/1000000)⟩, ⟨145, true, (64027/500000)⟩, ⟨456, true, (162351/1000000)⟩, ⟨15, true, (152193/1000000)⟩, ⟨156, true, (449227/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [52, 8, 63, 31, 52], ⟨37, false, (51043/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [53, 9, 64, 32, 17, 14], ⟨78, false, (90439/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [54, 10, 65, 33, 22, 2], ⟨347, false, (1363/2500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [54, 59, 65, 28, 49, 63, 41], ⟨146, true, (206497/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [55, 60, 66, 29, 68, 14, 45], ⟨467, true, (99263/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [56, 61, 67, 30, 52, 33, 58], ⟨167, true, (57609/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [41, 36, 69, 70, 68, 48, 28], ⟨678, true, (22701/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [4, 2, 64, 39, 40, 53, 54], ⟨16, true, (169617/1000000)⟩⟩]
def state70 : List Endpoint := [⟨16, true, (169617/1000000)⟩, ⟨678, true, (22701/200000)⟩, ⟨167, true, (57609/500000)⟩, ⟨467, true, (99263/500000)⟩, ⟨146, true, (206497/500000)⟩, ⟨347, false, (1363/2500)⟩, ⟨78, false, (90439/250000)⟩, ⟨37, false, (51043/125000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [9, 15, 44, 66, 67, 63, 46], ⟨468, true, (128083/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 38, 37, 17, 9, 57], ⟨457, false, (114163/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [11, 39, 38, 18, 69, 65, 48], ⟨478, true, (234391/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [12, 40, 39, 19, 12], ⟨157, false, (275533/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,4, false⟩, [29, 38, 69, 70, 32, 27, 76], ⟨46, false, (413637/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [30, 39, 70, 71, 22, 41], ⟨136, true, (181231/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,5, true⟩, [31, 40, 71, 72, 14, 4], ⟨456, false, (214239/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [32, 41, 72, 73, 16, 3], ⟨156, false, (573339/1000000)⟩⟩]
def state71 : List Endpoint := [⟨156, false, (573339/1000000)⟩, ⟨456, false, (214239/1000000)⟩, ⟨136, true, (181231/1000000)⟩, ⟨46, false, (413637/1000000)⟩, ⟨157, false, (275533/1000000)⟩, ⟨478, true, (234391/1000000)⟩, ⟨457, false, (114163/500000)⟩, ⟨468, true, (128083/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [0, 10, 42, 45, 34, 49, 41], ⟨37, true, (61833/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, true⟩, [1, 11, 43, 46, 65, 2], ⟨457, false, (220979/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,1, true⟩, [2, 12, 44, 47, 2], ⟨157, false, (67329/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [68, 72, 43, 48, 33, 11, 81], ⟨67, true, (6273/40000)⟩⟩, ⟨.polynomial 59, [3, 83, 28], ⟨35, true, (77697/100000)⟩⟩, ⟨.polynomial 59, [73, 4, 84], ⟨357, false, (7406/15625)⟩⟩, ⟨.polynomial 103, [85, 2, 48], ⟨56, true, (43863/100000)⟩⟩, ⟨.polynomial 112, [55, 9, 19], ⟨134, true, (352099/500000)⟩⟩]
def state72 : List Endpoint := [⟨134, true, (352099/500000)⟩, ⟨56, true, (43863/100000)⟩, ⟨357, false, (7406/15625)⟩, ⟨35, true, (77697/100000)⟩, ⟨67, true, (6273/40000)⟩, ⟨157, false, (67329/250000)⟩, ⟨457, false, (220979/1000000)⟩, ⟨37, true, (61833/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨134, true, (352099/500000)⟩, ⟨56, true, (43863/100000)⟩, ⟨357, false, (7406/15625)⟩, ⟨35, true, (77697/100000)⟩, ⟨157, false, (67329/250000)⟩, ⟨457, false, (220979/1000000)⟩, ⟨156, false, (573339/1000000)⟩, ⟨46, false, (413637/1000000)⟩, ⟨478, true, (234391/1000000)⟩, ⟨468, true, (128083/1000000)⟩, ⟨16, true, (169617/1000000)⟩, ⟨678, true, (22701/200000)⟩, ⟨167, true, (57609/500000)⟩, ⟨467, true, (99263/500000)⟩, ⟨146, true, (206497/500000)⟩, ⟨78, false, (90439/250000)⟩, ⟨37, false, (51043/125000)⟩, ⟨345, false, (139363/500000)⟩, ⟨134, false, (435973/500000)⟩, ⟨123, true, (314859/1000000)⟩, ⟨456, true, (162351/1000000)⟩, ⟨15, true, (152193/1000000)⟩, ⟨357, true, (74961/200000)⟩, ⟨58, true, (57067/100000)⟩, ⟨58, false, (217457/250000)⟩, ⟨45, true, (357171/1000000)⟩, ⟨56, false, (557997/1000000)⟩, ⟨36, true, (3518/15625)⟩, ⟨567, true, (37761/200000)⟩, ⟨358, true, (1063/6250)⟩, ⟨137, true, (101839/500000)⟩, ⟨157, true, (147007/1000000)⟩, ⟨346, true, (109973/1000000)⟩, ⟨345, true, (2281/15625)⟩, ⟨14, true, (301251/1000000)⟩, ⟨17, true, (115251/1000000)⟩, ⟨124, false, (875421/1000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 5, 6, 8, 11, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 30, 32, 36, 37, 39, 43, 49, 50, 51, 52, 53, 56, 58, 70, 71, 74, 75, 76, 77, 78, 79, 81, 82, 83, 86, 87, 88, 89] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 64, [32, 42, 13], ⟨347, true, (401499/1000000)⟩⟩, ⟨.polynomial 109, [23, 31, 32], ⟨135, true, (72549/100000)⟩⟩, ⟨.polynomial 65, [4, 45, 44], ⟨567, false, (17999/62500)⟩⟩, ⟨.polynomial 70, [43, 11, 42], ⟨148, true, (420391/1000000)⟩⟩, ⟨.polynomial 113, [35, 32, 16], ⟨156, true, (45103/100000)⟩⟩, ⟨.polynomial 73, [3, 47, 48, 35, 7], ⟨136, true, (182311/1000000)⟩⟩, ⟨.polynomial 100, [44, 11, 52, 39, 28], ⟨45, false, (480341/1000000)⟩⟩, ⟨.polynomial 101, [10, 48, 32, 36, 31], ⟨345, true, (15291/100000)⟩⟩]
def state73 : List Endpoint := [⟨345, true, (15291/100000)⟩, ⟨45, false, (480341/1000000)⟩, ⟨136, true, (182311/1000000)⟩, ⟨156, true, (45103/100000)⟩, ⟨148, true, (420391/1000000)⟩, ⟨567, false, (17999/62500)⟩, ⟨135, true, (72549/100000)⟩, ⟨347, true, (401499/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 12, [56, 8, 42, 27, 44], ⟨13, true, (183159/1000000)⟩⟩, ⟨.polynomial 114, [36, 18, 54, 41, 16], ⟨368, true, (23611/250000)⟩⟩, ⟨.polynomial 115, [20, 19, 55, 24, 17], ⟨168, true, (145377/1000000)⟩⟩, ⟨.polynomial 105, [54, 25, 5, 31, 17], ⟨346, true, (23723/200000)⟩⟩, ⟨.polynomial 116, [55, 24, 54, 7, 9], ⟨136, true, (182861/1000000)⟩⟩, ⟨.polynomial 75, [60, 35, 59, 12, 18], ⟨37, true, (326711/1000000)⟩⟩, ⟨.polynomial 75, [61, 36, 60, 13, 30], ⟨457, true, (88401/500000)⟩⟩, ⟨.polynomial 102, [61, 45, 50, 37, 31], ⟨157, true, (38043/250000)⟩⟩]
def state74 : List Endpoint := [⟨157, true, (38043/250000)⟩, ⟨457, true, (88401/500000)⟩, ⟨37, true, (326711/1000000)⟩, ⟨136, true, (182861/1000000)⟩, ⟨346, true, (23723/200000)⟩, ⟨168, true, (145377/1000000)⟩, ⟨368, true, (23611/250000)⟩, ⟨13, true, (183159/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 102, [32, 20, 62, 46, 38], ⟨17, false, (121439/500000)⟩⟩, ⟨.polynomial 117, [64, 45, 63, 30, 22], ⟨67, true, (163009/1000000)⟩⟩, ⟨.polynomial 93, [5, 64, 30, 21, 60, 39, 44], ⟨137, true, (8651/40000)⟩⟩, ⟨.polynomial 106, [11, 64, 60, 46, 63, 20, 26], ⟨358, true, (9181/50000)⟩⟩, ⟨.polynomial 20, [20, 65, 16, 47, 64, 30, 27], ⟨138, true, (106323/250000)⟩⟩, ⟨.polynomial 118, [19, 68, 21, 67, 38, 4, 37], ⟨145, true, (159827/1000000)⟩⟩, ⟨.polynomial 119, [63, 8, 2, 69, 66, 68, 37], ⟨345, true, (155103/1000000)⟩⟩, ⟨.polynomial 78, [19, 9, 2, 70, 67, 58, 41], ⟨78, true, (21517/100000)⟩⟩]
def state75 : List Endpoint := [⟨78, true, (21517/100000)⟩, ⟨345, true, (155103/1000000)⟩, ⟨145, true, (159827/1000000)⟩, ⟨138, true, (106323/250000)⟩, ⟨358, true, (9181/50000)⟩, ⟨137, true, (8651/40000)⟩, ⟨67, true, (163009/1000000)⟩, ⟨17, false, (121439/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨78, true, (21517/100000)⟩, ⟨345, true, (155103/1000000)⟩, ⟨145, true, (159827/1000000)⟩, ⟨358, true, (9181/50000)⟩, ⟨137, true, (8651/40000)⟩, ⟨67, true, (163009/1000000)⟩, ⟨157, true, (38043/250000)⟩, ⟨457, true, (88401/500000)⟩, ⟨37, true, (326711/1000000)⟩, ⟨136, true, (182861/1000000)⟩, ⟨346, true, (23723/200000)⟩, ⟨168, true, (145377/1000000)⟩, ⟨368, true, (23611/250000)⟩, ⟨13, true, (183159/1000000)⟩, ⟨45, false, (480341/1000000)⟩, ⟨148, true, (420391/1000000)⟩, ⟨457, false, (220979/1000000)⟩, ⟨478, true, (234391/1000000)⟩, ⟨678, true, (22701/200000)⟩, ⟨467, true, (99263/500000)⟩, ⟨146, true, (206497/500000)⟩, ⟨345, false, (139363/500000)⟩, ⟨357, true, (74961/200000)⟩, ⟨58, true, (57067/100000)⟩, ⟨45, true, (357171/1000000)⟩, ⟨14, true, (301251/1000000)⟩, ⟨17, true, (115251/1000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 29, 32, 35, 37, 38, 41, 46, 47, 49, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 22, [33, 0, 32, 23, 22, 35, 27], ⟨567, true, (38799/200000)⟩⟩, ⟨.polynomial 27, [25, 33, 37, 11, 38, 34, 17], ⟨36, true, (14961/62500)⟩⟩, ⟨.polynomial 107, [30, 26, 23], ⟨34, false, (99713/125000)⟩⟩, ⟨.polynomial 38, [31, 1, 36], ⟨56, false, (543773/1000000)⟩⟩, ⟨.polynomial 85, [12, 40, 26], ⟨35, true, (198629/250000)⟩⟩, ⟨.polynomial 85, [33, 13, 41], ⟨357, false, (228219/500000)⟩⟩, ⟨.polynomial 86, [4, 41, 18], ⟨38, true, (21341/50000)⟩⟩, ⟨.polynomial 39, [44, 43, 14], ⟨45, true, (181401/500000)⟩⟩]
def state76 : List Endpoint := [⟨45, true, (181401/500000)⟩, ⟨38, true, (21341/50000)⟩, ⟨357, false, (228219/500000)⟩, ⟨35, true, (198629/250000)⟩, ⟨56, false, (543773/1000000)⟩, ⟨34, false, (99713/125000)⟩, ⟨36, true, (14961/62500)⟩, ⟨567, true, (38799/200000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 40, [44, 13, 7], ⟨56, true, (112501/250000)⟩⟩, ⟨.polynomial 120, [19, 18, 29], ⟨134, true, (71447/100000)⟩⟩, ⟨.polynomial 96, [20, 42, 29], ⟨347, true, (410141/1000000)⟩⟩, ⟨.polynomial 108, [33, 15, 17], ⟨135, true, (185813/250000)⟩⟩, ⟨.polynomial 46, [45, 44, 11], ⟨357, true, (75999/200000)⟩⟩, ⟨.polynomial 121, [45, 25, 31], ⟨378, true, (300949/1000000)⟩⟩, ⟨.polynomial 97, [39, 28], ⟨15, true, (159801/1000000)⟩⟩, ⟨.polynomial 89, [7, 11], ⟨456, true, (33991/200000)⟩⟩]
def state77 : List Endpoint := [⟨456, true, (33991/200000)⟩, ⟨15, true, (159801/1000000)⟩, ⟨378, true, (300949/1000000)⟩, ⟨357, true, (75999/200000)⟩, ⟨135, true, (185813/250000)⟩, ⟨347, true, (410141/1000000)⟩, ⟨134, true, (71447/100000)⟩, ⟨56, true, (112501/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 53, [18], ⟨134, false, (840173/1000000)⟩⟩, ⟨.polynomial 53, [7], ⟨145, false, (28553/100000)⟩⟩, ⟨.polynomial 54, [19], ⟨135, false, (844897/1000000)⟩⟩, ⟨.polynomial 54, [7], ⟨345, false, (64187/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [48, 53, 11, 18, 13, 23], ⟨368, true, (5967/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [49, 8, 57, 29, 49], ⟨37, false, (201577/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,4, true⟩, [50, 9, 58, 30, 19, 2], ⟨347, false, (31957/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [50, 2, 58, 21, 48, 13, 38], ⟨146, true, (210787/500000)⟩⟩]
def state78 : List Endpoint := [⟨146, true, (210787/500000)⟩, ⟨347, false, (31957/62500)⟩, ⟨37, false, (201577/500000)⟩, ⟨368, true, (5967/62500)⟩, ⟨345, false, (64187/250000)⟩, ⟨135, false, (844897/1000000)⟩, ⟨145, false, (28553/100000)⟩, ⟨134, false, (840173/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [51, 3, 59, 22, 61, 13, 41], ⟨467, true, (206837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [52, 4, 60, 23, 51, 29, 54], ⟨167, true, (58711/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [3, 1, 58, 36, 39, 51, 52], ⟨16, true, (176551/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [8, 33, 31, 14, 7, 9], ⟨457, false, (207257/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [9, 34, 32, 15, 62, 59, 43], ⟨478, true, (48049/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [10, 35, 33, 16, 10], ⟨157, false, (248627/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,4, false⟩, [24, 29, 62, 63, 27, 22, 67], ⟨46, false, (379767/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,7, false⟩, [25, 30, 63, 64, 9, 67], ⟨67, false, (219919/1000000)⟩⟩]
def state79 : List Endpoint := [⟨67, false, (219919/1000000)⟩, ⟨46, false, (379767/1000000)⟩, ⟨157, false, (248627/1000000)⟩, ⟨478, true, (48049/200000)⟩, ⟨457, false, (207257/1000000)⟩, ⟨16, true, (176551/1000000)⟩, ⟨167, true, (58711/500000)⟩, ⟨467, true, (206837/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [26, 31, 64, 65, 20, 36], ⟨136, true, (39101/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,8, false⟩, [27, 32, 65, 66, 36, 19], ⟨368, true, (98731/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,5, true⟩, [28, 33, 66, 67, 14, 6], ⟨456, false, (12147/62500)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 5,1, true⟩, [29, 34, 67, 68, 16, 5], ⟨156, false, (551257/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [0, 10, 35, 42, 31, 49, 34], ⟨37, true, (328901/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, true⟩, [1, 11, 36, 43, 19, 2], ⟨457, false, (199541/1000000)⟩⟩, ⟨.polynomial 59, [1, 74, 25], ⟨35, true, (100237/125000)⟩⟩, ⟨.polynomial 112, [49, 6, 15], ⟨134, true, (367847/500000)⟩⟩]
def state80 : List Endpoint := [⟨134, true, (367847/500000)⟩, ⟨35, true, (100237/125000)⟩, ⟨457, false, (199541/1000000)⟩, ⟨37, true, (328901/1000000)⟩, ⟨156, false, (551257/1000000)⟩, ⟨456, false, (12147/62500)⟩, ⟨368, true, (98731/1000000)⟩, ⟨136, true, (39101/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨134, true, (367847/500000)⟩, ⟨35, true, (100237/125000)⟩, ⟨457, false, (199541/1000000)⟩, ⟨456, false, (12147/62500)⟩, ⟨368, true, (98731/1000000)⟩, ⟨136, true, (39101/200000)⟩, ⟨67, false, (219919/1000000)⟩, ⟨46, false, (379767/1000000)⟩, ⟨478, true, (48049/200000)⟩, ⟨16, true, (176551/1000000)⟩, ⟨167, true, (58711/500000)⟩, ⟨467, true, (206837/1000000)⟩, ⟨37, false, (201577/500000)⟩, ⟨345, false, (64187/250000)⟩, ⟨134, false, (840173/1000000)⟩, ⟨456, true, (33991/200000)⟩, ⟨15, true, (159801/1000000)⟩, ⟨357, true, (75999/200000)⟩, ⟨45, true, (181401/500000)⟩, ⟨56, false, (543773/1000000)⟩, ⟨36, true, (14961/62500)⟩, ⟨567, true, (38799/200000)⟩, ⟨137, true, (8651/40000)⟩, ⟨346, true, (23723/200000)⟩, ⟨168, true, (145377/1000000)⟩, ⟨17, true, (115251/1000000)⟩, ⟨38, false, (139101404257/250000000000)⟩, ⟨35, false, (876149/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 5, 6, 7, 8, 9, 11, 13, 14, 15, 18, 20, 23, 24, 25, 27, 32, 36, 38, 39, 44, 50, 51, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 64, [23, 30, 11], ⟨347, true, (104613/250000)⟩⟩, ⟨.polynomial 67, [6, 5, 25], ⟨138, true, (439613/1000000)⟩⟩, ⟨.polynomial 70, [31, 10, 30], ⟨148, true, (85249/200000)⟩⟩, ⟨.polynomial 122, [22, 5, 37, 18, 21], ⟨567, false, (25551/100000)⟩⟩, ⟨.polynomial 123, [35, 15, 34, 19, 0], ⟨346, true, (137143/1000000)⟩⟩, ⟨.polynomial 75, [40, 22, 39, 4, 7], ⟨37, true, (372131/1000000)⟩⟩, ⟨.polynomial 75, [41, 23, 40, 5, 18], ⟨457, true, (92093/500000)⟩⟩, ⟨.polynomial 75, [19, 9, 41, 6, 24], ⟨47, false, (109291/1000000)⟩⟩]
def state81 : List Endpoint := [⟨47, false, (109291/1000000)⟩, ⟨457, true, (92093/500000)⟩, ⟨37, true, (372131/1000000)⟩, ⟨346, true, (137143/1000000)⟩, ⟨567, false, (25551/100000)⟩, ⟨148, true, (85249/200000)⟩, ⟨138, true, (439613/1000000)⟩, ⟨347, true, (104613/250000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 75, [20, 10, 43, 25, 7], ⟨57, false, (53897/500000)⟩⟩, ⟨.polynomial 75, [21, 11, 44, 26, 43], ⟨347, false, (242507/500000)⟩⟩, ⟨.polynomial 102, [44, 32, 35, 27, 22], ⟨157, true, (158521/1000000)⟩⟩, ⟨.polynomial 124, [5, 21, 36, 41, 17], ⟨137, true, (24743/100000)⟩⟩, ⟨.polynomial 125, [47, 1, 46, 41, 14], ⟨17, true, (58613/500000)⟩⟩, ⟨.polynomial 117, [48, 34, 47, 24, 15], ⟨67, true, (37363/200000)⟩⟩, ⟨.polynomial 126, [31, 43, 2, 7, 4], ⟨157, true, (6673/40000)⟩⟩, ⟨.polynomial 77, [12, 16, 13, 33, 47, 31, 29], ⟨58, true, (614347/1000000)⟩⟩]
def state82 : List Endpoint := [⟨58, true, (614347/1000000)⟩, ⟨157, true, (6673/40000)⟩, ⟨67, true, (37363/200000)⟩, ⟨17, true, (58613/500000)⟩, ⟨137, true, (24743/100000)⟩, ⟨157, true, (158521/1000000)⟩, ⟨347, false, (242507/500000)⟩, ⟨57, false, (53897/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 20, [16, 49, 13, 36, 48, 25, 23], ⟨138, true, (492069/1000000)⟩⟩, ⟨.polynomial 78, [14, 11, 0, 52, 49, 4, 31], ⟨78, true, (256237/1000000)⟩⟩, ⟨.polynomial 22, [49, 0, 48, 2, 35, 51, 44], ⟨567, true, (209027/1000000)⟩⟩, ⟨.polynomial 27, [37, 49, 53, 14, 54, 50, 21], ⟨36, true, (276353/1000000)⟩⟩, ⟨.polynomial 107, [47, 38, 33], ⟨34, false, (154019/200000)⟩⟩, ⟨.polynomial 38, [48, 1, 52], ⟨56, false, (126699/250000)⟩⟩, ⟨.polynomial 39, [57, 56, 15], ⟨45, true, (185093/500000)⟩⟩, ⟨.polynomial 127, [15, 14, 25], ⟨45, false, (208313/500000)⟩⟩]
def state83 : List Endpoint := [⟨45, false, (208313/500000)⟩, ⟨45, true, (185093/500000)⟩, ⟨56, false, (126699/250000)⟩, ⟨34, false, (154019/200000)⟩, ⟨36, true, (276353/1000000)⟩, ⟨567, true, (209027/1000000)⟩, ⟨78, true, (256237/1000000)⟩, ⟨138, true, (492069/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨45, false, (208313/500000)⟩, ⟨45, true, (185093/500000)⟩, ⟨56, false, (126699/250000)⟩, ⟨34, false, (154019/200000)⟩, ⟨36, true, (276353/1000000)⟩, ⟨567, true, (209027/1000000)⟩, ⟨157, true, (6673/40000)⟩, ⟨67, true, (37363/200000)⟩, ⟨137, true, (24743/100000)⟩, ⟨346, true, (137143/1000000)⟩, ⟨456, false, (12147/62500)⟩, ⟨357, true, (75999/200000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 9, 10, 12, 19, 27, 41, 58] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 40, [12, 7, 5], ⟨56, true, (244421/500000)⟩⟩, ⟨.polynomial 108, [12, 9, 7], ⟨135, true, (3177/4000)⟩⟩, ⟨.polynomial 128, [1, 2], ⟨46, true, (72439/250000)⟩⟩, ⟨.polynomial 89, [4, 5], ⟨456, true, (37359/200000)⟩⟩, ⟨.polynomial 89, [14, 6], ⟨45, false, (192581/500000)⟩⟩, ⟨.polynomial 54, [3], ⟨345, false, (823/4000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,5, true⟩, [9, 15, 3, 10, 1, 0], ⟨456, false, (179439/1000000)⟩⟩]
def state84 : List Endpoint := [⟨456, false, (179439/1000000)⟩, ⟨345, false, (823/4000)⟩, ⟨45, false, (192581/500000)⟩, ⟨456, true, (37359/200000)⟩, ⟨46, true, (72439/250000)⟩, ⟨135, true, (3177/4000)⟩, ⟨56, true, (244421/500000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmppmpmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hBQS hCFP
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
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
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
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  exact false_of_endpoints (index := areaIndex (4,5,6))
    (l := 3) (u := 0) (low := (37359/200000)) (high := (179439/1000000))
    hstate84 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRppmmmppmpmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hBQS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmppmpmpp
